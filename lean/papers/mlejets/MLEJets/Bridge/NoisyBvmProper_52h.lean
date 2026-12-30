import MLEJets.Bridge.BvmProperModel_52h
import MLEJets.Bridge.NoisyBvmLinPaper_52g
import MLEJets.Bridge.P1KLComparableL2

/-!
# the noisy model — continuity on compact sets, and the two KL directions

* `P1ScoreFamily.noisy_Sig_contOn_joint`: `(u,η) ↦ Σₙ(u,η) = Σ[f_{ϑ₀+Δu,η}] + σ_ε²(u)I` is continuous on
  `{ϑ₀ + Δₙu_jet ∈ U} × H'`;
* `continuousOn_noisyLinG`: the paper's coordinate map `noisyLinG` is continuous where `σ₀² + Δₙ,ε vₑ > 0`;
* `P1ScoreFamily.isCompact_noisyLinSet`: with `Θ`, `S` compact, `Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))` is compact;
* `P1ScoreFamily.noisy_lin_contOn`, `noisy_reml_lin_contOn`: hence (with `Θ ⊆ U`, `S ⊆ (0,∞)`, `H ⊆ H'`) the
  log-likelihood ratio in the paper's coordinates, `(v,η) ↦ Lₙ(noisyLinG v, η)`, and its restricted version, are
  continuous on `noisyLinSet × H`, a compact set: the posterior is proper with a first moment (`BvmProper_52h`);
* `P1ScoreFamily.noisy_klM_ge_klFwd`: **comparability of the two KL directions** on `noisyUκ κ` (the noisy analogue of
  `klComparable_P1L2`): the spectrum of `I + Eₙ(u,η₀)` lies in `[c_κ, C_κ]` (`noisyRepS_specOn`), so
  `KL(P₀ ‖ P_u) = klM ≥ ρ · KL(P_u ‖ P₀)` with `ρ > 0` (`kl_both_bounds_of_l2`);
* `P1ScoreFamily.klM_lower_of_klFwd_lin`: `ass:identeps` in the paper's direction `KL(P_ϑ ‖ P₀) ≥ c‖v‖² - C` on
  `noisyLinSet` gives the bound on `klM` used by the 52g theorems.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.MeanE ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section


/-! ### Generic continuity along maps -/

/-- `CovData.continuousOn_logLik` along a map `b ↦ (f b, g b)`. -/
theorem CovData.continuousOn_logLik_comp {m : ℕ → ℕ} {q' : ℕ} {N : Type*} (C : CovData m q' N) {n : ℕ}
    {β : Type*} [TopologicalSpace β] {f : β → (Fin q' → ℝ)} {g : β → N} {A : Set β}
    (hS : ContinuousOn (fun b => C.Sig n (f b) (g b)) A) (y : EuclideanSpace ℝ (Fin (m n))) :
    ContinuousOn (fun b => C.logLik n (f b) (g b) y) A := by
  rw [continuousOn_iff_continuous_restrict] at hS ⊢
  replace hS : Continuous fun b : A => C.Sig n (f b.1) (g b.1) := hS
  have h1 := CovData.continuous_pdf (β := A) (S := fun b => C.Sig n (f b.1) (g b.1)) hS (fun b => C.Sig_pd n _ _)
  have h2 : Continuous fun b : A => ((b, y) : A × EuclideanSpace ℝ (Fin (m n))) :=
    continuous_id.prodMk continuous_const
  have h1' := h1.comp h2
  have hpos : ∀ (S : Matrix (Fin (m n)) (Fin (m n)) ℝ), S.PosDef → 0 < GaussianLean.Density.mvGaussianPDFReal S y :=
    fun S hS => by
      unfold GaussianLean.Density.mvGaussianPDFReal
      exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hS.det_pos _)) (Real.exp_pos _)
  have : Continuous fun b : A => Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n (f b.1) (g b.1)) y /
      GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 C.η₀) y) :=
    (h1'.div_const _).log fun b => (div_pos (hpos _ (C.Sig_pd n _ _)) (hpos _ (C.Sig_pd n 0 C.η₀))).ne'
  refine this.congr fun b => ?_
  simp only [Set.restrict_apply, CovData.logLik]

/-- `MeanData.continuousOn_LA` along a map `b ↦ (f b, g b)`. -/
theorem _root_.MLEJets.MeanE.MeanData.continuousOn_LA_comp {m : ℕ → ℕ} {q' : ℕ} {N : Type*} {r₀ : ℕ}
    (D : MLEJets.MeanE.MeanData m q' N r₀) {n : ℕ} {β : Type*} [TopologicalSpace β] {f : β → (Fin q' → ℝ)}
    {g : β → N} {A : Set β} (hS : ContinuousOn (fun b => D.C.Sig n (f b) (g b)) A)
    (y : EuclideanSpace ℝ (Fin (m n))) :
    ContinuousOn (fun b => D.LA n (f b) (g b) y) A := by
  have hc : Continuous fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => (D.A n)ᵀ * M * D.A n :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hA : ContinuousOn (fun b => D.contrastCov.Sig n (f b) (g b)) A := hc.comp_continuousOn hS
  exact D.contrastCov.continuousOn_logLik_comp hA (D.contr n y)

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- `noisyLinG` is continuous on `{v : σ₀² + Δₙ,ε vₑ > 0}`. -/
lemma continuousOn_noisyLinG {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ) :
    ContinuousOn (noisyLinG Δ σ0sq n) {v | 0 < σ0sq + Δ n (Fin.last q) * v (Fin.last q)} := by
  refine continuousOn_pi.2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    simp only [noisyLinG_last]
    refine ContinuousOn.div_const (ContinuousOn.mul continuousOn_const ?_) _
    refine ContinuousOn.log (by fun_prop) fun v hv => ?_
    have : 1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq = (σ0sq + Δ n (Fin.last q) * v (Fin.last q)) / σ0sq := by
      field_simp
    rw [this]; exact (div_pos hv hσ).ne'
  · have e : (fun v => noisyLinG Δ σ0sq n v i) = fun v => v i := by
      funext v; simp [noisyLinG, Function.update_of_ne hi]
    rw [e]; exact (continuous_apply i).continuousOn


/-- **`(u,η) ↦ Σₙ(u,η)` of the noisy model is continuous on `{ϑ₀ + Δₙu_jet ∈ U} × H'`.** -/
theorem noisy_Sig_contOn_joint (n : ℕ) :
    ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n z.1 z.2)
      {z | p3Loc P.θ0 (jetΔ Δ n) (jetRest q z.1) ∈ P.U ∧ z.2 ∈ P.H'} := by
  have hm : Continuous fun z : (Fin (q + 1) → ℝ) × P2Vec r => ((jetRest q z.1, z.2) : (Fin q → ℝ) × P2Vec r) :=
    ((jetRest q).continuous.comp continuous_fst).prodMk continuous_snd
  have h0 := P.continuousOn_Sig_joint K x (jetΔ Δ) n
  have h1 := h0.comp hm.continuousOn
    (s := {z : (Fin (q + 1) → ℝ) × P2Vec r | p3Loc P.θ0 (jetΔ Δ n) (jetRest q z.1) ∈ P.U ∧ z.2 ∈ P.H'})
    (fun z hz => hz)
  have h2 : Continuous fun z : (Fin (q + 1) → ℝ) × P2Vec r =>
      σ0sq * Real.exp (Δ n (Fin.last q) * z.1 (Fin.last q) / σ0sq) := by fun_prop
  have h3 := h1.add (h2.continuousOn.smul (continuousOn_const (c := (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))))
  refine h3.congr fun z _ => ?_
  rfl

include hΔ in
/-- **The paper's local parameter set is compact** (`Θ`, `S` compact, `Δₙ > 0`). -/
theorem isCompact_noisyLinSet {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) {S : Set ℝ} (hSc : IsCompact S)
    (n : ℕ) : IsCompact (P.noisyLinSet Δ σ0sq Θ S n) := by
  have hp : Continuous fun v : Fin (q + 1) → ℝ => p3Loc P.θ0 (jetΔ Δ n) (jetRest q v) := by
    unfold p3Loc; fun_prop
  have hs : Continuous fun v : Fin (q + 1) → ℝ => σ0sq + Δ n (Fin.last q) * v (Fin.last q) := by fun_prop
  have hcl : IsClosed (P.noisyLinSet Δ σ0sq Θ S n) :=
    (hΘc.isClosed.preimage hp).inter (hSc.isClosed.preimage hs)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  obtain ⟨B, hB⟩ := hΘc.isBounded.exists_norm_le
  obtain ⟨B', hB'⟩ := hSc.isBounded.exists_norm_le
  set M := ∑ i : Fin (q + 1), (B + ‖P.θ0‖ + B' + |σ0sq|) / Δ n i
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun v hv => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hM0 : ∀ i, 0 ≤ (B + ‖P.θ0‖ + B' + |σ0sq|) / Δ n i := fun i => by
    have := (norm_nonneg _).trans (hB _ hv.1)
    have := (norm_nonneg _).trans (hB' _ hv.2)
    exact div_nonneg (by positivity) (hΔ n i).le
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hM0 i)).2 fun i => ?_
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_univ i))
  rw [Real.norm_eq_abs, le_div_iff₀ (hΔ n i)]
  have hvm : |v i| * Δ n i = |Δ n i * v i| := by rw [abs_mul, abs_of_pos (hΔ n i)]; ring
  rw [hvm]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hv.1)
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' _ hv.2)
  induction i using Fin.lastCases with
  | last =>
    have h := hB' _ hv.2
    rw [Real.norm_eq_abs] at h
    have := abs_le.1 h
    have hs := le_abs_self σ0sq
    have hs2 := neg_abs_le σ0sq
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg P.θ0]
  | cast j =>
    have h := hB _ hv.1
    have hj := (norm_le_pi_norm (p3Loc P.θ0 (jetΔ Δ n) (jetRest q v)) j).trans h
    have hj0 := norm_le_pi_norm P.θ0 j
    simp only [p3Loc, Pi.add_apply, jetΔ, jetRest_apply, Real.norm_eq_abs] at hj hj0
    have e : Δ n (Fin.castSucc j) * v (Fin.castSucc j) =
        (P.θ0 j + Δ n (Fin.castSucc j) * v (Fin.castSucc j)) - P.θ0 j := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [abs_nonneg σ0sq]

include hσ in
/-- **Continuity of the noisy log-likelihood ratio in the paper's coordinates on `noisyLinSet × H`** (and the set is
compact), for `Θ ⊆ U` compact, `S ⊆ (0,∞)` compact, `H ⊆ H'`. -/
theorem noisy_lin_contOn {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ P.U) {S : Set ℝ}
    (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) {H : Set (P2Vec r)} (hH : H ⊆ P.H') (n : ℕ) :
    ∃ Kc : Set (Fin (q + 1) → ℝ), IsCompact Kc ∧ P.noisyLinSet Δ σ0sq Θ S n ⊆ Kc ∧
      ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r =>
        (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n (noisyLinG Δ σ0sq n z.1) z.2)
        (Kc ×ˢ H) := by
  refine ⟨_, P.isCompact_noisyLinSet Δ hΔ σ0sq hΘc hSc n, subset_rfl, ?_⟩
  have hS0 := P.noisy_Sig_contOn_joint K x Δ hΔ σ0sq hσ n
  have hG : ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r => ((noisyLinG Δ σ0sq n z.1, z.2) :
      (Fin (q + 1) → ℝ) × P2Vec r)) (P.noisyLinSet Δ σ0sq Θ S n ×ˢ H) := by
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    refine (continuousOn_noisyLinG Δ hσ n).comp continuous_fst.continuousOn fun z hz => ?_
    exact hSpos hz.1.2
  have hmaps : MapsTo (fun z : (Fin (q + 1) → ℝ) × P2Vec r => ((noisyLinG Δ σ0sq n z.1, z.2) :
      (Fin (q + 1) → ℝ) × P2Vec r)) (P.noisyLinSet Δ σ0sq Θ S n ×ˢ H)
      {z | p3Loc P.θ0 (jetΔ Δ n) (jetRest q z.1) ∈ P.U ∧ z.2 ∈ P.H'} := by
    intro z hz
    refine ⟨?_, hH hz.2⟩
    show p3Loc P.θ0 (jetΔ Δ n) (jetRest q (noisyLinG Δ σ0sq n z.1)) ∈ P.U
    rw [jetRest_noisyLinG]; exact hΘU hz.1.1
  have h := hS0.comp hG hmaps
  exact h

/-! ### The two KL directions -/

include hσ in
/-- **Comparability of the two KL directions on `noisyUκ κ`** (noisy analogue of `klComparable_P1L2`): the spectrum
of `I + Eₙ(u,η₀)` lies in `[c_κ, C_κ]`, so `klM = KL(P₀ ‖ P_u) ≥ ρ KL(P_u ‖ P₀)` for a `ρ > 0`. -/
theorem noisy_klM_ge_klFwd {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ ρ > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ P.noisyUκ Δ κ n,
      ρ * (InformationTheory.klDiv
          (multivariateGaussian 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n u P.η0))
          (multivariateGaussian 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n 0 P.η0))).toReal ≤
        (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0 := by
  set a := P.cκ σ0sq κ
  set b := P.Cκ σ0sq κ
  have ha : 0 < a := P.cκ_pos σ0sq κ
  have hab : a ≤ b := P.cκ_le_Cκ σ0sq hσ κ hκ
  have hb : 0 < b := ha.trans_le hab
  set ρ := (2 * a) / (2 * (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2)) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, ?_⟩
  have hspec := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem)
  filter_upwards [hspec] with n hn u hu
  obtain ⟨hT0, h1, h2, h3, h4⟩ := kl_both_bounds_of_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData
    (P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ) rfl n u ha (fun i => hn u hu P.η0 rfl i)
  set T := ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).Eη n u (P.noisyCov K x Δ hΔ σ0sq hσ).covData.η₀ *
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).Eη n u (P.noisyCov K x Δ hΔ σ0sq hσ).covData.η₀).trace
  have hden : 0 < 2 * (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2) := by positivity
  calc ρ * _ ≤ ρ * (T / (2 * a)) := mul_le_mul_of_nonneg_left h2 hρ0.le
    _ = T / (2 * (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2)) := by
        rw [hρ]; field_simp
    _ ≤ _ := h3

include hσ in
/-- **`ass:identeps` in the paper's direction gives the bound on `klM`**: if
`KL(P_{noisyLinG v,η₀} ‖ P₀) ≥ c‖v‖² - C` on `noisyLinSet Θ S` (`Θ` with a uniform margin in `U`, `S ⊂ [a,b]`,
`a > 0`, `Δₙ → 0`), then `klM(noisyLinG v, η₀) = KL(P₀ ‖ P_{noisyLinG v,η₀}) ≥ c'‖v‖² - C'` there. -/
theorem klM_lower_of_klFwd_lin (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) {S : Set ℝ} (hSpos : S ⊆ Ioi 0)
    (hSb : ∃ a b : ℝ, 0 < a ∧ S ⊆ Icc a b)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet Δ σ0sq Θ S n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n (noisyLinG Δ σ0sq n v) P.η0))
        (multivariateGaussian 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n 0 P.η0))).toReal) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet Δ σ0sq Θ S n,
      c * ‖v‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n (noisyLinG Δ σ0sq n v) P.η0 := by
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS Δ σ0sq hσ hΔ0 hΘU hSb
  obtain ⟨ρ, hρ, hρev⟩ := P.noisy_klM_ge_klFwd K x Δ hΔ σ0sq hσ hκ
  obtain ⟨c, C₀, hc, hev⟩ := hkl
  refine ⟨ρ * c, ρ * C₀, mul_pos hρ hc, ?_⟩
  filter_upwards [hev, hhull, hρev] with n h1 h2 h3 v hv
  have hu : noisyLinG Δ σ0sq n v ∈ P.noisyUκ Δ κ n :=
    h2 (subset_cubeHull _ (P.noisyLinG_mem Δ hσ hSpos (hΔ n _) hv))
  have := mul_le_mul_of_nonneg_left (h1 v hv) hρ.le
  calc ρ * c * ‖v‖ ^ 2 - ρ * C₀ = ρ * (c * ‖v‖ ^ 2 - C₀) := by ring
    _ ≤ _ := this
    _ ≤ _ := h3 _ hu

end P1ScoreFamily

end

end MLEJets.Bridge
