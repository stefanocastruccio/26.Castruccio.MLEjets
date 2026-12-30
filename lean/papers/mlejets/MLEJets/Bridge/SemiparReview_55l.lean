import MLEJets.Bridge.SemiparRowBundle_55k
import MLEJets.Bridge.ThmBvmNoNoise_52h
import MLEJets.Bridge.GridGlobalMLEDecoupled_53z
import MLEJets.Bridge.GridNuisLan_52e

/-!
# `thm:semipar`, repairs after the review of 55k

* **LAN in the paper's coordinate** (`σ_ε²` itself): `lanAt_lin_55l` (log chart ⟹ linear, any noisy model),
  `P1ScoreFamily.semipar_lan_lin_55l` (branches (ii), (iii)), `NlBetaFamily.semipar_iv_lan_lin_55l` (branch (iv), both design
  classes, working scale).
* **Branch (i), posterior**: `semipar_bvm_uncond_55l`, no premise on the posterior.
* **Branch (vi), working ML with the nuisance at `η*`**: `SemiparGrid52e.HStar.semipar_globalmle_working_55l`, under
  `thm:globalmle`'s own hypotheses (Assumption H near `ϑ₀` only), norming `Δ_h(η₀)`.

-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

section Lan
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK WithLp

/-- LAN (along every bounded sequence) passes from the logarithmic noise coordinate to the paper's linear one. -/
theorem lanAt_lin_55l {q r d : ℕ} (C : P2CovData (q + 1) r d)
    (hΔ : Tendsto (fun n => C.Δ n (Fin.last q)) atTop (𝓝 0)) {η : P2Vec r}
    (hEig : EigBdd fun n => C.covData.toExper.Γ n η) (hL : LANAt C.covData.toExper η) :
    LANAt C.linExper_55i η := by
  set X := C.covData.toExper with hX
  have hσ := C.σ0sq_pos
  have hZ : AsymptoticStats.BddP (Pb X η) (fun n ω => ‖X.Z n η ω‖) := by
    obtain ⟨c, Cu, hc, hev⟩ := hEig
    exact bddP_score_of_cov (CovData.isCovExper_toExper ({ C.covData with η₀ := η } : CovData _ _ _)) (K := Cu)
      (hev.mono fun n hn x => (hn x).2)
  obtain ⟨c, Cu, hc, hev⟩ := hEig
  rintro v ⟨T, hT⟩
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  set g : ℕ → Fin (q + 1) → ℝ := fun n => P1ScoreFamily.noisyLinG C.Δ C.σ0sq n (v n) with hg
  have hclose : ∀ δ > 0, ∀ᶠ n in atTop, ‖g n - v n‖ ≤ δ := fun δ hδ =>
    (P1ScoreFamily.noisyLinG_close C.Δ hσ (fun n => C.Δ_pos n _) hΔ T δ hδ).mono fun n hn => hn _ (hT n)
  have hsymm : ∀ n, (X.Γ n η).IsHermitian := fun n => (CovData.info_posSemidef C.covData n η).1
  have hent : ∀ᶠ n in atTop, ∀ a b, |X.Γ n η a b| ≤ 4 * |Cu| := by
    filter_upwards [hev] with n hn a b
    have hq : ∀ x : Fin (q + 1) → ℝ, 0 ≤ quad (X.Γ n η) x ∧ quad (X.Γ n η) x ≤ |Cu| * (x ⬝ᵥ x) := fun x => by
      have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact ⟨(mul_nonneg hc.le hx).trans (hn x).1, (hn x).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx)⟩
    have hba : X.Γ n η b a = X.Γ n η a b := by simpa using (hsymm n).apply a b
    have e1 : ∀ i j, quad (X.Γ n η) (Pi.single i 1 + Pi.single j 1) =
        X.Γ n η i i + X.Γ n η i j + X.Γ n η j i + X.Γ n η j j := fun i j => by
      simp [quad, Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
    have e2 : ∀ i, quad (X.Γ n η) (Pi.single i 1) = X.Γ n η i i := fun i => by simp [quad]
    have e3 : ∀ i, (Pi.single i (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Pi.single i 1 = 1 := fun i => by simp
    have e4 : (Pi.single a (1 : ℝ) + Pi.single b 1 : Fin (q + 1) → ℝ) ⬝ᵥ (Pi.single a 1 + Pi.single b 1) ≤ 4 := by
      by_cases h : a = b
      · subst h; simp [dotProduct_add, add_dotProduct]; norm_num
      · simp [dotProduct_add, add_dotProduct, h, Ne.symm h]; norm_num
    have h1 := hq (Pi.single a 1 + Pi.single b 1)
    have h2 := hq (Pi.single a 1)
    have h3 := hq (Pi.single b 1)
    rw [e1, hba] at h1; rw [e2, e3] at h2 h3
    have h4 := mul_le_mul_of_nonneg_left e4 (abs_nonneg Cu)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  -- the linear and the quadratic term
  have hw : Tendsto (fun n => ‖g n - v n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, h0⟩ := eventually_atTop.1 (hclose (ε / 2) (by positivity))
    exact ⟨n0, fun n hn => by simpa using lt_of_le_of_lt (h0 n hn) (by linarith)⟩
  have hquad : Tendsto (fun n => quad (X.Γ n η) (g n) - quad (X.Γ n η) (v n)) atTop (𝓝 0) := by
    have hb : ∀ᶠ n in atTop, |quad (X.Γ n η) (g n) - quad (X.Γ n η) (v n)| ≤
        (((q : ℝ) + 1) * ((q + 1) * (4 * |Cu| * (2 * T + 1)))) * ‖g n - v n‖ := by
      filter_upwards [hent, hclose 1 one_pos] with n h1 h2
      have e : quad (X.Γ n η) (g n) - quad (X.Γ n η) (v n) =
          ∑ a, ∑ b, X.Γ n η a b * (g n a * g n b - v n a * v n b) := by
        simp only [quad, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e]
      have hterm : ∀ a b, |X.Γ n η a b * (g n a * g n b - v n a * v n b)| ≤ 4 * |Cu| * (2 * T + 1) * ‖g n - v n‖ := by
        intro a b
        have ha : |g n a - v n a| ≤ ‖g n - v n‖ := norm_le_pi_norm (g n - v n) a
        have hb : |g n b - v n b| ≤ ‖g n - v n‖ := norm_le_pi_norm (g n - v n) b
        have hva : |v n a| ≤ T := (norm_le_pi_norm (v n) a).trans (hT n)
        have hvb : |v n b| ≤ T := (norm_le_pi_norm (v n) b).trans (hT n)
        have hgb : |g n b| ≤ T + 1 := by
          have := abs_add_le (g n b - v n b) (v n b); rw [sub_add_cancel] at this; linarith
        have e' : g n a * g n b - v n a * v n b = (g n a - v n a) * g n b + v n a * (g n b - v n b) := by ring
        have : |g n a * g n b - v n a * v n b| ≤ (2 * T + 1) * ‖g n - v n‖ := by
          rw [e']
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have i1 := mul_le_mul ha hgb (abs_nonneg _) (norm_nonneg _)
          have i2 := mul_le_mul hva hb (abs_nonneg _) hT0
          nlinarith
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (h1 a b) this (abs_nonneg _) (by positivity)
      calc _ ≤ ∑ a : Fin (q + 1), ∑ b : Fin (q + 1), 4 * |Cu| * (2 * T + 1) * ‖g n - v n‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hterm a b))
        _ = _ := by simp; ring
    refine squeeze_zero_norm' (hb.mono fun n hn => by simpa using hn) ?_
    simpa using hw.const_mul (((q : ℝ) + 1) * ((q + 1) * (4 * |Cu| * (2 * T + 1))))
  -- LAN along the truncated `gₙ`, which is bounded
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hclose 1 one_pos)
  set g' : ℕ → Fin (q + 1) → ℝ := fun n => if n0 ≤ n then g n else 0 with hg'
  have h1 := hL g' ⟨T + 1, fun n => by
    simp only [hg']; split_ifs with h
    · have := norm_add_le (g n - v n) (v n); rw [sub_add_cancel] at this; linarith [hn0 n h, hT n]
    · simp; linarith⟩
  have hlin : AsymptoticStats.ConvP (Pb X η) (fun n ω => (g n - v n) ⬝ᵥ X.Z n η ω) := by
    have h2 := ((AsymptoticStats.ConvP.of_tendsto (P := Pb X η) hw).mul_bddP hZ).const_mul ((q : ℝ) + 1)
    refine h2.of_abs_le fun n ω => ?_
    refine le_trans ?_ (le_abs_self _)
    calc |(g n - v n) ⬝ᵥ X.Z n η ω| ≤ ∑ i : Fin (q + 1), ‖g n - v n‖ * ‖X.Z n η ω‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm (g n - v n) i) (norm_le_pi_norm (X.Z n η ω) i)
              (abs_nonneg _) (norm_nonneg _))
      _ = _ := by simp
  have h1' : AsymptoticStats.ConvP (Pb X η) (fun n ω => (X.L n (g' n) η ω - X.L n 0 η ω) -
      (g' n ⬝ᵥ X.Z n η ω - quad (X.Γ n η) (g' n) / 2)) := h1
  have hq2 : Tendsto (fun n => (quad (X.Γ n η) (g n) - quad (X.Γ n η) (v n)) / 2) atTop (𝓝 0) := by
    simpa using hquad.div_const 2
  have h3 := (h1'.add hlin).sub (AsymptoticStats.ConvP.of_tendsto (P := Pb X η) hq2)
  have hPb : Pb C.linExper_55i η = Pb X η := funext fun n => by
    show C.covData.toExper.P n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n 0) η = _
    rw [P1ScoreFamily.noisyLinG_zero]; rfl
  rw [hPb]
  show AsymptoticStats.ConvP _ _
  refine h3.congr_abs (eventually_atTop.2 ⟨n0, fun n hn => Eventually.of_forall fun ω => ?_⟩)
  have hz : P1ScoreFamily.noisyLinG C.Δ C.σ0sq n 0 = 0 := P1ScoreFamily.noisyLinG_zero C.Δ C.σ0sq n
  show |(X.L n (g n) η ω - X.L n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n 0) η ω) -
    (v n ⬝ᵥ X.Z n η ω - quad (X.Γ n η) (v n) / 2)| = _
  rw [hz]; simp only [hg', if_pos hn, sub_dotProduct]
  congr 1; ring

namespace P1ScoreFamily
variable {q r r' d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')
/-- LAN at `f_⋆` in the paper's local parameter, from LAN in the log chart. -/
theorem semipar_lan_lin_of_55l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hL : LANAt ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper (P.augN A hs).η0) :
    LANAt ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).linExper_55i (P.augN A hs).η0 := by
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK (P.jetLower_55i hd hK hγd hjet)
  exact lanAt_lin_55l _ ((P.augN A hs).noiseRate_55i K x σ0sq hσ hd hγd hK hjetA hD hxD).1
    ((P.augN A hs).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (P.augN A hs).η0_mem hjetA) hL

/-- **`thm:semipar`(a), branches (ii), (iii), in the paper's coordinate**: LAN at `f_⋆` of the `h_⋆`-model, local parameter
`Δₙ⁻¹(ϑ^ε − ϑ₀^ε)` with `σ_ε²` itself. Design input: `ass:infoeps` of the working family. -/
theorem semipar_lan_lin_55l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) :
    LANAt ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).linExper_55i (P.augN A hs).η0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK (P.jetLower_55i hd hK hγd hjet)
  obtain ⟨hΔ0, hnJ, hnE⟩ := (P.augN A hs).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((P.augN A hs).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := (hK.eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast hn
  have h0 := (P.augN A hs).noisy_gaussCond0 K x _ ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ
    (P2Atoms.triv (q + 1) r' K) hU hD hxD hK1 hΔ0 hnJ hnE
  have h1 := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
    hσ).gaussCond0_covData (P2Atoms.triv (q + 1) r' K) h0
  exact P.semipar_lan_lin_of_55l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet
    (lanAt_of_cov_52e (CovData.isCovExper_toExper _) h1.lan h1.hnorm)
end P1ScoreFamily

end Lan

section Bvm
open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

section SemiparF
variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) (hs : HStar d P.γ') {R : ℝ}
  (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
local notation "PA" => P1ScoreLocal'.aug P hs
local notation "DR" => P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (PA)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
local notation "Pe" => P1ScoreLocal.RetData.extend (DR) R hR
local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
/-- Branch (i), posterior, no premise on the posterior; any closed nonempty `H₁ ⊆ H`. -/
theorem semipar_bvm_uncond_55l (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R)
    (hinfo : InfoAss (𝓜))
    (hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c * ‖u‖ ^ 2 - C ≤ (𝓜).R.kl₁ n u) :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      BvMLik' (Pb (𝓜).E (𝓜).E.η₀) (𝓜).E.L (fun n => (𝓜).E.Z n (𝓜).E.η₀) (fun n => (𝓜).E.Γ n (𝓜).E.η₀)
        (𝓜).Uθ (H₁ ×ˢ {(0 : ℝ)}) := by
  have hHA := semipar_HA_sub P hs hH hHR hR1
  have hid := semipar_identAss P hs hR hx hΘc hΘcv hΘU hΘ hHc hHv hη₀ hH hHR hR1 hkl
  intro H₁ h1 h2 h3
  exact thm_bvm_sub_paper_52h (PA) hR hx hΘc hΘcv hΘU hΘ (P.aug_scoreC2 hs hC2) hD hxD hK hKt hγd hinfo
    hid (fun p hp => (hHA hp).1) (fun p hp => (hHA hp).2) _
    (prod_mono h1 (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)) (h2.prod isClosed_singleton)
    (h3.prod (singleton_nonempty _))
end SemiparF

end Bvm

section Vi
namespace SemiparGrid52e
open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open MLEJets.Bridge.GlobalMLER53z
variable {p r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace HStar
variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U U₂ : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 3200000 in
/-- Branch (vi), working ML with the nuisance held at `η*`, under `thm:globalmle`'s own hypotheses: `ass:H` on the local
`U` only; E, F, `ass:K` for the model at `η*` on `U₂ = Θ'`; G at the truth, its growth part at `η*`; norming
`Δ_h(η₀)`. -/
theorem semipar_globalmle_working_55l (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U₂)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (B : P3Atoms (p + 2) (r + 1) N) (Aw : P3Atoms (p + 2) r N) :
    let hAa := hH.aug_AssHS hs1 hA
    let hG0a := slice_transfer (hs := hs) (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0,
        centEnv γ (h n) a ω ^ 2 ≤ C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG0
    let D0 := (centNuisCov hAa hU hUc hx₀ N (centDelta Dd (augLS L hs (augJ η0 0)) x₀ h) none h m
      (centDelta_pos (hAa.F _ hAa.η0_mem) hd hh hh1 hDd0 hG0a) hh hh1 hm).toCovData
    let P0 := D0.toModel B
    let Pw := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hA.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
      (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel Aw
    ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) ehw,
      Pw.IsMax Pw.L (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {ηs} uh ehw → D0.IsStageStat uh →
      ∀ e ∈ augSet H (Icc 0 1),
        P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) e ∧
        ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM e)) →
          TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
            (fun _ => P0.QM e) (multivariateGaussian 0 Γ⁻¹)) := by
  intro hAa hG0a D0 P0 Pw uh ehw hmax hst e he
  have eL := augLS_slice L hs ηs
  have eL0 := augLS_slice L hs η0
  obtain ⟨Cs, hC⟩ := thm_globalmle_paper_53z hAa hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    (slice_mem hηs) (slice_transfer (P := fun F => AssE F x₀ U₂) hE₂) (slice_transfer (P := fun F => AssF F x₀ U₂ γ) hF₂)
    hU₂ hUc₂ hx₀₂ (slice_transfer (P := fun F => centAssKi F U₂ γ) hK₂)
    (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
    hΓ hΘc hΘv hΘn hΘU (slice_transfer (P := fun F => centBandK F x₀ Θ h) hband)
    (slice_transfer (P := fun F => centKiii F x₀ Θ h (centDelta Dd F x₀ h)) hKiii) (fun _ => 0)
    (P3Atoms.triv _ _ _) hG0a
    (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
      (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
      hG20) B
  have eΔ : centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h = centDelta Dd (L ηs) x₀ h := by rw [eL]
  have eΔ0 : centDelta Dd (augLS L hs (augJ η0 0)) x₀ h = centDelta Dd (L η0) x₀ h := by rw [eL0]
  have key := hC (P3Atoms.triv _ _ _) uh (fun _ _ => augJ ηs 0) ?_ hst e he
  · have er : ∀ (n : ℕ) (a : Fin (p + 2)), centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h n a /
        centDelta Dd (augLS L hs (augJ η0 0)) x₀ h n a = centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a :=
      fun n a => by rw [eL, eL0]
    simp only [er] at key; exact key
  intro n ω
  obtain ⟨hu, -, hle⟩ := hmax n ω
  refine ⟨by rw [eΔ]; exact hu, rfl, fun u hu' η hη => ?_⟩
  rw [Set.mem_singleton_iff] at hη
  subst hη
  rw [eΔ] at hu'
  refine le_of_eq_of_le (cgMU_logLik_congr eL _ _ _ _ _ _ _ _ hU₂ hx₀₂ N _ _ eΔ none h m _ _ hh hh1 hm _ Aw n u _ ηs ω)
    (le_of_le_of_eq (hle u hu' ηs rfl) (cgMU_logLik_congr eL _ _ _ _ _ _ _ _ hU₂ hx₀₂ N _ _ eΔ none h m _ _ hh hh1 hm
      _ Aw n (uh n ω) _ ηs ω).symm)
end HStar
end SemiparGrid52e

end Vi

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy GaussianLean.Skeleton.LK

variable {d : ℕ}

/-- **LAN at `η₀`, in the form `LANAt`, from any whitening `L²` representation of the noisy model** whose score matrices at
the truth are the noisy symbol derivatives (proof of `lamMin_of_rep_53p`). -/
theorem lanAt_of_rep_55l {q r : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (R : L2Rep q (P2Vec r) C.K ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ)) (hη : R.η₀ = C.η0)
    (hW : R.WhitensCov (fun n u η => C.Sig n (WithLp.toLp 2 u) η) Bs.W)
    (hDr : ∀ n a, R.D n a =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq) (P2CovData.dSymb Bs n a))
    (hdm : ∀ n a, Measurable (C.dF n C.η0 a)) (hdi : ∀ n a, Integrable (C.dF n C.η0 a))
    (hL : R.LocalM) (hR : R.RegL4) : LANAt C.covData.toExper C.covData.toExper.η₀ := by
  have hRM : RepMatConcl R.E R.D R.Eeta R.Beta (∅ : Set (P2Vec r)) :=
    R.repMatConcl_L4 (w := fun _ => 0) (C₀ := 0) (d := 0) hL hR (fun η hη => absurd hη (Set.notMem_empty η))
  have hc := (C.isCovModel A).toP2IsCovAt
  have h0 := p2GaussCond0_of_repMat (M := C.toModel A) (Sig := fun n u => C.Sig n u C.η0)
    (dSig := fun n a => C.dSig n C.η0 a) hc hRM Bs.W (fun n => ⟨Bs.unit n, Bs.eq n⟩)
    (fun n u => by
      show _ = 1 + R.Eη n u R.η₀
      rw [hη]
      exact (hW n).2.2 u C.η0)
    (Eventually.of_forall fun n a => by
      rw [hDr n a, ← P2CovData.l2Rep_repD_int Bs n a (hdm n a) (hdi n a)]
      rfl)
  exact lanAt_of_cov_52e (CovData.isCovExper_toExper _) (C.gaussCond0_covData A h0).lan
    (C.gaussCond0_covData A h0).hnorm


/-- Eigenvalue bounds pass to a sequence at vanishing distance. -/
theorem eigBdd_of_tendsto_sub_55l {q : ℕ} {G W : ℕ → Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (hc : 0 < c)
    (hW : ∀ᶠ n in atTop, P2EigIn (W n) c C) (hd : Tendsto (fun n => G n - W n) atTop (𝓝 0)) : EigBdd G := by
  have hsum : Tendsto (fun n => ∑ a, ∑ b, |(G n - W n) a b|) atTop (𝓝 0) := by
    have : ∀ a b, Tendsto (fun n => |(G n - W n) a b|) atTop (𝓝 0) := fun a b => by
      simpa using (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hd a) b).abs
    simpa using tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => this a b
  refine ⟨c / 2, C + c / 2, by positivity, ?_⟩
  filter_upwards [hW, hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 2))] with n h1 h2 x
  have hx : ∀ a, |x a| ^ 2 ≤ x ⬝ᵥ x := fun a => by
    rw [sq_abs, dotProduct]
    exact (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ a)).trans' (by
      simp [sq])
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e : quad (G n) x - quad (W n) x = ∑ a, ∑ b, (G n - W n) a b * (x a * x b) := by
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdiff : |quad (G n) x - quad (W n) x| ≤ c / 2 * (x ⬝ᵥ x) := by
    rw [e]
    calc _ ≤ ∑ a, ∑ b, |(G n - W n) a b| * (x ⬝ᵥ x) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          nlinarith [hx a, hx b, sq_nonneg (|x a| - |x b|)]
      _ = (∑ a, ∑ b, |(G n - W n) a b|) * (x ⬝ᵥ x) := by simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2.le hxx
  have h3 := h1 (WithLp.toLp 2 x)
  have e2 : ‖(WithLp.toLp 2 x : P2Vec q)‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [e2] at h3
  have h4 : c * (x ⬝ᵥ x) ≤ quad (W n) x ∧ quad (W n) x ≤ C * (x ⬝ᵥ x) := h3
  rw [abs_le] at hdiff
  constructor <;> nlinarith [h4.1, h4.2, hdiff.1, hdiff.2]

/-- The normalised information of the two forms of a noisy model agree at the base nuisance. -/
theorem covData_Γ_eq_55l {q r : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K) (n : ℕ) :
    C.covData.toExper.Γ n C.η0 = (C.toModel A).Γn n C.η0 := by
  ext a b
  have h := C.covData_info A n a b
  rw [P2Model.Γn, P2norm_apply]
  refine Eq.trans h ?_
  show C.Δ n a * C.Δ n b * _ = C.Δ n a * _ * C.Δ n b
  rw [mul_right_comm]; rfl

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 1600000 in
/-- **LAN at `(ϑ₀,η₀)`, in the form `LANAt`, for a general `NlBetaFamily` and any norming** (hypotheses of
`nlbeta_lamMin_gen_53p`). -/
theorem nlbeta_lanAt_gen_55l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hω : P.V3Orders_53l L K σ0sq γ Δ)
    (A : P2Atoms (q + 1) r K) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    LANAt (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper.η₀ := by
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hN hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  refine lanAt_of_rep_55l _ A (P.noisyBase L K xd Δ hΔ σ0sq hσ) _ rfl
    (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ _ _ _) (fun n a => ?_)
    (fun n a => (P.noisyDF_meas_int L Δ n P.η0 a).1)
    (fun n a => (P.noisyDF_meas_int L Δ n P.η0 a).2) hloc hreg
  simp only [L2Rep.D]
  congr 1
  funext z
  exact P.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ n a z

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

set_option maxHeartbeats 1600000 in
/-- **`thm:semipar`(a), branch (iv), in the paper's coordinate**: LAN at `f_⋆` of the `h_⋆`-model, working scale `Δₙ`, local
parameter `Δₙ⁻¹(ϑ^ε − ϑ₀^ε)` with `σ_ε²` itself as the last coordinate; both design classes of `prop:nlbeta`. -/
theorem semipar_iv_lan_lin_55l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    LANAt ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).η0 := by
  have hxD := hQ.mem_55f
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hxD (hQ.lpr_55f hd P.dim_lt hK) hK
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  let Aw : P2Atoms (q + 1) r K := P2Atoms.triv (q + 1) r K
  let A0 : P2Atoms (q + 1) (r + 1) K := P2Atoms.triv (q + 1) (r + 1) K
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hlog := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lanAt_gen_55l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD
  have hΓ := (P.semipar_iv_lan_same_55k L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hF3 hLn hK A0 Aw hd hD hQ).2
  have hE := eigBdd_of_tendsto_sub_55l hcE (hEig Aw) hΓ
  refine lanAt_lin_55l _ hnz.2 ?_ hlog
  obtain ⟨c1, C1, h1, h2⟩ := hE
  refine ⟨c1, C1, h1, h2.mono fun n hn x => ?_⟩
  exact (congrArg (fun G => c1 * (x ⬝ᵥ x) ≤ quad G x ∧ quad G x ≤ C1 * (x ⬝ᵥ x))
    (covData_Γ_eq_55l ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ) A0 n)).mpr (hn x)

end NlBetaFamily

end MLEJets.NlBeta
end
