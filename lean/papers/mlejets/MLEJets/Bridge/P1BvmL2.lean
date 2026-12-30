import MLEJets.Bridge.P1LkKLMatL2
import MLEJets.DeriveNuisBdd
import MLEJets.GaussianMorrey
import MLEJets.Bridge.ComposeLikThm

/-!
# Part 1, `L²` route: Bernstein–von Mises (`thm:bvm`, `prop:bvm`, full likelihood, fixed design)

`supp_core/remlbvm.tex`, Corollary `thm:bvm` / Proposition `prop:bvm`: "Under the hypotheses of
Theorem `thm:main1`(b) with Assumption `ass:ident`, let the prior on `ϑ` have a bounded density that is continuous and
positive at `ϑ₀`, and let the prior on the nuisance be any probability measure on `H`. Then the posterior distribution
of `Δₙ⁻¹(ϑ-ϑ₀)` is, in total variation and in probability, asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)`."
The proof is `thm:lk-main`(f), which holds as soon as the hypotheses of (d) do.

The concrete conclusion `BvMAt` (`bvmAt_of_cov`) needs (d3) `LkD3`, the tails (d2) `LkD2` and the nuisance part
`LkNuisBdd` (`sup_{η∈H}|Lₙ(0,η)| = O_P(1)`). On the Part 1 `L²` route:

* `klM_zero_abs_le_of_l2` (generic, `L²` form of `klM_zero_abs_le_of_fin`): `|𝒦ₙ(0,η)| ≤ K` on `H` from (F1),
  (F5), `HW`, (N) (`L2Rep.trace_sq_sub_le`, `lem:lk-quad`).
* `lkNuisBdd_of_klZero_tailHS` (generic): `LkNuisBdd` from that bound and `LkTailHS` (the chaos part at `u = 0` on
  the lattice cylinder containing `{0} × H'`, `zero_chaos_le_within`): the argument of `lkNuisBdd_of_paperHyps`
  with the finite representation removed.
* `klZero_P1L2`, `P1ScoreFamily.verifyLemma_model`: the Part 1 inputs (as `lkKLMat_P1L2`, `genmle_P1Score`).
* `P1ScoreFamily.bvm_model`, `thm_bvm_paper_F`: **`thm:bvm` (full likelihood) on the concrete Part 1 model**, from
  the hypotheses of `genmle_paper_F3` minus `thm:lk-field`(iv): (d3) from `SigC1Hyp`, (d2) from `LkKLMat` (derived)
  and `LkTailHS`, `LkNuisBdd` from `LkTailHS` and the KL bound above. The two kept inputs `SigC1Hyp`, `LkTailHS` are
  exactly the maximum-likelihood inputs still open for `thm:genmle`(b).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open AsymptoticStats (dirMat MatC1On)
open ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ### Generic: the Kullback–Leibler part at `u = 0`, `L²` form -/

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
  [MeasurableSpace X]

/-- **`|𝒦ₙ(0,η)| ≤ K` on `H`, `L²` form** (as `klM_zero_abs_le_of_fin`): if `R` represents `C`, eventually
`0 ∈ 𝒰ₙ`, (F1) holds on `𝒰ₙ × H` (`c₁ > 0`) and (F5), `HW`, (N) (first order) hold with `H` convex, bounded and
containing `η₀`, then `|𝒦ₙ(0,η)| ≤ K` for `η ∈ H`, eventually. -/
theorem klM_zero_abs_le_of_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη0 : R.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h𝒰 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n) (hH : Convex ℝ H) (h0 : R.η₀ ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : R.SpecOn 𝒰 H c₁ C₁)
    {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w) (hreg : R.RegEnv w) (hb : R.BddOn 𝒰 H)
    (hN : R.HN1on w 𝒰 H) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |C.klM n 0 η| ≤ K := by
  obtain ⟨Cd, hCd⟩ := R.trace_sq_sub_le hH h0 hD h5 hw hreg hb hN
  set b := max C₁ c₁ with hb'
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set den := 2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2) with hden
  set ku := 2 * (c₁ ^ 2 * b⁻¹) with hku
  have hden0 : 0 < den := by positivity
  have hku0 : 0 < ku := by positivity
  refine ⟨2 * Cd / ku, ?_⟩
  filter_upwards [h𝒰, hF1, hCd] with n h0n hF1n hCdn η hη
  have hsp : ∀ η' ∈ H, ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η')).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η')).eigenvalues i ≤ b := fun η' hη' i =>
    ⟨(hF1n 0 h0n η' hη' i).1, (hF1n 0 h0n η' hη' i).2.trans (le_max_left _ _)⟩
  have hlow := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc₁ (hsp η hη)
  have hlow₀ := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 R.η₀)) hc₁ (hsp R.η₀ h0)
  have hup := klPart_le_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc₁ (hsp η hη)
  have e1 : C.klM n 0 η = klPart (l2Mat (R.ν n) (R.φ n) (R.r n 0 η)) := C.klM_eq_klPart_l2Mat hW hη0 n 0 η
  have e0 : C.klM n 0 R.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n 0 R.η₀)) :=
    C.klM_eq_klPart_l2Mat hW hη0 n 0 R.η₀
  rw [← e1] at hlow hup
  rw [← e0, show C.klM n 0 R.η₀ = 0 by rw [hη0]; exact C.klM_zero_base n] at hlow₀
  set S := l2Mat (R.ν n) (R.φ n) (R.r n 0 η)
  set S₀ := l2Mat (R.ν n) (R.φ n) (R.r n 0 R.η₀)
  have hS₀ : (S₀ * S₀).trace ≤ 0 := by
    have := (div_le_iff₀ hden0).1 hlow₀; simpa using this
  have hSnn : 0 ≤ (S * S).trace := by
    rw [AsymptoticStats.trace_mul_self_eq_sum_sq (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η))]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiff := trace_sq_ge_half_sub (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n 0 R.η₀))
    (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n 0 η))
  have hneg : ((S₀ - S) * (S₀ - S)).trace = ((S - S₀) * (S - S₀)).trace := by
    rw [← neg_sub S S₀, neg_mul_neg]
  rw [hneg] at hdiff
  have hCdu : ((S - S₀) * (S - S₀)).trace ≤ Cd := hCdn 0 h0n η hη
  have hS : (S * S).trace ≤ 2 * Cd := by linarith
  have hlo : 0 ≤ C.klM n 0 η := le_trans (div_nonneg hSnn hden0.le) hlow
  rw [abs_of_nonneg hlo]
  calc C.klM n 0 η ≤ (S * S).trace / ku := hup
    _ ≤ 2 * Cd / ku := by gcongr

end Generic

/-! ### Generic: `LkNuisBdd` from the KL bound at `u = 0` and `LkTailHS` -/

section NuisBdd

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {d : ℕ}
  {X : GaussianLean.Skeleton.LK.Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **`LkNuisBdd` from `|𝒦ₙ(0,·)| ≤ K` on `H` and `LkTailHS`** (no finite representation; the argument of
`lkNuisBdd_of_paperHyps`): `Lₙ(0,η) = 𝒱ₙ(0,η) - 𝒦ₙ(0,η)`, the KL part bounded on `H` by `hK`, the chaos part
bounded in probability uniformly on `H` by `zero_chaos_le_within` on the lattice cylinder of `LkTailHS` (applied
with `H₁ := H`) that contains `{0} × H'`. -/
theorem lkNuisBdd_of_klZero_tailHS (hX : IsCovExper X C) {R : Rep q N d}
    (hK : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |C.klM n 0 η| ≤ K)
    (htail : LkTailHS X R C) : LkNuisBdd X R := by
  intro U 𝒰 H H₁ hAll ε hε
  have hAllH := AllHyp.self hAll
  obtain ⟨K, hK⟩ := hK U 𝒰 H H₁ hAll
  obtain ⟨hP, -⟩ := hAll
  have hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨r, L, H₁', Hc, s, ctr, Np', Cg, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hreg, hg, -⟩ :=
    htail U 𝒰 H H hAllH
  have hψ : (fun p : EuclideanSpace ℝ (Fin r) => L p + C.η₀) 0 = C.η₀ := by simp
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hloc : ∀ᶠ n in atTop, ∃ a : Fin q → ℝ, ‖a‖ ≤ 1 / 2 ∧
      MatC1On (cyl a Hc) (fun w => C'.chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0) ∧
      ∀ w ∈ cyl a Hc, (C'.chaosMat n w.1 w.2 * C'.chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
        ∀ i, (dirMat (Np' n w) (stdBasis q r i) * dirMat (Np' n w) (stdBasis q r i)).trace ≤ Cg := by
    filter_upwards [hcov, hreg, hg, hU0] with n hc hr hgn h0n
    obtain ⟨j, hj⟩ := hc 0 h0n
    exact ⟨ctr n j, by rwa [zero_sub, norm_neg] at hj, hr j, hgn j⟩
  obtain ⟨t, -, hT⟩ := zero_chaos_le_within (C := C') (ν := (volume : Measure (EuclideanSpace ℝ (Fin r))))
    hcv hcp hint hs1 (by simpa using hsk) hloc ε hε
  refine ⟨t + K, ?_⟩
  filter_upwards [hT, hK] with n hn hKn
  have hS : C'.Sig n 0 C'.η₀ = C.Sig n 0 C.η₀ := by simp only [hC', CovData.comp, hψ]
  have hPb : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hS] at hn
  rw [hPb]
  refine le_trans (measure_mono fun y hy => ?_) hn
  obtain ⟨η, hη, hLy⟩ := hy
  have hk := hKn η hη
  obtain ⟨p, hp, rfl⟩ := hH₁ hη
  refine ⟨p, hH₁c hp, ?_⟩
  rw [hC', C.comp_wh_base (fun p => L p + C.η₀) hψ, C.comp_chaosMat (fun p => L p + C.η₀) hψ]
  have hdec := C.logLik_eq_chaos_sub_kl n 0 (L p + C.η₀) y
  rw [hX.L_eq] at hLy
  rw [hdec] at hLy
  have h1 := abs_sub (1 / 2 * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n 0 (L p + C.η₀) * C.wh n C.η₀) y -
    (C.chaosMat n 0 (L p + C.η₀)).trace)) (C.klM n 0 (L p + C.η₀))
  linarith

end NuisBdd

/-! ### Part 1: the KL bound at `u = 0`, `pa-lem:verify` on the model -/

section P1

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`|𝒦ₙ(0,η)| ≤ K` on `H` for a Part 1 model on the `L²` route** (as `lkKLMat_P1L2`, with
`klM_zero_abs_le_of_l2` in place of `klM_lower_of_l2`): under `AllHyp`, (F1) and the balls in `𝒰ₙ` come from
`AllHyp`, (F5) from the density bound, `HW` for `w = (1+t)^{-γ'}`, and the bounded symbols and (N) on the model's
`𝒰ₙ × Hs` are inputs. -/
theorem klZero_P1L2 (C : P1CovData q N d) {hx : ∀ n, Function.Injective (C.x n)}
    {hpos : ∀ n u η ω, 0 < C.F n u η ω} {Wh : C.Whitening}
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Δ : ℕ → Fin q → ℝ} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰s : ℕ → Set (Fin q → ℝ)}
    {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)
    (hR : M.R = C.toRep Wh DrE D2rE Δ m Cs 𝒰s Hs kl₁ kl₂) (hη : M.E.η₀ = C.η0)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ')
    (hHs : ∃ D, ∀ η ∈ Hs, ‖η - C.η0‖ ≤ D)
    (hrange : ∃ c C' : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰s n, ∀ η ∈ Hs, ∀ ω, c ≤ 1 + C.rE n u η ω ∧ 1 + C.rE n u η ω ≤ C')
    (hN1 : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰s n, ∀ x, ∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ Hs,
      HasFDerivAt (fun e => (C.l2Rep Wh DrE D2rE 0).r n u e x) (L η) η ∧
        ‖L η‖ ≤ Cn * wN γ' ((C.l2Rep Wh DrE D2rE 0).ρ n x)) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ →
      ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |(C.toCovData hx hpos DrE).klM n 0 η| ≤ K := by
  intro U 𝒰 H H₁ hA
  obtain ⟨hP, hF1, -, -, -, -, -, hNs, -, -, hB⟩ := hA
  obtain ⟨-, h𝒰b, -, -, -, hHc, h0H, -, -, -, -⟩ := hP
  rw [hR] at hF1 hNs hB
  have h0 : C.η0 ∈ H := hη ▸ h0H
  have hHHs : H ⊆ Hs := fun η hη => hB η hη
  have h𝒰 : ∀ᶠ n in atTop, 𝒰 n ⊆ 𝒰s n := by
    obtain ⟨Cn, hev⟩ := hNs
    filter_upwards [hev] with n hn u hu using (hn u hu C.η0 h0).1
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n := by
    filter_upwards [h𝒰b 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨D, hD⟩ := hHs
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := DrE) (D2rE := D2rE) hdens 0
  obtain ⟨cr, Cr, hrev⟩ := hrange
  obtain ⟨Cn, hNev⟩ := hN1
  refine klM_zero_abs_le_of_l2 (R := C.l2Rep Wh DrE D2rE 0) (C.l2Rep_whitens DrE D2rE 0) rfl h𝒰0 hHc h0
    (fun η hη => hD η (hHHs hη)) hc₁ hF1ev h5 (l2Rep_HW hγ' 0) (C.l2Rep_regEnv0 Wh DrE D2rE γ') ?_ ⟨Cn, ?_⟩
  · filter_upwards [hrev, h𝒰] with n hn h𝒰n u hu η hη
    refine ⟨|cr - 1| + |Cr - 1|, ((((C.F_meas n u η).div C.f0_meas).sub_const 1).comp
      measurable_fst).aestronglyMeasurable, Eventually.of_forall fun p => ?_⟩
    obtain ⟨h1, h2⟩ := hn u (h𝒰n hu) η (hHHs hη) p.1
    show |C.rE n u η p.1| ≤ _
    rw [abs_le]
    constructor <;> cases abs_cases (cr - 1) <;> cases abs_cases (Cr - 1) <;> linarith
  · filter_upwards [hNev, h𝒰] with n hn h𝒰n u hu x
    obtain ⟨L, hL⟩ := hn u (h𝒰n hu) x
    exact ⟨L, fun η hη => ⟨(hL η (hHHs hη)).1.hasFDerivWithinAt, (hL η (hHHs hη)).2⟩⟩

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **The KL bound at `u = 0` for the model of a family** (`klZero_P1L2` with the density bound, the bounded symbols
and (N) on `locSet Δ U × H'` derived, as `lkKLMat_model`). -/
theorem klZero_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N),
      AllHyp (P.model K x hx Θ Dset O trE2 kl₁ kl₂).E (P.model K x hx Θ Dset O trE2 kl₁ kl₂).R U 𝒰 H H₁ →
      ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H,
        |((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).klM n 0 η|
          ≤ C' :=
  klZero_P1L2 (P.cov K x (P.Δn K x hx)) _ rfl rfl (P.hdens K x _ hD hx hxD) P.γ'_gt
    ⟨P.RH, fun η hη => P.H'_bd η hη⟩ (P.range_locSet K x _) (P.hN1_locSet K x _ _ _)

/-- **`pa-lem:verify` for the model of a family** (`verifyLemma_p1L2` with the symbol inputs of `genmle_P1Score`; the
norming bound `L2` from `Norming`, `L2_model`). -/
theorem verifyLemma_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) :
    VerifyLemma (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hΔ0 : ∀ n a, 0 ≤ (P.model K x hx Θ Dset O trE2 kl₁ kl₂).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  refine verifyLemma_p1L2 (M := P.model K x hx Θ Dset O trE2 kl₁ kl₂) (C := P.cov K x (P.Δn K x hx))
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) rfl (P.hdr _) (P.hC2 K x _)
    (P.hdens K x _ hD hx hxD) ?_ ?_
  · intro Hc _ _ _ hHcH _ _ hN
    exact P.symbInputs (P.model K x hx Θ Dset O trE2 kl₁ kl₂) K x hΔ0 (le_max_left _ _) (le_max_right _ _)
      (fun _ _ hu => hu) hHcH (P.balls_locSet hN.2.1 hUn) (P.L2_model hx hD hxD hK hN.2.2.1)
      (P1ScoreFamily.nuis_base_mono (M := P.model K x hx Θ Dset O trE2 kl₁ kl₂) rfl (fun _ => subset_rfl) hHcH)
  · intro H H₁ hI h2 h3 h4 h5 _ _ hN
    exact ⟨⟨P.locSet_convex _ P.U_convex, P.balls_locSet hN.2.1 hUn, P.balls_locSet hN.2.1 hΘ,
      P.cubeHull_locSet hN.2.1 hΘU, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, h3, h4, h5⟩,
      P.symbInputs (P.model K x hx Θ Dset O trE2 kl₁ kl₂) K x hΔ0 (le_max_left _ _) (le_max_right _ _)
        (fun _ _ hu => hu) h2 (P.balls_locSet hN.2.1 hUn) (P.L2_model hx hD hxD hK hN.2.2.1)
        (P1ScoreFamily.nuis_base_mono (M := P.model K x hx Θ Dset O trE2 kl₁ kl₂) rfl (fun _ => subset_rfl) h2)⟩

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`thm:bvm` (full likelihood, known mean, no noise) for the model of a family with the Gaussian atoms**: for
`H₁ = {η*}` or `H₁ = H` (the nuisance prior a point mass or any probability on `H`), the posterior of `u` is
asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation in `P₀`-probability, with posterior mean
`Γₙ⁻¹Zₙ + o_P(1)` (`BvMAt`). From `ass:info`, `ass:ident` and the maximum-likelihood inputs `SigC1Hyp`, `LkTailHS`
(no `FieldThm`, no `LikThm`): `bvmAt_of_cov` with (d3) from `SigC1Hyp`, (d2) from `LkKLMat` (derived,
`lkKLMat_model`) and `LkTailHS`, `LkNuisBdd` from `LkTailHS` and `klZero_model`. -/
theorem bvm_model [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    (hsig : SigC1Hyp (𝓜g).E (𝓜g).R
      ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))))
    (htail : LkTailHS (𝓜g).E (𝓜g).R
      ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))))
    {H : Set N} (hid : IdentAss (𝓜g) H) (hH : H ⊆ P.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), BvMAt (𝓜g).E (𝓜g).Uθ H₁ := by
  intro H₁ hH₁
  have hJ : ∀ a, Tendsto (fun n => (𝓜g).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜g) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜g).Δ n a = 1 / √((𝓜g).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜g).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜g) hΓ hΔ hpsd hJ hinfo
  have hV := P.verifyLemma_model hx (O := O) (trE2 := P.trG K x hx) (kl₁ := P.klG K x hx)
    (kl₂ := P.klM' K x hx) hD hxD hK hΘ hΘU
  have hKL := P.klComparable_model K x hx Θ Dset O
  have hη₀ : (𝓜g).E.η₀ ∈ H := hid.2.2.2.1
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  have hAll := allHyp_of_verify (𝓜g) hV hKL hid hH hsub.1 hsub.2.1 hsub.2.2 P.ellipP P.scoreP hnorm
  have hX := CovData.isCovExper_toExper
    ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx)))
  exact bvmAt_of_cov hX hAll (lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_sigC1Hyp hX hsig))
    (lkD2_of_cov_far hX (P.lkKLMat_model K x hx hD hxD) (lkFarChaos_of_lkTailHS htail))
    (lkNuisBdd_of_klZero_tailHS hX (P.klZero_model hx hD hxD) htail)

end P1ScoreFamily

/-! ### `thm:bvm` for `P1ScoreLocal'` with the paper's `Θ` -/

section BvmF

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:bvm` / `prop:bvm` (full likelihood, fixed design, no noise) for `P : P1ScoreLocal'` with the paper's
`Θ`**, on the model of `genmle_paper_F3`: under the hypotheses of `thm:genmle`(b) (`P1ScoreLocal'` = `ass:ellip` +
`ass:score`(a); design in a bounded set; `2γ_a ≤ d`; `ass:info`; `ass:ident` for `Θ × H`, `Θ` compact convex in `U`
with `ϑ₀` interior, `H ⊆ H' ∩ B(η₀,R)`), for the nuisance prior a point mass at `η* ∈ H` or any probability on `H`,
the posterior of `u = Δₙ⁻¹(ϑ-ϑ₀)` is asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation in `P₀`-probability,
with posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMAt`, for every prior density bounded, continuous and positive at
`ϑ₀`). Kept: the two open maximum-likelihood inputs `SigC1Hyp`, `LkTailHS` (as in `genmle_paper_F3`). -/
theorem thm_bvm_paper_F (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N] [MeasurableSpace N]
    [BorelSpace N] (hinfo : InfoAss (𝓜))
    (hsig : SigC1Hyp (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    (htail : LkTailHS (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), BvMAt (𝓜).E (𝓜).Uθ H₁ :=
  P1ScoreFamily.bvm_model (Pe) hx hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hsig htail hid
    (fun η hη => ⟨hH hη, hHR hη⟩) hηs

end BvmF

end P1

end MLEJets.Bridge
