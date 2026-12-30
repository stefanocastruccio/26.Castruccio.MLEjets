import MLEJets.Bridge.GridCentNuisBoxG0R_51h
import MLEJets.Bridge.P3ProfGridL2
import GaussianLean.Densities.LoewnerBrackets

/-!
# A lower bound on the profile correction `Dpr(0,η*)`; lower tightness of the profile criterion at `(ϑ₀,η*)`
#

The profile log-likelihood ratio is `Lprₙ(u,η) = LAₙ(u,η) + Dprₙ(u,η)` (REML part plus the deterministic correction
`Dprₙ(u,η) = ½{log det MᵀΣₙ(u,η)⁻¹M - log det MᵀΣₙ(0,η₀)⁻¹M}`, `MeanData.Lpr_eq`). At a comparison point
`(ϑ₀,η*)`, `η* ≠ η₀`, `LA(0,η*)` is lower tight by Le Cam's first lemma (`centNuis_lowerTight_lremlU`); here:

* **`logdet_gram_inv_ge`** (general): `S₁ ≤ cS₀` (Loewner, both positive definite, `c > 0`) and `M` injective give
  `log det MᵀS₁⁻¹M ≥ log det MᵀS₀⁻¹M - r₀ log c`.
* **`MeanData.Dpr_ge_of_loewner`** (general): `Σₙ(u,η) ≤ cΣₙ(0,η₀)` gives `Dprₙ(u,η) ≥ -(r₀/2) log c`.
* `specCov_loewner_of_le`: `w₁ ≤ cw₂` pointwise (integrable, `w₁ ≥ 0`... ) gives `specCov w₁ ≤ c specCov w₂`.
* **`centNuis_Sig_zero_loewner`**: for the centred grid model with nuisance, `Σₙ(0,η) ≤ e^{K}Σₙ(0,η₀)` for every
  `η ∈ H` (Assumption H(i): `|log f_{ϑ,η} - log f_{ϑ,η₀}| ≤ K`, `centNuisCov_F_ratio`).
* **`centNuis_lowerTight_lprU`**: the true profile criterion `centNuisLprU(0,η*)` is lower tight under `P₀`, given
  the contiguity `P_{ϑ₀,η*} ◁ P₀` (as for REML).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section general

lemma dotProduct_transpose_mul_mul {m r₀ : ℕ} (M : Matrix (Fin m) (Fin r₀) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin r₀ → ℝ) : y ⬝ᵥ (Mᵀ * S * M) *ᵥ y = (M *ᵥ y) ⬝ᵥ (S *ᵥ (M *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Gram determinants of inverses are antitone in the Loewner order**: `S₁ ≤ cS₀` gives
`log det MᵀS₁⁻¹M ≥ log det MᵀS₀⁻¹M - r₀ log c`. -/
theorem logdet_gram_inv_ge {m r₀ : ℕ} {S₀ S₁ : Matrix (Fin m) (Fin m) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    {c : ℝ} (hc : 0 < c) (h : (c • S₀ - S₁).PosSemidef) (M : Matrix (Fin m) (Fin r₀) ℝ)
    (hM : Function.Injective M.mulVec) :
    Real.log (Mᵀ * S₀⁻¹ * M).det - r₀ * Real.log c ≤ Real.log (Mᵀ * S₁⁻¹ * M).det := by
  have hcS : (c • S₀).PosDef := h₀.smul hc
  have hG0 : (Mᵀ * S₀⁻¹ * M).PosDef := AsymptoticStats.posDef_AtSA h₀.inv hM
  have hG1 : (Mᵀ * S₁⁻¹ * M).PosDef := AsymptoticStats.posDef_AtSA h₁.inv hM
  have hinv : (c • S₀)⁻¹ = c⁻¹ • S₀⁻¹ := by
    have := Matrix.inv_smul' (A := S₀) (Units.mk0 c hc.ne') (isUnit_iff_ne_zero.2 h₀.det_pos.ne')
    simpa [Units.smul_def] using this
  have hGc : (Mᵀ * (c • S₀)⁻¹ * M) = c⁻¹ • (Mᵀ * S₀⁻¹ * M) := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  have hGcpd : (Mᵀ * (c • S₀)⁻¹ * M).PosDef := AsymptoticStats.posDef_AtSA hcS.inv hM
  have hdiff : (Mᵀ * S₁⁻¹ * M - Mᵀ * (c • S₀)⁻¹ * M).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨hG1.isHermitian.sub hGcpd.isHermitian, fun y => ?_⟩
    have hq := quad_inv_le_of_loewner h₁ hcS h (M *ᵥ y)
    simp only [star_trivial]
    rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mul_mul, dotProduct_transpose_mul_mul]
    linarith
  have hdet := det_le_det_of_loewner hGcpd hG1 hdiff
  rw [hGc, det_smul, Fintype.card_fin] at hdet
  have hd0 := hG0.det_pos
  have hcp : 0 < c⁻¹ ^ r₀ := by positivity
  have hlog := Real.log_le_log (mul_pos hcp hd0) hdet
  rw [Real.log_mul hcp.ne' hd0.ne', Real.log_pow, Real.log_inv] at hlog
  linarith

/-- **`Dpr` is bounded below under a Loewner bound**: `Σₙ(u,η) ≤ cΣₙ(0,η₀)` gives `Dprₙ(u,η) ≥ -(r₀/2) log c`. -/
theorem _root_.MLEJets.MeanE.MeanData.Dpr_ge_of_loewner {m : ℕ → ℕ} {q : ℕ} {N : Type*} {r₀ : ℕ}
    (D : MLEJets.MeanE.MeanData m q N r₀) (n : ℕ) (u : Fin q → ℝ) (η : N) {c : ℝ} (hc : 0 < c)
    (h : (c • D.C.Sig n 0 D.C.η₀ - D.C.Sig n u η).PosSemidef) :
    -((r₀ : ℝ) / 2 * Real.log c) ≤ D.Dpr n u η := by
  have := logdet_gram_inv_ge (D.C.Sig_pd n 0 D.C.η₀) (D.C.Sig_pd n u η) hc h (D.Mx n) (D.M_inj n)
  unfold MLEJets.MeanE.MeanData.Dpr
  linarith

/-- Loewner comparison of spectral covariances: `0 ≤ w₁ ≤ c w₂` pointwise gives `specCov w₁ ≤ c specCov w₂`. -/
lemma specCov_loewner_of_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {μ : Measure V} {k : ℕ} (x : Fin k → V) {w₁ w₂ : V → ℝ}
    (h₁ : Integrable w₁ μ) (h₂ : Integrable w₂ μ) {c : ℝ} (hle : ∀ ω, w₁ ω ≤ c * w₂ ω) :
    (c • specCov μ x w₂ - specCov μ x w₁).PosSemidef := by
  rw [← specCov_const_mul, ← specCov_sub' x (h₂.const_mul c) h₁]
  exact specCov_posSemidef x (fun ω => by linarith [hle ω]) ((h₂.const_mul c).sub h₁)

end general

section centNuisDpr

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **`Σₙ(u,η) ≤ e^{K}Σₙ(u,η₀)`** for the centred grid model with nuisance, every `η ∈ H`, one `K`. -/
theorem centNuis_Sig_loewner : ∃ K : ℝ, 0 ≤ K ∧ ∀ n (u : P3Vec (p + 2)), ∀ η ∈ H,
    (Real.exp K • (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u η0 -
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u η).PosSemidef := by
  obtain ⟨K, hK0, hK⟩ := centNuisCov_F_ratio hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  refine ⟨K, hK0, fun n u η hη => ?_⟩
  set C := centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  unfold P3FoldCov.Sig
  refine specCov_loewner_of_le _ ((C.F_int n u η).integrable_indicator (measurableSet_Ch _))
    ((C.F_int n u η0).integrable_indicator (measurableSet_Ch _)) fun ω => ?_
  by_cases hω : ω ∈ (Ch (C.h n) : Set E)
  · simp only [Set.indicator_of_mem hω]
    exact (hK n u η hη ω).2
  · simp [Set.indicator_of_notMem hω]

set_option maxHeartbeats 1600000 in
/-- **Le Cam's first lemma for the true profile criterion**: `centNuisLprU(0,η*) = LA(0,η*) + Dpr(0,η*)` is lower
tight under `P₀` (`η* ∈ H`), given the contiguity `P_{ϑ₀,η*} ◁ P₀`: `LA(0,η*)` by `centNuis_lowerTight_lremlU`,
`Dpr(0,η*) ≥ -(r₀/2)K` by `centNuis_Sig_loewner` and `MeanData.Dpr_ge_of_loewner`. -/
theorem centNuis_lowerTight_lprU (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hmc : P3Contig
      (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0 ηs)
      (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)) :
    P3LowerTight (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)
      (fun n ω => centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n 0 ηs ω) := by
  have hLA := centNuis_lowerTight_lremlU hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη A X hX Ac hspan hk ηs hmc
  obtain ⟨K, hK0, hS⟩ := centNuis_Sig_loewner hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  set Dm := meanDataOfSpan (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan hk
    with hDm
  have hD : ∀ n, -((r₀ : ℝ) / 2 * K) ≤ Dm.Dpr n 0 ηs := fun n => by
    have hpsd : (Real.exp K • Dm.C.Sig n 0 Dm.C.η₀ - Dm.C.Sig n 0 ηs).PosSemidef := by
      have e1 : Dm.C.Sig n 0 Dm.C.η₀ = (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n 0 η0 := by
        show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) η0 = _
        rw [WithLp.toLp_zero, centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
          (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)]
        rfl
      have e2 : Dm.C.Sig n 0 ηs = (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n 0 ηs := by
        show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) ηs = _
        rw [WithLp.toLp_zero, centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ηs
          (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ηs)]
        rfl
      rw [e1, e2]
      exact hS n 0 ηs hηs
    have := Dm.Dpr_ge_of_loewner n 0 ηs (Real.exp_pos K) hpsd
    rwa [Real.log_exp] at this
  have hlpr : ∀ n ω, centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n 0 ηs ω - (r₀ : ℝ) / 2 * K ≤
      centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n 0 ηs ω := fun n ω => by
    have e : centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n 0 ηs ω =
        Dm.Lpr n (WithLp.ofLp 0) ηs (WithLp.toLp 2 (ω n)) := rfl
    have e2 : Dm.LA n (WithLp.ofLp 0) ηs (WithLp.toLp 2 (ω n)) = centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
        Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n 0 ηs ω := rfl
    rw [e, MLEJets.MeanE.MeanData.Lpr_eq, e2]
    have := hD n
    simp only [WithLp.ofLp_zero] at *
    linarith
  intro ε hε
  obtain ⟨K', hK'⟩ := hLA ε hε
  refine ⟨K' + (r₀ : ℝ) / 2 * K, hK'.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [hlpr n ω]

set_option maxHeartbeats 1600000 in
/-- The profile far bound of the true profile criterion on `farB`, under the clipped model's `P₀`. -/
theorem centNuisU_farProf_clip (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (K : ℝ) :
    Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0
      {ω | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk
        n w.1 w.2 ω}) atTop (𝓝 0) := by
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  set M := D.remlModel A X hX Ac hspan hk with hM
  have hc := D.isCovModel_toModel (A.withReml D.toCovData Ac hAinj)
  let LF := centNuisFarLinkUU (hH := hH) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := Δ) (noise := noise) (h := h)
    (m := m) (hΔ := hΔ) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hband hDd hDint hgrid hΘc hΘv
    hx₀Θ hΘU (A.withReml D.toCovData Ac hAinj) (trivGrid M)
  let DF : MLEJets.MeanE.MeanData M.N (p + 2) (P3Vec r) r₀ :=
    { C := LF.C
      k := k
      Mx := X
      A := Ac
      AM := fun n => contrasts_kill_regressors (X n) (Ac n) (hspan n)
      A_inj := hAinj
      M_inj := hX
      card := hk }
  have hLr : ∀ n (w : P3Vec (p + 2) × P3Vec r) (ω : M.Ω), M.Lreml n w.1 w.2 ω =
      Real.log (mvGaussianPDFReal (DF.contrastCov.Sig n (LF.φ n w).1 (LF.φ n w).2)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 (M.data n ω))) /
        mvGaussianPDFReal (DF.contrastCov.Sig n 0 DF.contrastCov.η₀)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) := by
    intro n w ω
    have h1 : D.toCovData.Sig n w.1.ofLp w.2 = LF.C.Sig n (LF.φ n w).1 (LF.φ n w).2 := LF.hφ n w
    have h2 : D.toCovData.Sig n 0 D.toCovData.η₀ = LF.C.Sig n 0 LF.C.η₀ := LF.hbase n
    show (contrCov D.toCovData Ac hAinj).logLik n w.1.ofLp w.2 _ = _
    simp only [CovData.logLik, contrCov, MLEJets.MeanE.MeanData.contrastCov, h1, h2]
    rfl
  have hpath' : P3RemlPath M (meanDataOfSpan D.toCovData X hX Ac hspan hk).C
      (meanDataOfSpan D.toCovData X hX Ac hspan hk).A (meanDataOfSpan D.toCovData X hX Ac hspan hk).A_inj := by
    intro n u η ω; rfl
  have hLik : ∀ n (w : P3Vec (p + 2) × P3Vec r) (ω : M.Ω),
      p3Lpr (M := M) (meanDataOfSpan D.toCovData X hX Ac hspan hk) n w.1 w.2 ω ≤
        M.Lreml n w.1 w.2 ω + DF.Dpr n (LF.φ n w).1 (LF.φ n w).2 := by
    intro n w ω
    refine le_of_eq ((p3Lpr_eq (M := M) _ hpath' n w.1 w.2 ω).trans ?_)
    have h1 : (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.Sig n w.1.ofLp w.2 =
        DF.C.Sig n (LF.φ n w).1 (LF.φ n w).2 := LF.hφ n w
    have h2 : (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.Sig n 0
        (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.η₀ = DF.C.Sig n 0 DF.C.η₀ := LF.hbase n
    have hx : (meanDataOfSpan D.toCovData X hX Ac hspan hk).Mx = DF.Mx := rfl
    congr 1
    unfold MLEJets.MeanE.MeanData.Dpr
    rw [h1, h2, hx]
  have hfarP := LF.farBound_prof hc.toP3IsCovAt DF rfl hLr hLik trivial trivial 1 le_rfl
  have h2 : Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω : ∀ k, Fin (N k) → ℝ | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
        X hX Ac hspan hk n w.1 w.2 ω}) atTop (𝓝 0) := hfarP K
  refine h2.congr fun n => ?_
  exact centNuisU_seqLaw_apply hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη η0 _

end centNuisDpr

end MLEJets.Bridge
