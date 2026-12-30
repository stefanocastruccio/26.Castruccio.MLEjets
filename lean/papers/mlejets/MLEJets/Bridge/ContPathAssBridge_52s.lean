import Mathlib
import Microergodic.GIAssume
import GaussianLean.Fourier.BasisDecayFromValue_52s
import GaussianLean.Fourier.ContPathCLTInterior_52s

/-!
# Companion `thm:clt` (continuous path) from the formalized Assumptions A–C of the companion paper

The structures `Microergodic.AssC` (Assumption `ass:C`, basis) and `Microergodic.AssAB` (Assumptions `ass:A`–`ass:B`,
compatible-basis form), already used for the grid theorem (companion Theorem 5), imply the value and decay forms used
by the continuous-path proof of only the `k = 0` (value)
clauses of their expansions are used.

* `contBasisValue_of_assC_52s`, `contBasisDecay_of_assAB_52s`;
* **`thm_clt_contPath_interior_paper_52s`**: companion `thm:clt` for the path of the field observed on `D`, in the
  interior case (every `γ_j < d/2`), from `AssC`, `AssAB`, the taper, and `ContPathStep2Rest_52s` (Step 2, items 2–4,
  and `G ≻ 0`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric WithLp
open scoped Topology

namespace MLEJets.ContPathBridgeR52s

open GaussianLean GaussianLean.ContPathR52s Microergodic

variable {d J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `AssC` gives the value form of Assumption C. -/
theorem contBasisValue_of_assC_52s (HC : AssC b e β γ γR) (hβ : 0 ≤ β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ)
    (hR : ∀ j, γ j < γR) : ContBasisValue_52s b e β γ γR where
  b_meas := HC.meas
  b_bdd := HC.bdd
  e_cont := HC.e_cont
  e0_pos := HC.e0_pos
  beta_nonneg := hβ
  gamma_zero := hγ0
  gamma_mono := hmono
  gammaR := hR
  expansion := by
    obtain ⟨T, C, h1, h0, hexp⟩ := HC.expansion
    refine ⟨T, C, h1, h0, fun j ω hω => ?_⟩
    have h := hexp j 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have e : ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω = ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω :=
      Finset.sum_congr rfl fun i _ => by simp [homogCut_52s, jetTerm, hω]
    rw [e]
    simpa using h

/-- `AssAB` and `AssC` give the decay form of Assumptions A–C. -/
theorem contBasisDecay_of_assAB_52s {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} (HAB : AssAB f b μ β γR)
    (HC : AssC b e β γ γR) (hβ : 0 ≤ β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hR : ∀ j, γ j < γR) :
    ContBasisDecay_52s f b μ β γ γR where
  f_meas := HAB.meas
  b_meas := HC.meas
  f_bounds := HAB.asymp
  b0_bounds := HC.b0_asymp
  b_decay := (contBasisValue_of_assC_52s HC hβ hγ0 hmono hR).b_decay
  rem_decay := by
    obtain ⟨M, hM⟩ := HAB.rem_bdd
    obtain ⟨C, hC⟩ := HAB.rem_symbol
    have hq : 0 ≤ 2 * β + γR := by linarith [hR 0, hγ0]
    refine ⟨max M C * 2 ^ (2 * β + γR), fun ω => abs_le_bracket_of_far_52s hq hM (fun ω hω => ?_) ω⟩
    have h := hC 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simpa using h
  beta_nonneg := hβ
  gamma_zero := hγ0
  gamma_pos := fun j hj => by
    rw [← hγ0]; exact hmono (Fin.pos_iff_ne_zero.2 hj)
  gammaR_pos := by have := hR 0; rw [hγ0] at this; exact this
  mu0_pos := HAB.mu0_pos

/-- **Companion Theorem `thm:clt` (path observed on `D`), interior case, from Assumptions A–C as formalized for the
grid theorem.** Assumptions: `AssC` (basis, even direction functions, not identically zero, `e₀ > 0`), `AssAB`
(`f ≍ (1+|ω|)^{-2β}`, compatible basis, `μ₀ > 0`), `2β > d`, `0 = γ₀ < … < γ_J < d/2 < γ_{J+1}`, `f` even;
`Y'` a continuous modification of the field; `χ ∈ C_c^∞` real with `χ̂ ≢ 0`; `Λ = (2π/L)ℤ^d`, `K₀ > 0`,
`𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N+1}`; and `ContPathStep2Rest_52s` (Step 2, items 2–4; `G ≻ 0`). Then
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀²κ G⁻¹)`, `G = GcCont_52s e γ`. -/
theorem thm_clt_contPath_interior_paper_52s {f χ : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {L K₀ κ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HC : AssC b e β γ γR) (HAB : AssAB f b μ β γR) (hd : 0 < d) (hβ : 0 ≤ β) (hγ0 : γ 0 = 0)
    (hmono : StrictMono γ) (hint : ∀ j, γ j < d / 2) (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    (R : ContPathStep2Rest_52s f χ L K₀ b e γ κ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * κ) • (GcCont_52s e γ)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hR : ∀ j, γ j < γR := fun j => by linarith [hint j]
  exact thm_clt_contPath_interior_52s (contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR)
    (contBasisValue_of_assC_52s HC hβ hγ0 hmono hR) hd (by linarith) hint heven HC.e_even HC.e_ne hχ hcs hχ0
    hL hK hcont hm hmod R hY

end MLEJets.ContPathBridgeR52s
