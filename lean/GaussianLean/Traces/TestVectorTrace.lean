import GaussianLean.Traces.HSTestVectors
import GaussianLean.Elementary.WeightedSquares
import GaussianLean.Matrices.Realify

/-!
# Trace lower bounds from test vectors with Gram row sums (real and complex)

Moved to the library at the round-28 merge from `MLEJets/TestVectors.lean` (section `GridSumC`) and
`MLEJets/TestVectorsComplex.lean`; names unchanged (`GaussianLean.R1`).

* `tv_gridsum_c`: for a symmetric projection `Π`, symmetric `S` and `u_k ∈ range Π` with Gram row sums
  `∑_l ⟨u_k,u_l⟩² ≤ g₀ + η'`, `σ_k = ⟨Su_k,u_k⟩`, `ν, η > 0`:
  `ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹{(1-η)ν∑s(k)² - η⁻¹ν∑(σ_k - s(k))²} ≤ tr(ΠSΠS)`
  (the matrix form of `lem:tv-gridsum`(c) of the MLE-jets paper);
* `tv_gridsum_c_complex`: the same for a Hermitian projection, Hermitian `S` and complex `u_k`, with
  `Re tr(ΠSΠS)`, via realification (`GaussianLean.realify`) with the `2#K` real test vectors `rvec u_k`, `rvec(iu_k)`.
-/

namespace GaussianLean.R1

open Matrix GaussianLean

set_option linter.unusedSectionVars false

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

/-- **`lem:tv-gridsum`(c)**, finite-rank form. Let `u_k ∈ V = range Π` (here: `Πu_k = u_k`) with Gram row sums
`∑_l ⟨u_k,u_l⟩² ≤ g₀ + η'` (`lem:taper`(3): `g₀ = L^d∫χ⁴/(∫χ²)²`, `η' = o(1)`, `taper_three`), `σ_k = ⟨Su_k,u_k⟩`,
`ν > 0`. Then for `η > 0`
`tr(ΠSΠS) ≥ ν⁻¹g₀⁻¹ (1 + η'/g₀)⁻¹ {(1-η)ν∑s(k)² - η⁻¹ν∑(σ_k - s(k))²}`; with `ν = (2π/L)^d`,
`ν⁻¹g₀⁻¹ = |D|eff(χ)/(2π)^d` (`gridsum_constant`) and `(1 + η'/g₀)⁻¹ = 1 + o(1)`. -/
theorem tv_gridsum_c (P S : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S)
    (u : K → ι → ℝ) (hV : ∀ k, P *ᵥ u k = u k) (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, (u k ⬝ᵥ u l) ^ 2 ≤ g0 + η') (s : K → ℝ) (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    (ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹ *
        ((1 - η) * (ν * ∑ k, s k ^ 2) - η⁻¹ * (ν * ∑ k, (u k ⬝ᵥ S *ᵥ u k - s k) ^ 2)) ≤
      (P * S * P * S).trace := by
  have hg : 0 < g0 + η' := by linarith
  have hbase := trace_proj_test_ge_gen P S hP hPt hSt u hV (g0 + η') hg (hadamard_of_rowsum u (g0 + η') hrow)
  have hk : ∀ k, (1 - η) * s k ^ 2 - η⁻¹ * (u k ⬝ᵥ S *ᵥ u k - s k) ^ 2 ≤ (u k ⬝ᵥ S *ᵥ u k) ^ 2 := by
    intro k
    have := GaussianLean.sq_add_ge (s k) (u k ⬝ᵥ S *ᵥ u k - s k) η hη
    rw [show s k + (u k ⬝ᵥ S *ᵥ u k - s k) = u k ⬝ᵥ S *ᵥ u k by ring] at this
    rw [inv_mul_eq_div]; linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have e : (ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹ *
      ((1 - η) * (ν * ∑ k, s k ^ 2) - η⁻¹ * (ν * ∑ k, (u k ⬝ᵥ S *ᵥ u k - s k) ^ 2)) =
      ((1 - η) * ∑ k, s k ^ 2 - η⁻¹ * ∑ k, (u k ⬝ᵥ S *ᵥ u k - s k) ^ 2) / (g0 + η') := by
    field_simp
  rw [e]
  exact (div_le_div_of_nonneg_right hsum hg.le).trans hbase


open Matrix GaussianLean

set_option linter.unusedSectionVars false


lemma star_smul_dot_smul (c c' : ℂ) (u w : ι → ℂ) :
    star (c • u) ⬝ᵥ (c' • w) = (star c * c') * (star u ⬝ᵥ w) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The two complex units `1, i`. -/
def unitTwo (j : Fin 2) : ℂ := if j = 0 then 1 else Complex.I

lemma star_unitTwo_mul_self (j : Fin 2) : star (unitTwo j) * unitTwo j = 1 := by
  unfold unitTwo; split_ifs <;> simp [Complex.ext_iff]

lemma sum_unitTwo_sq (c : ℂ) (hc : star c * c = 1) (z : ℂ) :
    ∑ j : Fin 2, ((star c * unitTwo j) * z).re ^ 2 = ‖z‖ ^ 2 := by
  have h1 : ((star c * 1) * z).re ^ 2 + ((star c * Complex.I) * z).re ^ 2 = ‖star c * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have h2 : ‖star c * z‖ = ‖z‖ := by
    have hn : ‖star c‖ ^ 2 = 1 := by
      have := congrArg (fun w : ℂ => ‖w‖) hc
      simp only [norm_mul, norm_one, norm_star] at this
      rw [norm_star]; nlinarith [norm_nonneg c]
    have : ‖star c‖ = 1 := by nlinarith [norm_nonneg (star c)]
    rw [norm_mul, this, one_mul]
  rw [Fin.sum_univ_two, ← h2, ← h1]
  simp [unitTwo]

/-- **`lem:tv-gridsum`(c) for complex test vectors** (Hermitian `Π`, `S`; complex Gram row sums). -/
theorem tv_gridsum_c_complex (P S : Matrix ι ι ℂ) (hP : P * P = P) (hPh : Pᴴ = P) (hSh : Sᴴ = S)
    (u : K → ι → ℂ) (hV : ∀ k, P *ᵥ u k = u k) (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, ‖star (u k) ⬝ᵥ u l‖ ^ 2 ≤ g0 + η') (s : K → ℝ) (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    (ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹ *
        ((1 - η) * (ν * ∑ k, s k ^ 2) - η⁻¹ * (ν * ∑ k, ((star (u k) ⬝ᵥ S *ᵥ u k).re - s k) ^ 2)) ≤
      ((P * S * P * S).trace).re := by
  set U : K × Fin 2 → ι ⊕ ι → ℝ := fun p => rvec (unitTwo p.2 • u p.1)
  have hPR : realify P * realify P = realify P := by rw [← realify_mul, hP]
  have hPRt : (realify P)ᵀ = realify P := by rw [← realify_conjTranspose, hPh]
  have hSRt : (realify S)ᵀ = realify S := by rw [← realify_conjTranspose, hSh]
  have hVR : ∀ p, realify P *ᵥ U p = U p := by
    intro p
    simp only [U, realify_mulVec, mulVec_smul, hV]
  have hdot : ∀ p p', U p ⬝ᵥ U p' =
      ((star (unitTwo p.2) * unitTwo p'.2) * (star (u p.1) ⬝ᵥ u p'.1)).re := by
    intro p p'
    simp only [U, rvec_dot, star_smul_dot_smul]
  have hrowR : ∀ p, ∑ p', (U p ⬝ᵥ U p') ^ 2 ≤ g0 + η' := by
    intro p
    rw [Fintype.sum_prod_type]
    simp only [hdot]
    calc ∑ l, ∑ j : Fin 2, ((star (unitTwo p.2) * unitTwo j) * (star (u p.1) ⬝ᵥ u l)).re ^ 2
        = ∑ l, ‖star (u p.1) ⬝ᵥ u l‖ ^ 2 :=
          Finset.sum_congr rfl fun l _ => sum_unitTwo_sq _ (star_unitTwo_mul_self _) _
      _ ≤ g0 + η' := hrow p.1
  have hσ : ∀ p, U p ⬝ᵥ realify S *ᵥ U p = (star (u p.1) ⬝ᵥ S *ᵥ u p.1).re := by
    intro p
    simp only [U, realify_mulVec, mulVec_smul, rvec_dot, star_smul_dot_smul, star_unitTwo_mul_self, one_mul]
  have key := tv_gridsum_c (realify P) (realify S) hPR hPRt hSRt U hVR g0 η' hg0 hη' hrowR (fun p => s p.1) ν hν η hη
  have htr : (realify P * realify S * realify P * realify S).trace = 2 * ((P * S * P * S).trace).re := by
    rw [← realify_mul, ← realify_mul, ← realify_mul, trace_realify]
  rw [htr] at key
  simp only [hσ, Fintype.sum_prod_type, Fin.sum_univ_two] at key
  have hc : 0 ≤ (ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹ := by positivity
  set X := (1 - η) * (ν * ∑ k, s k ^ 2) - η⁻¹ * (ν * ∑ k, ((star (u k) ⬝ᵥ S *ᵥ u k).re - s k) ^ 2)
  have e : (1 - η) * (ν * ∑ k, (s k ^ 2 + s k ^ 2)) -
      η⁻¹ * (ν * ∑ k, (((star (u k) ⬝ᵥ S *ᵥ u k).re - s k) ^ 2 + ((star (u k) ⬝ᵥ S *ᵥ u k).re - s k) ^ 2)) =
      2 * X := by
    simp only [X, Finset.sum_add_distrib]; ring
  rw [e] at key
  nlinarith

end GaussianLean.R1
