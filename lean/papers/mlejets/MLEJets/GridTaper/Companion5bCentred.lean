import MLEJets.GridTaper.Companion5bGNStep
import MLEJets.GridTaper.Companion5bOneStepAlg
/-!
# Companion Theorem 5(b), conclusion (3): the re-centred estimator in score form (exact)

(supplement `app:unknownbeta`, Proposition `onestep`, step (a) and the centring `μ̂^c_0`.)

With `Q = Q_c = I + c e_β e_0ᵀ`, `c = 2μ̂_0 log N` (`μ̂_0` the one-step output), the re-centring is exactly the
inverse transpose of `Q`: `θ̂^c - θ = Q^{-T}(θ̂ - θ)` (`thetaHatC_sub`). Hence (`thetaHatC_score_form`), for every
positive diagonal normalization `δ` (e.g. `D^e_N`):

  `δ^{1/2}(θ̂^c - θ) = (δ^{-1/2}𝓗^c δ^{-1/2})⁻¹ δ^{-1/2} ∑_k (Q∇m_k(θ̃)){Z_k - ∇m_k(θ̃)ᵀ(μ, β - β̃)}`,

`𝓗^c = ∑_k (Q∇m_k)(Q∇m_k)ᵀ`. The centred regressor is `Q∇m_k(θ̃) = (a^h(k;β̃), λ̃_k + 2μ̂_0 log N)`, the random
analogue of `a^e_k = (a^h(k;β), λ^h(k) + 2μ_0 log N)`; the oracle has the same form with `a^e_k` (`ls_normalized_error`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

lemma Qc_mul_Qc_neg (c : ℝ) : Qc (J := J) c * Qc (-c) = 1 := by
  have : Qc (J := J) (-c) = 1 - Matrix.single (Fin.last (J + 1)) (0 : Fin (J + 2)) c := by
    rw [Qc, sub_eq_add_neg]
    congr 1
    ext i j
    simp only [Matrix.single_apply, Matrix.neg_apply]
    split_ifs <;> simp
  rw [this]; exact Qc_mul_inv c

lemma snoc_zero (v : Fin (J + 1) → ℝ) (x : ℝ) : snoc v x 0 = v 0 := by
  have : (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc := rfl
  rw [this, snoc_castSucc]

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ)

/-- **The re-centring is `Q^{-T}`**: `θ̂^c - θ = Q_{-c}ᵀ(θ̂ - θ)`, `c = 2μ̂_0 log N`. -/
theorem thetaHatC_sub (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) :
    thetaHatC D bβ N β βt y - snoc μ β =
      (Qc (-(2 * gnStep D bβ N βt y 0 * Real.log (Nh D N))))ᵀ *ᵥ (gnStep D bβ N βt y - snoc μ β) := by
  ext i
  rw [Qc_transpose_mulVec]
  by_cases hi : i = 0
  · subst hi
    simp only [Pi.sub_apply, thetaHatC, Function.update_self, ite_true, snoc_last]
    ring
  · simp only [Pi.sub_apply, thetaHatC, Function.update_of_ne hi, hi, ite_false, add_zero]

/-- **The re-centred one-step error in score form** (exact). -/
theorem thetaHatC_score_form (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ)
    (hH : IsUnit (gramOn (D.K N) (gradm D bβ N (muTilde D bβ N βt y) βt)).det)
    (δ : Fin (J + 2) → ℝ) (hδ : ∀ j, 0 < δ j) (μ : Fin (J + 1) → ℝ) (β : ℝ) :
    let c := 2 * gnStep D bβ N βt y 0 * Real.log (Nh D N)
    let g := gradm D bβ N (muTilde D bβ N βt y) βt
    diagonal (fun j => Real.sqrt (δ j)) *ᵥ (thetaHatC D bβ N β βt y - snoc μ β) =
      (diagonal (fun j => (Real.sqrt (δ j))⁻¹) * gramOn (D.K N) (fun m => Qc c *ᵥ g m) *
          diagonal (fun j => (Real.sqrt (δ j))⁻¹))⁻¹ *ᵥ
        (diagonal (fun j => (Real.sqrt (δ j))⁻¹) *ᵥ
          ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • (Qc c *ᵥ g m)) := by
  intro c g
  set s := ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • g m
  -- `θ̂ - θ = 𝓗⁻¹ s`
  have h1 : gnStep D bβ N βt y - snoc μ β = (gramOn (D.K N) g)⁻¹ *ᵥ s := by
    have e := gnStep_score_form D bβ N βt y hH (fun _ => 1) (fun _ => one_pos) μ β
    simp only [Real.sqrt_one, inv_one] at e
    rw [diagonal_one, one_mulVec, Matrix.one_mul, Matrix.mul_one, one_mulVec] at e
    exact e
  have hQ := Qc_det (J := J) c
  have hHc : IsUnit (gramOn (D.K N) (fun m => Qc c *ᵥ g m)).det := by
    rw [gramOn_mulVec_left, det_mul, det_mul, det_transpose]
    exact (hQ.mul hH).mul hQ
  have hs : ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • (Qc c *ᵥ g m) = Qc c *ᵥ s := by
    rw [mulVec_sum]; simp only [mulVec_smul]
  have h2 : thetaHatC D bβ N β βt y - snoc μ β = (gramOn (D.K N) (fun m => Qc c *ᵥ g m))⁻¹ *ᵥ (Qc c *ᵥ s) := by
    rw [thetaHatC_sub, h1, ← transpose_mulVec_inv_conj (Qc c) _ hQ s, ← gramOn_mulVec_left, mulVec_mulVec,
      ← transpose_mul, Qc_mul_Qc_neg, transpose_one, one_mulVec]
  rw [h2, hs]
  have := ls_normalized_error _ hHc δ hδ (Qc c *ᵥ s) 0
  simpa using this

end Microergodic.C5b
