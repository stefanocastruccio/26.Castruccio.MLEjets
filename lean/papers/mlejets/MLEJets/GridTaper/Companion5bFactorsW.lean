import Mathlib
import GaussianLean.PeriodogramRegression.Factors
/-!
# Step 2, item 1 (`step2_factors`) with slowly growing regressors

`uW_bound_w`, `step2_factors_of_decay_w`: the library's `uW_bound`, `step2_factors_of_decay` with the bound
`|a_j(k)| ≤ A` replaced by `|a_j(k)| ≤ A_{N,j}`, `A_{N,j}/D_{N,jj}^{1/2} → 0` (as in `PgramInputsW`); same proofs.
-/

open Filter Topology Finset Matrix

namespace GaussianLean

variable {ι : Type*} {p : ℕ}

section

variable {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}

theorem uW_bound_w (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G))
    {A : ℕ → Fin p → ℝ} (hA : ∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A N j)
    (hAs : ∀ j, Tendsto (fun N => A N j / Real.sqrt (gramDiag (K N) (a N) j)) atTop (𝓝 0)) (t : Fin p → ℝ) :
    ∃ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ k ∈ K N, |uW (K N) (a N) t k| ≤ β N := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpd.det_pos.ne'
  have hinv := tendsto_matrix_inv hG hGu
  set y : ℕ → Fin p → ℝ := fun N => (normGram (K N) (a N))⁻¹ *ᵥ t
  refine ⟨fun N => ∑ j, |y N j| * ((Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * A N j), ?_, ?_⟩
  · have hy : Tendsto y atTop (𝓝 (G⁻¹ *ᵥ t)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hinv
    have : Tendsto (fun N => ∑ j, |y N j| * ((Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * A N j)) atTop
        (𝓝 (∑ j : Fin p, |(G⁻¹ *ᵥ t) j| * 0)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      refine Tendsto.mul ((continuous_abs.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp hy)) ?_
      exact (hAs j).congr fun N => by rw [div_eq_inv_mul]
    simpa using this
  · have hdet : Tendsto (fun N => (normGram (K N) (a N)).det) atTop (𝓝 G.det) :=
      ((continuous_id.matrix_det).tendsto G).comp hG
    filter_upwards [eventually_all.mpr fun j => (hD j).eventually_gt_atTop 0,
      hdet.eventually_ne hGu.ne_zero] with N hDN hN k hk
    have hHN := isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)
    have hsymm : ((normGram (K N) (a N))⁻¹)ᵀ = (normGram (K N) (a N))⁻¹ := by
      rw [transpose_nonsing_inv, normGram_transpose]
    rw [uW_eq_normGram _ _ hDN hHN, dotProduct_mulVec, ← hsymm, vecMul_transpose]
    simp only [invSqrtD, mulVec_diagonal, dotProduct, y]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    gcongr
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    · exact hA N k hk j

end

theorem step2_factors_of_decay_w {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G))
    {A : ℕ → Fin p → ℝ} (hA : ∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A N j)
    (hAs : ∀ j, Tendsto (fun N => A N j / Real.sqrt (gramDiag (K N) (a N) j)) atTop (𝓝 0))
    (ε : ℕ → ι → ℝ) (W : ℕ → ι → ι → ℝ) (hW0 : ∀ N k l, 0 ≤ W N k l)
    (η₁ η₂ : ι → ℝ) (hη₁ : ∀ N, ∀ k ∈ K N, |ε N k| ≤ η₁ k)
    (hη₂ : ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, W N k l * |ε N l| ≤ η₂ k)
    (hlim₁ : Tendsto η₁ cofinite (𝓝 0)) (hlim₂ : Tendsto η₂ cofinite (𝓝 0)) (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      (|ε N k| + ∑ l ∈ K N, W N k l * |ε N l|)) atTop (𝓝 0) := by
  classical
  set η : ι → ℝ := fun k => |η₁ k| + |η₂ k|
  have hη0 : ∀ k, 0 ≤ η k := fun k => by positivity
  have hηlim : Tendsto η cofinite (𝓝 0) := by
    have := ((continuous_abs.tendsto 0).comp hlim₁).add ((continuous_abs.tendsto 0).comp hlim₂)
    simpa using this
  -- bounded and small outside finite sets
  have hηsmall : ∀ e > 0, ∃ F : Finset ι, ∀ k ∉ F, η k ≤ e := fun e he => by
    obtain ⟨F, hF⟩ := exists_finset_of_tendsto_cofinite hηlim he
    exact ⟨F, fun k hk => (le_abs_self _).trans (hF k hk)⟩
  obtain ⟨F1, hF1⟩ := hηsmall 1 one_pos
  set Mη : ℝ := 1 + ∑ k ∈ F1, η k
  have hηb : ∀ k, η k ≤ Mη := by
    intro k
    by_cases hk : k ∈ F1
    · have := single_le_sum (f := η) (fun k _ => hη0 k) hk
      simp only [Mη]; linarith
    · have := sum_nonneg fun k (_ : k ∈ F1) => hη0 k
      simp only [Mη]; linarith [hF1 k hk]
  -- the weights `u²` on `𝒦_N`
  set Wt : ℕ → ι → ℝ := fun N k => if k ∈ K N then uW (K N) (a N) t k ^ 2 else 0
  have hWt0 : ∀ N k, 0 ≤ Wt N k := fun N k => by simp only [Wt]; split_ifs <;> positivity
  have hsum := tendsto_sum_uW_sq' hGpd hD hG t
  obtain ⟨B, hB⟩ := hsum.bddAbove_range
  have hBW : ∀ N, ∑ k ∈ K N, Wt N k ≤ B := fun N => by
    have : ∑ k ∈ K N, Wt N k = ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 :=
      sum_congr rfl fun k hk => by simp [Wt, hk]
    rw [this]; exact hB ⟨N, rfl⟩
  obtain ⟨β, hβ, hβle⟩ := uW_bound_w hGpd hD hG hA hAs t
  have hloc : ∀ F : Finset ι, Tendsto (fun N => ∑ k ∈ F, Wt N k) atTop (𝓝 0) := by
    intro F
    have hb : Tendsto (fun N => (F.card : ℝ) * β N ^ 2) atTop (𝓝 0) := by
      simpa using (hβ.pow 2).const_mul (F.card : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun N => sum_nonneg fun k _ => hWt0 N k) ?_ hb
    filter_upwards [hβle] with N hN
    calc ∑ k ∈ F, Wt N k ≤ ∑ k ∈ F, β N ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          simp only [Wt]
          split_ifs with hk
          · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hN k hk) 2
          · positivity
      _ = (F.card : ℝ) * β N ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hmain := noconc_eta K Wt hWt0 hBW η hη0 hηb hηsmall hloc
  refine squeeze_zero (fun N => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (abs_nonneg _) (sum_nonneg fun l _ => mul_nonneg (hW0 N k l) (abs_nonneg _))))
    (fun N => ?_) hmain
  · refine sum_le_sum fun k hk => ?_
    simp only [Wt, hk, ite_true]
    rw [mul_comm (η k)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact add_le_add ((hη₁ N k hk).trans (le_abs_self _)) ((hη₂ N k hk).trans (le_abs_self _))

end GaussianLean
