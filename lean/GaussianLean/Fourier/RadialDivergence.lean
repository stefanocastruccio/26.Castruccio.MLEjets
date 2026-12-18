import Mathlib

/-!
# Item 2 of Proposition `prop:oscill` from the paper's Hankel asymptotic

If `F(ω) = c_Ξ |ω|^{-α} cos(R|ω| + ϑ₀) + O(|ω|^{-α-1})` with `c_Ξ > 0`, `R > 0`, `α = 2β + γ` and `0 ≤ 2γ ≤ n`, then
`∫ F² (1+|ω|)^{4β} = ∞` (`not_integrable_of_hankel_asymptotic`). This is the paper's argument for item 2: on the set
where `|cos(R|ω|+ϑ₀)| ≥ 1/2` the main term dominates; in polar coordinates (`integrable_fun_norm_addHaar`) the
radial profile is compared with its shift by `π/(2R)`, which exchanges `cos²` and `sin²`.
-/

open Real MeasureTheory Set

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The radial minorant `H(y) = 1_{y ≥ ρ₀} y^{-2γ} max(cos²(Ry+ϑ) - 1/4, 0)`. -/
def hankelMinorant (ρ₀ R ϑ γ : ℝ) (y : ℝ) : ℝ :=
  (Ici ρ₀).indicator (fun y => y ^ (-(2 * γ)) * max (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0) y

lemma measurable_hankelMinorant (ρ₀ R ϑ γ : ℝ) : Measurable (hankelMinorant ρ₀ R ϑ γ) := by
  unfold hankelMinorant
  refine Measurable.indicator ?_ measurableSet_Ici
  fun_prop

lemma hankelMinorant_nonneg (ρ₀ R ϑ γ : ℝ) (hρ₀ : 0 ≤ ρ₀) (y : ℝ) : 0 ≤ hankelMinorant ρ₀ R ϑ γ y := by
  unfold hankelMinorant
  by_cases hy : y ∈ Ici ρ₀
  · rw [indicator_of_mem hy]
    exact mul_nonneg (rpow_nonneg (le_trans hρ₀ hy) _) (le_max_right _ _)
  · rw [indicator_of_notMem hy]

theorem not_integrable_of_hankel_asymptotic [Nontrivial V] {F : V → ℝ} {cΞ ϑ C₁ R β γ : ℝ}
    (hc : 0 < cΞ) (hR : 0 < R) (hγn : 2 * γ ≤ Module.finrank ℝ V) (hβ : 0 ≤ β)
    (hasym : ∀ ω : V, 1 ≤ ‖ω‖ →
      |F ω - cΞ * ‖ω‖ ^ (-(2 * β + γ)) * Real.cos (R * ‖ω‖ + ϑ)| ≤ C₁ * ‖ω‖ ^ (-(2 * β + γ) - 1)) :
    ¬ Integrable (fun ω : V => F ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2) := by
  intro hI
  set s := π / (2 * R)
  have hs : 0 < s := by positivity
  set ρ₀ := max (max 1 (4 * C₁ / cΞ)) s
  have hρ₁ : 1 ≤ ρ₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hρC : 4 * C₁ / cΞ ≤ ρ₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hρs : s ≤ ρ₀ := le_max_right _ _
  set H := hankelMinorant ρ₀ R ϑ γ
  -- step 1: `H(|ω|) ≤ (16/cΞ²) F(ω)² (1+|ω|)^{4β}`
  have hHle : ∀ ω : V, H ‖ω‖ ≤ 16 / cΞ ^ 2 * (F ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2) := by
    intro ω
    set ρ := ‖ω‖
    have hR0 : 0 ≤ 16 / cΞ ^ 2 * (F ω ^ 2 * ((1 + ρ) ^ (2 * β)) ^ 2) := by positivity
    by_cases hρ : ρ ∈ Ici ρ₀
    · have hρ1 : 1 ≤ ρ := le_trans hρ₁ hρ
      have hρ0 : 0 < ρ := by linarith
      simp only [H, hankelMinorant, indicator_of_mem hρ]
      by_cases hcos : Real.cos (R * ρ + ϑ) ^ 2 - 1 / 4 ≤ 0
      · rw [max_eq_right hcos, mul_zero]; exact hR0
      push Not at hcos
      have hcos2 : 1 / 2 ≤ |Real.cos (R * ρ + ϑ)| := by
        by_contra h; push Not at h
        have : Real.cos (R * ρ + ϑ) ^ 2 < 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (R * ρ + ϑ))]
        linarith
      have hmax : max (Real.cos (R * ρ + ϑ) ^ 2 - 1 / 4) 0 ≤ 1 := by
        refine max_le ?_ zero_le_one
        nlinarith [Real.cos_sq_le_one (R * ρ + ϑ)]
      set α := 2 * β + γ
      have hpα : 0 < ρ ^ (-α) := rpow_pos_of_pos hρ0 _
      have e1 : ρ ^ (-α - 1) = ρ ^ (-α) / ρ := by
        rw [rpow_sub hρ0, rpow_one]
      -- |F| ≥ cΞ ρ^{-α}/4
      have hF : cΞ * ρ ^ (-α) / 4 ≤ |F ω| := by
        have h1 : |F ω - cΞ * ρ ^ (-α) * Real.cos (R * ρ + ϑ)| ≤ C₁ * ρ ^ (-α - 1) := hasym ω hρ1
        rw [e1] at h1
        have h2 : C₁ * (ρ ^ (-α) / ρ) ≤ cΞ * ρ ^ (-α) / 4 := by
          rcases le_or_gt C₁ 0 with hC | hC
          · have : C₁ * (ρ ^ (-α) / ρ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
            have : 0 ≤ cΞ * ρ ^ (-α) / 4 := by positivity
            linarith
          · have hCρ : C₁ / ρ ≤ cΞ / 4 := by
              rw [div_le_iff₀ hρ0]
              have := le_trans hρC hρ
              rw [div_le_iff₀ hc] at this
              nlinarith
            calc C₁ * (ρ ^ (-α) / ρ) = C₁ / ρ * ρ ^ (-α) := by ring
              _ ≤ cΞ / 4 * ρ ^ (-α) := by gcongr
              _ = _ := by ring
        have h3 : cΞ * ρ ^ (-α) / 2 ≤ |cΞ * ρ ^ (-α) * Real.cos (R * ρ + ϑ)| := by
          have hp : 0 < cΞ * ρ ^ (-α) := by positivity
          rw [abs_mul, abs_of_pos hp]
          calc cΞ * ρ ^ (-α) / 2 = cΞ * ρ ^ (-α) * (1 / 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hcos2 hp.le
        have h4 := abs_sub_abs_le_abs_sub (cΞ * ρ ^ (-α) * Real.cos (R * ρ + ϑ)) (F ω)
        rw [abs_sub_comm] at h4
        linarith
      -- (1+ρ)^{2β} ≥ ρ^{2β}
      have hw : ρ ^ (2 * β) ≤ (1 + ρ) ^ (2 * β) := rpow_le_rpow hρ0.le (by linarith) (by linarith)
      have key : ρ ^ (-(2 * γ)) = (ρ ^ (-α) * ρ ^ (2 * β)) ^ 2 := by
        rw [← rpow_add hρ0, ← rpow_natCast, ← rpow_mul hρ0.le]; congr 1; push_cast; ring
      have hF2 : (cΞ * ρ ^ (-α) / 4 * ρ ^ (2 * β)) ^ 2 ≤ (F ω * (1 + ρ) ^ (2 * β)) ^ 2 := by
        rw [← sq_abs (F ω * _), abs_mul, abs_of_pos (rpow_pos_of_pos (by linarith) _)]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul hF hw (by positivity) (abs_nonneg _)) 2
      calc ρ ^ (-(2 * γ)) * max (Real.cos (R * ρ + ϑ) ^ 2 - 1 / 4) 0 ≤ ρ ^ (-(2 * γ)) * 1 := by gcongr
        _ = 16 / cΞ ^ 2 * (cΞ * ρ ^ (-α) / 4 * ρ ^ (2 * β)) ^ 2 := by
          rw [key]; field_simp; ring
        _ ≤ 16 / cΞ ^ 2 * (F ω * (1 + ρ) ^ (2 * β)) ^ 2 := by gcongr
        _ = _ := by ring
    · simp only [H, hankelMinorant, indicator_of_notMem hρ]; exact hR0
  -- step 2: `H ∘ ‖·‖` is integrable, hence so is `y^{n-1} H(y)` on `(0, ∞)`
  have hHi : Integrable (fun ω : V => H ‖ω‖) :=
    (hI.const_mul (16 / cΞ ^ 2)).mono' ((measurable_hankelMinorant _ _ _ _).comp measurable_norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hankelMinorant_nonneg _ _ _ _ (by linarith) _)]
        exact hHle ω)
  have h1 := (integrable_fun_norm_addHaar (volume : Measure V) (f := H)).1 hHi
  set n := Module.finrank ℝ V
  set φ : ℝ → ℝ := fun y => y ^ (n - 1) • H y
  have hφ : Integrable φ := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := Ioi 0)]
    · exact h1
    · intro y hy
      by_contra hy0
      apply hy
      simp only [mem_Ioi, not_lt] at hy0
      have : y ∉ Ici ρ₀ := fun h => by simp only [mem_Ici] at h; linarith
      simp only [φ, H, hankelMinorant, indicator_of_notMem this, smul_zero]
  have hφs : Integrable (fun y => φ (y + s)) := hφ.comp_add_right s
  -- step 3: `φ(y) + φ(y+s) ≥ y^{-1}/4` for `y ≥ ρ₀`
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hlow : ∀ y, ρ₀ ≤ y → y ^ (-1 : ℝ) / 4 ≤ φ y + φ (y + s) := by
    intro y hy
    have hy1 : 1 ≤ y := le_trans hρ₁ hy
    have hy0 : 0 < y := by linarith
    have hpow : ∀ z : ℝ, 1 ≤ z → z ^ (-1 : ℝ) ≤ z ^ (n - 1) * z ^ (-(2 * γ)) := by
      intro z hz
      rw [← rpow_natCast, ← rpow_add (by linarith), Nat.cast_sub hn1]
      exact rpow_le_rpow_of_exponent_le hz (by push_cast; linarith)
    have hg : 1 / 2 ≤ max (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0 +
        max (Real.cos (R * (y + s) + ϑ) ^ 2 - 1 / 4) 0 := by
      have e : Real.cos (R * (y + s) + ϑ) = -Real.sin (R * y + ϑ) := by
        rw [show R * (y + s) + ϑ = (R * y + ϑ) + π / 2 by simp only [s]; field_simp; ring,
          Real.cos_add_pi_div_two]
      rw [e, neg_sq]
      have := Real.cos_sq_add_sin_sq (R * y + ϑ)
      linarith [le_max_left (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0,
        le_max_left (Real.sin (R * y + ϑ) ^ 2 - 1 / 4) 0]
    have hys : y ∈ Ici ρ₀ := hy
    have hys' : y + s ∈ Ici ρ₀ := by simp only [mem_Ici]; linarith
    simp only [φ, H, hankelMinorant, indicator_of_mem hys, indicator_of_mem hys', smul_eq_mul]
    have hA := hpow y hy1
    have hB := hpow (y + s) (by linarith)
    have hys2 : (y + s) ^ (-1 : ℝ) ≥ y ^ (-1 : ℝ) / 2 := by
      rw [rpow_neg_one, rpow_neg_one, ge_iff_le, div_le_iff₀ (by norm_num), inv_mul_eq_div,
        le_div_iff₀ (by linarith)]
      field_simp; linarith
    have hm1 := le_max_right (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0
    have hm2 := le_max_right (Real.cos (R * (y + s) + ϑ) ^ 2 - 1 / 4) 0
    have hyp : 0 < y ^ (-1 : ℝ) := rpow_pos_of_pos hy0 _
    calc y ^ (-1 : ℝ) / 4 ≤ y ^ (-1 : ℝ) / 2 * (max (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0 +
          max (Real.cos (R * (y + s) + ϑ) ^ 2 - 1 / 4) 0) := by nlinarith
      _ ≤ y ^ (-1 : ℝ) * max (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0 +
          (y + s) ^ (-1 : ℝ) * max (Real.cos (R * (y + s) + ϑ) ^ 2 - 1 / 4) 0 := by nlinarith
      _ ≤ y ^ (n - 1) * (y ^ (-(2 * γ)) * max (Real.cos (R * y + ϑ) ^ 2 - 1 / 4) 0) +
          (y + s) ^ (n - 1) * ((y + s) ^ (-(2 * γ)) * max (Real.cos (R * (y + s) + ϑ) ^ 2 - 1 / 4) 0) := by
        rw [← mul_assoc, ← mul_assoc]; gcongr
  -- step 4: contradiction with `∫_{ρ₀}^∞ y^{-1} = ∞`
  have hint : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioi ρ₀) := by
    refine ((hφ.add hφs).const_mul 4).integrableOn.mono' (by fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : ρ₀ < y) => ?_
    rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (by linarith) _)]
    have := hlow y hy.le
    simp only [Pi.add_apply]
    linarith
  have := (integrableOn_Ioi_rpow_iff (by linarith : (0 : ℝ) < ρ₀)).1 hint
  linarith

end GaussianLean
