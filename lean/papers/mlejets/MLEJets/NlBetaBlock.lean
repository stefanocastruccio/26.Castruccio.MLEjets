import Mathlib

/-!
# Adding a weakly coupled coordinate to a weighted lower bound (`prop:nlnoise`, last sentence)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a): "Proposition `prop:nlnoise` (last sentence) decouples the noise
variance". The algebra: if the quadratic form is bounded below by `cΣ_au_a²w_a` on `{u_e = 0}`, `I_ee ≥ c_ew_e` and
the cross entries satisfy `|I_ae + I_ea| ≤ 2δ(w_aw_e)^{1/2}` with `δ²|ι| ≤ cc_e/4`, then
`vᵀIv ≥ min(c, c_e)/2 · Σ_av_a²w_a` for every `v`.

* **`quad_lower_add_coord`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.NlBeta

open Matrix Finset

/-- **A weakly coupled extra coordinate** keeps a weighted lower bound (see the module docstring). -/
theorem quad_lower_add_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Matrix ι ι ℝ) (e : ι) (w : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) {c ce δ : ℝ} (hc : 0 < c) (hce : 0 < ce) (hδ : 0 ≤ δ)
    (hjet : ∀ u : ι → ℝ, u e = 0 → c * ∑ a, u a ^ 2 * w a ≤ u ⬝ᵥ (I *ᵥ u))
    (hee : ce * w e ≤ I e e)
    (hcross : ∀ a, a ≠ e → |I a e + I e a| ≤ 2 * δ * Real.sqrt (w a * w e))
    (hsmall : δ ^ 2 * (Fintype.card ι : ℝ) ≤ c * ce / 4) (v : ι → ℝ) :
    min c ce / 2 * ∑ a, v a ^ 2 * w a ≤ v ⬝ᵥ (I *ᵥ v) := by
  classical
  set u : ι → ℝ := Function.update v e 0 with hu
  set t := v e
  have hue : u e = 0 := by simp [u]
  have hv : v = u + Pi.single e t := by
    ext a; by_cases h : a = e
    · subst h; simp [u, t]
    · simp [u, h]
  -- the expansion of the quadratic form
  have hs : ∀ a, (I *ᵥ (Pi.single e t : ι → ℝ)) a = I a e * t := fun a => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have h1 : u ⬝ᵥ (I *ᵥ Pi.single e t) = t * ∑ a, u a * I a e := by
    simp only [dotProduct, hs]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : Pi.single e t ⬝ᵥ (I *ᵥ u) = t * ∑ a, I e a * u a := by
    rw [single_dotProduct]; rfl
  have h3 : Pi.single e t ⬝ᵥ (I *ᵥ Pi.single e t) = t ^ 2 * I e e := by
    rw [single_dotProduct, hs]; ring
  have hsum : ∑ a, u a * (I a e + I e a) = ∑ a, u a * I a e + ∑ a, I e a * u a := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have hexp : v ⬝ᵥ (I *ᵥ v) = u ⬝ᵥ (I *ᵥ u) + t * ∑ a, u a * (I a e + I e a) + t ^ 2 * I e e := by
    rw [hv, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, h3, hsum]
    ring
  -- the weights
  set J := ∑ a, u a ^ 2 * w a
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hw a)
  have hwv : ∑ a, v a ^ 2 * w a = J + t ^ 2 * w e := by
    have : ∀ a, v a ^ 2 * w a = u a ^ 2 * w a + ((Pi.single e t : ι → ℝ) a) ^ 2 * w a := fun a => by
      by_cases h : a = e
      · subst h; simp [hue, t]
      · simp [u, h]
    have hs2 : ∑ a, ((Pi.single e t : ι → ℝ) a) ^ 2 * w a = t ^ 2 * w e := by
      rw [Fintype.sum_eq_single e (fun a ha => by simp [ha])]; simp
    simp_rw [this]
    rw [Finset.sum_add_distrib, hs2]
  -- Cauchy–Schwarz for the cross term
  set S := ∑ a, |u a| * Real.sqrt (w a)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => by positivity
  have hCS : S ^ 2 ≤ (Fintype.card ι : ℝ) * J := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun a => |u a| * Real.sqrt (w a))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw a)]
  have hcr : |t * ∑ a, u a * (I a e + I e a)| ≤ 2 * δ * (|t| * Real.sqrt (w e)) * S := by
    rw [abs_mul]
    have : |∑ a, u a * (I a e + I e a)| ≤ ∑ a, |u a| * (2 * δ * (Real.sqrt (w a) * Real.sqrt (w e))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      by_cases h : a = e
      · subst h; simp [hue]
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.sqrt_mul (hw a)]; exact hcross a h
    calc |t| * |∑ a, u a * (I a e + I e a)|
        ≤ |t| * ∑ a, |u a| * (2 * δ * (Real.sqrt (w a) * Real.sqrt (w e))) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by
          simp only [S, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  -- AM–GM: `2δSY ≤ (c/2)J + (c_e/2)Y²`
  set Y := |t| * Real.sqrt (w e)
  have hY2 : Y ^ 2 = t ^ 2 * w e := by
    simp only [Y]; rw [mul_pow, sq_abs, Real.sq_sqrt (hw e)]
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨e⟩
    exact_mod_cast this
  set k := c / (2 * (Fintype.card ι : ℝ))
  have hk : 0 < k := by positivity
  have hamgm : 2 * δ * Y * S ≤ k * S ^ 2 + (δ * Y) ^ 2 / k := by
    have h0 : 0 ≤ (k * S - δ * Y) ^ 2 / k := div_nonneg (sq_nonneg _) hk.le
    have e : (k * S - δ * Y) ^ 2 / k = k * S ^ 2 + (δ * Y) ^ 2 / k - 2 * δ * Y * S := by
      field_simp; ring
    linarith
  have hk1 : k * S ^ 2 ≤ c / 2 * J := by
    have : k * S ^ 2 ≤ k * ((Fintype.card ι : ℝ) * J) := mul_le_mul_of_nonneg_left hCS hk.le
    refine this.trans (le_of_eq ?_)
    simp only [k]; field_simp
  have hk2 : (δ * Y) ^ 2 / k ≤ ce / 2 * (t ^ 2 * w e) := by
    rw [mul_pow, hY2, div_le_iff₀ hk]
    have hT : 0 ≤ t ^ 2 * w e := mul_nonneg (sq_nonneg _) (hw e)
    have : δ ^ 2 * (t ^ 2 * w e) ≤ ce / 2 * (t ^ 2 * w e) * k := by
      have e : ce / 2 * (t ^ 2 * w e) * k = (c * ce / 4) / (Fintype.card ι : ℝ) * (t ^ 2 * w e) := by
        simp only [k]; field_simp; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hT
      rw [le_div_iff₀ (by linarith)]; exact hsmall
    exact this
  -- conclusion
  have hq := hjet u hue
  have hee' : ce * (t ^ 2 * w e) ≤ t ^ 2 * I e e := by
    have := mul_le_mul_of_nonneg_left hee (sq_nonneg t)
    linarith
  have hcr' := neg_abs_le (t * ∑ a, u a * (I a e + I e a))
  rw [hexp, hwv]
  have hm1 : min c ce / 2 * J ≤ c / 2 * J := mul_le_mul_of_nonneg_right (by
    have := min_le_left c ce; linarith) hJ0
  have hm2 : min c ce / 2 * (t ^ 2 * w e) ≤ ce / 2 * (t ^ 2 * w e) := mul_le_mul_of_nonneg_right (by
    have := min_le_right c ce; linarith) (mul_nonneg (sq_nonneg _) (hw e))
  nlinarith

end MLEJets.NlBeta
