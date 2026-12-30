import MLEJets.Bridge.P1CorVerifyPeriodicHloPrep

/-!
# `cor:verify`(b), periodic designs, part 43: the alias layer with a general separation constant

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*: the frequencies `k` range over the shrunken
Voronoi cell `C^δ_{h,Λ}`, not only over the ball `|k| ≤ c₀/h` of `TaperAlias`. All that the alias layer uses about
`k` is the separation `|(ω-k)_q| ≥ c` for `q ≠ 0`; here it is a hypothesis with an arbitrary constant `c > 0`
(the ball case is `c = c₀/h`, `norm_als_sub_ge`; the shrunken cell `k ∈ (1−δ)C_{h,Λ}` gives
`c = δπ/(h‖Bᵀ‖_F^{1/2})`, `norm_als_sub_smul_ge'`).

* `mem_cell_iff_inner`: `ω ∈ C_{h,Λ}` ⇔ `−|λ_q|² ≤ 2⟨ω,λ_q⟩` for all `q`;
* **`mem_cell_of_smul_add`**: `k' ∈ C`, `0 ≤ c < 1`, `|ω − ck'| ≤ (1−c)π/(h‖Bᵀ‖_F^{1/2})` ⇒ `ω ∈ C` (balls around points
  of the shrunken cell stay in the cell; replaces `ball_subset_cell'`);
* **`tail_als_le_sep`**, **`hasSum_sub_zero_le_sep`**, **`taper_fibre_approx_sep`**, **`taperCoef_sub_main_le_sep`**:
  `tail_als_le`, `hasSum_sub_zero_le`, `taper_fibre_approx`, `taperCoef_sub_main_le` with the separation constant
  `c` in place of `c₀/h` (no cell membership needed);
* `sep_of_smul_cell`: the separation hypothesis for `ω ∈ C`, `k = ck'`, `k' ∈ C`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma mem_cell_iff_inner {h : ℝ} {ω : Fin d → ℝ} :
    ω ∈ P.cell h ↔ ∀ q, -‖P.dualE h q‖ ^ 2 ≤ 2 * ⟪(WithLp.toLp 2 ω : E), P.dualE h q⟫ := by
  refine ⟨fun hω q => P.cell_two_inner_ge hω q, fun H q => ?_⟩
  have h1 := H q
  have : ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ ‖(WithLp.toLp 2 ω : E) + P.dualE h q‖ ^ 2 := by
    rw [norm_add_sq_real]; linarith
  rw [← P.toLp_als, norm_toLp_sq, norm_toLp_sq] at this
  exact this

/-- **Balls around the shrunken cell stay in the cell**: `k' ∈ C_{h,Λ}`, `0 ≤ c < 1` and
`|ω − ck'| ≤ (1−c)π/(h‖Bᵀ‖_F^{1/2})` give `ω ∈ C_{h,Λ}`. -/
theorem mem_cell_of_smul_add {h c : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c) (hc1 : c < 1) {k' ω : Fin d → ℝ}
    (hk : k' ∈ P.cell h)
    (hω : ‖(WithLp.toLp 2 (ω - c • k') : E)‖ ≤ (1 - c) * (π / (h * √(frob P.Bᵀ)))) : ω ∈ P.cell h := by
  have h1c : 0 < 1 - c := by linarith
  set z : Fin d → ℝ := (1 - c)⁻¹ • (ω - c • k')
  have hz : z ∈ P.cell h := by
    refine P.ball_subset_cell hh ?_
    have hF := frob_pos P.Bᵀ
    have hn : ‖(WithLp.toLp 2 z : E)‖ ≤ π / (h * √(frob P.Bᵀ)) := by
      simp only [z, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1c]
      rw [inv_mul_le_iff₀ h1c]; exact hω
    rw [← norm_toLp_sq]
    calc ‖(WithLp.toLp 2 z : E)‖ ^ 2 ≤ (π / (h * √(frob P.Bᵀ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = (π / h) ^ 2 / frob P.Bᵀ := by rw [div_pow, mul_pow, Real.sq_sqrt hF.le]; field_simp
  have hωz : ω = c • k' + (1 - c) • z := by
    simp only [z, smul_smul, mul_inv_cancel₀ h1c.ne', one_smul]; abel
  rw [P.mem_cell_iff_inner] at hz hk ⊢
  intro q
  have e : ⟪(WithLp.toLp 2 ω : E), P.dualE h q⟫ =
      c * ⟪(WithLp.toLp 2 k' : E), P.dualE h q⟫ + (1 - c) * ⟪(WithLp.toLp 2 z : E), P.dualE h q⟫ := by
    rw [hωz, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
  rw [e]
  nlinarith [hz q, hk q]

/-- The separation hypothesis on the shrunken cell. -/
lemma sep_of_smul_cell {h c : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {ω k' : Fin d → ℝ}
    (hω : ω ∈ P.cell h) (hk : k' ∈ P.cell h) :
    ∀ q, q ≠ 0 → (1 - c) * π / (h * √(frob P.Bᵀ)) ≤ ‖(WithLp.toLp 2 (P.als h (ω - c • k') q) : E)‖ :=
  fun _ hq => P.norm_als_sub_smul_ge' hh hc1 hc0 hω hk hq

/-- **`tail_als_le` with a general separation `c`**: if `|(ω-k)_q| ≥ c > 0` for `q ≠ 0`, then
`Σ_{q≠0}b_q ≤ C c^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
theorem tail_als_le_sep {h r N C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N) (hC : 0 ≤ C)
    {ω k : Fin d → ℝ} {c₀ : ℝ} (hc0 : 0 < c₀)
    (hsep : ∀ q, q ≠ 0 → c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖)
    (b : (Fin d → ℤ) → ℝ) (hb0 : ∀ q, 0 ≤ b q)
    (hb : ∀ q, q ≠ 0 → b q ≤ C * (1 + ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) ^ (-N)) :
    Summable (fun q => if q = 0 then 0 else b q) ∧
    ∑' q, (if q = 0 then 0 else b q) ≤
      C * c₀ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  set y : E := WithLp.toLp 2 (ω - k)
  set z : (Fin d → ℤ) → ℝ := fun q => (1 + ‖y + P.dualE h q‖) ^ (-r)
  have hz0 : ∀ q, 0 ≤ z q := fun q => by positivity
  have hK0 : 0 ≤ √(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d :=
    mul_nonneg (by positivity) (GaussianLean.foldOneConst_nonneg zero_le_one)
  obtain ⟨hzs, hzt⟩ := summable_tsum_le_of_ennreal hz0 hK0 (P.tsum_dualE_rpow_le hh hh1 hr y)
  have hy : ∀ q, (WithLp.toLp 2 (P.als h (ω - k) q) : E) = y + P.dualE h q := fun q => P.toLp_als h _ q
  have hterm : ∀ q, (if q = 0 then 0 else b q) ≤ C * c₀ ^ (-(N - r)) * z q := by
    intro q
    by_cases hq : q = 0
    · rw [ite_eq_left hq]; have := hz0 q; positivity
    rw [ite_eq_right hq]
    refine (hb q hq).trans ?_
    have hfar := hsep q hq
    rw [hy] at hfar ⊢
    set t := 1 + ‖y + P.dualE h q‖
    have ht : c₀ ≤ t := by simp only [t]; linarith
    have ht0 : 0 < t := hc0.trans_le ht
    have e : t ^ (-N) = t ^ (-(N - r)) * t ^ (-r) := by
      rw [← Real.rpow_add ht0]; ring_nf
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (hz0 q)
    exact Real.rpow_le_rpow_of_nonpos hc0 ht (by linarith)
  have hsum : Summable (fun q => if q = 0 then 0 else b q) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> simp [hb0]) hterm (hzs.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' q, (if q = 0 then 0 else b q) ≤ ∑' q, C * c₀ ^ (-(N - r)) * z q :=
        hsum.tsum_le_tsum hterm (hzs.mul_left _)
    _ = C * c₀ ^ (-(N - r)) * ∑' q, z q := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hzt (by positivity)

/-- **`hasSum_sub_zero_le` with a general separation `c`**. -/
theorem hasSum_sub_zero_le_sep {h r N C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    (hC : 0 ≤ C) {ω k : Fin d → ℝ} {c₀ : ℝ} (hc0 : 0 < c₀)
    (hsep : ∀ q, q ≠ 0 → c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖)
    {g : (Fin d → ℤ) → ℂ} {S : ℂ} (hS : HasSum g S)
    (hg : ∀ q, q ≠ 0 → ‖g q‖ ≤ C * (1 + ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) ^ (-N)) :
    ‖S - g 0‖ ≤ C * c₀ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  classical
  have h1 : HasSum (fun q => g q - if q = 0 then g 0 else 0) (S - g 0) :=
    hS.sub (hasSum_ite_eq 0 (g 0))
  have e : (fun q => g q - if q = 0 then g 0 else 0) = fun q => if q = 0 then 0 else g q := by
    funext q; by_cases hq : q = 0 <;> simp [hq]
  rw [e] at h1
  obtain ⟨hs, ht⟩ := P.tail_als_le_sep hh hh1 hr hrN hC hc0 hsep (fun q => ‖g q‖) (fun q => norm_nonneg _) hg
  have hn : (fun q => ‖if q = 0 then (0 : ℂ) else g q‖) = fun q => if q = 0 then 0 else ‖g q‖ := by
    funext q; by_cases hq : q = 0 <;> simp [hq]
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (by rw [hn]; exact hs)).trans ?_
  rw [hn]; exact ht

/-- **`taper_fibre_approx` with a general separation `c`**. -/
theorem taper_fibre_approx_sep {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    (r₀ : Fin p) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N) (hg : Decay χ N)
    (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    {ω k : Fin d → ℝ} {c₀ : ℝ} (hc0 : 0 < c₀)
    (hsep : ∀ q, q ≠ 0 → c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) :
    ‖((h ^ d * |P.B.det| : ℝ) : ℂ) * (∑' l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
        Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E),
          WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) * Complex.I))) -
      Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) * Complex.I)) *
        angFT χ (-WithLp.toLp 2 (ω - k))‖ ≤
      Cχ * c₀ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  have hS := P.hasSum_poisson_sublattice hh r₀ hc hN hg ⟨Cχ, hCχ, hF⟩ (ω - k)
  have h0 := P.hasSum_sub_zero_le_sep hh hh1 hr hrN hCχ hc0 hsep hS ?_
  · simpa only [P.als_zero] using h0
  intro q _
  rw [norm_mul]
  have hu : ‖Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E),
      -WithLp.toLp 2 (P.als h (ω - k) q)⟫ : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul]
  refine (hF _).trans_eq ?_
  rw [norm_neg]

/-- **`taperCoef_sub_main_le` with a general separation `c`**. -/
theorem taperCoef_sub_main_le_sep {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    (r₀ : Fin p) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N) (hg : Decay χ N)
    (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    {ω k : Fin d → ℝ} {c₀ : ℝ} (hc0 : 0 < c₀)
    (hsep : ∀ q, q ≠ 0 → c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) :
    ‖P.taperCoef h χ r₀ k ω - P.taperMain h χ r₀ k ω‖ ≤
      (h ^ d * |P.B.det|)⁻¹ * (Cχ * c₀ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) := by
  have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have hAc : ((h ^ d * |P.B.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
  have h0 := P.taper_fibre_approx_sep hh hh1 hr hrN r₀ hc hN hg hCχ hF hc0 hsep
  have e : P.taperCoef h χ r₀ k ω - P.taperMain h χ r₀ k ω = ((h ^ d * |P.B.det| : ℝ) : ℂ)⁻¹ *
      (((h ^ d * |P.B.det| : ℝ) : ℂ) * P.taperCoef h χ r₀ k ω -
        Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) * Complex.I)) *
          angFT χ (-WithLp.toLp 2 (ω - k))) := by
    unfold taperMain; field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  exact mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hA.le)

end MLEJets.Periodic.PerPattern
