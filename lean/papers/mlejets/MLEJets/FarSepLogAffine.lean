import MLEJets.FarLatticePaper
import MLEJets.FarBandMonotone

/-!
# (FR3) of `cor:far` for log-affine symbols: `lem:far-lattice` + `eq:far-bandK`

Paper: `supp/tool_far.tex`, (FR3) in the proof of `cor:far` (`lem:far-lattice` with the band condition
`eq:far-bandK`). General: the log-ratio `x(ω) = α - β log(a + |ω|²)` (the affine-link / Matérn families: `x =
log(f_θ/f₀)` with `β` the difference of smoothness exponents and `α` that of the log-scales), any half-space `H`, any
lattice step `s` and band `K/2 ≤ |ω| ≤ K` with `0 ≤ a ≤ 4K²/9`:

`∑_{m ∈ 𝒦} min{x(sm)², 1} ≥ c'·2#𝒦·(c_v min{(β log(3/2)/2)², 1} - C'(s/K)(1 + 8|β|))`, `𝒦 = bandIdx d s K H`.

* `norm_ge_of_mem_cthickening`: `|ω| ≥ K/2 - δ` on the `δ`-thickening of the band.
* `hasFDerivAt_log_affine`, `norm_fderiv_log_affine_le`: `x' = -β(a+|ω|²)⁻¹·2⟨ω,·⟩`, `|x'| ≤ 2|β|/|ω|`.
* `band_log_affine_lower`: `K^{-d}∫_{K/2≤|ω|≤K} min{x², 1} ≥ c_v min{(β log(3/2)/2)², 1}`
  (`band_min_sq_lower_monotone` with the sub-annuli `[K/2, 2K/3]`, `[19K/20, K]`).
* **`log_affine_sep`**: the separation bound above (with the counting bounds of `far_lattice_paper`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_ge_of_mem_cthickening {δ r₁ r₂ : ℝ} (hδ : 0 ≤ δ) {ω : E}
    (hω : ω ∈ cthickening δ (closedAnnulus r₁ r₂ : Set E)) : r₁ - δ ≤ ‖ω‖ := by
  rcases (closedAnnulus r₁ r₂ : Set E).eq_empty_or_nonempty with he | hne
  · rw [he, cthickening_empty] at hω; exact absurd hω (Set.notMem_empty _)
  have h1 : r₁ - ‖ω‖ ≤ infDist ω (closedAnnulus r₁ r₂ : Set E) := (le_infDist hne).2 fun y hy => by
    have := norm_sub_norm_le y ω
    rw [dist_eq_norm, norm_sub_rev]
    linarith [hy.1]
  have h2 : infDist ω (closedAnnulus r₁ r₂ : Set E) ≤ δ := by
    rw [infDist]
    exact ENNReal.toReal_le_of_le_ofReal hδ (mem_cthickening_iff.1 hω)
  linarith

/-- The derivative of `x(ω) = α - β log(a + |ω|²)`. -/
lemma hasFDerivAt_log_affine (α β a : ℝ) {ω : E} (hP : a + ‖ω‖ ^ 2 ≠ 0) :
    HasFDerivAt (fun ξ : E => α - β * Real.log (a + ‖ξ‖ ^ 2))
      ((-β) • ((a + ‖ω‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ ω))) ω := by
  have hd := (((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add a).log hP).const_mul (-β)
  have := hd.const_add α
  convert this using 1
  · funext ξ; ring
  · ext v; simp [smul_eq_mul]

lemma norm_fderiv_log_affine_le (β : ℝ) {a : ℝ} (ha : 0 ≤ a) {ω : E} (hω : 0 < ‖ω‖) :
    ‖(-β) • ((a + ‖ω‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ ω))‖ ≤ 2 * |β| / ‖ω‖ := by
  have hP : 0 < a + ‖ω‖ ^ 2 := by positivity
  rw [norm_smul, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hP), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [le_div_iff₀ hω]
  have hb := abs_nonneg β
  have h1 : (a + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖) * ‖ω‖ ≤ 2 := by
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hP]; nlinarith
  calc |β| * ((a + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖)) * ‖ω‖ = |β| * ((a + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖) * ‖ω‖) := by ring
    _ ≤ |β| * 2 := mul_le_mul_of_nonneg_left h1 hb
    _ = 2 * |β| := by ring

/-- The constant of the band volume: `c_v = min((2/3)^d - (1/2)^d, 1 - (19/20)^d)·|B₁|`. -/
def bandCv (n : ℕ) : ℝ :=
  min ((2 / 3 : ℝ) ^ n - (1 / 2) ^ n) (1 - (19 / 20 : ℝ) ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

lemma bandCv_pos (hd : 0 < d) : 0 < bandCv d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hV : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  refine mul_pos (lt_min ?_ ?_) hV
  · have := pow_lt_pow_left₀ (by norm_num : (1 / 2 : ℝ) < 2 / 3) (by norm_num) hd.ne'
    linarith
  · have := pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num) hd.ne'
    linarith

/-- **`eq:far-bandK` for log-affine symbols**: `K^{-d}∫_{K/2≤|ω|≤K} min{x², 1} ≥ c_v min{(β log(3/2)/2)², 1}`. -/
theorem band_log_affine_lower (hd : 0 < d) {K : ℝ} (hK : 0 < K) (α β : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (haK : a ≤ 4 * K ^ 2 / 9) :
    bandCv d * min ((β * Real.log (3 / 2) / 2) ^ 2) 1 ≤
      (∫ ω in (closedAnnulus (K / 2) K : Set E), min ((α - β * Real.log (a + ‖ω‖ ^ 2)) ^ 2) 1) / K ^ d := by
  have hKd : 0 < K ^ d := pow_pos hK d
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hmeas : Measurable fun ω : E => α - β * Real.log (a + ‖ω‖ ^ 2) := by fun_prop
  have hψ : MonotoneOn (fun r : ℝ => Real.log (a + r ^ 2)) (Icc (K / 2) K) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := by linarith [hx.1]
    exact Real.log_le_log (by nlinarith [hx.1]) (by nlinarith)
  have hgap : Real.log (3 / 2) ≤ Real.log (a + (19 * K / 20) ^ 2) - Real.log (a + (2 * K / 3) ^ 2) :=
    log_add_sq_gap ha (by nlinarith) (by nlinarith) (by positivity)
  have hB := band_min_sq_lower_monotone (volume : Measure E) hmeas (α := α) (β := -β)
    (ψ := fun r : ℝ => Real.log (a + r ^ 2)) (r₀ := K / 2) (r₁ := 2 * K / 3) (r₂ := 19 * K / 20) (r₃ := K)
    (fun ω _ => by ring) hψ (by linarith) (by linarith) (by linarith) hgap (Real.log_nonneg (by norm_num))
  have hfr : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hv1 := volume_real_closedAnnulus (volume : Measure E) (r₁ := K / 2) (r₂ := 2 * K / 3) (by positivity)
    (by linarith)
  have hv2 := volume_real_closedAnnulus (volume : Measure E) (r₁ := 19 * K / 20) (r₂ := K) (by positivity)
    (by linarith)
  rw [hfr] at hv1 hv2
  have hmin : bandCv d * K ^ d ≤ min (volume.real (closedAnnulus (K / 2) (2 * K / 3) : Set E))
      (volume.real (closedAnnulus (19 * K / 20) K : Set E)) := by
    rw [hv1, hv2, bandCv]
    set V := volume.real (ball (0 : E) 1)
    have hV : 0 ≤ V := measureReal_nonneg
    refine le_min ?_ ?_
    · have : min ((2 / 3 : ℝ) ^ d - (1 / 2) ^ d) (1 - (19 / 20 : ℝ) ^ d) ≤ (2 / 3 : ℝ) ^ d - (1 / 2) ^ d :=
        min_le_left _ _
      have e : ((2 * K / 3) ^ d - (K / 2) ^ d) * V = ((2 / 3 : ℝ) ^ d - (1 / 2) ^ d) * V * K ^ d := by
        rw [show 2 * K / 3 = (2 / 3) * K by ring, show K / 2 = (1 / 2) * K by ring, mul_pow, mul_pow]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hV) hKd.le
    · have : min ((2 / 3 : ℝ) ^ d - (1 / 2) ^ d) (1 - (19 / 20 : ℝ) ^ d) ≤ 1 - (19 / 20 : ℝ) ^ d :=
        min_le_right _ _
      have e : (K ^ d - (19 * K / 20) ^ d) * V = (1 - (19 / 20 : ℝ) ^ d) * V * K ^ d := by
        rw [show 19 * K / 20 = (19 / 20) * K by ring, mul_pow]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hV) hKd.le
  rw [le_div_iff₀ hKd]
  have hc0 : 0 ≤ min ((-β * Real.log (3 / 2) / 2) ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
  have hsq : (-β * Real.log (3 / 2) / 2) ^ 2 = (β * Real.log (3 / 2) / 2) ^ 2 := by ring
  rw [hsq] at hB hc0
  calc bandCv d * min ((β * Real.log (3 / 2) / 2) ^ 2) 1 * K ^ d
      = min ((β * Real.log (3 / 2) / 2) ^ 2) 1 * (bandCv d * K ^ d) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmin hc0).trans hB

/-- **(FR3) for log-affine symbols** (`lem:far-lattice` + `eq:far-bandK`): constants `C₀, c, C, c', C'` of
`far_lattice_paper`; for every half-space `H`, `K ≥ 1`, `0 < s ≤ K/C₀` with `√d s ≤ K/4`, and `0 ≤ a ≤ 4K²/9`,
`x(ω) = α - β log(a+|ω|²)`:
`c'·2#𝒦·(c_v min{(β log(3/2)/2)², 1} - C'(s/K + (8|β|/K)s)) ≤ ∑_{m∈𝒦} min{x(sm)², 1}`. -/
theorem log_affine_sep (hd : 0 < d) :
    ∃ C₀ c C c' C' : ℝ, 0 < C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < c' ∧ 0 ≤ C' ∧
      ∀ (H : Set E) (u : E), HalfSpaceLike H u →
      ∀ (K s : ℝ), 1 ≤ K → 0 < s → s ≤ K / C₀ → √d * s ≤ K / 4 →
      c * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K H).card : ℝ) ∧
      2 * ((bandIdx d s K H).card : ℝ) ≤ C * K ^ d / s ^ d ∧
      ∀ (α β a : ℝ), 0 ≤ a → a ≤ 4 * K ^ 2 / 9 →
        c' * (2 * ((bandIdx d s K H).card : ℝ)) *
            (bandCv d * min ((β * Real.log (3 / 2) / 2) ^ 2) 1 - C' * (s / K + 8 * |β| / K * s)) ≤
          ∑ m ∈ bandIdx d s K H, min ((α - β * Real.log (a + ‖lcPt d s m‖ ^ 2)) ^ 2) 1 := by
  obtain ⟨C₀, c, C, c', C', hC₀, hc, hC, hc', hC', HL⟩ := far_lattice_paper (d := d) hd
  refine ⟨C₀, c, C, c', C', hC₀, hc, hC, hc', hC', fun H u hH K s hK hs hsK hsd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := HL H u hH K s hK hs hsK
  refine ⟨h1, h2, fun α β a ha haK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hsd0 : 0 ≤ √(d : ℝ) * s := by positivity
  have hderiv : ∀ ω ∈ cthickening (√d * s) (closedAnnulus (K / 2) K : Set E),
      HasFDerivAt (fun ξ : E => α - β * Real.log (a + ‖ξ‖ ^ 2))
        ((-β) • ((a + ‖ω‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ ω))) ω ∧
      ‖(-β) • ((a + ‖ω‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ ω))‖ ≤ 8 * |β| / K := by
    intro ω hω
    have hn := norm_ge_of_mem_cthickening hsd0 hω
    have hn4 : K / 4 ≤ ‖ω‖ := by linarith
    have hn0 : 0 < ‖ω‖ := by linarith
    refine ⟨hasFDerivAt_log_affine α β a (by positivity), (norm_fderiv_log_affine_le β ha hn0).trans ?_⟩
    rw [div_le_div_iff₀ hn0 hK0]
    have hb := abs_nonneg β
    nlinarith
  have hev : ∀ ω : E, (fun ξ : E => α - β * Real.log (a + ‖ξ‖ ^ 2)) (-ω) =
      (fun ξ : E => α - β * Real.log (a + ‖ξ‖ ^ 2)) ω := fun ω => by simp only [norm_neg]
  have hmain := h3 (8 * |β| / K) (fun ξ : E => α - β * Real.log (a + ‖ξ‖ ^ 2))
    (fun ω => (-β) • ((a + ‖ω‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ ω))) (by positivity) hev hderiv
  have hband := band_log_affine_lower hd hK0 α β ha haK
  have hm0 : 0 ≤ c' * (2 * ((bandIdx d s K H).card : ℝ)) := by positivity
  refine le_trans ?_ hmain
  refine mul_le_mul_of_nonneg_left ?_ hm0
  linarith

end GaussianLean
