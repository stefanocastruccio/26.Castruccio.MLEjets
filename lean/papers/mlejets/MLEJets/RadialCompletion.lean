import MLEJets.Bridge.P1CorVerifyADirLower

/-!
# Radial completion of a directional boundary score

Paper: main text, Corollary `cor:verify`(a) with several boundary coordinates; the sharp per-direction upper bound
`wᵀIₙw ≤ (κ_D wᵀ𝒜w + ε)log n` (`gd-cor:rates`(c) with the angular average `∫_S σ_w²` instead of `sup σ_w²`).

Route: for a score `g` with `|g| ≤ C_e w_{d/2}`, `‖∇g‖ ≤ C_g w_{d/2+1}` and `|ω|^{d/2}g(ω) − σ(ω̂) → 0`, and a constant
`M ≥ C_e² + 1, sup σ²`, the radial completion `r = √(M(1+|ω|²)^{-d/2} − g²)` is again a directional boundary score
(`C¹`, bounded, `‖∇r‖ ≤ Cw_{d/2+1}`, `|ω|^{d/2}r − √(M − σ²)(ω̂) → 0`), so the lower chain applies to `r`, while
`g² + r² = M(1+|ω|²)^{-d/2}` is radial with the known upper rate.

General (namespace `Part1Lower`):
* `onePlus_sq_rpow_bounds`: `(1+t)^{-2a} ≤ (1+t²)^{-a} ≤ 2^a(1+t)^{-2a}`;
* `radW`, `radC`: the radial weight `(1+|ω|²)^{-d/2}` and the completion `√(M radW − g²)`;
* `abs_sqrt_sub_sqrt_le`: `|√a − √b| ≤ √|a − b|`;
* `tendsto_radW_scale`: `|ω|^d (1+|ω|²)^{-d/2} → 1`;
* `dir_lim_comb'`: the directional expansion passes to `s_w = ∑w_js_j` (every `η`);
* `radC_sq`, `radC_lower`, `radC_bdd`, `radC_diff_grad`, `radC_lim`;
* **`radC_boundaryI`**: `r` satisfies `BoundaryScoreAssI d 1 0` with `A|S^{d-1}| = M|S^{d-1}| − ∫_Sσ²`;
* `boundaryScoreAssI_single`: a single directional score satisfies `BoundaryScoreAssI d 1 0` with `A|S| = ∫_Sσ²`;
* `integral_sphere_sq_le`, `radW_meas`, `radW_even`, `radW_le_norm_rpow`, `wP_mul`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 Metric
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `(1+t)^{-2a} ≤ (1+t²)^{-a} ≤ 2^a(1+t)^{-2a}` for `t, a ≥ 0`. -/
lemma onePlus_sq_rpow_bounds {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (1 + t) ^ (-(2 * a)) ≤ (1 + t ^ 2) ^ (-a) ∧ (1 + t ^ 2) ^ (-a) ≤ 2 ^ a * (1 + t) ^ (-(2 * a)) := by
  have e : (1 + t) ^ (-(2 * a)) = ((1 + t) ^ 2) ^ (-a) := by
    rw [show -(2 * a) = (2 : ℝ) * (-a) by ring, Real.rpow_mul (by linarith), Real.rpow_two]
  rw [e]
  constructor
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  · have h2 : ((1 + t) ^ 2 / 2) ^ (-a) = 2 ^ a * ((1 + t) ^ 2) ^ (-a) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        mul_comm]
    rw [← h2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (t - 1)]) (by linarith)

lemma wP_mul (a b : ℝ) (ω : E) : wP a ω * wP b ω = wP (a + b) ω := by
  unfold wP
  rw [← Real.rpow_add (by positivity)]; congr 1; ring

lemma wP_pos (a : ℝ) (ω : E) : 0 < wP a ω := by unfold wP; positivity

/-- The radial weight `(1+|ω|²)^{-d/2}`. -/
def radW (d : ℕ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2))

/-- The radial completion `√(M(1+|ω|²)^{-d/2} − g²)`. -/
def radC (d : ℕ) (M : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(M * radW d ω - g ω ^ 2)

lemma radW_pos (ω : E) : 0 < radW d ω := by unfold radW; positivity

lemma radW_le_one (ω : E) : radW d ω ≤ 1 := by
  unfold radW
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ω‖]) (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)

/-- `w_{d/2}² ≤ radW`. -/
lemma wP_sq_le_radW (ω : E) : wP ((d : ℝ) / 2) ω ^ 2 ≤ radW d ω := by
  have h := (onePlus_sq_rpow_bounds (norm_nonneg ω) (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)).1
  unfold radW
  refine le_trans (le_of_eq ?_) h
  unfold wP
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring

/-- `radW ≤ |ω|^{-d}` for `ω ≠ 0`. -/
lemma radW_le_norm_rpow (ω : E) (hω : 0 < ‖ω‖) : radW d ω ≤ ‖ω‖ ^ (-(d : ℝ)) := by
  unfold radW
  have h : (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2)) ≤ (‖ω‖ ^ 2) ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  refine h.trans (le_of_eq ?_)
  rw [← Real.rpow_two, ← Real.rpow_mul hω.le]; congr 1; ring

/-- `|√a − √b| ≤ √|a − b|`. -/
lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |√a - √b| ≤ √|a - b| := by
  apply Real.abs_le_sqrt
  have e : a - b = (√a - √b) * (√a + √b) := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    nlinarith
  have hs : 0 ≤ √a + √b := by positivity
  have hle : |√a - √b| ≤ √a + √b := by
    rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  rw [e, abs_mul, abs_of_nonneg hs, ← sq_abs]
  nlinarith [abs_nonneg (√a - √b)]

/-- `|ω|^d(1+|ω|²)^{-d/2} → 1`. -/
lemma tendsto_radW_scale (d : ℕ) :
    Tendsto (fun t : ℝ => (t ^ ((d : ℝ) / 2)) ^ 2 * (1 + t ^ 2) ^ (-((d : ℝ) / 2))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h1 : Tendsto (fun t : ℝ => 1 - (1 + t ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h0)
  have h2 := h1.rpow_const (p := (d : ℝ) / 2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [show 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) by field_simp; ring,
    Real.div_rpow (by positivity) hp.le, Real.rpow_neg hp.le, sq (t ^ _), ← Real.mul_rpow ht.le ht.le, sq t,
    div_eq_mul_inv]

/-- The directional expansion passes to linear combinations (every `η`). -/
lemma dir_lim_comb' {q : ℕ} {s σ : Fin q → E → ℝ}
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω| ≤ η)
    (w : Fin q → ℝ) :
    ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * (∑ j, w j * s j ω) - dirN (fun x => ∑ j, w j * σ j x) ω| ≤ η := by
  intro η hη
  have hS : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨R, hR⟩ := hlim (η / (1 + ∑ j, |w j|)) (by positivity)
  refine ⟨R, fun ω hω => ?_⟩
  have e : ‖ω‖ ^ ((d : ℝ) / 2) * (∑ j, w j * s j ω) - dirN (fun x => ∑ j, w j * σ j x) ω =
      ∑ j, w j * (‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω) := by
    simp only [dirN, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc |∑ j, w j * (‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω)|
      ≤ ∑ j, |w j| * (η / (1 + ∑ j, |w j|)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR j ω hω) (abs_nonneg _)
    _ = η * ((∑ j, |w j|) / (1 + ∑ j, |w j|)) := by rw [← Finset.sum_mul]; ring
    _ ≤ η * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        rw [div_le_one (by positivity)]; linarith
    _ = η := mul_one η

/-- The argument of the square root is at least `w_{d/2}²` when `|g| ≤ C_e w_{d/2}`, `M ≥ C_e² + 1`. -/
lemma radC_arg_lower {g : E → ℝ} {Ce M : ℝ} (hCe : 0 ≤ Ce) (henv : ∀ ω, |g ω| ≤ Ce * wP ((d : ℝ) / 2) ω) (hM : Ce ^ 2 + 1 ≤ M)
    (ω : E) : wP ((d : ℝ) / 2) ω ^ 2 ≤ M * radW d ω - g ω ^ 2 := by
  have h1 := wP_sq_le_radW (d := d) ω
  have hw := wP_pos ((d : ℝ) / 2) ω
  have hg : g ω ^ 2 ≤ Ce ^ 2 * wP ((d : ℝ) / 2) ω ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (henv ω) 2
  have hr := radW_pos (d := d) ω
  nlinarith

lemma radC_sq {g : E → ℝ} {Ce M : ℝ} (hCe : 0 ≤ Ce) (henv : ∀ ω, |g ω| ≤ Ce * wP ((d : ℝ) / 2) ω) (hM : Ce ^ 2 + 1 ≤ M) (ω : E) :
    radC d M g ω ^ 2 = M * radW d ω - g ω ^ 2 :=
  Real.sq_sqrt ((sq_nonneg _).trans (radC_arg_lower hCe henv hM ω))

lemma radC_lower {g : E → ℝ} {Ce M : ℝ} (hCe : 0 ≤ Ce) (henv : ∀ ω, |g ω| ≤ Ce * wP ((d : ℝ) / 2) ω) (hM : Ce ^ 2 + 1 ≤ M) (ω : E) :
    wP ((d : ℝ) / 2) ω ≤ radC d M g ω := by
  unfold radC
  exact Real.le_sqrt_of_sq_le (radC_arg_lower hCe henv hM ω)

lemma radC_bdd {g : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (ω : E) : |radC d M g ω| ≤ √M := by
  unfold radC
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have := radW_le_one (d := d) ω
  have := radW_pos (d := d) ω
  nlinarith [sq_nonneg (g ω)]

/-- The derivative of `radW`: `‖∇radW‖ ≤ d2^{d/2+1}w_{d+1}`. -/
lemma radW_hasFDerivAt (ω : E) : ∃ L : E →L[ℝ] ℝ, HasFDerivAt (radW d) L ω ∧
    ‖L‖ ≤ d * 2 ^ ((d : ℝ) / 2 + 1) * wP ((d : ℝ) + 1) ω := by
  have hρ : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : E => 1 + ‖y‖ ^ 2)
      (2 • (innerSL ℝ ω).comp (ContinuousLinearMap.id ℝ E)) ω :=
    ((hasFDerivAt_id ω).norm_sq).const_add 1
  have h2 := h1.rpow_const (p := -((d : ℝ) / 2)) (Or.inl hρ.ne')
  refine ⟨_, h2, ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set c : ℝ := -((d : ℝ) / 2) * (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2) - 1) with hc
  have hcabs : |c| = (d : ℝ) / 2 * (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2 + 1)) := by
    rw [hc, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    congr 2; ring
  have hb := (onePlus_sq_rpow_bounds (norm_nonneg ω) (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2 + 1)).2
  have hwt : ‖ω‖ * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 2 + 1))) ≤ wP ((d : ℝ) + 1) ω := by
    unfold wP
    have e : (1 + ‖ω‖) ^ (-((d : ℝ) + 1)) = (1 + ‖ω‖) * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 2 + 1))) := by
      rw [← Real.rpow_one_add' (by positivity) (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h; linarith)]
      congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold wP; positivity) fun v => ?_
  have hv : (c • 2 • (innerSL ℝ ω).comp (ContinuousLinearMap.id ℝ E)) v = c * (2 * inner ℝ ω v) := by simp
  rw [hv, Real.norm_eq_abs, abs_mul c, hcabs, abs_mul, abs_two]
  have hi := abs_real_inner_le_norm ω v
  have hP : 0 ≤ (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2 + 1)) := by positivity
  have h3 : (d : ℝ) / 2 * (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2 + 1)) * (2 * |inner ℝ ω v|) ≤
      d * ((1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2 + 1)) * ‖ω‖) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hi (mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2) hP)
    nlinarith
  refine h3.trans ?_
  have h4 : (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2 + 1)) * ‖ω‖ ≤ 2 ^ ((d : ℝ) / 2 + 1) * wP ((d : ℝ) + 1) ω := by
    calc (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2 + 1)) * ‖ω‖
        ≤ 2 ^ ((d : ℝ) / 2 + 1) * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 2 + 1))) * ‖ω‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = 2 ^ ((d : ℝ) / 2 + 1) * (‖ω‖ * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 2 + 1)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwt (by positivity)
  have := mul_le_mul_of_nonneg_left h4 hd0
  have := mul_le_mul_of_nonneg_right this (norm_nonneg v)
  linarith

/-- **The completion is `C¹` with `‖∇r‖ ≤ Cw_{d/2+1}`.** -/
theorem radC_diff_grad {g : E → ℝ} {Ce Cg M : ℝ} (hCe : 0 ≤ Ce) (hdiff : Differentiable ℝ g)
    (henv : ∀ ω, |g ω| ≤ Ce * wP ((d : ℝ) / 2) ω) (hgrad : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Cg * wP ((d : ℝ) / 2 + 1) ω)
    (hM : Ce ^ 2 + 1 ≤ M) :
    Differentiable ℝ (radC d M g) ∧ ∀ ω, ‖fderiv ℝ (radC d M g) ω‖ ≤
      (M * d * 2 ^ ((d : ℝ) / 2 + 1) + 2 * Ce * Cg) / 2 * wP ((d : ℝ) / 2 + 1) ω := by
  have hCg : 0 ≤ Cg := by
    have h := (norm_nonneg _).trans (hgrad 0)
    exact nonneg_of_mul_nonneg_left h (wP_pos _ _)
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg Ce]
  have hfun : radC d M g = fun y => √(M * radW d y - g y * g y) := by
    funext y; simp only [radC, sq]
  have key : ∀ ω, ∃ L : E →L[ℝ] ℝ, HasFDerivAt (radC d M g) L ω ∧
      ‖L‖ ≤ (M * d * 2 ^ ((d : ℝ) / 2 + 1) + 2 * Ce * Cg) / 2 * wP ((d : ℝ) / 2 + 1) ω := by
    intro ω
    obtain ⟨LW, hW, hLW⟩ := radW_hasFDerivAt (d := d) ω
    have hg := (hdiff ω).hasFDerivAt
    have hh := (hW.const_mul M).sub (hg.mul hg)
    have hpos := radC_arg_lower hCe henv hM ω
    have hwp := wP_pos ((d : ℝ) / 2) ω
    have hne : M * radW d ω - g ω * g ω ≠ 0 := by
      rw [← sq]; exact (lt_of_lt_of_le (by positivity) hpos).ne'
    have hs : HasFDerivAt (radC d M g) ((1 / (2 * √(M * radW d ω - g ω * g ω))) •
        (M • LW - (g ω • fderiv ℝ g ω + g ω • fderiv ℝ g ω))) ω := by
      rw [hfun]; exact hh.sqrt hne
    refine ⟨_, hs, ?_⟩
    have hsq : wP ((d : ℝ) / 2) ω ≤ √(M * radW d ω - g ω * g ω) := by
      rw [← sq]; exact Real.le_sqrt_of_sq_le hpos
    have hsq0 : 0 < √(M * radW d ω - g ω * g ω) := lt_of_lt_of_le hwp hsq
    have hgω : |g ω| * ‖fderiv ℝ g ω‖ ≤ Ce * Cg * wP ((d : ℝ) + 1) ω := by
      have := mul_le_mul (henv ω) (hgrad ω) (norm_nonneg _) (by have := wP_pos ((d : ℝ) / 2) ω; positivity)
      rw [show (d : ℝ) + 1 = (d : ℝ) / 2 + ((d : ℝ) / 2 + 1) by ring, ← wP_mul]
      linarith
    have hnf : ‖M • LW - (g ω • fderiv ℝ g ω + g ω • fderiv ℝ g ω)‖ ≤
        (M * d * 2 ^ ((d : ℝ) / 2 + 1) + 2 * Ce * Cg) * wP ((d : ℝ) + 1) ω := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0, ← two_smul ℝ (g ω • fderiv ℝ g ω), norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      have := mul_le_mul_of_nonneg_left hLW hM0
      nlinarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e : wP ((d : ℝ) + 1) ω = wP ((d : ℝ) / 2) ω * wP ((d : ℝ) / 2 + 1) ω := by
      rw [wP_mul]; congr 1; ring
    rw [e] at hnf
    have hC1 : 0 ≤ M * d * 2 ^ ((d : ℝ) / 2 + 1) + 2 * Ce * Cg := by positivity
    have hw1 := wP_pos ((d : ℝ) / 2 + 1) ω
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    refine hnf.trans ?_
    have : (M * d * 2 ^ ((d : ℝ) / 2 + 1) + 2 * Ce * Cg) * wP ((d : ℝ) / 2 + 1) ω * wP ((d : ℝ) / 2) ω ≤
        (M * d * 2 ^ ((d : ℝ) / 2 + 1) + 2 * Ce * Cg) * wP ((d : ℝ) / 2 + 1) ω *
          √(M * radW d ω - g ω * g ω) := mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  refine ⟨fun ω => (key ω).choose_spec.1.differentiableAt, fun ω => ?_⟩
  obtain ⟨L, hL, hLb⟩ := key ω
  rw [hL.fderiv]; exact hLb

lemma sq_le_of_abs_le {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at this

/-- **The directional expansion of the completion**: `|ω|^{d/2}r(ω) − √(M − σ²)(ω̂) → 0` uniformly. -/
theorem radC_lim {g σ : E → ℝ} {Ce M B : ℝ} (hCe : 0 ≤ Ce) (henv : ∀ ω, |g ω| ≤ Ce * wP ((d : ℝ) / 2) ω)
    (hM : Ce ^ 2 + 1 ≤ M) (hσb : ∀ ω, |σ ω| ≤ B) (hMB : B ^ 2 ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * g ω - dirN σ ω| ≤ η) :
    ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * radC d M g ω - dirN (fun y => √(M - σ y ^ 2)) ω| ≤ η := by
  intro η hη
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg Ce]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hσb 0)
  set δ1 : ℝ := η ^ 2 / (2 * (M + 1)) with hδ1d
  set δ2 : ℝ := min 1 (η ^ 2 / (2 * (2 * B + 1))) with hδ2d
  have hδ1 : 0 < δ1 := by positivity
  have hδ2 : 0 < δ2 := lt_min one_pos (by positivity)
  obtain ⟨R1, hR1⟩ := eventually_atTop.1 ((tendsto_radW_scale d).eventually (Metric.closedBall_mem_nhds 1 hδ1))
  obtain ⟨R2, hR2⟩ := hlim δ2 hδ2
  refine ⟨max R1 R2, fun ω hω => ?_⟩
  have h1 := hR1 ‖ω‖ ((le_max_left _ _).trans hω)
  have h2 := hR2 ω ((le_max_right _ _).trans hω)
  rw [Real.dist_eq] at h1
  have hY : |dirN σ ω| ≤ B := hσb _
  have ha0 : 0 ≤ M * radW d ω - g ω ^ 2 := (sq_nonneg _).trans (radC_arg_lower hCe henv hM ω)
  have hT : 0 ≤ ‖ω‖ ^ ((d : ℝ) / 2) := by positivity
  have e1 : ‖ω‖ ^ ((d : ℝ) / 2) * radC d M g ω =
      √((‖ω‖ ^ ((d : ℝ) / 2)) ^ 2 * (M * radW d ω - g ω ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT]; rfl
  have e2 : dirN (fun y => √(M - σ y ^ 2)) ω = √(M - dirN σ ω ^ 2) := rfl
  rw [e1, e2]
  have hb0 : 0 ≤ M - dirN σ ω ^ 2 := by have := sq_le_of_abs_le hY; linarith
  refine (abs_sqrt_sub_sqrt_le (by positivity) hb0).trans ?_
  rw [show η = √(η ^ 2) from (Real.sqrt_sq hη.le).symm]
  refine Real.sqrt_le_sqrt ?_
  set X := ‖ω‖ ^ ((d : ℝ) / 2) * g ω
  set Y := dirN σ ω
  have e3 : (‖ω‖ ^ ((d : ℝ) / 2)) ^ 2 * (M * radW d ω - g ω ^ 2) - (M - Y ^ 2) =
      M * ((‖ω‖ ^ ((d : ℝ) / 2)) ^ 2 * (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2)) - 1) - (X ^ 2 - Y ^ 2) := by
    simp only [X, radW]; ring
  rw [e3]
  have hXY : |X ^ 2 - Y ^ 2| ≤ δ2 * (2 * B + 1) := by
    rw [show X ^ 2 - Y ^ 2 = (X - Y) * (X + Y) by ring, abs_mul]
    have hXY1 : |X + Y| ≤ 2 * B + 1 := by
      have h3 : |X + Y| ≤ |X - Y| + |2 * Y| := by
        have := abs_add_le (X - Y) (2 * Y); rwa [show X - Y + 2 * Y = X + Y by ring] at this
      rw [abs_mul, abs_two] at h3
      have : |X - Y| ≤ 1 := h2.trans (min_le_left _ _)
      linarith
    exact mul_le_mul h2 hXY1 (abs_nonneg _) hδ2.le
  have hδ2' : δ2 * (2 * B + 1) ≤ η ^ 2 / 2 := by
    have := min_le_right 1 (η ^ 2 / (2 * (2 * B + 1)))
    calc δ2 * (2 * B + 1) ≤ η ^ 2 / (2 * (2 * B + 1)) * (2 * B + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = η ^ 2 / 2 := by field_simp
  have hA : |M * ((‖ω‖ ^ ((d : ℝ) / 2)) ^ 2 * (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2)) - 1)| ≤ η ^ 2 / 2 := by
    rw [abs_mul, abs_of_nonneg hM0]
    refine (mul_le_mul_of_nonneg_left h1 hM0).trans ?_
    rw [hδ1d, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg η]
  have := abs_add_le (M * ((‖ω‖ ^ ((d : ℝ) / 2)) ^ 2 * (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 2)) - 1))
    (-(X ^ 2 - Y ^ 2))
  rw [abs_neg, ← sub_eq_add_neg] at this
  linarith

/-- **The radial completion is a directional boundary score** (`BoundaryScoreAssI`, one coordinate, `γ = d/2`), with
`A|S^{d-1}| = M|S^{d-1}| − ∫_S σ²`. -/
theorem radC_boundaryI (hd : 0 < d) {g σ : E → ℝ} {Ce Cg M B : ℝ} (hCe : 0 ≤ Ce) (hdiff : Differentiable ℝ g)
    (henv : ∀ ω, |g ω| ≤ Ce * wP ((d : ℝ) / 2) ω) (hgrad : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Cg * wP ((d : ℝ) / 2 + 1) ω)
    (hσm : Measurable σ) (hσb : ∀ ω, |σ ω| ≤ B)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * g ω - dirN σ ω| ≤ η)
    (hM : Ce ^ 2 + 1 ≤ M) (hMB : B ^ 2 ≤ M) :
    BoundaryScoreAssI d 1 0 (fun _ => radC d M g) (fun _ => (d : ℝ) / 2)
      ((M * Vd d - ∫ y : sphere (0 : E) 1, σ y ^ 2 ∂(volume : Measure E).toSphere) / Vd d) := by
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg Ce]
  obtain ⟨hdr, hgr⟩ := radC_diff_grad hCe hdiff henv hgrad hM
  set σr : E → ℝ := fun y => √(M - σ y ^ 2) with hσr
  have hσrm : Measurable σr := (measurable_const.sub (hσm.pow_const 2)).sqrt
  have hσsq : ∀ ω, σ ω ^ 2 ≤ M := fun ω => (sq_le_of_abs_le (hσb ω)).trans hMB
  have hσrb : ∀ ω, |σr ω| ≤ √M := fun ω => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (σ ω)])
  have H := boundaryScoreAssI_dir (q := 1) hd (s := fun _ => radC d M g) (σ := fun _ => σr) (fun _ => hdr)
    (fun _ ω => radC_bdd hM0 ω) (fun _ ω => hgr ω) (fun _ => hσrm) (fun _ ω => hσrb ω)
    (fun η hη => let ⟨R, hR⟩ := radC_lim hCe henv hM hσb hMB hlim η hη; ⟨R, fun _ ω hω => hR ω hω⟩)
    (fun _ => 1)
  have e1 : (fun (_ : Fin 1) (ω : E) => ∑ j : Fin 1, (fun _ => (1 : ℝ)) j * (fun _ => radC d M g) j ω) =
      fun _ => radC d M g := by
    funext j ω; simp
  have hint : Integrable (fun y : sphere (0 : E) 1 => σ y ^ 2) (volume : Measure E).toSphere := by
    refine Integrable.of_bound (C := M) ((hσm.comp measurable_subtypeVal).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hσsq _
  have e2 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (gramDir (fun _ : Fin 1 => σr) *ᵥ fun _ => 1) =
      M * Vd d - ∫ y : sphere (0 : E) 1, σ y ^ 2 ∂(volume : Measure E).toSphere := by
    rw [← integral_sphere_sq_eq_gram (fun _ => hσrm) (fun _ ω => hσrb ω)]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    have : ∀ y : sphere (0 : E) 1, σr y ^ 2 = M - σ y ^ 2 := fun y => Real.sq_sqrt (by linarith [hσsq y])
    simp_rw [this]
    rw [integral_sub (integrable_const _) hint, integral_const, smul_eq_mul, toSphere_real_univ]; ring
  rw [e1, e2] at H; exact H

/-- `∫_S σ² ≤ B²|S^{d-1}|` for `|σ| ≤ B`. -/
lemma integral_sphere_sq_le {σ : E → ℝ} (hσm : Measurable σ) {B : ℝ} (hσb : ∀ ω, |σ ω| ≤ B) :
    ∫ y : sphere (0 : E) 1, σ y ^ 2 ∂(volume : Measure E).toSphere ≤ B ^ 2 * Vd d := by
  have hint : Integrable (fun y : sphere (0 : E) 1 => σ y ^ 2) (volume : Measure E).toSphere := by
    refine Integrable.of_bound (C := B ^ 2) ((hσm.comp measurable_subtypeVal).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_le_of_abs_le (hσb _)
  calc ∫ y : sphere (0 : E) 1, σ y ^ 2 ∂(volume : Measure E).toSphere
      ≤ ∫ _y : sphere (0 : E) 1, B ^ 2 ∂(volume : Measure E).toSphere :=
        integral_mono hint (integrable_const _) fun y => sq_le_of_abs_le (hσb _)
    _ = B ^ 2 * Vd d := by rw [integral_const, smul_eq_mul, toSphere_real_univ, mul_comm]

lemma radW_meas : Measurable (radW d) := by
  unfold radW; exact (measurable_const.add (measurable_norm.pow_const 2)).pow_const _

lemma radW_even (ω : E) : radW d (-ω) = radW d ω := by simp only [radW, norm_neg]

/-- **A single directional boundary score satisfies `BoundaryScoreAssI`** (one coordinate, `γ = d/2`) with
`A|S^{d-1}| = ∫_S σ²`. -/
theorem boundaryScoreAssI_single (hd : 0 < d) {g σ : E → ℝ} (hdiff : Differentiable ℝ g) {Cb Cg B : ℝ}
    (hgb : ∀ ω, |g ω| ≤ Cb) (hgrad : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Cg * wP ((d : ℝ) / 2 + 1) ω)
    (hσm : Measurable σ) (hσb : ∀ ω, |σ ω| ≤ B)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * g ω - dirN σ ω| ≤ η) :
    BoundaryScoreAssI d 1 0 (fun _ => g) (fun _ => (d : ℝ) / 2)
      ((∫ y : sphere (0 : E) 1, σ y ^ 2 ∂(volume : Measure E).toSphere) / Vd d) := by
  have H := boundaryScoreAssI_dir (q := 1) hd (s := fun _ => g) (σ := fun _ => σ) (fun _ => hdiff)
    (fun _ ω => hgb ω) (fun _ ω => hgrad ω) (fun _ => hσm) (fun _ ω => hσb ω)
    (fun η hη => let ⟨R, hR⟩ := hlim η hη; ⟨R, fun _ ω hω => hR ω hω⟩) (fun _ => 1)
  have e1 : (fun (_ : Fin 1) (ω : E) => ∑ j : Fin 1, (fun _ => (1 : ℝ)) j * (fun _ => g) j ω) =
      fun _ => g := by
    funext j ω; simp
  have e2 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (gramDir (fun _ : Fin 1 => σ) *ᵥ fun _ => 1) =
      ∫ y : sphere (0 : E) 1, σ y ^ 2 ∂(volume : Measure E).toSphere := by
    rw [← integral_sphere_sq_eq_gram (fun _ => hσm) (fun _ ω => hσb ω)]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [e1, e2] at H; exact H

end MLEJets.Part1Lower
