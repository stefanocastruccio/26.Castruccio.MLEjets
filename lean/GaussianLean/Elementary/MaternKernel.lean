import Mathlib

/-!
# The Matérn kernel `(α² + |ω|²)^{-p}`: two-sided bounds and derivative bounds

For `0 < a ≤ α ≤ b` and `x = |ω|₂`:

* `maternKernel_lo`, `maternKernel_hi`: `K^{-p}(1+x)^{-2p} ≤ (α²+x²)^{-p} ≤ k^{-p}(1+x)^{-2p}` with
  `k = min(a²,1)/2`, `K = max(b²,1)`;
* `hasFDerivAt_maternKernel_ω`, `norm_maternKernelDω_le`: the `ω`-gradient (on `ℝ^d` with the sup norm) is bounded by
  `3pd/min(a²,1) · (1+x)⁻¹ · (α²+x²)^{-p}`;
* `hasDerivAt_maternKernel_α`, `abs_maternKernelDα_le`: the `α`-derivative is bounded by
  `4pb/min(a²,1) · (1+x)^{-2} · (α²+x²)^{-p}`;
* evenness, continuity.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean.MaternKernel

open Real

variable {d : ℕ}

/-- `∑ ωᵢ²`. -/
def sq (ω : Fin d → ℝ) : ℝ := ∑ i, ω i ^ 2

lemma sq_nonneg' (ω : Fin d → ℝ) : 0 ≤ sq ω := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma sq_eq_norm (ω : Fin d → ℝ) : sq ω = ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [sq, Real.norm_eq_abs, sq_abs]

lemma sq_neg (ω : Fin d → ℝ) : sq (-ω) = sq ω := by simp [sq]

/-- The Matérn kernel `(α² + |ω|²)^{-p}`. -/
noncomputable def maternKernel (p α : ℝ) (ω : Fin d → ℝ) : ℝ := (α ^ 2 + sq ω) ^ (-p)

lemma base_pos {α : ℝ} (hα : α ≠ 0) (ω : Fin d → ℝ) : 0 < α ^ 2 + sq ω := by
  have := sq_nonneg' ω; have : 0 < α ^ 2 := by positivity
  linarith

lemma maternKernel_pos (p : ℝ) {α : ℝ} (hα : α ≠ 0) (ω : Fin d → ℝ) : 0 < maternKernel p α ω :=
  rpow_pos_of_pos (base_pos hα ω) _

lemma maternKernel_neg (p α : ℝ) (ω : Fin d → ℝ) : maternKernel p α (-ω) = maternKernel p α ω := by
  simp [maternKernel, sq_neg]

lemma continuous_maternKernel (p : ℝ) {α : ℝ} (hα : α ≠ 0) : Continuous (maternKernel (d := d) p α) := by
  unfold maternKernel sq
  refine Continuous.rpow_const (by fun_prop) fun ω => Or.inl (base_pos hα ω).ne'

/-- Lower comparison `min(a²,1)/2 · (1+x)² ≤ α² + x²` (`0 < a ≤ |α|`, `x ≥ 0`). -/
lemma base_ge {a α x : ℝ} (ha : 0 < a) (hα : a ≤ |α|) (hx : 0 ≤ x) :
    min (a ^ 2) 1 / 2 * (1 + x) ^ 2 ≤ α ^ 2 + x ^ 2 := by
  have hm0 : 0 ≤ min (a ^ 2) 1 := le_min (by positivity) zero_le_one
  have h1 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
  have haα : a ^ 2 ≤ α ^ 2 := by rw [← sq_abs α]; exact pow_le_pow_left₀ ha.le hα 2
  have h2 : min (a ^ 2) 1 * (1 + x ^ 2) ≤ α ^ 2 + x ^ 2 := by
    have := min_le_left (a ^ 2) 1; have := min_le_right (a ^ 2) 1
    nlinarith [sq_nonneg x]
  calc min (a ^ 2) 1 / 2 * (1 + x) ^ 2 ≤ min (a ^ 2) 1 / 2 * (2 * (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = min (a ^ 2) 1 * (1 + x ^ 2) := by ring
    _ ≤ _ := h2

/-- Upper comparison `α² + x² ≤ max(b²,1)(1+x)²` (`|α| ≤ b`, `x ≥ 0`). -/
lemma base_le {b α x : ℝ} (hα : |α| ≤ b) (hx : 0 ≤ x) : α ^ 2 + x ^ 2 ≤ max (b ^ 2) 1 * (1 + x) ^ 2 := by
  have hb : α ^ 2 ≤ b ^ 2 := by rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have := le_max_left (b ^ 2) 1; have := le_max_right (b ^ 2) 1
  have hM : 0 ≤ max (b ^ 2) 1 := le_trans zero_le_one (le_max_right _ _)
  nlinarith [sq_nonneg x]

/-- `(K(1+x)²)^{-p} = K^{-p}(1+x)^{-2p}`. -/
lemma rpow_mul_sq {K x p : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    (K * (1 + x) ^ 2) ^ (-p) = K ^ (-p) * (1 + x) ^ (-(2 * p)) := by
  rw [mul_rpow hK (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 2; push_cast; ring

/-- **Lower bound** `max(b²,1)^{-p}(1+x)^{-2p} ≤ (α²+x²)^{-p}` (`0 < a ≤ |α| ≤ b`, `p ≥ 0`). -/
lemma maternKernel_lo {p a b α : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (haα : a ≤ |α|) (hαb : |α| ≤ b)
    (ω : Fin d → ℝ) :
    max (b ^ 2) 1 ^ (-p) * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * p)) ≤
      maternKernel p α ω := by
  set x := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hx : 0 ≤ x := norm_nonneg _
  have hα0 : α ≠ 0 := by intro h; rw [h, abs_zero] at haα; linarith
  unfold maternKernel; rw [sq_eq_norm, ← rpow_mul_sq (le_trans zero_le_one (le_max_right _ _)) hx]
  exact rpow_le_rpow_of_nonpos (by have := base_pos hα0 ω; rwa [sq_eq_norm] at this)
    (base_le hαb hx) (by linarith)

/-- **Upper bound** `(α²+x²)^{-p} ≤ (min(a²,1)/2)^{-p}(1+x)^{-2p}` (`0 < a ≤ |α|`, `p ≥ 0`). -/
lemma maternKernel_hi {p a α : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (haα : a ≤ |α|) (ω : Fin d → ℝ) :
    maternKernel p α ω ≤
      (min (a ^ 2) 1 / 2) ^ (-p) * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * p)) := by
  set x := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hx : 0 ≤ x := norm_nonneg _
  have hm : 0 < min (a ^ 2) 1 / 2 := by have : 0 < min (a ^ 2) 1 := lt_min (by positivity) one_pos; positivity
  unfold maternKernel; rw [sq_eq_norm, ← rpow_mul_sq hm.le hx]
  exact rpow_le_rpow_of_nonpos (by positivity) (base_ge ha haα hx) (by linarith)

/-- The `ω`-gradient of `|ω|²`. -/
noncomputable def dsq (ω : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * ω i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

lemma hasFDerivAt_sq (ω : Fin d → ℝ) : HasFDerivAt (sq (d := d)) (dsq ω) ω := by
  unfold sq dsq
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i ω).pow 2)
  convert h using 1
  · ext y; simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext v; simp

lemma norm_dsq_le (ω : Fin d → ℝ) :
    ‖dsq ω‖ ≤ 2 * d * ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ := by
  set x := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hωi : ∀ i, |ω i| ≤ x := fun i => by
    have := PiLp.norm_apply_le (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d)) i
    simpa [Real.norm_eq_abs] using this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : (dsq ω) v = ∑ i, 2 * ω i * v i := by simp [dsq]
  rw [hv, Real.norm_eq_abs]
  calc |∑ i, 2 * ω i * v i| ≤ ∑ i, |2 * ω i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, 2 * x * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_mul, abs_two]
        have := norm_le_pi_norm v i; rw [Real.norm_eq_abs] at this
        have := hωi i
        have := abs_nonneg (ω i); have := abs_nonneg (v i)
        nlinarith
    _ = 2 * d * x * ‖v‖ := by simp; ring

/-- The `ω`-gradient of the kernel. -/
noncomputable def maternKernelDω (p α : ℝ) (ω : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  (-p * (α ^ 2 + sq ω) ^ (-p - 1)) • dsq ω

lemma hasFDerivAt_maternKernel_ω (p : ℝ) {α : ℝ} (hα : α ≠ 0) (ω : Fin d → ℝ) :
    HasFDerivAt (maternKernel p α) (maternKernelDω p α ω) ω := by
  have h := ((hasFDerivAt_sq ω).const_add (α ^ 2)).rpow_const (p := -p) (Or.inl (base_pos hα ω).ne')
  exact h

/-- `x(1+x) ≤ 3/(2 min(a²,1)) (α²+x²)`. -/
lemma mul_one_add_le {a α x : ℝ} (ha : 0 < a) (hα : a ≤ |α|) (hx : 0 ≤ x) :
    x * (1 + x) ≤ 3 / (2 * min (a ^ 2) 1) * (α ^ 2 + x ^ 2) := by
  have hm : 0 < min (a ^ 2) 1 := lt_min (by positivity) one_pos
  have h2 : min (a ^ 2) 1 * (1 + x ^ 2) ≤ α ^ 2 + x ^ 2 := by
    have := base_ge ha hα hx
    have haα : a ^ 2 ≤ α ^ 2 := by rw [← sq_abs α]; exact pow_le_pow_left₀ ha.le hα 2
    have := min_le_left (a ^ 2) 1; have := min_le_right (a ^ 2) 1
    nlinarith [sq_nonneg x]
  have h3 : x * (1 + x) ≤ 3 / 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- **`ω`-gradient bound** `‖∇_ω g‖ ≤ 3pd/min(a²,1) · (1+x)⁻¹ g` (`0 < a ≤ |α|`, `p ≥ 0`). -/
lemma norm_maternKernelDω_le {p a α : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (haα : a ≤ |α|) (ω : Fin d → ℝ) :
    ‖maternKernelDω p α ω‖ ≤ 3 * p * d / min (a ^ 2) 1 *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)⁻¹ * maternKernel p α ω := by
  set x := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hx : 0 ≤ x := norm_nonneg _
  have hα0 : α ≠ 0 := by intro h; rw [h, abs_zero] at haα; linarith
  have hB := base_pos hα0 ω
  have hm : 0 < min (a ^ 2) 1 := lt_min (by positivity) one_pos
  have hBx : α ^ 2 + sq ω = α ^ 2 + x ^ 2 := by rw [sq_eq_norm]
  have hpow : (α ^ 2 + sq ω) ^ (-p - 1) = maternKernel p α ω / (α ^ 2 + sq ω) := by
    unfold maternKernel; rw [rpow_sub hB, rpow_one]
  have hg : 0 ≤ maternKernel p α ω := (maternKernel_pos p hα0 ω).le
  unfold maternKernelDω
  rw [norm_smul, Real.norm_eq_abs, hpow, abs_mul, abs_neg, abs_of_nonneg hp,
    abs_of_nonneg (div_nonneg hg hB.le)]
  have hd := norm_dsq_le ω
  have key := mul_one_add_le ha haα hx
  rw [← hBx] at key
  -- p * (g / B) * ‖dsq‖ ≤ p * g / B * 2 d x ≤ ...
  calc p * (maternKernel p α ω / (α ^ 2 + sq ω)) * ‖dsq ω‖
      ≤ p * (maternKernel p α ω / (α ^ 2 + sq ω)) * (2 * d * x) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * p * d * maternKernel p α ω * (x * (1 + x)) / ((α ^ 2 + sq ω) * (1 + x)) := by
        field_simp
    _ ≤ 2 * p * d * maternKernel p α ω * (3 / (2 * min (a ^ 2) 1) * (α ^ 2 + sq ω)) /
          ((α ^ 2 + sq ω) * (1 + x)) := by
        gcongr
    _ = _ := by field_simp

/-- The `α`-derivative of the kernel. -/
noncomputable def maternKernelDα (p α : ℝ) (ω : Fin d → ℝ) : ℝ :=
  -p * (α ^ 2 + sq ω) ^ (-p - 1) * (2 * α)

lemma hasDerivAt_maternKernel_α (p : ℝ) {α : ℝ} (hα : α ≠ 0) (ω : Fin d → ℝ) :
    HasDerivAt (fun t => maternKernel p t ω) (maternKernelDα p α ω) α := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + sq ω) (2 * α) α := by
    simpa using (hasDerivAt_pow 2 α).add_const (sq ω)
  have h := h1.rpow_const (p := -p) (Or.inl (base_pos hα ω).ne')
  unfold maternKernel maternKernelDα
  convert h using 1; ring

/-- **`α`-derivative bound** `|∂_α g| ≤ 4pb/min(a²,1) · (1+x)^{-2} g` (`0 < a ≤ α ≤ b`, `p ≥ 0`). -/
lemma abs_maternKernelDα_le {p a b α : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (haα : a ≤ α) (hαb : α ≤ b)
    (ω : Fin d → ℝ) :
    |maternKernelDα p α ω| ≤ 4 * p * b / min (a ^ 2) 1 *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 : ℝ)) * maternKernel p α ω := by
  set x := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hx : 0 ≤ x := norm_nonneg _
  have hα0 : 0 < α := ha.trans_le haα
  have hB := base_pos hα0.ne' ω
  have hm : 0 < min (a ^ 2) 1 := lt_min (by positivity) one_pos
  have hpow : (α ^ 2 + sq ω) ^ (-p - 1) = maternKernel p α ω / (α ^ 2 + sq ω) := by
    unfold maternKernel; rw [rpow_sub hB, rpow_one]
  have hg : 0 ≤ maternKernel p α ω := (maternKernel_pos p hα0.ne' ω).le
  have hge := base_ge ha (by rw [abs_of_pos hα0]; exact haα) hx
  rw [← sq_eq_norm] at hge
  have hr : (1 + x) ^ (-(2 : ℝ)) = ((1 + x) ^ 2)⁻¹ := by
    rw [rpow_neg (by positivity), ← rpow_natCast]; norm_num
  rw [hr]
  unfold maternKernelDα
  rw [hpow, abs_mul, abs_mul, abs_neg, abs_of_nonneg hp, abs_of_nonneg (div_nonneg hg hB.le),
    abs_of_pos (by positivity : (0:ℝ) < 2 * α)]
  have h1x : 0 < (1 + x) ^ 2 := by positivity
  rw [show 4 * p * b / min (a ^ 2) 1 * ((1 + x) ^ 2)⁻¹ * maternKernel p α ω =
      (p * maternKernel p α ω * (2 * b)) / (min (a ^ 2) 1 / 2 * (1 + x) ^ 2) by field_simp; ring]
  rw [show p * (maternKernel p α ω / (α ^ 2 + sq ω)) * (2 * α) =
      (p * maternKernel p α ω * (2 * α)) / (α ^ 2 + sq ω) by ring]
  have hn : p * maternKernel p α ω * (2 * α) ≤ p * maternKernel p α ω * (2 * b) := by
    have : 0 ≤ p * maternKernel p α ω := mul_nonneg hp hg
    nlinarith
  calc (p * maternKernel p α ω * (2 * α)) / (α ^ 2 + sq ω)
      ≤ (p * maternKernel p α ω * (2 * b)) / (α ^ 2 + sq ω) := div_le_div_of_nonneg_right hn hB.le
    _ ≤ _ := by
        have h0 : 0 ≤ p * maternKernel p α ω := mul_nonneg hp hg
        have hb0 : 0 ≤ b := hα0.le.trans hαb
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hge

/-- `e^{-2K}x² ≤ (e^x - 1)²` for `|x| ≤ K`. -/
lemma sq_exp_sub_one_ge {x K : ℝ} (hx : |x| ≤ K) : exp (-2 * K) * x ^ 2 ≤ (exp x - 1) ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg x).trans hx
  have hb : exp (-K) * |x| ≤ |exp x - 1| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [add_one_le_exp x])]
      have : exp (-K) ≤ 1 := exp_le_one_iff.2 (by linarith)
      nlinarith [add_one_le_exp x]
    · rw [abs_of_neg h0, abs_of_nonpos (by linarith [exp_le_one_iff.2 h0.le])]
      have h1 : exp x * (1 - x) ≤ 1 := by
        have := add_one_le_exp (-x)
        have e : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
        nlinarith [exp_pos x]
      have h2 : exp (-K) ≤ exp x := exp_le_exp.2 (by linarith [neg_abs_le x])
      nlinarith
  have e2 : exp (-2 * K) = exp (-K) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
  rw [e2, ← sq_abs (exp x - 1), ← sq_abs x, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb 2

end GaussianLean.MaternKernel
