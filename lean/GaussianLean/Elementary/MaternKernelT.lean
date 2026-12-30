import GaussianLean.Elementary.MaternKernel

/-!
# The Matérn kernel in the squared range `t = α²`: `(t + |ω|²)^{-p}`

* `maternKernelT p t ω = (t + |ω|²)^{-p}`, equal to `maternKernel p √t ω` for `t ≥ 0` (`maternKernelT_eq`);
* `maternKernelT_add_one`: `(t+|ω|²)^{-p-1} = (t+|ω|²)^{-p} (t+|ω|²)⁻¹`;
* `inv_base_le`: `(t+|ω|²)⁻¹ ≤ 2/min(a,1) · (1+|ω|₂)^{-2}` for `0 < a ≤ t`;
* `hasDerivAt_maternKernelT_t`: `∂_t (t+|ω|²)^{-p} = -p (t+|ω|²)^{-p-1}`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean.MaternKernel

open Real

variable {d : ℕ}

/-- The Matérn kernel in `t = α²`: `(t + |ω|²)^{-p}`. -/
noncomputable def maternKernelT (p t : ℝ) (ω : Fin d → ℝ) : ℝ := (t + sq ω) ^ (-p)

lemma baseT_pos {t : ℝ} (ht : 0 < t) (ω : Fin d → ℝ) : 0 < t + sq ω := by
  have := sq_nonneg' ω; linarith

lemma maternKernelT_pos (p : ℝ) {t : ℝ} (ht : 0 < t) (ω : Fin d → ℝ) : 0 < maternKernelT p t ω :=
  rpow_pos_of_pos (baseT_pos ht ω) _

lemma maternKernelT_eq (p : ℝ) {t : ℝ} (ht : 0 ≤ t) : maternKernelT (d := d) p t = maternKernel p (√t) := by
  funext ω; unfold maternKernelT maternKernel; rw [sq_sqrt ht]

lemma maternKernelT_neg (p t : ℝ) (ω : Fin d → ℝ) : maternKernelT p t (-ω) = maternKernelT p t ω := by
  simp [maternKernelT, sq_neg]

lemma continuous_maternKernelT (p : ℝ) {t : ℝ} (ht : 0 < t) : Continuous (maternKernelT (d := d) p t) := by
  unfold maternKernelT sq
  exact Continuous.rpow_const (by fun_prop) fun ω => Or.inl (baseT_pos ht ω).ne'

lemma maternKernelT_add_one (p : ℝ) {t : ℝ} (ht : 0 < t) (ω : Fin d → ℝ) :
    maternKernelT (p + 1) t ω = maternKernelT p t ω * (t + sq ω)⁻¹ := by
  unfold maternKernelT
  rw [neg_add, rpow_add (baseT_pos ht ω), rpow_neg_one]

/-- `(t+|ω|²)⁻¹ ≤ 2/min(a,1) · (1+|ω|₂)^{-2}` for `0 < a ≤ t`. -/
lemma inv_base_le {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ω : Fin d → ℝ) :
    (t + sq ω)⁻¹ ≤ 2 / min a 1 * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 : ℝ)) := by
  set x := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hx : 0 ≤ x := norm_nonneg _
  have hsa : √a ≤ |√t| := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt hat
  have h1 := base_ge (sqrt_pos.2 ha) hsa hx
  rw [sq_sqrt ha.le, sq_sqrt (ha.le.trans hat)] at h1
  have hsq : sq ω = x ^ 2 := sq_eq_norm ω
  have hm : 0 < min a 1 := lt_min ha one_pos
  have hpos : 0 < min a 1 / 2 * (1 + x) ^ 2 := by positivity
  rw [hsq, rpow_neg (by positivity), rpow_two, ← div_eq_mul_inv, div_div]
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- `∂_t (t+|ω|²)^{-p} = -p (t+|ω|²)^{-p-1}` (`t > 0`). -/
lemma hasDerivAt_maternKernelT_t (p : ℝ) {t : ℝ} (ht : 0 < t) (ω : Fin d → ℝ) :
    HasDerivAt (fun s => maternKernelT p s ω) (-p * maternKernelT (p + 1) t ω) t := by
  have h := ((hasDerivAt_id' t).add_const (sq ω)).rpow_const (p := -p) (Or.inl (baseT_pos ht ω).ne')
  unfold maternKernelT
  convert h using 1
  rw [one_mul, neg_add, ← sub_eq_add_neg]

end GaussianLean.MaternKernel
