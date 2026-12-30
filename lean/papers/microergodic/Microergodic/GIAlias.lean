import Mathlib
import Microergodic.GRLimit

/-!
# The aliased power sums `Ψ_i` are continuous and bounded on `{|u| ≤ cπ}`
(paper: `appendix.tex`, Section `app:grid`, paragraph after Lemma `lem:alias`: "each `Ψ_i` is even and `C²` on
`{|u| ≤ c'π}`"; here only continuity is needed)

For `p ∈ ℤ^d \ {0}` and `|u| ≤ π`, `|u + 2πp| ≥ |2πp|/2 ≥ π`, so the terms of
`Ψ(u) = ∑_{p ≠ 0} e((u+2πp)/|u+2πp|) |u+2πp|^{-s}` are continuous on the closed ball and dominated by
`M 2^s |2πp|^{-s}`, which is summable for `s > d`. By the Weierstrass test `Ψ` is continuous on `{|u| ≤ π}`
(`continuousOn_aliasSum`), and `Ψ ≥ 0` if `e ≥ 0` (`aliasSum_nonneg`).
-/

open MeasureTheory GaussianLean Metric
open scoped Real

namespace Microergodic

variable {d : ℕ}

lemma two_pi_le_norm_latticePt {p : Fin d → ℤ} (hp : p ≠ 0) : 2 * π ≤ ‖latticePt d (2 * π) p‖ := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  have h1 := abs_apply_le_norm (latticePt d (2 * π) p) i
  rw [latticePt_apply, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h2 : (1 : ℝ) ≤ |(p i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  nlinarith [Real.two_pi_pos]

lemma half_norm_le_norm_add {u : Freq d} (hu : ‖u‖ ≤ π) {p : Fin d → ℤ} (hp : p ≠ 0) :
    ‖latticePt d (2 * π) p‖ / 2 ≤ ‖u + latticePt d (2 * π) p‖ := by
  have h1 := two_pi_le_norm_latticePt hp
  have h2 : ‖latticePt d (2 * π) p‖ ≤ ‖u + latticePt d (2 * π) p‖ + ‖u‖ := by
    have := norm_sub_le (u + latticePt d (2 * π) p) u
    simpa using this
  linarith

lemma norm_add_latticePt_pos {u : Freq d} (hu : ‖u‖ ≤ π) {p : Fin d → ℤ} (hp : p ≠ 0) :
    0 < ‖u + latticePt d (2 * π) p‖ :=
  lt_of_lt_of_le (by linarith [two_pi_le_norm_latticePt hp, Real.pi_pos]) (half_norm_le_norm_add hu hp)

/-- The `p`-th term of `Ψ`. -/
noncomputable def aliasTerm (e : Freq d → ℝ) (s : ℝ) (p : {p : Fin d → ℤ // p ≠ 0}) (u : Freq d) : ℝ :=
  e (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) * ‖u + latticePt d (2 * π) p‖ ^ (-s)

lemma aliasSum_eq (e : Freq d → ℝ) (s : ℝ) : aliasSum e s = fun u => ∑' p, aliasTerm e s p u := rfl

lemma normalize_mem_sphere {x : Freq d} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : Freq d) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma continuousOn_aliasTerm {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) (s : ℝ) {r : ℝ}
    (hr : r ≤ π) (p : {p : Fin d → ℤ // p ≠ 0}) : ContinuousOn (aliasTerm e s p) (closedBall 0 r) := by
  set P := latticePt d (2 * π) p
  have hne : ∀ u ∈ closedBall (0 : Freq d) r, u + P ≠ 0 := fun u hu =>
    norm_pos_iff.1 (norm_add_latticePt_pos ((mem_closedBall_zero_iff.1 hu).trans hr) p.2)
  have hc : Continuous fun u : Freq d => u + P := continuous_id.add continuous_const
  have hn : ContinuousOn (fun u : Freq d => ‖u + P‖⁻¹) (closedBall 0 r) :=
    hc.norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 (hne u hu)
  have hv : ContinuousOn (fun u : Freq d => ‖u + P‖⁻¹ • (u + P)) (closedBall 0 r) :=
    hn.smul hc.continuousOn
  have h1 : ContinuousOn (fun u : Freq d => e (‖u + P‖⁻¹ • (u + P))) (closedBall 0 r) :=
    ContinuousOn.comp (g := e) he hv fun u hu => normalize_mem_sphere (hne u hu)
  have h2 : ContinuousOn (fun u : Freq d => ‖u + P‖ ^ (-s)) (closedBall 0 r) :=
    hc.norm.continuousOn.rpow_const fun u hu => Or.inl (norm_ne_zero_iff.2 (hne u hu))
  exact h1.mul h2

/-- **Continuity of the aliased power sum** on `{|u| ≤ r}`, `r ≤ π`, for `s > d`. -/
theorem continuousOn_aliasSum {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s : ℝ}
    (hs : (d : ℝ) < s) {r : ℝ} (hr : r ≤ π) : ContinuousOn (aliasSum e s) (closedBall 0 r) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have h0 : -s < -(d : ℝ) := by linarith
  have h1 : Summable fun p : {p : Fin d → ℤ // p ≠ 0} => ‖latticePt d (2 * π) p‖ ^ (-s) :=
    (summable_lattice_rpow_all (d := d) (a := 2 * π) Real.two_pi_pos h0).subtype _
  have hsum := (h1.mul_left ((1 / 2 : ℝ) ^ (-s))).mul_left M
  rw [aliasSum_eq]
  refine continuousOn_tsum (continuousOn_aliasTerm he s hr) hsum fun p u hu => ?_
  have hu' : ‖u‖ ≤ π := (mem_closedBall_zero_iff.1 hu).trans hr
  have hpos := norm_add_latticePt_pos hu' p.2
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hpos)
  simp only [aliasTerm]
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  refine mul_le_mul (hM _ hsph) ?_ (Real.rpow_nonneg hpos.le _) ((norm_nonneg _).trans (hM _ hsph))
  rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  refine Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (lt_of_lt_of_le Real.two_pi_pos (two_pi_le_norm_latticePt p.2))) ?_ (by linarith)
  have := half_norm_le_norm_add hu' p.2
  linarith

/-- `Ψ ≥ 0` when `e ≥ 0` on the sphere. -/
theorem aliasSum_nonneg {e : Freq d → ℝ} (he : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ e y) (s : ℝ)
    {u : Freq d} (hu : ‖u‖ ≤ π) : 0 ≤ aliasSum e s u := by
  refine tsum_nonneg fun p => mul_nonneg (he _ ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have hpos := norm_add_latticePt_pos hu p.2
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

end Microergodic
