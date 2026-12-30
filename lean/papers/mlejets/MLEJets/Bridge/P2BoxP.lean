import MLEJets.Skeleton.Part2

/-!
# Part 2, (P) for parameter boxes in local coordinates

Paper: `sections/part2.tex` / `supp/part2.tex` (`Θ'` bounded, `S'` compact: the parameter set is a box around `ϑ₀`).
In local coordinates `u = Δₙ⁻¹(ϑ - ϑ₀)` a box `{|ϑ_a - ϑ₀,a| ≤ B_a}` is `P2box Δ B n = {u | ∀ a, |Δₙₐu_a| ≤ B_a}`. When
`Δₙₐ → 0` (and `B_a > 0`), the conditions of (P) on `calU`, `U` used by `hypNlBetaNear2_singleton` hold for
`calU = P2box Δ (2B)`, `U = P2box Δ B`:

* `P2box_convex`: `calU n` convex;
* `P2box_ball`: every ball `{‖u‖ ≤ T}` lies in `P2box Δ B n` eventually;
* `P2box_cubeHull`: the cube hull of `P2box Δ B n` lies in `P2box Δ (2B) n` eventually.

No `sorry`, no `axiom`.
-/

namespace GaussianLean.Skeleton

open Filter Topology

variable {q : ℕ}

/-- The box `{u | ∀ a, |Δₙₐu_a| ≤ B_a}` in local coordinates. -/
def P2box (Δ : ℕ → Fin q → ℝ) (B : Fin q → ℝ) (n : ℕ) : Set (P2Vec q) := {u | ∀ a, |Δ n a * u a| ≤ B a}

theorem P2box_convex (Δ : ℕ → Fin q → ℝ) (B : Fin q → ℝ) (n : ℕ) : Convex ℝ (P2box Δ B n) := by
  intro u hu v hv t s ht hs hts a
  have e : Δ n a * (t • u + s • v) a = t * (Δ n a * u a) + s * (Δ n a * v a) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]
  calc |t * (Δ n a * u a) + s * (Δ n a * v a)| ≤ |t * (Δ n a * u a)| + |s * (Δ n a * v a)| := abs_add_le _ _
    _ = t * |Δ n a * u a| + s * |Δ n a * v a| := by
      rw [abs_mul t, abs_mul s, abs_of_nonneg ht, abs_of_nonneg hs]
    _ ≤ t * B a + s * B a := add_le_add (mul_le_mul_of_nonneg_left (hu a) ht) (mul_le_mul_of_nonneg_left (hv a) hs)
    _ = B a := by rw [← add_mul, hts, one_mul]

theorem P2box_ball {Δ : ℕ → Fin q → ℝ} {B : Fin q → ℝ} (hB : ∀ a, 0 < B a)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ P2box Δ B n := by
  have h : ∀ a, ∀ᶠ n in atTop, |Δ n a| * |T| ≤ B a := fun a => by
    have ht : Tendsto (fun n => |Δ n a| * |T|) atTop (𝓝 0) := by
      simpa using ((hΔ a).abs).mul_const |T|
    exact (ht.eventually (gt_mem_nhds (hB a))).mono fun n hn => hn.le
  filter_upwards [eventually_all.2 h] with n hn u hu a
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hua : |u a| ≤ |T| := by
    have h1 : |u a| ≤ ‖u‖ := by
      have := PiLp.norm_apply_le u a
      simpa [Real.norm_eq_abs] using this
    exact h1.trans (hu.trans (le_abs_self T))
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hua (abs_nonneg _)).trans (hn a)

theorem P2box_cubeHull {Δ : ℕ → Fin q → ℝ} {B : Fin q → ℝ} (hB : ∀ a, 0 < B a)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, P2cubeHull (P2box Δ B n) ⊆ P2box Δ (2 • B) n := by
  have h : ∀ a, ∀ᶠ n in atTop, |Δ n a| ≤ B a := fun a =>
    ((hΔ a).abs.eventually (gt_mem_nhds (by simpa using hB a))).mono fun n hn => by simpa using hn.le
  filter_upwards [eventually_all.2 h] with n hn x hx a
  obtain ⟨k, ⟨y, hy, hky⟩, hkx⟩ := hx
  have hxy : |x a - y a| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hky a).1, (hky a).2, (hkx a).1, (hkx a).2]
  have e : Δ n a * x a = Δ n a * y a + Δ n a * (x a - y a) := by ring
  rw [e]
  calc |Δ n a * y a + Δ n a * (x a - y a)| ≤ |Δ n a * y a| + |Δ n a * (x a - y a)| := abs_add_le _ _
    _ ≤ B a + B a := by
      refine add_le_add (hy a) ?_
      rw [abs_mul]
      calc |Δ n a| * |x a - y a| ≤ |Δ n a| * 1 := mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
        _ ≤ B a := by rw [mul_one]; exact hn a
    _ = (2 • B) a := by simp [two_mul]

end GaussianLean.Skeleton
