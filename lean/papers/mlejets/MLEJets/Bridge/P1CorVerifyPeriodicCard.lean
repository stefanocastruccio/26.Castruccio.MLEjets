import MLEJets.Bridge.P1CorVerifyPeriodicFibre

/-!
# Periodic designs: the number of points tends to infinity

Paper: `supp/part1.tex` l.435-436 (`T_h = {h(x_r+λ) : r ≤ p, λ ∈ Λ} ∩ D`, `n ∼ |D|h^{-d}`). Only the qualitative part is
proved: if `D` has nonempty interior and every pattern point `h(x_r + Bλ)` in `D°` is a design point, then
`Kₙ → ∞` as `h → 0` (a ball `B(y,ρ) ⊆ D°` contains the `M` points `h(x_{r₀} + B(⌊v⌋ + ke₁))`, `k < M`,
`v = B⁻¹(y/h - x_{r₀})`, once `h` is small).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Periodic

open Filter Topology Matrix Metric GaussianLean

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`Kₙ → ∞` for a full periodic design** on a domain with nonempty interior, `h → 0`. -/
theorem periodic_card_tendsto (hd : 0 < d) (Pat : PerPattern d p) {Dd : Set E} (hDi : (interior Dd).Nonempty)
    {K : ℕ → ℕ} (hK1 : ∀ n, 1 ≤ K n) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (r : ∀ n, Fin (K n) → Fin p) (lam : ∀ n, Fin (K n) → Fin d → ℤ)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l) :
    Tendsto K atTop atTop := by
  obtain ⟨y, hy⟩ := hDi
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have r0 : Fin p := r 0 ⟨0, hK1 0⟩
  set L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' Pat.B) with hL
  set e : (Fin d → ℝ) →L[ℝ] E :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) ≃L[ℝ] E).toContinuousLinearMap with he
  have he_apply : ∀ z : Fin d → ℝ, e z = WithLp.toLp 2 z := fun z => rfl
  have hL_apply : ∀ z, L z = Pat.B *ᵥ z := fun z => rfl
  set i0 : Fin d := ⟨0, hd⟩
  set e0 : Fin d → ℤ := Pi.single i0 1 with he0
  rw [tendsto_atTop_atTop]
  intro M
  set Cb : ℝ := ‖e‖ * (‖L‖ * (1 + M * ‖intVec e0‖)) with hCbdef
  have hCb : 0 ≤ Cb := by positivity
  have hev : ∀ᶠ n in atTop, h n * Cb < ρ := by
    have : Tendsto (fun n => h n * Cb) atTop (𝓝 0) := by simpa using hh0.mul_const Cb
    exact this.eventually (gt_mem_nhds hρ)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine ⟨N0, fun n hn => ?_⟩
  have hn' := hN0 n hn
  set v : Fin d → ℝ := Pat.B⁻¹ *ᵥ ((h n)⁻¹ • WithLp.ofLp y - Pat.x r0) with hv
  set ls : Fin d → ℤ := fun i => ⌊v i⌋ with hls
  set l : Fin M → Fin d → ℤ := fun k => ls + ((k : ℕ) : ℤ) • e0 with hl
  have hBv : Pat.B *ᵥ v = (h n)⁻¹ • WithLp.ofLp y - Pat.x r0 := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 Pat.B_det), one_mulVec]
  have hfr : ‖intVec ls - v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [Pi.sub_apply, intVec, hls, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (v i)]
    · linarith [Int.floor_le (v i)]
  have hmem : ∀ k : Fin M, (WithLp.toLp 2 (Pat.tpt (h n) r0 (l k)) : E) ∈ interior Dd := by
    intro k
    apply hball
    have hiv : intVec (l k) = intVec ls + ((k : ℕ) : ℝ) • intVec e0 := by
      funext i; simp [intVec, hl]
    set w : Fin d → ℝ := intVec ls - v + ((k : ℕ) : ℝ) • intVec e0 with hw
    have hkey : Pat.tpt (h n) r0 (l k) = WithLp.ofLp y + h n • (Pat.B *ᵥ w) := by
      have hB : Pat.B *ᵥ intVec (l k) = Pat.B *ᵥ v + Pat.B *ᵥ w := by
        rw [← Matrix.mulVec_add, hiv, hw]; congr 1; abel
      unfold PerPattern.tpt
      rw [hB, hBv, smul_add, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ (hh n).ne', one_smul]
      abel
    rw [Metric.mem_ball, dist_eq_norm]
    have hy' : (y : E) = WithLp.toLp 2 (WithLp.ofLp y) := rfl
    have hdiff : (WithLp.toLp 2 (Pat.tpt (h n) r0 (l k)) : E) - y = e (h n • L w) := by
      rw [he_apply, hL_apply, hkey, hy', ← WithLp.toLp_sub]
      congr 1; abel
    rw [hdiff]
    have hwb : ‖w‖ ≤ 1 + M * ‖intVec e0‖ := by
      refine (norm_add_le _ _).trans (add_le_add hfr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.le) (norm_nonneg _)
    calc ‖e (h n • L w)‖ ≤ ‖e‖ * ‖h n • L w‖ := e.le_opNorm _
      _ ≤ ‖e‖ * (h n * (‖L‖ * (1 + M * ‖intVec e0‖))) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hh n)]
          refine mul_le_mul_of_nonneg_left ((L.le_opNorm w).trans ?_) (hh n).le
          exact mul_le_mul_of_nonneg_left hwb (norm_nonneg _)
      _ = h n * Cb := by rw [hCbdef]; ring
      _ < ρ := hn'
  let g : Fin M → Fin (K n) := fun k => (hfull n r0 (l k) (hmem k)).choose
  have hg : Function.Injective g := by
    intro k₁ k₂ hk
    have h1 := (hfull n r0 (l k₁) (hmem k₁)).choose_spec.2
    have h2 := (hfull n r0 (l k₂) (hmem k₂)).choose_spec.2
    have hll : l k₁ = l k₂ := by
      rw [← h1, ← h2]; exact congrArg (lam n) hk
    have := congrFun hll i0
    simp [hl, he0] at this
    exact Fin.ext (by exact_mod_cast this)
  simpa using Fintype.card_le_of_injective g hg

end MLEJets.Periodic
