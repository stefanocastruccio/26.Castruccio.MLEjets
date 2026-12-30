import MLEJets.Bridge.PcSymbCore_56a

/-!
# The folded sum is twice continuously differentiable in the parameter (57a)

`contDiffOn_tsum_two_57a`: a series of `C²` functions on an open set whose values and first two derivatives are locally
dominated by a summable sequence is `C²`. `contDiffOn_foldSum_57a`: for `z ↦ F_z(η)` of class `C²` with locally uniform
bounds `B(1+|η|)^{-s}`, `s > d`, on `F_z`, `DF_z`, `D²F_z`, the folded sum `z ↦ ∑_q F_z(ω+2πq/h)` is `C²`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On an open set, a derivative field of class `C^k` makes the function `C^{k+1}`. -/
theorem contDiffOn_of_deriv_57a {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set V} (hT : IsOpen T)
    {g : V → W} {g' : V → V →L[ℝ] W} (k : ℕ) (h1 : ∀ z ∈ T, HasFDerivAt g (g' z) z) (h2 : ContDiffOn ℝ k g' T) :
    ContDiffOn ℝ (k + 1) g T :=
  (contDiffOn_succ_iff_fderiv_of_isOpen hT).2 ⟨fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by exact_mod_cast WithTop.coe_ne_top), h2.congr fun z hz => (h1 z hz).fderiv⟩

theorem hasFDerivAt_tsum_ball_57a {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {z₀ : V}
    {ρ : ℝ} (hρ : 0 < ρ) {g : ι → V → W} {g' : ι → V → V →L[ℝ] W} {u : ι → ℝ} (hu : Summable u)
    (hd : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, HasFDerivAt (g i) (g' i z) z)
    (hb : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, ‖g i z‖ ≤ u i ∧ ‖g' i z‖ ≤ u i) {z : V} (hz : z ∈ Metric.ball z₀ ρ) :
    HasFDerivAt (fun z => ∑' i, g i z) (∑' i, g' i z) z :=
  hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball z₀ ρ).isPreconnected hd
    (fun i z hz => (hb i z hz).2) (Metric.mem_ball_self hρ)
    (Summable.of_norm_bounded hu fun i => (hb i z₀ (Metric.mem_ball_self hρ)).1) hz

theorem contDiffOn_tsum_ball_57a {ι : Type*} {z₀ : V} {ρ : ℝ} (hρ : 0 < ρ) {f : ι → V → ℝ} {f1 : ι → V → V →L[ℝ] ℝ}
    {f2 : ι → V → V →L[ℝ] V →L[ℝ] ℝ} {u : ι → ℝ} (hu : Summable u)
    (hd1 : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, HasFDerivAt (f i) (f1 i z) z)
    (hd2 : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, HasFDerivAt (f1 i) (f2 i z) z)
    (hc : ∀ i, ContinuousOn (f2 i) (Metric.ball z₀ ρ))
    (hb0 : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, ‖f i z‖ ≤ u i) (hb1 : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, ‖f1 i z‖ ≤ u i)
    (hb2 : ∀ i, ∀ z ∈ Metric.ball z₀ ρ, ‖f2 i z‖ ≤ u i) :
    ContDiffOn ℝ 2 (fun z => ∑' i, f i z) (Metric.ball z₀ ρ) := by
  have h2 : ContDiffOn ℝ ((0 : ℕ) + 1) (fun z => ∑' i, f1 i z) (Metric.ball z₀ ρ) :=
    contDiffOn_of_deriv_57a Metric.isOpen_ball 0 (g' := fun z => ∑' i, f2 i z)
      (fun z hz => hasFDerivAt_tsum_ball_57a hρ hu hd2 (fun i z hz => ⟨hb1 i z hz, hb2 i z hz⟩) hz)
      (contDiffOn_zero.2 (continuousOn_tsum hc hu hb2))
  have h1 : ContDiffOn ℝ ((1 : ℕ) + 1) (fun z => ∑' i, f i z) (Metric.ball z₀ ρ) :=
    contDiffOn_of_deriv_57a Metric.isOpen_ball 1 (g' := fun z => ∑' i, f1 i z)
      (fun z hz => hasFDerivAt_tsum_ball_57a hρ hu hd1 (fun i z hz => ⟨hb0 i z hz, hb1 i z hz⟩) hz)
      (h2.of_le (by simp))
  exact h1.of_le (by rw [Nat.cast_one, one_add_one_eq_two])

theorem contDiffOn_tsum_two_57a {ι : Type*} {S : Set V} (hS : IsOpen S) {f : ι → V → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) S)
    (hloc : ∀ z₀ ∈ S, ∃ ρ > 0, Metric.ball z₀ ρ ⊆ S ∧ ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ z ∈ Metric.ball z₀ ρ,
      ‖f i z‖ ≤ u i ∧ ‖fderiv ℝ (f i) z‖ ≤ u i ∧ ‖fderiv ℝ (fderiv ℝ (f i)) z‖ ≤ u i) :
    ContDiffOn ℝ 2 (fun z => ∑' i, f i z) S := by
  intro z₀ hz₀
  obtain ⟨ρ, hρ, hsub, u, hu, hb⟩ := hloc z₀ hz₀
  have hT : IsOpen (Metric.ball z₀ ρ) := Metric.isOpen_ball
  have hcd1 : ∀ i, ContDiffOn ℝ 1 (fderiv ℝ (f i)) (Metric.ball z₀ ρ) := fun i =>
    ContDiffOn.fderiv_of_isOpen (m := 1) (n := 2) ((hf i).mono hsub) hT (by rw [one_add_one_eq_two])
  have hF := contDiffOn_tsum_ball_57a (f1 := fun i => fderiv ℝ (f i)) (f2 := fun i => fderiv ℝ (fderiv ℝ (f i))) hρ hu
    (fun i z hz => ((((hf i).mono hsub).contDiffAt (hT.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt)
    (fun i z hz => (((hcd1 i).contDiffAt (hT.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt)
    (fun i => (hcd1 i).continuousOn_fderiv_of_isOpen hT le_rfl)
    (fun i z hz => (hb i z hz).1) (fun i z hz => (hb i z hz).2.1) (fun i z hz => (hb i z hz).2.2)
  exact (hF.contDiffAt (hT.mem_nhds (Metric.mem_ball_self hρ))).contDiffWithinAt

/-- `∑_q (1+|ω+2πq/h|)^{-s} < ∞`, `s > d`. -/
theorem summable_alias_57a {s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := by
  have h1 := (foldgen (E := ℝ) (g := fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-s)) (f := fun η => (1 + ‖η‖) ^ (-s))
    (W := fun _ => 1) (Wh := fun _ => 1) (c := 1) (C := 1) (s := s) (a := 0) (CW := 1) one_pos (fun η => by simp)
    (fun η => by simp) le_rfl (by simpa using hs) hh hh1 (foldAdmissible_one (d := d) (h := h))
    (fun η => by rw [one_mul, Real.norm_of_nonneg (by positivity)]) ω).1
  exact h1.congr fun q => Real.norm_of_nonneg (by positivity)

theorem contDiffOn_foldSum_57a {S : Set V} (hS : IsOpen S) {F : V → (Fin d → ℝ) → ℝ}
    (hF : ∀ η, ContDiffOn ℝ 2 (fun z => F z η) S)
    (hloc : ∀ z₀ ∈ S, ∃ ρ > 0, Metric.ball z₀ ρ ⊆ S ∧ ∃ B s : ℝ, (d : ℝ) < s ∧ ∀ z ∈ Metric.ball z₀ ρ, ∀ η,
      ‖F z η‖ ≤ B * (1 + ‖η‖) ^ (-s) ∧ ‖fderiv ℝ (fun z => F z η) z‖ ≤ B * (1 + ‖η‖) ^ (-s) ∧
      ‖fderiv ℝ (fderiv ℝ fun z => F z η) z‖ ≤ B * (1 + ‖η‖) ^ (-s))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) : ContDiffOn ℝ 2 (fun z => foldSum h (F z) ω) S := by
  refine contDiffOn_tsum_two_57a hS (fun q => hF _) fun z₀ hz₀ => ?_
  obtain ⟨ρ, hρ, hsub, B, s, hs, hb⟩ := hloc z₀ hz₀
  exact ⟨ρ, hρ, hsub, _, (summable_alias_57a hs hh hh1 ω).mul_left B, fun q z hz => hb z hz _⟩

end MLEJets.Bridge
