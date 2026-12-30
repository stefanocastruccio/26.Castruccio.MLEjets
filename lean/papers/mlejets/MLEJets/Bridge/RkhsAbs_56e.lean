import Mathlib

/-!
# Evaluation vectors and projections in a Hilbert space

* `exists_eval_56e`: if `|∑ a_i v_i| ≤ C‖∑ a_i e_i‖` for all finite combinations, there is `k` in the closed span of
  the `e_i` with `⟪k, e_i⟫ = v_i` and `‖k‖ ≤ C`; `eval_unique_56e`: it is unique;
* `tendsto_proj_56e`: if every `e_i` is a limit of points of the subspaces `V_n`, the projections onto `V_n` converge
  strongly to the identity on the closed span.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}

/-- The closed linear span of the `e_i`. -/
def clSpan_56e (e : ι → H) : Submodule ℂ H := (Submodule.span ℂ (range e)).topologicalClosure

omit [CompleteSpace H] in
lemma mem_clSpan_56e (e : ι → H) (i : ι) : e i ∈ clSpan_56e e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

instance (e : ι → H) : CompleteSpace (clSpan_56e e) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem exists_eval_56e (e : ι → H) (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : ι →₀ ℂ, ‖a.sum fun i c => c * v i‖ ≤ C * ‖a.sum fun i c => c • e i‖) :
    ∃ k ∈ clSpan_56e e, (∀ i, ⟪k, e i⟫_ℂ = v i) ∧ ‖k‖ ≤ C := by
  set Λ : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ e
  set ev : (ι →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ v
  have hΛ : ∀ a, Λ a = a.sum fun i c => c • e i := fun a => Finsupp.linearCombination_apply ℂ a
  have hev : ∀ a, ev a = a.sum fun i c => c * v i := fun a => Finsupp.linearCombination_apply ℂ a
  have hb : ∀ a, ‖ev a‖ ≤ C * ‖Λ a‖ := fun a => by rw [hΛ, hev]; exact h a
  have hker : LinearMap.ker Λ ≤ LinearMap.ker ev := by
    intro a ha
    have := hb a
    rw [LinearMap.mem_ker.1 ha, norm_zero, mul_zero] at this
    exact LinearMap.mem_ker.2 (norm_le_zero_iff.1 this)
  set f : LinearMap.range Λ →ₗ[ℂ] ℂ := ((LinearMap.ker Λ).liftQ ev hker).comp Λ.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ a, f ⟨Λ a, LinearMap.mem_range_self Λ a⟩ = ev a := fun a => by
    show (LinearMap.ker Λ).liftQ ev hker (Λ.quotKerEquivRange.symm ⟨Λ a, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  set p : Seminorm ℂ H := (normSeminorm ℂ H).comp ((C : ℂ) • LinearMap.id)
  have hp : ∀ x, p x = C * ‖x‖ := fun x => by
    show ‖(C : ℂ) • x‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
  obtain ⟨g, hg, hgb⟩ := Module.Dual.exists_extension_of_le_seminorm (LinearMap.range Λ) f (p := p) (by
    rintro ⟨x, a, rfl⟩
    rw [hf, hp]; exact hb a)
  set G : StrongDual ℂ H := LinearMap.mkContinuous g C (fun x => (hgb x).trans (hp x).le)
  set k' := (InnerProductSpace.toDual ℂ H).symm G
  have hk' : ∀ x, ⟪k', x⟫_ℂ = g x := fun x => InnerProductSpace.toDual_symm_apply
  have hk'n : ‖k'‖ ≤ C := by
    rw [LinearIsometryEquiv.norm_map]; exact LinearMap.mkContinuous_norm_le _ hC _
  refine ⟨(clSpan_56e e).starProjection k', Submodule.starProjection_apply_mem _ _, fun i => ?_,
    (Submodule.norm_starProjection_apply_le _ _).trans hk'n⟩
  have h1 : ⟪k' - (clSpan_56e e).starProjection k', e i⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (mem_clSpan_56e e i)
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [← h1, hk']
  have h2 : Λ (Finsupp.single i 1) = e i := by simp [Λ]
  have h3 := hg ⟨Λ (Finsupp.single i 1), LinearMap.mem_range_self Λ _⟩
  rw [hf] at h3
  simp only [h2] at h3
  rw [h3]; simp [ev]

omit [CompleteSpace H] in
/-- Vectors of the closed span are determined by their inner products with the `e_i`. -/
theorem eval_unique_56e {e : ι → H} {x y : H} (hx : x ∈ clSpan_56e e) (hy : y ∈ clSpan_56e e)
    (h : ∀ i, ⟪x, e i⟫_ℂ = ⟪y, e i⟫_ℂ) : x = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  have hd : x - y ∈ clSpan_56e e := Submodule.sub_mem _ hx hy
  have hcl : IsClosed {z : H | ⟪x - y, z⟫_ℂ = 0} := isClosed_eq (by fun_prop) continuous_const
  have hsp : (Submodule.span ℂ (range e) : Set H) ⊆ {z : H | ⟪x - y, z⟫_ℂ = 0} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; simp [inner_sub_left, h i]
    | zero => simp
    | add a b _ _ ha hb => simp only [mem_ofPred_eq] at *; rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => simp only [mem_ofPred_eq] at *; rw [inner_smul_right, ha, mul_zero]
  exact closure_minimal hsp hcl hd

/-- **Strong convergence of the projections.** -/
theorem tendsto_proj_56e {α : Type*} {l : Filter α} (e : ι → H) (W : α → Submodule ℂ H)
    [∀ a, (W a).HasOrthogonalProjection] (hW : ∀ i, ∃ y : α → H, (∀ᶠ a in l, y a ∈ W a) ∧ Tendsto y l (𝓝 (e i)))
    {x : H} (hx : x ∈ clSpan_56e e) : Tendsto (fun a => (W a).starProjection x) l (𝓝 x) := by
  have hP : ∀ (a : α) (z : H), ‖(W a).starProjection z‖ ≤ ‖z‖ := fun a z => Submodule.norm_starProjection_apply_le _ _
  have hsp : ∀ z ∈ Submodule.span ℂ (range e), Tendsto (fun a => (W a).starProjection z) l (𝓝 z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      obtain ⟨y, hy, hyl⟩ := hW i
      rw [tendsto_iff_norm_sub_tendsto_zero] at hyl ⊢
      have h2 := hyl.const_mul 2
      rw [mul_zero] at h2
      refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) (hy.mono fun a ha => ?_) h2
      have e1 : (W a).starProjection (e i) - e i = (y a - e i) - (W a).starProjection (y a - e i) := by
        rw [map_sub, Submodule.starProjection_eq_self_iff.2 ha]; abel
      rw [e1]
      exact (norm_sub_le _ _).trans (by linarith [hP a (y a - e i)])
    | zero => simpa using tendsto_const_nhds
    | add a b _ _ ha hb => simpa using ha.add hb
    | smul c a _ ha => simpa using ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (show x ∈ closure (Submodule.span ℂ (range e) : Set H) from hx)
    (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hsp z hz) (ε / 3) (by positivity)] with a ha
  rw [dist_eq_norm] at *
  have e1 : (W a).starProjection x - x = (W a).starProjection (x - z) + ((W a).starProjection z - z) - (x - z) := by
    rw [map_sub]; abel
  rw [e1]
  calc _ ≤ ‖(W a).starProjection (x - z)‖ + ‖(W a).starProjection z - z‖ + ‖x - z‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith [hP a (x - z)]

end MLEJets.Bridge
