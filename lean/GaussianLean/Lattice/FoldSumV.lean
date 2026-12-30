import GaussianLean.Lattice.TsumDerivSymb

/-!
# Vector-valued folded lattice sums

The folding `g_h(ω) = ∑_{q ∈ ℤ^d} g(ω + 2πq/h)` for `g` with values in a Banach space `F` (`foldSumV`; for `F = ℝ` it
is `foldSum` by definition), used for derivative fields (`F = E →L[ℝ] ℝ`) of folded symbols.

* `foldSumV_apply`: `(g_h(ω)) v = (g(·) v)_h(ω)` for a dominated `CLM`-valued `g`;
* `norm_foldSumV_le`: `‖g_h(ω)‖ ≤ k_h(ω)` when `‖g‖ ≤ k ≤ B(1+|·|)^{-s}`, `s > d`;
* `hasFDerivAt_foldSumV_param`: termwise differentiation in a parameter, with the derivative the folding of the
  derivatives (`hasFDerivAt_tsum_of_isPreconnected` on a ball);
* `continuousOn_foldSumV_param`: continuity in a parameter (`continuousOn_tsum`);
* `aestronglyMeasurable_clm_of_apply`: a `CLM`-valued map on a finite-dimensional space is a.e. strongly measurable
  when all its applications are;
* `measurable_apply_of_hasFDerivAt`: a parameter derivative `x ↦ ∂_p g(p₀,x) v` of functions measurable near `p₀` is
  measurable (limit of difference quotients, `measurable_of_tendsto_metrizable`);
* `norm_clm_pi_le`, `norm_clm_euclid_prod_le`: operator-norm bounds through the coordinate vectors.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

set_option linter.unusedSectionVars false

open Real Set Filter Topology MeasureTheory

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The folding of an `F`-valued function: `g_h(ω) = ∑_q g(ω + (2π/h)q)`. -/
noncomputable def foldSumV (h : ℝ) (g : (Fin d → ℝ) → F) (ω : Fin d → ℝ) : F :=
  ∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q)

lemma foldSum_eq_foldSumV (h : ℝ) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : foldSum h g ω = foldSumV h g ω := rfl

lemma summable_norm_foldV {g : (Fin d → ℝ) → F} {B s h : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s)
    (hg : ∀ ξ, ‖g ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-s)) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hg _) (summable_fold_dom hh hs ω)

/-- `(g_h(ω)) v = (g(·) v)_h(ω)` for a dominated `CLM`-valued `g`. -/
lemma foldSumV_apply [CompleteSpace F] {g : (Fin d → ℝ) → E →L[ℝ] F} {B s h : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s)
    (hg : ∀ ξ, ‖g ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-s)) (ω : Fin d → ℝ) (v : E) :
    foldSumV h g ω v = foldSumV h (fun ξ => g ξ v) ω := by
  unfold foldSumV
  exact (ContinuousLinearMap.apply ℝ F v).map_tsum (summable_norm_foldV hh hs hg ω).of_norm

/-- `‖g_h(ω)‖ ≤ k_h(ω)` when `‖g‖ ≤ k ≤ B(1+|·|)^{-s}`, `s > d`. -/
lemma norm_foldSumV_le {g : (Fin d → ℝ) → F} {k : (Fin d → ℝ) → ℝ} {B s h : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s)
    (hgk : ∀ ξ, ‖g ξ‖ ≤ k ξ) (hk : ∀ ξ, k ξ ≤ B * (1 + ‖ξ‖) ^ (-s)) (ω : Fin d → ℝ) :
    ‖foldSumV h g ω‖ ≤ foldSum h k ω := by
  have hks : Summable fun q : Fin d → ℤ => k (ω + (2 * π / h) • intVec q) :=
    Summable.of_nonneg_of_le (fun _ => (norm_nonneg _).trans (hgk _)) (fun _ => hk _) (summable_fold_dom hh hs ω)
  exact (norm_tsum_le_tsum_norm (summable_norm_foldV hh hs (fun ξ => (hgk ξ).trans (hk ξ)) ω)).trans
    (Summable.tsum_le_tsum (fun _ => hgk _) (summable_norm_foldV hh hs (fun ξ => (hgk ξ).trans (hk ξ)) ω) hks)

/-- **Termwise differentiation of an `F`-valued folded symbol in a parameter**: on an open `S` with value and
derivative dominated by `B(1+|η|)^{-s}`, `s > d`, the derivative at `t₀ ∈ S` is the folding of the derivatives. -/
theorem hasFDerivAt_foldSumV_param [CompleteSpace F] {S : Set E} (hS : IsOpen S) {G : E → (Fin d → ℝ) → F}
    {G' : E → (Fin d → ℝ) → E →L[ℝ] F} {B s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hG : ∀ t ∈ S, ∀ η, HasFDerivAt (fun v => G v η) (G' t η) t)
    (hGb : ∀ t ∈ S, ∀ η, ‖G t η‖ ≤ B * (1 + ‖η‖) ^ (-s))
    (hG'b : ∀ t ∈ S, ∀ η, ‖G' t η‖ ≤ B * (1 + ‖η‖) ^ (-s)) {t₀ : E} (ht₀ : t₀ ∈ S) (ω : Fin d → ℝ) :
    HasFDerivAt (fun v => foldSumV h (G v) ω) (foldSumV h (G' t₀) ω) t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS t₀ ht₀
  have hu := summable_fold_dom (B := B) hh hs ω
  exact hasFDerivAt_tsum_of_isPreconnected (u := fun q : Fin d → ℤ => B * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s))
    (s := Metric.ball t₀ ε) (x₀ := t₀) (x := t₀) (f := fun q v => G v (ω + (2 * π / h) • intVec q))
    (f' := fun q v => G' v (ω + (2 * π / h) • intVec q)) hu Metric.isOpen_ball (convex_ball t₀ ε).isPreconnected
    (fun q v hv => hG v (hball hv) _) (fun q v hv => hG'b v (hball hv) _) (Metric.mem_ball_self hε)
    (Summable.of_norm_bounded hu fun q => hGb t₀ ht₀ _) (Metric.mem_ball_self hε)

/-- **Continuity of an `F`-valued folded symbol in a parameter.** -/
theorem continuousOn_foldSumV_param [CompleteSpace F] {X : Type*} [TopologicalSpace X] {S : Set X}
    {G : X → (Fin d → ℝ) → F} {B s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hG : ∀ η, ContinuousOn (fun v => G v η) S) (hGb : ∀ t ∈ S, ∀ η, ‖G t η‖ ≤ B * (1 + ‖η‖) ^ (-s))
    (ω : Fin d → ℝ) : ContinuousOn (fun v => foldSumV h (G v) ω) S :=
  continuousOn_tsum (fun _ => hG _) (summable_fold_dom (B := B) hh hs ω) (fun _ t ht => hGb t ht _)

/-- **A `CLM`-valued map on a finite-dimensional space is a.e. strongly measurable when its applications are**
(expansion in a basis). -/
theorem aestronglyMeasurable_clm_of_apply [FiniteDimensional ℝ E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → E →L[ℝ] ℝ} (h : ∀ v, AEStronglyMeasurable (fun x => φ x v) μ) : AEStronglyMeasurable φ μ := by
  set b := Module.finBasis ℝ E
  have hφ : φ = fun x => ∑ i, φ x (b i) • LinearMap.toContinuousLinearMap (b.coord i) := by
    funext x; ext v
    calc φ x v = φ x (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp [mul_comm]
  rw [hφ]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h (b i)).smul_const _

/-- **Measurability of a parameter derivative**: if `p ↦ g(p,x)` has derivative `L x` at `p₀` for every `x` and
`g(p,·)` is measurable for `p` near `p₀`, then `x ↦ L x v` is measurable (limit of difference quotients along
`p₀ + v/(k+1)`). -/
theorem measurable_apply_of_hasFDerivAt {α : Type*} [MeasurableSpace α] {g : E → α → ℝ} {L : α → E →L[ℝ] ℝ}
    {p₀ : E} (hd : ∀ x, HasFDerivAt (fun p => g p x) (L x) p₀) (hm : ∀ᶠ p in 𝓝 p₀, Measurable (g p)) (v : E) :
    Measurable fun x => L x v := by
  have ht0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun k => by
      simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  have hpt : Tendsto (fun k : ℕ => p₀ + (1 / ((k : ℝ) + 1)) • v) atTop (𝓝 p₀) := by
    have := tendsto_const_nhds (x := p₀) |>.add (ht0.smul_const v)
    simpa using this
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hpt.eventually hm)
  refine measurable_of_tendsto_metrizable (f := fun k x => (1 / (((k + K : ℕ) : ℝ) + 1))⁻¹ *
    (g (p₀ + (1 / (((k + K : ℕ) : ℝ) + 1)) • v) x - g p₀ x)) (fun k => ?_) ?_
  · exact ((hK (k + K) le_add_self).sub hm.self_of_nhds).const_mul _
  · rw [tendsto_pi_nhds]; intro x
    have hda : HasDerivAt (fun t : ℝ => g (p₀ + t • v) x) (L x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => p₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
      have hd' : HasFDerivAt (fun p => g p x) (L x) (p₀ + (0 : ℝ) • v) := by simpa using hd x
      have := hd'.comp_hasDerivAt (0 : ℝ) h1
      simpa [Function.comp_def] using this
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hda).comp (ht.comp (tendsto_add_atTop_nat K))
    simpa [Function.comp_def] using this

/-- `‖T‖ ≤ ∑ₐ ‖T eₐ‖` for `T` on `Fin q → ℝ` (sup norm). -/
lemma norm_clm_pi_le {q : ℕ} (T : (Fin q → ℝ) →L[ℝ] F) : ‖T‖ ≤ ∑ a, ‖T (Pi.single a 1)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : T v = ∑ a, v a • T (Pi.single a 1) := by
    conv_lhs => rw [show v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) by
      ext b; simp [Pi.single_apply]]
    simp [map_sum, map_smul]
  rw [hv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg _)

/-- `‖D‖ ≤ ∑ₐ ‖D(eₐ,0)‖ + ‖D ∘ inr‖` for `D` on `ℝ^q × G` (Euclidean first factor). -/
lemma norm_clm_euclid_prod_le {q : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : (EuclideanSpace ℝ (Fin q) × G) →L[ℝ] F) :
    ‖D‖ ≤ ∑ a, ‖D (EuclideanSpace.single a 1, 0)‖ + ‖D.comp (ContinuousLinearMap.inr ℝ _ G)‖ := by
  refine D.opNorm_le_bound (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)) fun p => ?_
  have h1 : p.1 = ∑ a, p.1 a • EuclideanSpace.single a 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr p.1]
    simp
  have hp : D p = ∑ a, p.1 a • D (EuclideanSpace.single a 1, 0) + D.comp (ContinuousLinearMap.inr ℝ _ G) p.2 := by
    have e1 : p = (p.1, 0) + (0, p.2) := by simp
    have e2 : D (p.1, 0) = ∑ a, p.1 a • D (EuclideanSpace.single a 1, 0) := by
      have : D (p.1, 0) = D.comp (ContinuousLinearMap.inl ℝ _ G) p.1 := rfl
      rw [this]
      conv_lhs => rw [h1]
      rw [map_sum]
      simp [map_smul]
    rw [e1, map_add, e2]
    simp
  rw [hp, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)) ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le p.1 a).trans (norm_fst_le p)) (norm_nonneg _)
  · exact ((D.comp _).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))

end GaussianLean
