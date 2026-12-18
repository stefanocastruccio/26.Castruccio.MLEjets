import GaussianLean.Lattice.FoldingEuclid

/-!
# Differentiation of folded symbols in a parameter (input E4 of the MLE-jets inventory)

For a family `t ↦ G_t` of functions on `ℝ^d` (parameter `t` in an open set `S` of a normed space), dominated together
with its parameter derivative by `B(1+|η|)^{-s}`, `s > d`, the folding `t ↦ (G_t)_h(ω) = ∑_q G_t(ω + 2πq/h)` is
differentiable on `S` with the termwise derivative (`hasFDerivAt_tsum_of_isPreconnected` on a ball inside `S`), and is
continuous on `S` when every `t ↦ G_t(η)` is (`continuousOn_tsum`).

* `hasFDerivAt_foldSum_param`: `∂_t (G_t)_h(ω)` exists, and applied to `v` it is the folding of `∂_tG_t(·) v`.
* `continuousOn_foldSum_param`: continuity of `t ↦ (G_t)_h(ω)` on `S`.
* `hasFDerivAt_foldSum_param_of_preconnected`: the general form (preconnected open `S`, value bound at one base point).
* One real parameter: `hasDerivAt_foldSum_param` (corollary), the mean value bound
  `|(g_t)_h-(g_0)_h| ≤ C (w_s)_h |t|` (`foldSum_param_lip`), `|g_h| ≤ C (w_s)_h` (`abs_foldSum_le`), and
  `(w_s)_h ≤ C₁(1,s)` for `0 < h ≤ 1` (`foldSum_wpow_le`).
-/

namespace GaussianLean

open Real Set Filter Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma summable_fold_dom {B s h : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => B * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) :=
  (summable_fold_of_le (C := 1) hh hs (g := fun η => (1 + ‖η‖) ^ (-s)) (fun η => by positivity)
    (fun η => by simp) ω).mul_left B

/-- **Termwise differentiation of the folded symbol in a parameter**, general form: `S` open and preconnected, the
value bound needed only at one base point `x₀ ∈ S`, the derivative bound on `S`. -/
theorem hasFDerivAt_foldSum_param_of_preconnected {S : Set E} (hS : IsOpen S) (hSc : IsPreconnected S)
    {G : E → (Fin d → ℝ) → ℝ} {G' : E → (Fin d → ℝ) → E →L[ℝ] ℝ} {B s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hG : ∀ t ∈ S, ∀ η, HasFDerivAt (fun v => G v η) (G' t η) t) {x₀ : E} (hx₀ : x₀ ∈ S)
    (hGb : ∀ η, |G x₀ η| ≤ B * (1 + ‖η‖) ^ (-s))
    (hG'b : ∀ t ∈ S, ∀ η, ‖G' t η‖ ≤ B * (1 + ‖η‖) ^ (-s)) {t₀ : E} (ht₀ : t₀ ∈ S) (ω : Fin d → ℝ) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun v => foldSum h (G v) ω) L t₀ ∧
      ∀ w, L w = foldSum h (fun η => G' t₀ η w) ω := by
  have hu := summable_fold_dom (B := B) hh hs ω
  have hsum0 : Summable fun q : Fin d → ℤ => G x₀ (ω + (2 * π / h) • intVec q) :=
    Summable.of_norm_bounded hu fun q => by rw [Real.norm_eq_abs]; exact hGb _
  have key := hasFDerivAt_tsum_of_isPreconnected (u := fun q : Fin d → ℤ => B * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s))
    (s := S) (x₀ := x₀) (x := t₀)
    (f := fun q v => G v (ω + (2 * π / h) • intVec q))
    (f' := fun q v => G' v (ω + (2 * π / h) • intVec q)) hu hS hSc (fun q v hv => hG v hv _)
    (fun q v hv => hG'b v hv _) hx₀ hsum0 ht₀
  refine ⟨_, key, fun w => ?_⟩
  have hL : Summable fun q : Fin d → ℤ => G' t₀ (ω + (2 * π / h) • intVec q) :=
    Summable.of_norm_bounded hu fun q => hG'b t₀ ht₀ _
  unfold foldSum
  exact (ContinuousLinearMap.apply ℝ ℝ w).map_tsum hL

/-- **Termwise differentiation of the folded symbol in a parameter** (open `S`, bounds on `S`). -/
theorem hasFDerivAt_foldSum_param {S : Set E} (hS : IsOpen S) {G : E → (Fin d → ℝ) → ℝ}
    {G' : E → (Fin d → ℝ) → E →L[ℝ] ℝ} {B s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hG : ∀ t ∈ S, ∀ η, HasFDerivAt (fun v => G v η) (G' t η) t)
    (hGb : ∀ t ∈ S, ∀ η, |G t η| ≤ B * (1 + ‖η‖) ^ (-s))
    (hG'b : ∀ t ∈ S, ∀ η, ‖G' t η‖ ≤ B * (1 + ‖η‖) ^ (-s)) {t₀ : E} (ht₀ : t₀ ∈ S) (ω : Fin d → ℝ) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun v => foldSum h (G v) ω) L t₀ ∧
      ∀ w, L w = foldSum h (fun η => G' t₀ η w) ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS t₀ ht₀
  exact hasFDerivAt_foldSum_param_of_preconnected Metric.isOpen_ball (convex_ball t₀ ε).isPreconnected hs hh
    (fun t ht => hG t (hball ht)) (Metric.mem_ball_self hε) (hGb t₀ ht₀) (fun t ht => hG'b t (hball ht))
    (Metric.mem_ball_self hε) ω

/-- **Continuity of the folded symbol in a parameter.** -/
theorem continuousOn_foldSum_param {X : Type*} [TopologicalSpace X] {S : Set X} {G : X → (Fin d → ℝ) → ℝ}
    {B s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h) (hG : ∀ η, ContinuousOn (fun v => G v η) S)
    (hGb : ∀ t ∈ S, ∀ η, |G t η| ≤ B * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ) :
    ContinuousOn (fun v => foldSum h (G v) ω) S := by
  unfold foldSum
  exact continuousOn_tsum (fun q => hG _) (summable_fold_dom (B := B) hh hs ω)
    (fun q v hv => by rw [Real.norm_eq_abs]; exact hGb v hv _)

/-! ### One real parameter -/

/-- `|g_h| ≤ C (w_s)_h` from `|g| ≤ C(1+|η|)^{-s}`. -/
theorem abs_foldSum_le {g : (Fin d → ℝ) → ℝ} {C s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hgb : ∀ η, |g η| ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ) :
    |foldSum h g ω| ≤ C * foldSum h (fun η => (1 + ‖η‖) ^ (-s)) ω := by
  have hw := summable_fold_of_le (C := 1) hh hs (g := fun η => (1 + ‖η‖) ^ (-s)) (fun η => by positivity)
    (fun η => by simp) ω
  have hb : Summable fun q : Fin d → ℤ => C * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := hw.mul_left C
  have hsg : Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) :=
    hb.of_norm_bounded fun q => by rw [Real.norm_eq_abs]; exact hgb _
  unfold foldSum
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsg.norm).trans
    (hsg.norm.tsum_le_tsum (fun q => by rw [Real.norm_eq_abs]; exact hgb _) hb)

/-- **Termwise differentiation of the folding in one real parameter** (corollary of
`hasFDerivAt_foldSum_param_of_preconnected` on the ball, base point `0`). -/
theorem hasDerivAt_foldSum_param {g g' : ℝ → (Fin d → ℝ) → ℝ} {C s h ε t₀ : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hg : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ η, HasDerivAt (fun τ => g τ η) (g' t η) t)
    (hgb : ∀ η, |g 0 η| ≤ C * (1 + ‖η‖) ^ (-s))
    (hg'b : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ η, |g' t η| ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ)
    (ht₀ : t₀ ∈ Metric.ball (0 : ℝ) ε) :
    HasDerivAt (fun t => foldSum h (g t) ω) (foldSum h (g' t₀) ω) t₀ := by
  have hε : 0 < ε := Metric.pos_of_mem_ball ht₀
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_foldSum_param_of_preconnected (E := ℝ) Metric.isOpen_ball
    (convex_ball (0 : ℝ) ε).isPreconnected (G := g)
    (G' := fun t η => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' t η)) hs hh
    (fun t ht η => (hg t ht η).hasFDerivAt) (Metric.mem_ball_self hε) hgb
    (fun t ht η => (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) (fun w => by
      simp [Real.norm_eq_abs, mul_comm])).trans (hg'b t ht η)) ht₀ ω
  have := hL.hasDerivAt
  rw [hLw 1] at this
  · simpa using this

/-- **Lipschitz bound of the folding in a parameter**: `|(g_t)_h - (g_0)_h| ≤ C (w_s)_h |t|` on the ball. -/
theorem foldSum_param_lip {g g' : ℝ → (Fin d → ℝ) → ℝ} {C s h ε : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h)
    (hg : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ η, HasDerivAt (fun τ => g τ η) (g' t η) t)
    (hgb : ∀ η, |g 0 η| ≤ C * (1 + ‖η‖) ^ (-s))
    (hg'b : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ η, |g' t η| ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ)
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) ε) :
    |foldSum h (g t) ω - foldSum h (g 0) ω| ≤ C * foldSum h (fun η => (1 + ‖η‖) ^ (-s)) ω * |t| := by
  have hε : 0 < ε := Metric.pos_of_mem_ball ht
  have := (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => foldSum h (g t) ω) (f' := fun t => foldSum h (g' t) ω)
    (fun x hx => (hasDerivAt_foldSum_param hs hh hg hgb hg'b ω hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact abs_foldSum_le hs hh (hg'b x hx) ω) (Metric.mem_ball_self hε) ht
  simpa [Real.norm_eq_abs] using this

/-- `(w_s)_h ≤ C₁(1,s)` everywhere, `0 < h ≤ 1`, `s > d`. -/
theorem foldSum_wpow_le {s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) :
    foldSum h (fun η => (1 + ‖η‖) ^ (-s)) ω ≤ foldOneConst 1 s d := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have := (fold_one (c := 1) (C := 1) one_pos (fun η => (one_mul _).le) (fun η => (one_mul _).ge) hs hh hh1 ω).2
  exact this.trans (mul_le_of_le_one_right (foldOneConst_nonneg zero_le_one) (mEnv_le_one hs0 ω))

end GaussianLean
