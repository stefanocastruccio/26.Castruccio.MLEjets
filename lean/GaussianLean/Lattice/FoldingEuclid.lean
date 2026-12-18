import GaussianLean.Lattice.FoldingGeneral
import GaussianLean.Lattice.Peetre
import GaussianLean.Traces.GramFolding
import GaussianLean.Tapers.GridSlowVariation
import GaussianLean.Elementary.PiLpTransfer
import GaussianLean.Lattice.FoldingValue

/-!
# `lem:fold`(1),(3) transferred to `EuclideanSpace` (input E1 of the MLE-jets inventory)

`lem:fold` is proved on `Fin d → ℝ` with the sup norm (`GaussianLean.Lattice.Folding`, `FoldingGeneral`); the grid
Christoffel bound `christoffel_grid` (`lem:christoffel`, general `F`) and the Part 3 links take the weight `F_h` on
`EuclideanSpace ℝ (Fin d)`, with the ratio bound in the Euclidean norm and the gradient bound `GridGrad`
(`|∇ log F_h| ≤ C_g (1 + dist(ω, Λ_h^*))^{-1}`, Euclidean distance `distH`). Here, for a single density `f` with
`c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`, differentiable with `|∇f| ≤ A w_1 f` (the hypotheses of `lem:fold`
"for any single such density", and of `lem:pc-facts` with `F = f_h`), the Euclidean folding
`foldE h f ω = f_h(ω)` satisfies:

* `measurable_foldSum` (all `h`), `foldSum_pos` (`h > 0`);
* `hasFDerivAt_foldSum_all`: termwise differentiation of `f_h` at **every** point (not only off `Λ_h^*`), for `f`
  differentiable everywhere with `|f|, |∇f| ≤ C(1+|η|_∞)^{-s}` (dominated derivatives on unit balls, Peetre);
* `norm_deriv_log_foldSum_le`: `|∇ log f_h| ≤ A m_1` at every point and for every `h > 0` (each alias satisfies
  `w_1(ω + 2πq/h) ≤ m_1(ω)`);
* `foldE_ratio`: `f_h(ω) ≤ (C₁/c)(1+|ζ|)^s f_h(ω-ζ)` in the Euclidean norm (`lem:fold`(1), `fold_one_shift`);
* `gridGrad_foldE`: `GridGrad (foldE · f) (max 1 √d · A)` (Euclidean distance `distH ≤ √d · dist_∞`);
* `gridFacts_foldE`: the four hypotheses of `christoffel_grid` / `lem:pc-facts` for `F_h = f_h` bundled.

Also the Euclidean-to-sup-norm transfer of the hypotheses (`supBounds_of_euclid`, `supGrad_of_euclid`), so the
paper's Euclidean Assumptions A–B (`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`, `|∇_ω f| ≤ C(1+|ω|)^{-1} f`) feed the
sup-norm library. All class 1.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open Real MeasureTheory Set

variable {d : ℕ}

/-! ### Norms -/

/-- `‖x‖₂ ≤ √d ‖x‖_∞` on `ℝ^d`. -/
lemma norm_toLp_le_sqrt (x : Fin d → ℝ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ≤ √d * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have := norm_le_pi_norm x i
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc √(∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i‖ ^ 2) ≤ √(d * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = √d * ‖x‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg x)]

/-- `‖ω‖₂ ≤ max 1 √d · ‖ω‖_∞` for `ω ∈ EuclideanSpace`. -/
lemma norm_le_sqrt_ofLp (ω : EuclideanSpace ℝ (Fin d)) : ‖ω‖ ≤ max 1 √d * ‖WithLp.ofLp ω‖ := by
  have := norm_toLp_le_sqrt (d := d) (WithLp.ofLp ω)
  simp only [WithLp.toLp_ofLp] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Transfer of the decay bounds** from the Euclidean to the sup norm: if `c(1+|ω|₂)^{-s} ≤ f(ω) ≤ C(1+|ω|₂)^{-s}`
(`s ≥ 0`), then `c K^{-s}(1+|ω|_∞)^{-s} ≤ f ≤ C(1+|ω|_∞)^{-s}`, `K = max 1 √d`. -/
theorem supBounds_of_euclid {f : (Fin d → ℝ) → ℝ} {c C s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) :
    (∀ η, c * (max 1 √d) ^ (-s) * (1 + ‖η‖) ^ (-s) ≤ f η) ∧ (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) := by
  have hK : 1 ≤ max 1 √d := le_max_left _ _
  have hK0 : 0 < max 1 √d := lt_of_lt_of_le one_pos hK
  have hC : ∀ η, 0 ≤ C := fun η => by
    have h1 := (le_trans (by positivity) (hlo η)).trans (hhi η)
    have h2 : 0 < (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by positivity
    by_contra hneg; push Not at hneg; nlinarith
  refine ⟨fun η => (le_trans ?_ (hlo η)), fun η => (hhi η).trans ?_⟩
  · have e1 : ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖ ≤ max 1 √d * ‖η‖ :=
      (norm_toLp_le_sqrt η).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have e2 : 1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖ ≤ max 1 √d * (1 + ‖η‖) := by
      nlinarith [norm_nonneg η]
    have e3 : (max 1 √d * (1 + ‖η‖)) ^ (-s) ≤ (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) :=
      rpow_le_rpow_of_nonpos (by positivity) e2 (by linarith)
    rw [mul_rpow hK0.le (by positivity)] at e3
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e3 hc
  · have e1 : ‖η‖ ≤ ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖ := by
      simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (hC η)

/-! ### Measurability, positivity, termwise differentiation everywhere -/

/-- The folding of a measurable function is measurable (every `h`). -/
theorem measurable_foldSum {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (h : ℝ) : Measurable (foldSum h g) := by
  unfold foldSum
  exact Measurable.tsum fun q => hg.comp (measurable_id.add_const _)

/-- `f_h > 0` for `h > 0` when `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `c > 0`, `s > d`. -/
theorem foldSum_pos {f : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hh : 0 < h) (ω : Fin d → ℝ) : 0 < foldSum h f ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hsum := summable_fold_of_le hh hs hf0 hhi ω
  unfold foldSum
  refine hsum.tsum_pos (fun q => hf0 _) 0 ?_
  simp only [intVec_zero, smul_zero, add_zero]
  exact lt_of_lt_of_le (by positivity) (hlo ω)

/-- **Termwise differentiation of the folded series at every point**: if `g` is differentiable everywhere with
`|g(η)| ≤ C(1+|η|_∞)^{-s}` and `‖g'(η)‖ ≤ C(1+|η|_∞)^{-s}`, `s > d`, then for every `h > 0` and every `ω` (lattice
points included), `g_h` has derivative `∑_q g'(ω + 2πq/h)` at `ω`. Proof: on the unit ball around `ω`, Peetre gives
`‖g'(x + 2πq/h)‖ ≤ 2^s C(1+|ω + 2πq/h|)^{-s}`, summable in `q` (`summable_fold_of_le`); `hasFDerivAt_tsum_of_isPreconnected`. -/
theorem hasFDerivAt_foldSum_all {g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {C s h : ℝ}
    (hs : (d : ℝ) < s) (hh : 0 < h)
    (hg : ∀ η, HasFDerivAt g (g' η) η) (hgb : ∀ η, |g η| ≤ C * (1 + ‖η‖) ^ (-s))
    (hg'b : ∀ η, ‖g' η‖ ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ) :
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hgb 0); simp at this; linarith
  set u : (Fin d → ℤ) → ℝ := fun q => 2 ^ s * C * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s)
  have hu : Summable u := by
    have := summable_fold_of_le (C := 1) hh hs (g := fun η => (1 + ‖η‖) ^ (-s)) (fun η => by positivity)
      (fun η => by simp) ω
    exact this.mul_left (2 ^ s * C)
  -- the pointwise bound on the unit ball
  have hball : ∀ q (x : Fin d → ℝ), x ∈ Metric.ball ω 1 →
      (1 + ‖x + (2 * π / h) • intVec q‖) ^ (-s) ≤ 2 ^ s * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := by
    intro q x hx
    have hp := peetre_rpow (x + (2 * π / h) • intVec q) (ω + (2 * π / h) • intVec q) hs0.le
    have e : x + (2 * π / h) • intVec q - (ω + (2 * π / h) • intVec q) = x - ω := by abel
    rw [e] at hp
    have hxω : ‖x - ω‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have h2 : (1 + ‖x - ω‖) ^ s ≤ 2 ^ s := rpow_le_rpow (by positivity) (by linarith) hs0.le
    exact hp.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hsum0 : Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) := by
    refine Summable.of_norm_bounded (g := fun q => C * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s)) ?_ ?_
    · have := summable_fold_of_le (C := 1) hh hs (g := fun η => (1 + ‖η‖) ^ (-s)) (fun η => by positivity)
        (fun η => by simp) ω
      exact this.mul_left C
    · intro q; rw [Real.norm_eq_abs]; exact hgb _
  have key := hasFDerivAt_tsum_of_isPreconnected (u := u) (s := Metric.ball ω 1) (x₀ := ω) (x := ω)
    (f := fun q x => g (x + (2 * π / h) • intVec q))
    (f' := fun q x => g' (x + (2 * π / h) • intVec q)) hu Metric.isOpen_ball
    (convex_ball ω 1).isPreconnected
    (fun q x _ => (hg _).comp x ((hasFDerivAt_id x).add_const _) |>.congr_fderiv (by simp))
    (fun q x hx => (hg'b _).trans (by
      have := hball q x hx
      calc C * (1 + ‖x + (2 * π / h) • intVec q‖) ^ (-s) ≤ C * (2 ^ s * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s)) :=
            mul_le_mul_of_nonneg_left this hC
        _ = u q := by simp only [u]; ring))
    (Metric.mem_ball_self one_pos) hsum0 (Metric.mem_ball_self one_pos)
  exact key

/-- The dominating bounds of `hasFDerivAt_foldSum_all` from `f ≤ C(1+|η|)^{-s}`, `‖f'‖ ≤ A w_1 f`. -/
lemma fold_dom_bounds {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A C s : ℝ}
    (hf0 : ∀ η, 0 ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hA : 0 ≤ A)
    (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) :
    (∀ η, |f η| ≤ C * max A 1 * (1 + ‖η‖) ^ (-s)) ∧ (∀ η, ‖f' η‖ ≤ C * max A 1 * (1 + ‖η‖) ^ (-s)) := by
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hM : 1 ≤ max A 1 := le_max_right _ _
  refine ⟨fun η => ?_, fun η => ?_⟩
  · rw [abs_of_nonneg (hf0 η)]
    have hp : 0 ≤ (1 + ‖η‖) ^ (-s) := by positivity
    calc f η ≤ C * (1 + ‖η‖) ^ (-s) := hhi η
      _ ≤ C * max A 1 * (1 + ‖η‖) ^ (-s) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hM) hp
  · have hp : 0 ≤ (1 + ‖η‖) ^ (-s) := by positivity
    have hw := wEnv_le_one zero_le_one η
    have hw0 := wEnv_nonneg 1 η
    calc ‖f' η‖ ≤ A * wEnv 1 η * f η := hf' η
      _ ≤ A * 1 * f η := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA) (hf0 η)
      _ ≤ max A 1 * (C * (1 + ‖η‖) ^ (-s)) := by
          rw [mul_one]; exact mul_le_mul (le_max_left _ _) (hhi η) (hf0 η) (by linarith)
      _ = C * max A 1 * (1 + ‖η‖) ^ (-s) := by ring

/-- `w_1(ω + 2πq/h) ≤ m_1(ω)` for every alias (the distance to `Λ_h^*` is at most the norm of any alias). -/
lemma wEnv_one_alias_le_mEnv {h : ℝ} (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    wEnv 1 (ω + (2 * π / h) • intVec q) ≤ mEnv h 1 ω := by
  unfold wEnv mEnv
  have hmem : (2 * π / h) • intVec (-q) ∈ dualLattice (d := d) h := ⟨-q, rfl⟩
  have hD : Metric.infDist ω (dualLattice (d := d) h) ≤ ‖ω + (2 * π / h) • intVec q‖ := by
    have := Metric.infDist_le_dist_of_mem (x := ω) hmem
    rw [dist_eq_norm, intVec_neg, smul_neg, sub_neg_eq_add] at this
    exact this
  exact rpow_le_rpow_of_nonpos (by have := Metric.infDist_nonneg (x := ω) (s := dualLattice (d := d) h); linarith)
    (by linarith) (by norm_num)

/-- **`lem:fold`(3), log-gradient, at every point and every `h > 0`**: under the hypotheses of `fold_three_log_global`
with `f` differentiable everywhere and `‖f'‖ ≤ A w_1 f` everywhere, `log f_h` is differentiable at every `ω` with
derivative `(f_h(ω))⁻¹ ∑_q f'(ω + 2πq/h)` of norm `≤ A m_1(ω)`. -/
theorem norm_deriv_log_foldSum_le {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s h : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hA : 0 ≤ A)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => Real.log (foldSum h f y))
      ((foldSum h f ω)⁻¹ • ∑' q : Fin d → ℤ, f' (ω + (2 * π / h) • intVec q)) ω ∧
    ‖(foldSum h f ω)⁻¹ • ∑' q : Fin d → ℤ, f' (ω + (2 * π / h) • intVec q)‖ ≤ A * mEnv h 1 ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hw1 : ∀ η : Fin d → ℝ, wEnv 1 η ≤ 1 := fun η => wEnv_le_one zero_le_one η
  have hd := hasFDerivAt_foldSum_all (C := C * max A 1) hs hh hf
    (fold_dom_bounds hf0 hhi hA hf').1 (fold_dom_bounds hf0 hhi hA hf').2 ω
  have hpos := foldSum_pos hc hlo hhi hs hh ω
  refine ⟨?_, ?_⟩
  · have := hd.log hpos.ne'
    convert this using 1
  · have hsf := summable_fold_of_le hh hs hf0 hhi ω
    have hsg : Summable fun q : Fin d → ℤ => ‖f' (ω + (2 * π / h) • intVec q)‖ := by
      refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) (hsf.mul_left A)
      calc ‖f' (ω + (2 * π / h) • intVec q)‖ ≤ A * wEnv 1 (ω + (2 * π / h) • intVec q) * f (ω + (2 * π / h) • intVec q) :=
            hf' _
        _ ≤ A * 1 * f (ω + (2 * π / h) • intVec q) := by
            have := hw1 (ω + (2 * π / h) • intVec q); have := hf0 (ω + (2 * π / h) • intVec q)
            have := wEnv_nonneg 1 (ω + (2 * π / h) • intVec q)
            gcongr
        _ = A * f (ω + (2 * π / h) • intVec q) := by ring
    have hb : ‖∑' q : Fin d → ℤ, f' (ω + (2 * π / h) • intVec q)‖ ≤ A * mEnv h 1 ω * foldSum h f ω := by
      calc _ ≤ ∑' q : Fin d → ℤ, ‖f' (ω + (2 * π / h) • intVec q)‖ := norm_tsum_le_tsum_norm hsg
        _ ≤ ∑' q : Fin d → ℤ, A * mEnv h 1 ω * f (ω + (2 * π / h) • intVec q) := by
            refine hsg.tsum_le_tsum (fun q => ?_) (hsf.mul_left _)
            calc ‖f' (ω + (2 * π / h) • intVec q)‖ ≤ A * wEnv 1 (ω + (2 * π / h) • intVec q) * f (ω + (2 * π / h) • intVec q) :=
                  hf' _
              _ ≤ A * mEnv h 1 ω * f (ω + (2 * π / h) • intVec q) := by
                  have := wEnv_one_alias_le_mEnv (h := h) ω q
                  have := hf0 (ω + (2 * π / h) • intVec q)
                  have := wEnv_nonneg 1 (ω + (2 * π / h) • intVec q)
                  gcongr
        _ = A * mEnv h 1 ω * foldSum h f ω := tsum_mul_left
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
    linarith [hb]

/-! ### The Euclidean folding -/

/-- The folded density as a function on `EuclideanSpace ℝ (Fin d)`: `foldE h f ω = f_h(ω)`. -/
def foldE (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := foldSum h f (WithLp.ofLp ω)

/-- `ofLp` as a continuous linear map `EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)`, of norm `≤ 1`. -/
def ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap

@[simp] lemma ofLpCLM_apply (ω : EuclideanSpace ℝ (Fin d)) : ofLpCLM ω = WithLp.ofLp ω := rfl

lemma norm_ofLpCLM_le : ‖(ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ω => by
    rw [one_mul, ofLpCLM_apply]; exact MLEJets.PcLower.norm_ofLp_le ω

/-- `dist(ω, Λ_h^*)₂ ≤ max 1 √d · dist(ω, Λ_h^*)_∞`. -/
lemma distH_le_infDist (h : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    distH h ω ≤ max 1 √d * Metric.infDist (WithLp.ofLp ω) (dualLattice (d := d) h) := by
  have hK0 : 0 < max 1 √d := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [← div_le_iff₀' hK0]
  have hne : (dualLattice (d := d) h).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  refine (Metric.le_infDist hne).2 ?_
  rintro y ⟨q, rfl⟩
  rw [div_le_iff₀' hK0, dist_eq_norm]
  refine (distH_le h ω (-q)).trans ?_
  have e : ω + latticePt d (2 * π / h) (-q) =
      (WithLp.toLp 2 (WithLp.ofLp ω - (2 * π / h) • intVec q) : EuclideanSpace ℝ (Fin d)) := by
    ext i; simp [latticePt, intVec, sub_eq_add_neg, mul_comm]
  rw [e]
  exact (norm_toLp_le_sqrt _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- `m_1(ω)` (sup norm) `≤ max 1 √d · (1 + dist(ω, Λ_h^*)₂)^{-1}`. -/
lemma mEnv_one_le_distH (h : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    mEnv h 1 (WithLp.ofLp ω) ≤ max 1 √d * (1 + distH h ω)⁻¹ := by
  have hK : 1 ≤ max 1 √d := le_max_left _ _
  have hD := distH_le_infDist h ω
  have hI := Metric.infDist_nonneg (x := WithLp.ofLp ω) (s := dualLattice (d := d) h)
  have hH := distH_nonneg h ω
  unfold mEnv
  rw [rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith), ← div_eq_inv_mul,
    div_le_iff₀ (by linarith)]
  nlinarith

/-- **Ratio bound in the Euclidean norm** (`lem:fold`(1), comparison): `f_h(ω) ≤ (C₁/c)(1+|ζ|)^s f_h(ω-ζ)`,
`C₁ = foldOneConst C s d`, for `0 < h ≤ 1`. -/
theorem foldE_ratio {f : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hh : 0 < h) (hh1 : h ≤ 1) (ω ζ : EuclideanSpace ℝ (Fin d)) :
    foldE h f ω ≤ foldOneConst C s d / c * (1 + ‖ζ‖) ^ s * foldE h f (ω - ζ) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have := (fold_one_shift hc hlo hhi hs hh hh1 (WithLp.ofLp (ω - ζ)) (WithLp.ofLp ζ)).2
  have e : WithLp.ofLp (ω - ζ) + WithLp.ofLp ζ = WithLp.ofLp ω := by simp
  rw [e] at this
  unfold foldE
  refine this.trans ?_
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hK : 0 ≤ foldOneConst C s d / c := by
    unfold foldOneConst
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
    have := pi_pos
    positivity
  have hζ : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖ := MLEJets.PcLower.norm_ofLp_le ζ
  have := (foldSum_pos hc hlo hhi hs hh (WithLp.ofLp (ω - ζ))).le
  gcongr

/-- **`GridGrad` for the Euclidean folding**: `|∇ log f_h(ω)| ≤ max 1 √d · A (1 + dist(ω, Λ_h^*))^{-1}` for every
`h > 0` (hypothesis (ii) of `sec:taper`, `lem:fold`(3) on `EuclideanSpace`). -/
theorem gridGrad_foldE {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) :
    TaperGrid.GridGrad (fun h => foldE (d := d) h f) (max 1 √d * A) := by
  have hderiv : ∀ h, 0 < h → ∀ ω : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => Real.log (foldE h f x))
        (((foldSum h f (WithLp.ofLp ω))⁻¹ •
          ∑' q : Fin d → ℤ, f' (WithLp.ofLp ω + (2 * π / h) • intVec q)).comp ofLpCLM) ω := by
    intro h hh ω
    have := (norm_deriv_log_foldSum_le hc hlo hhi hs hh hA hf hf' (WithLp.ofLp ω)).1
    exact this.comp ω ofLpCLM.hasFDerivAt
  refine ⟨fun h hh => ?_, fun h hh ω => ?_⟩
  · intro ω
    have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
    have hd := hasFDerivAt_foldSum_all (C := C * max A 1) hs hh hf
      (fold_dom_bounds hf0 hhi hA hf').1 (fold_dom_bounds hf0 hhi hA hf').2 (WithLp.ofLp ω)
    exact (hd.comp ω ofLpCLM.hasFDerivAt).differentiableAt
  · rw [(hderiv h hh ω).fderiv]
    have hb := (norm_deriv_log_foldSum_le hc hlo hhi hs hh hA hf hf' (WithLp.ofLp ω)).2
    calc _ ≤ ‖(foldSum h f (WithLp.ofLp ω))⁻¹ • ∑' q : Fin d → ℤ, f' (WithLp.ofLp ω + (2 * π / h) • intVec q)‖ *
          ‖(ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * mEnv h 1 (WithLp.ofLp ω) * 1 :=
          mul_le_mul hb norm_ofLpCLM_le (norm_nonneg _) (by have := mEnv_nonneg h 1 (WithLp.ofLp ω); positivity)
      _ ≤ A * (max 1 √d * (1 + distH h ω)⁻¹) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (mEnv_one_le_distH h ω) hA
      _ = max 1 √d * A * (1 + distH h ω)⁻¹ := by ring

/-- **`lem:pc-facts` / `lem:christoffel` hypotheses for `F_h = f_h`** (`lem:fold`(1),(3) on `EuclideanSpace`): for a
single density with `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`, differentiable with `‖f'‖ ≤ A w_1 f`:
`f_h > 0` (`h > 0`), `f_h` measurable (every `h`), the ratio bound `f_h(ω) ≤ (C₁/c)(1+|ζ|)^s f_h(ω-ζ)` (`0 < h ≤ 1`),
and `GridGrad` with `C_g = max 1 √d · A`. -/
theorem gridFacts_foldE {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) :
    (∀ h, 0 < h → ∀ ω, 0 < foldE (d := d) h f ω) ∧ (∀ h, Measurable (foldE (d := d) h f)) ∧
    (∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, foldE h f ω ≤ foldOneConst C s d / c * (1 + ‖ζ‖) ^ s * foldE h f (ω - ζ)) ∧
    TaperGrid.GridGrad (fun h => foldE (d := d) h f) (max 1 √d * A) :=
  ⟨fun _ hh _ => foldSum_pos hc hlo hhi hs hh _,
   fun h => (measurable_foldSum hmeas h).comp (PiLp.continuous_ofLp 2 _).measurable,
   fun _ hh hh1 ω ζ => foldE_ratio hc hlo hhi hs hh hh1 ω ζ,
   gridGrad_foldE hc hlo hhi hs hA hf hf'⟩


/-! ### Square integrability of folded ratios (the folded symbols `s_a = (∂_af)_h / f_h`) -/

lemma foldOneConst_nonneg {C s : ℝ} (hC : 0 ≤ C) : 0 ≤ foldOneConst C s d := by
  unfold foldOneConst
  have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  have := pi_pos
  positivity

/-- **Folded ratios are bounded and square integrable**: if `f, g` are measurable, `c(1+|η|_∞)^{-s} ≤ f ≤
C(1+|η|_∞)^{-s}` (`s > d`) and `|g| ≤ A w_γ f` (`γ ≥ 0`), then for `0 < h ≤ 1` the ratio `g_h / f_h` is bounded by
`A C₁/c` and lies in `L²(S)` for every set `S` of finite measure. -/
theorem memLp_two_foldSum_div {f g : (Fin d → ℝ) → ℝ} {A γ c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hγ : 0 ≤ γ) (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η) (hf : Measurable f) (hg : Measurable g)
    {S : Set (Fin d → ℝ)} (hS : volume S ≠ ⊤) :
    MemLp (fun ω => foldSum h g ω / foldSum h f ω) 2 (volume.restrict S) := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  refine MemLp.of_bound ((measurable_foldSum hg h).div (measurable_foldSum hf h)).aestronglyMeasurable
    (A * (foldOneConst C s d / c)) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have hb := fold_value_div_le hc hlo hhi hlo hhi hs hγ hh hh1 hA hgf ω
  have hm := mEnv_le_one (h := h) hγ ω
  have hC : 0 ≤ C := by
    have := (le_trans (by positivity) (hlo 0)).trans (hhi 0); simp at this; linarith
  have hK : 0 ≤ A * (foldOneConst C s d / c) := mul_nonneg hA (div_nonneg (foldOneConst_nonneg hC) hc.le)
  calc _ ≤ A * (foldOneConst C s d / c) * mEnv h γ ω := hb
    _ ≤ A * (foldOneConst C s d / c) * 1 := mul_le_mul_of_nonneg_left hm hK
    _ = _ := mul_one _

end GaussianLean
