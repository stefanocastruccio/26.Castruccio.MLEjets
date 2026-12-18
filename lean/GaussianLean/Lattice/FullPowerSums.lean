import Mathlib
import GaussianLean.Lattice.AliasedPowerSums

/-!
# The full lattice power sum `Ψ_b(w) = ∑_{q∈ℤ^d} |w + 2πq|^{-2b}` as a function of `(b, w)`

(MLE-jets paper, `lem:bandmatern` and `ex:globalmatern`, `supp/part3.tex`.)

* `latPowSum b w = Ψ_b(w)`, split as `|w|^{-2b} + latPowTail b w` (`latPowSum_eq`), the tail over `q ≠ 0`;
* `latPowSumD b w = -2log|w||w|^{-2b} + ∑_{q≠0} -2log|w+2πq||w+2πq|^{-2b}`, the `b`-derivative
  (`hasDerivAt_latPowSum`, for `2b > d`, `0 < |w| ≤ π`);
* joint continuity in `(b, w)` on `[b₀, ∞) × ({|w| ≤ π} ∖ {0})`, `2b₀ > d` (`continuousOn_latPowSum`,
  `continuousOn_latPowSumD`), positivity (`latPowSum_pos`);
* uniform bounds of the tails on `{|w| ≤ π}` (`latPowTail_le`, `abs_latPowTailD_le`) and the behaviour at
  `w → 0` along a ray: `t^{2b}Ψ_b(te) → 1` (`tendsto_rpow_mul_latPowSum`), `t^{2b}∂_bΨ_b(te) → +∞`
  (`tendsto_rpow_mul_latPowSumD`), for a unit vector `e`.

The tail estimates reuse the majorants of `Lattice/AliasedPowerSums` (`abs_aliasTerm_le`,
`abs_aliasLogTerm_le`) and the lattice `p`-series `summable_lattice_rpow_all`.
-/

open Metric Set Filter Topology
open scoped Real

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The lattice power sum `Ψ_b(w) = ∑_{q∈ℤ^d} |w + 2πq|^{-2b}` (paper: `lem:bandmatern`). -/
noncomputable def latPowSum (b : ℝ) (w : Freq d) : ℝ :=
  ∑' q : Fin d → ℤ, ‖w + latticePt d (2 * π) q‖ ^ (-(2 * b))

/-- The tail `∑_{q ≠ 0} |w + 2πq|^{-2b}`. -/
noncomputable def latPowTail (b : ℝ) (w : Freq d) : ℝ :=
  ∑' p : {p : Fin d → ℤ // p ≠ 0}, ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b))

/-- The `b`-derivative of the tail, `∑_{q ≠ 0} -2log|w + 2πq| |w + 2πq|^{-2b}`. -/
noncomputable def latPowTailD (b : ℝ) (w : Freq d) : ℝ :=
  ∑' p : {p : Fin d → ℤ // p ≠ 0},
    -2 * Real.log ‖w + latticePt d (2 * π) p‖ * ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b))

/-- The `b`-derivative `∂_bΨ_b(w)`. -/
noncomputable def latPowSumD (b : ℝ) (w : Freq d) : ℝ :=
  -2 * Real.log ‖w‖ * ‖w‖ ^ (-(2 * b)) + latPowTailD b w

@[simp] lemma latticePt_zero_vec (a : ℝ) : latticePt d a 0 = 0 := by
  ext i; simp

/-- The majorant `(1/2)^{-s}|2πp|^{-s}` is summable over `p ≠ 0` for `s > d`. -/
lemma summable_latMaj {s : ℝ} (hs : (d : ℝ) < s) (C : ℝ) :
    Summable fun p : {p : Fin d → ℤ // p ≠ 0} =>
      C * ((1 / 2 : ℝ) ^ (-s) * ‖latticePt d (2 * π) p‖ ^ (-s)) :=
  (((summable_lattice_rpow_all (d := d) Real.two_pi_pos (by linarith : -s < -(d : ℝ))).subtype
    _).mul_left _).mul_left C

lemma tail_term_nonneg (b : ℝ) (w : Freq d) (p : {p : Fin d → ℤ // p ≠ 0}) :
    0 ≤ ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)) := Real.rpow_nonneg (norm_nonneg _) _

/-- Majorant of the tail terms, uniform in `b ≥ b₀ ≥ 0` and `|w| ≤ π`. -/
lemma tail_term_le {b b₀ : ℝ} (hb : b₀ ≤ b) (hb₀ : 0 ≤ b₀) {w : Freq d} (hw : ‖w‖ ≤ π)
    (p : {p : Fin d → ℤ // p ≠ 0}) :
    ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)) ≤
      1 * ((1 / 2 : ℝ) ^ (-(2 * b₀)) * ‖latticePt d (2 * π) p‖ ^ (-(2 * b₀))) := by
  have h1 := one_le_norm_add hw p.2
  have h2 : ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)) ≤ ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b₀)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 := abs_aliasTerm_le (e := fun _ => (1 : ℝ)) (M := 1) (s := 2 * b₀) (fun _ _ => by simp)
    (by linarith) hw p
  have e3 : aliasTerm (fun _ => (1 : ℝ)) (2 * b₀) p w = ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b₀)) := by
    simp [aliasTerm]
  rw [e3, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h3
  linarith

/-- Majorant of the logarithmic tail terms. -/
lemma tail_logterm_le {b b₀ ε : ℝ} (hb : b₀ ≤ b) (hε : 0 < ε) (hεs : ε ≤ 2 * b₀) {w : Freq d}
    (hw : ‖w‖ ≤ π) (p : {p : Fin d → ℤ // p ≠ 0}) :
    ‖-2 * Real.log ‖w + latticePt d (2 * π) p‖ * ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b))‖ ≤
      2 * (1 / ε * ((1 / 2 : ℝ) ^ (-(2 * b₀ - ε)) * ‖latticePt d (2 * π) p‖ ^ (-(2 * b₀ - ε)))) := by
  set v := w + latticePt d (2 * π) p
  have h1 : 1 ≤ ‖v‖ := one_le_norm_add hw p.2
  have hl : 0 ≤ Real.log ‖v‖ := Real.log_nonneg h1
  have h2 : ‖v‖ ^ (-(2 * b)) ≤ ‖v‖ ^ (-(2 * b₀)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 := abs_aliasLogTerm_le (e := fun _ => (1 : ℝ)) (M := 1) (s := 2 * b₀) (fun _ _ => by simp)
    hε hεs hw p
  have e3 : aliasLogTerm (fun _ => (1 : ℝ)) (2 * b₀) p w = Real.log ‖v‖ * ‖v‖ ^ (-(2 * b₀)) := by
    simp [aliasLogTerm, aliasTerm, v]
  rw [e3, abs_of_nonneg (mul_nonneg hl (Real.rpow_nonneg (norm_nonneg _) _))] at h3
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg hl, show |(-2 : ℝ)| = 2 by norm_num]
  have h4 := mul_le_mul_of_nonneg_left h2 hl
  linarith

/-- The exponent `ε = (2b₀ - d)/2` of the logarithmic majorant. -/
lemma latEps {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    0 < (2 * b₀ - d) / 2 ∧ (2 * b₀ - d) / 2 ≤ 2 * b₀ ∧ (d : ℝ) < 2 * b₀ - (2 * b₀ - d) / 2 := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact ⟨by linarith, by linarith, by linarith⟩

lemma summable_tail {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π) :
    Summable fun p : {p : Fin d → ℤ // p ≠ 0} => ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)) := by
  have hb0 : 0 ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  exact Summable.of_nonneg_of_le (tail_term_nonneg b w) (tail_term_le le_rfl hb0 hw)
    (summable_latMaj hb 1)

lemma summable_tailD {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π) :
    Summable fun p : {p : Fin d → ℤ // p ≠ 0} =>
      -2 * Real.log ‖w + latticePt d (2 * π) p‖ * ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)) := by
  obtain ⟨hε, hεs, hds⟩ := latEps hb
  exact Summable.of_norm_bounded ((summable_latMaj hds _).mul_left 2) (tail_logterm_le le_rfl hε hεs hw)

/-- `∑_q f(q) = f(0) + ∑_{q ≠ 0} f(q)` when the sum over `q ≠ 0` converges. -/
lemma tsum_eq_zero_add_tsum_ne {f : (Fin d → ℤ) → ℝ}
    (hf : Summable fun p : {p : Fin d → ℤ // p ≠ 0} => f p) :
    ∑' q, f q = f 0 + ∑' p : {p : Fin d → ℤ // p ≠ 0}, f p := by
  classical
  have hind : ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)).indicator f = Function.update f 0 0 := by
    funext x; by_cases hx : x = 0 <;> simp [hx, Set.indicator, Function.update]
  have h1 : Summable (Function.update f 0 0) := by
    rw [← hind]; exact (summable_subtype_iff_indicator (s := ({(0 : Fin d → ℤ)}ᶜ : Set _))).1 hf
  rw [h1.tsum_eq_add_tsum_ite' 0]
  congr 1
  rw [show (∑' p : {p : Fin d → ℤ // p ≠ 0}, f p) = ∑' x : ({(0 : Fin d → ℤ)}ᶜ : Set _), f x from rfl,
    tsum_subtype]
  exact tsum_congr fun x => by by_cases hx : x = 0 <;> simp [hx]

lemma nonneg_of_dim_lt {b : ℝ} (hb : (d : ℝ) < 2 * b) : 0 ≤ b := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- `Ψ_b(w) = |w|^{-2b} + ∑_{q≠0}|w+2πq|^{-2b}`. -/
lemma latPowSum_eq {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π) :
    latPowSum b w = ‖w‖ ^ (-(2 * b)) + latPowTail b w := by
  unfold latPowSum latPowTail
  rw [tsum_eq_zero_add_tsum_ne (f := fun q => ‖w + latticePt d (2 * π) q‖ ^ (-(2 * b)))
    (summable_tail hb hw)]
  simp

lemma latPowTail_nonneg (b : ℝ) (w : Freq d) : 0 ≤ latPowTail b w :=
  tsum_nonneg fun p => tail_term_nonneg b w p

/-- Uniform bound of the tail on `b ≥ b₀`, `|w| ≤ π`. -/
lemma latPowTail_le {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    ∃ K, ∀ b, b₀ ≤ b → ∀ w : Freq d, ‖w‖ ≤ π → latPowTail b w ≤ K :=
  ⟨_, fun b hb w hw => Summable.tsum_le_tsum (tail_term_le hb (nonneg_of_dim_lt hb₀) hw)
    (summable_tail (by linarith) hw) (summable_latMaj hb₀ 1)⟩

/-- Uniform bound of the derivative tail on `b ≥ b₀`, `|w| ≤ π`. -/
lemma abs_latPowTailD_le {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    ∃ K, ∀ b, b₀ ≤ b → ∀ w : Freq d, ‖w‖ ≤ π → |latPowTailD b w| ≤ K := by
  obtain ⟨hε, hεs, hds⟩ := latEps hb₀
  refine ⟨∑' p : {p : Fin d → ℤ // p ≠ 0}, 2 * (1 / ((2 * b₀ - d) / 2) * ((1 / 2 : ℝ) ^
    (-(2 * b₀ - (2 * b₀ - d) / 2)) * ‖latticePt d (2 * π) p‖ ^ (-(2 * b₀ - (2 * b₀ - d) / 2)))),
    fun b hb w hw => ?_⟩
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded ((summable_latMaj hds _).mul_left 2).hasSum
    (tail_logterm_le hb hε hεs hw)

lemma latPowSum_pos {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    0 < latPowSum b w := by
  rw [latPowSum_eq hb hw]
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (norm_pos_iff.2 hw0) _) (latPowTail_nonneg _ _)

/-- Joint continuity of the tail on `[b₀, ∞) × {|w| ≤ π}`. -/
theorem continuousOn_latPowTail {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    ContinuousOn (fun x : ℝ × Freq d => latPowTail x.1 x.2) (Ici b₀ ×ˢ closedBall 0 π) := by
  refine continuousOn_tsum (f := fun (p : {p : Fin d → ℤ // p ≠ 0}) (x : ℝ × Freq d) =>
      ‖x.2 + latticePt d (2 * π) p‖ ^ (-(2 * x.1))) (fun p => ?_) (summable_latMaj hb₀ 1)
      (fun p x hx => ?_)
  · refine ContinuousOn.rpow (continuous_snd.add continuous_const).norm.continuousOn
      ((continuous_const.mul continuous_fst).neg).continuousOn fun x hx => Or.inl ?_
    exact (norm_add_latticePt_pos (mem_closedBall_zero_iff.1 hx.2) p.2).ne'
  · rw [Real.norm_of_nonneg (tail_term_nonneg _ _ _)]
    exact tail_term_le hx.1 (nonneg_of_dim_lt hb₀) (mem_closedBall_zero_iff.1 hx.2) p

/-- Joint continuity of the derivative tail on `[b₀, ∞) × {|w| ≤ π}`. -/
theorem continuousOn_latPowTailD {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    ContinuousOn (fun x : ℝ × Freq d => latPowTailD x.1 x.2) (Ici b₀ ×ˢ closedBall 0 π) := by
  obtain ⟨hε, hεs, hds⟩ := latEps hb₀
  refine continuousOn_tsum (f := fun (p : {p : Fin d → ℤ // p ≠ 0}) (x : ℝ × Freq d) =>
      -2 * Real.log ‖x.2 + latticePt d (2 * π) p‖ * ‖x.2 + latticePt d (2 * π) p‖ ^ (-(2 * x.1)))
      (fun p => ?_) ((summable_latMaj hds _).mul_left 2)
      (fun p x hx => tail_logterm_le hx.1 hε hεs (mem_closedBall_zero_iff.1 hx.2) p)
  have hne : ∀ x ∈ Ici b₀ ×ˢ closedBall (0 : Freq d) π, ‖x.2 + latticePt d (2 * π) p‖ ≠ 0 :=
    fun x hx => (norm_add_latticePt_pos (mem_closedBall_zero_iff.1 hx.2) p.2).ne'
  have hn : ContinuousOn (fun x : ℝ × Freq d => ‖x.2 + latticePt d (2 * π) p‖)
      (Ici b₀ ×ˢ closedBall 0 π) := (continuous_snd.add continuous_const).norm.continuousOn
  exact (continuousOn_const.mul (hn.log hne)).mul
    (hn.rpow ((continuous_const.mul continuous_fst).neg).continuousOn fun x hx => Or.inl (hne x hx))

/-- The punctured ball `{0 < |w| ≤ π}` in the second factor. -/
noncomputable abbrev latDom (b₀ : ℝ) : Set (ℝ × Freq d) := Ici b₀ ×ˢ (closedBall 0 π \ {0})

lemma latDom_sub (b₀ : ℝ) : (latDom b₀ : Set (ℝ × Freq d)) ⊆ Ici b₀ ×ˢ closedBall 0 π :=
  prod_mono le_rfl sdiff_subset

/-- **Joint continuity of `Ψ_b(w)`** on `[b₀, ∞) × {0 < |w| ≤ π}`, `2b₀ > d`. -/
theorem continuousOn_latPowSum {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    ContinuousOn (fun x : ℝ × Freq d => latPowSum x.1 x.2) (latDom b₀) := by
  have h0 : ContinuousOn (fun x : ℝ × Freq d => ‖x.2‖ ^ (-(2 * x.1))) (latDom b₀) :=
    continuous_snd.norm.continuousOn.rpow ((continuous_const.mul continuous_fst).neg).continuousOn
      fun x hx => Or.inl (norm_ne_zero_iff.2 hx.2.2)
  refine (h0.add ((continuousOn_latPowTail hb₀).mono (latDom_sub b₀))).congr fun x hx => ?_
  exact latPowSum_eq (by linarith [hx.1.out]) (mem_closedBall_zero_iff.1 hx.2.1)

/-- Continuity of `w ↦ Ψ_b(w)` on `{0 < |w| ≤ π}`, `2b > d`. -/
theorem continuousOn_latPowSum_left {b : ℝ} (hb : (d : ℝ) < 2 * b) :
    ContinuousOn (latPowSum b) (closedBall (0 : Freq d) π \ {0}) := by
  have hf : Continuous fun w : Freq d => ((b, w) : ℝ × Freq d) := continuous_const.prodMk continuous_id
  have h := ContinuousOn.comp (g := fun x : ℝ × Freq d => latPowSum x.1 x.2)
    (f := fun w : Freq d => ((b, w) : ℝ × Freq d)) (continuousOn_latPowSum hb) hf.continuousOn
    (fun w hw => ⟨le_refl b, hw⟩)
  exact h

/-- **Joint continuity of `∂_bΨ_b(w)`** on `[b₀, ∞) × {0 < |w| ≤ π}`, `2b₀ > d`. -/
theorem continuousOn_latPowSumD {b₀ : ℝ} (hb₀ : (d : ℝ) < 2 * b₀) :
    ContinuousOn (fun x : ℝ × Freq d => latPowSumD x.1 x.2) (latDom b₀) := by
  have hn : ContinuousOn (fun x : ℝ × Freq d => ‖x.2‖) (latDom b₀) := continuous_snd.norm.continuousOn
  have hne : ∀ x ∈ (latDom b₀ : Set (ℝ × Freq d)), ‖x.2‖ ≠ 0 := fun x hx => norm_ne_zero_iff.2 hx.2.2
  exact ((continuousOn_const.mul (hn.log hne)).mul
    (hn.rpow ((continuous_const.mul continuous_fst).neg).continuousOn fun x hx => Or.inl (hne x hx))).add
    ((continuousOn_latPowTailD hb₀).mono (latDom_sub b₀))

/-- `d/db x^{-2b} = -2 log x · x^{-2b}`. -/
lemma hasDerivAt_rpow_neg_two_mul {x : ℝ} (hx : 0 < x) (b : ℝ) :
    HasDerivAt (fun b => x ^ (-(2 * b))) (-2 * Real.log x * x ^ (-(2 * b))) b := by
  have h1 := (Real.hasStrictDerivAt_const_rpow hx (-(2 * b))).hasDerivAt
  have h2 : HasDerivAt (fun b : ℝ => -(2 * b)) (-(2 * 1)) b := ((hasDerivAt_id b).const_mul 2).neg
  exact (h1.comp b h2).congr_deriv (by ring)

/-- Termwise differentiation of the tail in `b`. -/
theorem hasDerivAt_latPowTail {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π) :
    HasDerivAt (fun b => latPowTail b w) (latPowTailD b w) b := by
  set b₀ := (2 * b + d) / 4
  have hb₀ : (d : ℝ) < 2 * b₀ := by simp only [b₀]; linarith
  have hb₀b : b ∈ Ioi b₀ := by simp only [b₀, mem_Ioi]; linarith
  obtain ⟨hε, hεs, hds⟩ := latEps hb₀
  unfold latPowTail latPowTailD
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : {p : Fin d → ℤ // p ≠ 0}) (b : ℝ) => ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)))
    (g' := fun (p : {p : Fin d → ℤ // p ≠ 0}) (b : ℝ) =>
      -2 * Real.log ‖w + latticePt d (2 * π) p‖ * ‖w + latticePt d (2 * π) p‖ ^ (-(2 * b)))
    ((summable_latMaj hds _).mul_left 2) isOpen_Ioi
    isPreconnected_Ioi (fun p y _ => hasDerivAt_rpow_neg_two_mul (norm_add_latticePt_pos hw p.2) y)
    (fun p y hy => tail_logterm_le (le_of_lt hy) hε hεs hw p) hb₀b (summable_tail hb hw) hb₀b

/-- **`∂_bΨ_b(w) = latPowSumD b w`** for `2b > d`, `0 < |w| ≤ π`. -/
theorem hasDerivAt_latPowSum {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π)
    (hw0 : w ≠ 0) : HasDerivAt (fun b => latPowSum b w) (latPowSumD b w) b := by
  have h := (hasDerivAt_rpow_neg_two_mul (norm_pos_iff.2 hw0) b).add (hasDerivAt_latPowTail hb hw)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show (d : ℝ) / 2 < b by linarith)] with b' hb'
  exact latPowSum_eq (by linarith [hb'.out]) hw

lemma norm_smul_unit {e : Freq d} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) : ‖t • e‖ = t := by
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]

lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => t ^ p) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `t^{2b} K_t → 0` as `t → 0+` for `|K_t| ≤ K` near `0`. -/
lemma tendsto_rpow_mul_bdd {p K : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), |g t| ≤ K) :
    Tendsto (fun t : ℝ => t ^ p * g t) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_nhdsGT_zero hp).mul_const K
  rw [zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hg, self_mem_nhdsWithin] with t ht ht0
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht0) _)]
  exact mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (le_of_lt ht0) _)

lemma eventually_mem_Ioc_pi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 π :=
  Ioc_mem_nhdsGT Real.pi_pos

/-- **Behaviour at `0` along a ray**: `t^{2b}Ψ_b(te) → 1` as `t → 0+`. -/
theorem tendsto_rpow_mul_latPowSum {b : ℝ} (hb : (d : ℝ) < 2 * b) {e : Freq d} (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => t ^ (2 * b) * latPowSum b (t • e)) (𝓝[>] 0) (𝓝 1) := by
  have hb0 : 0 < 2 * b := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hb; linarith
    · have : (0 : ℝ) < d := by exact_mod_cast h
      linarith
  obtain ⟨K, hK⟩ := latPowTail_le hb
  have h1 : Tendsto (fun t : ℝ => 1 + t ^ (2 * b) * latPowTail b (t • e)) (𝓝[>] 0) (𝓝 1) := by
    have := tendsto_rpow_mul_bdd (g := fun t => latPowTail b (t • e)) (K := K) hb0 (by
      filter_upwards [eventually_mem_Ioc_pi] with t ht
      rw [abs_of_nonneg (latPowTail_nonneg _ _)]
      exact hK b le_rfl _ (by rw [norm_smul_unit he ht.1.le]; exact ht.2))
    simpa using this.const_add 1
  refine h1.congr' ?_
  filter_upwards [eventually_mem_Ioc_pi] with t ht
  have hn := norm_smul_unit he ht.1.le
  rw [latPowSum_eq hb (by rw [hn]; exact ht.2), hn, mul_add, Real.rpow_neg ht.1.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht.1 _).ne']

/-- **Behaviour at `0` along a ray**: `t^{2b}∂_bΨ_b(te) → +∞` as `t → 0+`. -/
theorem tendsto_rpow_mul_latPowSumD {b : ℝ} (hb : (d : ℝ) < 2 * b) {e : Freq d} (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => t ^ (2 * b) * latPowSumD b (t • e)) (𝓝[>] 0) atTop := by
  have hb0 : 0 < 2 * b := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hb; linarith
    · have : (0 : ℝ) < d := by exact_mod_cast h
      linarith
  obtain ⟨K, hK⟩ := abs_latPowTailD_le hb
  have h2 := tendsto_rpow_mul_bdd (g := fun t => latPowTailD b (t • e)) (K := K) hb0 (by
      filter_upwards [eventually_mem_Ioc_pi] with t ht
      exact hK b le_rfl _ (by rw [norm_smul_unit he ht.1.le]; exact ht.2))
  have h1 : Tendsto (fun t : ℝ => -2 * Real.log t) (𝓝[>] 0) atTop := by
    have := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop two_pos
    refine this.congr fun t => ?_
    simp only [Function.comp]; ring
  refine (h1.atTop_add h2).congr' ?_
  filter_upwards [eventually_mem_Ioc_pi] with t ht
  have hn := norm_smul_unit he ht.1.le
  have hp : t ^ (2 * b) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
  simp only [latPowSumD]
  rw [hn, Real.rpow_neg ht.1.le, mul_add]
  congr 1
  field_simp

end GaussianLean
