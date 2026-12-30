import MLEJets.Bridge.RepMatConcl

/-!
# Bridge 1, part (c), `L²(C_h)` form, with the first-order nuisance bounds at the endpoint only

`L2Rep.conditions_c_of_hyps` (`MLEJets.Bridge.L2ConditionsC`) takes `HN1seg`, the first-order bounds of (N) along the
whole segment `{0} × [η₀,η]` of the representation itself, and uses them only through their integrated form
(`nuis_integrated`): `|r_{0,η}| ≤ Kw'` and `|∂ₐr_{0,η} - ∂ₐr_{0,η₀}| ≤ ‖η-η₀‖Mₐw'`. Here that integrated form is the
hypothesis (`HN1end`), so that it can be obtained from a density that agrees with the model only at `η₀` and `η`
(the proof of `thm:nuislan`, `ass:H`: the bounds along `[η₀,η] ⊆ H'` come from `ass:H`(i) for `f` on `H'`, while
the model of Assumptions A–B is only read on `H`).

* `L2Rep.HN1end`, `L2Rep.HN1seg.toEnd` (`nuis_integrated`);
* `trace_Eeta_le_end`, `tendsto_trace_Beta_sub_end`, `tendsto_trace_D_mul_Eeta_end` (items 2, 4, 5, proofs of
  `L2ConditionsC` with the integrated bounds as input);
* `L2Rep.HypCMe`, `L2Rep.conditions_c_of_hypsE`, `L2Rep.repMatConclE`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] (R : L2Rep q N m X)

/-- **The first-order bounds of (N) at the endpoint `η`** (the conclusion of `nuis_integrated`):
`|r_{0,η}| ≤ Kw'` and `|∂ₐr_{0,η} - ∂ₐr_{0,η₀}| ≤ ‖η-η₀‖Mₐw'` for all large `n`, pointwise in `x`. -/
def HN1end (w : ℝ → ℝ) (η : N) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ x, |R.r n 0 η x| ≤ K * w (R.ρ n x) ∧
    ∀ a, |R.dr n a 0 η x - R.dr n a 0 R.η₀ x| ≤ ‖η - R.η₀‖ * (R.M n a x * w (R.ρ n x))

/-- `HN1seg` gives `HN1end` (`nuis_integrated`). -/
lemma HN1seg.toEnd {w : ℝ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {η : N} (hN : R.HN1seg w η) : R.HN1end w η :=
  R.nuis_integrated hw0 hN

/-- **Item 2**: `tr(E_{0,η}²) ≤ ∫(r^η)²Π dν ≤ C` for large `n`. -/
theorem trace_Eeta_le_end {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {η : N} (hRC : R.RegC η) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hN : R.HN1end w η) : ∃ CE, ∀ᶠ n in atTop, (R.Eeta n η * R.Eeta n η).trace ≤ CE := by
  obtain ⟨K, hK, hKev⟩ := hN
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ * K ^ 2 + C₀ * (K ^ 2 * τ 1), ?_⟩
  filter_upwards [h5.2, hKev, hτ] with n h5n hKn hτn
  have hr2 : ∀ x, R.r n 0 η x ^ 2 ≤ K ^ 2 * w (R.ρ n x) ^ 2 := fun x => by
    have h := (hKn x).1; rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hw1 : ∀ x, w (R.ρ n x) ^ 2 ≤ 1 := fun x => by have := hw.1 (R.ρ n x); nlinarith
  have hrK : ∀ x, |R.r n 0 η x| ≤ K := fun x =>
    (hKn x).1.trans (by nlinarith [(hw.1 (R.ρ n x)).2, (hw.1 (R.ρ n x)).1])
  have hb : BddSymb (R.ν n) (R.r n 0 η) K := ⟨hRC.2.1 n, ae_of_all _ hrK⟩
  have hb2 : BddSymb (R.ν n) (fun x => R.r n 0 η x ^ 2) (K ^ 2) :=
    ⟨(hRC.2.1 n).pow 2, ae_of_all _ fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hrK x) 2⟩
  refine (trace_sq_l2Mat_le (R.ortho n) hb).trans ?_
  rw [R.integral_split (hRC.1 n) 1 (integrable_bdd_mul_chrW (R.ortho n) hb2)]
  obtain ⟨hint, hτ1⟩ := hτn 1 le_rfl
  refine add_le_add ?_ ?_
  · have := (h5n 1 le_rfl).1 (fun x => R.r n 0 η x ^ 2) (K ^ 2) (sq_nonneg _) fun x _ => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hr2 x, hw1 x, sq_nonneg K]
    simp only [abs_pow, sq_abs, one_pow, mul_one] at this
    exact this
  · have hi : Integrable (fun x => R.r n 0 η x ^ 2) ((R.ν n).restrict {x | 1 < R.ρ n x}) :=
      (hint.const_mul (K ^ 2)).mono' ((hRC.2.1 n).restrict.pow 2)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hr2 x)
    refine ((h5n 1 le_rfl).2 _ hi).trans (mul_le_mul_of_nonneg_left ?_ h5.1)
    calc ∫ x in {x | 1 < R.ρ n x}, R.r n 0 η x ^ 2 ∂R.ν n
        ≤ ∫ x in {x | 1 < R.ρ n x}, K ^ 2 * w (R.ρ n x) ^ 2 ∂R.ν n :=
          integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hint.const_mul _) (ae_of_all _ hr2)
      _ = K ^ 2 * ∫ x in {x | 1 < R.ρ n x}, w (R.ρ n x) ^ 2 ∂R.ν n := integral_const_mul _ _
      _ ≤ K ^ 2 * τ 1 := mul_le_mul_of_nonneg_left hτ1 (sq_nonneg _)


/-- **Item 4**: `tr((B_a(η) - Dₐ)²) ≤ ∫(∂ₐr_{0,η} - ∂ₐr_{0,η₀})²Π dν → 0`, splitting at `ρ = A`. -/
theorem tendsto_trace_Beta_sub_end {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {η : N} (hR : R.Reg) (hRC : R.RegC η)
    (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w) (hN : R.HN1end w η)
    (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) (a : Fin q) :
    Tendsto (fun n => ((R.Beta n a η - R.D n a) * (R.Beta n a η - R.D n a)).trace) atTop (𝓝 0) := by
  obtain ⟨K, -, hKev⟩ := hN
  obtain ⟨C4, hC4⟩ := h4.2.1
  set Dd := ‖η - R.η₀‖
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => ?_) fun ε hε => ?_
  · have h : (R.Beta n a η - R.D n a)ᵀ = R.Beta n a η - R.D n a := by
      rw [transpose_sub, R.Beta_symm, R.D_symm]
    rw [← hs2_of_symm h]; exact hs2_nonneg _
  set δw := ε / (2 * (Dd ^ 2 * |C4| + 1)) with hδwdef
  have hδw : 0 < δw := by positivity
  have hw2 : Tendsto (fun x => w x ^ 2) atTop (𝓝 0) := by simpa using hw.2.1.pow 2
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hw2.eventually (gt_mem_nhds hδw))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  set Y := C₀ * A ^ d * Dd ^ 2
  have hY : 0 ≤ Y := by have := h5.1; positivity
  set εM := min 1 (ε / (2 * (Y + 1)))
  have hεM : 0 < εM := lt_min one_pos (by positivity)
  filter_upwards [h5.2, hKev, hC4, h4.2.2.2 a A εM hεM, hR.2.2, hE0] with n h5n hKn hC4n hMn hRn hEn
  have hE' := hEn 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl
  obtain ⟨⟨Bm, hBm⟩, hM2, -⟩ := hRn a
  have hM0 : ∀ x, 0 ≤ R.M n a x := h4.1 n a
  set δ : X → ℝ := fun x => R.dr n a 0 η x - R.dr n a 0 R.η₀ x with hδdef
  have hδ : ∀ x, |δ x| ≤ Dd * (R.M n a x * w (R.ρ n x)) := fun x => (hKn x).2 a
  have hδB : ∀ x, |δ x| ≤ Dd * Bm := fun x => (hδ x).trans (mul_le_mul_of_nonneg_left
    (by nlinarith [hw.1 (R.ρ n x), hM0 x, hBm x]) (norm_nonneg _))
  have hd0 : BddSymb (R.ν n) (R.dr n a 0 R.η₀) Bm := R.bdd_dr0 hE' (hR.2.1 n a) hBm
  have hd1 : BddSymb (R.ν n) (R.dr n a 0 η) (Dd * Bm + Bm) := ⟨hRC.2.2 n a, ae_of_all _ fun x => by
    have e : R.dr n a 0 η x = δ x + R.dr n a 0 R.η₀ x := by simp [hδdef]
    rw [e]; exact (abs_add_le _ _).trans (add_le_add (hδB x) (((hE' x).2.2.1 a).trans (hBm x)))⟩
  have hδb : BddSymb (R.ν n) δ (Dd * Bm) := ⟨(hRC.2.2 n a).sub (hR.2.1 n a), ae_of_all _ hδB⟩
  have hδ2b : BddSymb (R.ν n) (fun x => δ x ^ 2) ((Dd * Bm) ^ 2) :=
    ⟨hδb.meas.pow 2, ae_of_all _ fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hδB x) 2⟩
  have hsub : R.Beta n a η - R.D n a = l2Mat (R.ν n) (R.φ n) δ := (l2Mat_sub (R.ortho n) hd1 hd0).symm
  have hδ2 : ∀ x, δ x ^ 2 ≤ Dd ^ 2 * (R.M n a x ^ 2 * w (R.ρ n x) ^ 2) := fun x => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hδ x) 2
    rw [sq_abs] at this
    calc δ x ^ 2 ≤ _ := this
      _ = _ := by ring
  rw [hsub]
  refine (trace_sq_l2Mat_le (R.ortho n) hδb).trans ?_
  rw [R.integral_split (hRC.1 n) A (integrable_bdd_mul_chrW (R.ortho n) hδ2b)]
  have p1 : ∫ x in {x | R.ρ n x ≤ A}, δ x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ε / 2 := by
    have hb := (h5n A hA1).1 (fun x => δ x ^ 2) (Dd ^ 2 * εM ^ 2) (by positivity) fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _)]
      refine (hδ2 x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have hM := hMn x hx
      have hw1 := hw.1 (R.ρ n x)
      have : R.M n a x ^ 2 ≤ εM ^ 2 := pow_le_pow_left₀ (hM0 x) hM 2
      have : w (R.ρ n x) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (R.M n a x), sq_nonneg (w (R.ρ n x))]
    simp only [abs_pow, sq_abs] at hb
    refine hb.trans ?_
    have h1 : εM ≤ 1 := min_le_left _ _
    have h2 : εM ≤ ε / (2 * (Y + 1)) := min_le_right _ _
    have h3' : (Y + 1) * (ε / (2 * (Y + 1))) = ε / 2 := by field_simp
    calc C₀ * A ^ d * (Dd ^ 2 * εM ^ 2) = Y * εM ^ 2 := by ring
      _ ≤ Y * εM := by gcongr; nlinarith
      _ ≤ (Y + 1) * (ε / (2 * (Y + 1))) := by nlinarith
      _ = ε / 2 := h3'
  have hT : MeasurableSet {x | A < R.ρ n x} := measurableSet_lt measurable_const (hRC.1 n)
  have p2 : ∫ x in {x | A < R.ρ n x}, δ x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ε / 2 := by
    calc ∫ x in {x | A < R.ρ n x}, δ x ^ 2 * chrW (R.φ n) x ∂R.ν n
        ≤ ∫ x in {x | A < R.ρ n x}, Dd ^ 2 * δw * (R.M n a x ^ 2 * chrW (R.φ n) x) ∂R.ν n := by
          refine setIntegral_mono_on (integrable_bdd_mul_chrW (R.ortho n) hδ2b).integrableOn
            (hM2.const_mul _).integrableOn hT fun x hx => ?_
          have hwj : w (R.ρ n x) ^ 2 < δw := hA0 _ ((le_max_left _ _).trans (le_of_lt hx))
          have hPi := chrW_nonneg (R.φ n) x
          have : Dd ^ 2 * (R.M n a x ^ 2 * w (R.ρ n x) ^ 2) ≤ Dd ^ 2 * (R.M n a x ^ 2 * δw) := by gcongr
          calc δ x ^ 2 * chrW (R.φ n) x ≤ Dd ^ 2 * (R.M n a x ^ 2 * w (R.ρ n x) ^ 2) * chrW (R.φ n) x :=
                mul_le_mul_of_nonneg_right (hδ2 x) hPi
            _ ≤ Dd ^ 2 * (R.M n a x ^ 2 * δw) * chrW (R.φ n) x := mul_le_mul_of_nonneg_right this hPi
            _ = _ := by ring
      _ ≤ ∫ x, Dd ^ 2 * δw * (R.M n a x ^ 2 * chrW (R.φ n) x) ∂R.ν n :=
          setIntegral_le_integral (hM2.const_mul _) (ae_of_all _ fun x =>
            mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)))
      _ = Dd ^ 2 * δw * ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := integral_const_mul _ _
      _ ≤ Dd ^ 2 * δw * |C4| := by gcongr; exact (hC4n a).trans (le_abs_self _)
      _ ≤ δw * (Dd ^ 2 * |C4| + 1) := by nlinarith
      _ = ε / 2 := by rw [hδwdef]; field_simp
  linarith

/-- **Item 5**: `tr(DₐE_{0,η}) → 0`, splitting `r^η = r_{≤A} + r_{>A}` (`|tr(DΠr_{≤A}Π)| ≤ ‖D‖C₀A^dK` by (F5) and
(F2); `|tr(DΠr_{>A}Π)| ≤ ‖D‖_HS(C₀K²τ(A))^{1/2}`). -/
theorem tendsto_trace_D_mul_Eeta_end {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {η : N} (h2 : R.HF2 {R.η₀}) (hR : R.Reg)
    (hRC : R.RegC η) (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w) (hN : R.HN1end w η)
    (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) (a : Fin q) :
    Tendsto (fun n => (R.D n a * R.Eeta n η).trace) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKev⟩ := hN
  obtain ⟨CD, hCD⟩ := R.trace_D_sq_le_C hR h4 hE0
  obtain ⟨τ, hτ0, hτ⟩ := hw.2.2
  refine squeeze_zero_norm' (a := fun n => |(R.D n a * R.Eeta n η).trace|)
    (Eventually.of_forall fun n => le_of_eq (Real.norm_eq_abs _)) ?_
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => abs_nonneg _) fun ε hε => ?_
  set Y := |CD| * C₀ * K ^ 2
  have hY : 0 ≤ Y := by have := h5.1; positivity
  set δ := ε ^ 2 / (4 * (Y + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hτ0.eventually (gt_mem_nhds hδ))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hτA : τ A < δ := hA0 A (le_max_left _ _)
  have hDn : Tendsto (fun n => ‖R.D n a‖ * (C₀ * A ^ d * K)) atTop (𝓝 0) := by
    simpa using (R.tendsto_norm_D h2 a).mul_const (C₀ * A ^ d * K)
  filter_upwards [h5.2, hKev, hCD, hτ, hDn.eventually (gt_mem_nhds (half_pos hε))]
    with n h5n hKn hCDn hτn hDnn
  set r := R.r n 0 η
  set S := {x | R.ρ n x ≤ A}
  set T := {x | A < R.ρ n x}
  have hS : MeasurableSet S := measurableSet_le (hRC.1 n) measurable_const
  have hT : MeasurableSet T := measurableSet_lt measurable_const (hRC.1 n)
  set rle : X → ℝ := S.indicator r
  set rgt : X → ℝ := T.indicator r
  have hr : ∀ x, r x = rle x + rgt x := fun x => by
    by_cases h : R.ρ n x ≤ A
    · simp [rle, rgt, S, T, h, not_lt.2 h]
    · simp [rle, rgt, S, T, h, lt_of_not_ge h]
  have hrK : ∀ x, |r x| ≤ K := fun x =>
    (hKn x).1.trans (by nlinarith [(hw.1 (R.ρ n x)).2, (hw.1 (R.ρ n x)).1])
  have hind : ∀ (U : Set X) x, |U.indicator r x| ≤ K := fun U x => by
    have := norm_indicator_le_norm_self (s := U) (f := r) (a := x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (hrK x)
  have hble : BddSymb (R.ν n) rle K := ⟨(hRC.2.1 n).indicator hS, ae_of_all _ (hind S)⟩
  have hbgt : BddSymb (R.ν n) rgt K := ⟨(hRC.2.1 n).indicator hT, ae_of_all _ (hind T)⟩
  have e : (R.D n a * R.Eeta n η).trace = (R.D n a * l2Mat (R.ν n) (R.φ n) rle).trace +
      (R.D n a * l2Mat (R.ν n) (R.φ n) rgt).trace := by
    have : R.Eeta n η = l2Mat (R.ν n) (R.φ n) (fun x => rle x + rgt x) := by
      unfold Eeta; congr 1; funext x; exact hr x
    rw [this, l2Mat_add (R.ortho n) hble hbgt, Matrix.mul_add, trace_add]
  rw [e]
  have p1 : |(R.D n a * l2Mat (R.ν n) (R.φ n) rle).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_l2Mat_le (R.ortho n) hble _).trans ?_
    have hfun : (fun x => |rle x| * chrW (R.φ n) x) = S.indicator (fun x => |r x| * chrW (R.φ n) x) := by
      funext x; by_cases h : x ∈ S <;> simp [rle, h]
    rw [hfun, integral_indicator hS]
    have hb := (h5n A hA1).1 r K hK fun x _ => hrK x
    calc ‖R.D n a‖ * ∫ x in S, |r x| * chrW (R.φ n) x ∂R.ν n ≤ ‖R.D n a‖ * (C₀ * A ^ d * K) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ε / 2 := hDnn.le
  have p2 : |(R.D n a * l2Mat (R.ν n) (R.φ n) rgt).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_le_hs2 (R.D_symm n a) (l2Mat_transpose _ _)).trans ?_
    have hD : hs2 (R.D n a) ≤ |CD| := by
      rw [hs2_of_symm (R.D_symm n a)]; exact (hCDn a).trans (le_abs_self _)
    obtain ⟨hint, hτA'⟩ := hτn A hA1
    have hgt : hs2 (l2Mat (R.ν n) (R.φ n) rgt) ≤ C₀ * K ^ 2 * δ := by
      rw [hs2_of_symm (l2Mat_transpose _ _)]
      refine (trace_sq_l2Mat_le (R.ortho n) hbgt).trans ?_
      have hfun : (fun x => rgt x ^ 2 * chrW (R.φ n) x) = T.indicator (fun x => r x ^ 2 * chrW (R.φ n) x) := by
        funext x; by_cases h : x ∈ T <;> simp [rgt, h]
      rw [hfun, integral_indicator hT]
      have hr2 : ∀ x, r x ^ 2 ≤ K ^ 2 * w (R.ρ n x) ^ 2 := fun x => by
        have h := (hKn x).1; rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have hi : Integrable (fun x => r x ^ 2) ((R.ν n).restrict T) :=
        (hint.const_mul (K ^ 2)).mono' ((hRC.2.1 n).restrict.pow 2)
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hr2 x)
      refine ((h5n A hA1).2 r hi).trans ?_
      have : ∫ x in T, r x ^ 2 ∂R.ν n ≤ K ^ 2 * δ := by
        calc ∫ x in T, r x ^ 2 ∂R.ν n ≤ ∫ x in T, K ^ 2 * w (R.ρ n x) ^ 2 ∂R.ν n :=
              integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hint.const_mul _) (ae_of_all _ hr2)
          _ = K ^ 2 * ∫ x in T, w (R.ρ n x) ^ 2 ∂R.ν n := integral_const_mul _ _
          _ ≤ K ^ 2 * δ := mul_le_mul_of_nonneg_left (hτA'.trans hτA.le) (sq_nonneg _)
      calc C₀ * ∫ x in T, r x ^ 2 ∂R.ν n ≤ C₀ * (K ^ 2 * δ) := mul_le_mul_of_nonneg_left this h5.1
        _ = C₀ * K ^ 2 * δ := by ring
    calc √(hs2 (R.D n a)) * √(hs2 (l2Mat (R.ν n) (R.φ n) rgt)) ≤ √|CD| * √(C₀ * K ^ 2 * δ) := by
          gcongr
      _ = √(Y * δ) := by rw [← Real.sqrt_mul (abs_nonneg _)]; congr 1; ring
      _ ≤ √((ε / 2) ^ 2) := by
          gcongr
          rw [hδdef]
          have : Y * (ε ^ 2 / (4 * (Y + 1))) ≤ (Y + 1) * (ε ^ 2 / (4 * (Y + 1))) := by
            gcongr; linarith
          calc Y * (ε ^ 2 / (4 * (Y + 1))) ≤ (Y + 1) * (ε ^ 2 / (4 * (Y + 1))) := this
            _ = (ε / 2) ^ 2 := by field_simp; ring
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  linarith [abs_add_le (R.D n a * l2Mat (R.ν n) (R.φ n) rle).trace (R.D n a * l2Mat (R.ν n) (R.φ n) rgt).trace]

/-- **The hypotheses of `thm:lk-main`(c) at `η`, `L²` form, endpoint version**: as `HypCM`, with `HN1end` in place
of `HN1seg`. -/
def HypCMe (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ) (η : N) : Prop :=
  R.LocalM ∧ R.Reg ∧ R.RegC η ∧ R.HF5 C₀ d ∧ R.HW w ∧ R.HSpec η ∧ R.HN1end w η

/-- **`conditions_c_of_hyps` from `HypCMe`**: same conclusion as `L2Rep.conditions_c_of_hyps`. -/
theorem conditions_c_of_hypsE {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N} (h : R.HypCMe w C₀ d η) :
    (∀ a, Tendsto (fun n => (((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ - R.D n a) *
      ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ - R.D n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => ((1 + R.Eeta n η)⁻¹ * R.Beta n a η).trace -
      ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹).trace) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ * R.Beta n b η).trace / 2 -
      (R.D n a * R.D n b).trace / 2) atTop (𝓝 0)) ∧
    R.HSpec η ∧ (∃ CE, ∀ᶠ n in atTop, (R.Eeta n η * R.Eeta n η).trace ≤ CE) := by
  obtain ⟨hL, hR, hRC, h5, hw, hS, hN⟩ := h
  obtain ⟨h2, h4, hE⟩ := hL
  obtain ⟨c, C, hc, hev⟩ := hS
  obtain ⟨CE, hCE⟩ := R.trace_Eeta_le_end hRC h5 hw hN
  obtain ⟨CB, hCB⟩ := R.trace_D_sq_le_C hR h4 (hE 0)
  have core := trace_core (fun n => R.Eeta n η) (fun n a => R.Beta n a η) R.D (fun n => R.Eeta_symm n η)
    (fun n a => R.Beta_symm n a η) R.D_symm hc (hev.mono fun n hn i => (hn i).1) hCE hCB
    (R.tendsto_norm_D h2) (R.tendsto_trace_Beta_sub_end hR hRC h4 h5 hw hN (hE 0))
    (R.tendsto_trace_D_mul_Eeta_end h2 hR hRC h4 h5 hw hN (hE 0))
  exact ⟨core.1, core.2.1, core.2.2, ⟨c, C, hc, hev⟩, ⟨CE, hCE⟩⟩

end L2Rep


/-- `RepMatConcl` from the paper's `L²(C_h)` representation, with the endpoint form of (N) (`HypCMe`). -/
theorem L2Rep.repMatConclE {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X) {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    {H : Set N} (hL : R.LocalM) (hR : R.Reg) (hC : ∀ η ∈ H, R.HypCMe w C₀ d η) :
    RepMatConcl R.E R.D R.Eeta R.Beta H := by
  obtain ⟨h1, h2, h3, h4⟩ := R.conditions_a_of_hyps hL hR
  refine ⟨R.E_symm, R.D_symm, R.Eeta_symm, R.Beta_symm, h1, h2, h3, h4, fun η hη => ?_, fun η hη => ?_,
    fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
  · exact (R.conditions_c_of_hypsE (hC η hη)).1
  · exact (R.conditions_c_of_hypsE (hC η hη)).2.1
  · exact (R.conditions_c_of_hypsE (hC η hη)).2.2.1
  · exact (R.conditions_c_of_hypsE (hC η hη)).2.2.2.1
  · exact (R.conditions_c_of_hypsE (hC η hη)).2.2.2.2

end MLEJets.Bridge
