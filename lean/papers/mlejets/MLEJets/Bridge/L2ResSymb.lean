import MLEJets.Bridge.L2ConditionsC
import MLEJets.DeriveResCore

/-!
# Symbol-level estimates for the uniform residual estimate, `L²(C_h)` form

Mirror of `MLEJets.DeriveResSymb` (finite representation `FinRep`) for the paper's representation
`V ⊂ L²(νₙ)` (`L2Rep`): sums `∑ⱼ gⱼμⱼ` become integrals `∫ g·Π dν` against the Christoffel weight
`Π = chrW (φ n)`. These are the analytic inputs of the (d1)/(d3) assembly (`der_small`, the proof of
`lkSupMatWithin_fin`, `lkTailHS_fin`) on the `L²` route.

* `L2Rep.RegEnv`: the regularity side conditions (measurable `ρ`, `w(ρ)`, `Mₐ`; eventually bounded `Mₐ`);
* `L2Rep.int_wsq_le`: `∫ w(ρ)²Π dν ≤ C_w` ((F5) at `A = 1`, `HW`);
* `L2Rep.hBdd_l2Mat_of_env`: `|gₙ| ≤ K w(ρ) + K ∑ₐMₐ` ⇒ `‖ΠGₙΠ‖_HS` bounded;
* `L2Rep.tendsto_int_Msq_wsq`: `∫ Mₐ² w(ρ)² Π dν → 0` (`lem:lk-bounds`(iv): split at `ρ = A`);
* `L2Rep.hSmall_l2Mat_of_env`: `|gₙ| ≤ K (∑ₐMₐ) w(ρ) + K (∑ₐMₐ)²` ⇒ `‖ΠGₙΠ‖_HS → 0`;
* `L2Rep.tendsto_trace_mul_l2Mat_of_wenv`: `|gₙ| ≤ K w(ρ)`, `‖Aₙ‖_op → 0`, `‖Aₙ‖_HS` bounded ⇒
  `tr(Aₙ ΠGₙΠ) → 0` (the low/high-frequency split of `sec:lk-proofc`, (c2)).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.L2Compression MLEJets.DeriveRes
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- Regularity side conditions of the envelope estimates (vacuous for `FinRep`): `ρ`, `w ∘ ρ` and the envelopes
`Mₐ` are measurable, and for all large `n` the envelopes are bounded. -/
def RegEnv (w : ℝ → ℝ) : Prop :=
  (∀ n, Measurable (R.ρ n)) ∧ (∀ n, AEStronglyMeasurable (fun x => w (R.ρ n x)) (R.ν n)) ∧
    (∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)) ∧ ∀ᶠ n in atTop, ∀ a, ∃ B, ∀ x, R.M n a x ≤ B

/-- `‖ΠGΠ‖²_HS ≤ ∫ g²Π dν` for a bounded symbol. -/
lemma hs2_l2Mat_le {n : ℕ} {g : X → ℝ} {B : ℝ} (hg : BddSymb (R.ν n) g B) :
    hs2 (l2Mat (R.ν n) (R.φ n) g) ≤ ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  rw [hs2_of_symm (l2Mat_transpose _ _)]
  exact trace_sq_l2Mat_le (R.ortho n) hg

/-- A uniform bound for the envelopes at a fixed large `n` (from `RegEnv`): `0 ≤ Mₐ ≤ B` for all `a`. -/
lemma env_bound {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnv w) :
    ∀ᶠ n in atTop, ∃ B, 0 ≤ B ∧ ∀ a x, 0 ≤ R.M n a x ∧ R.M n a x ≤ B := by
  filter_upwards [hreg.2.2.2] with n hn
  choose B hB using hn
  refine ⟨∑ a, |B a|, Finset.sum_nonneg fun a _ => abs_nonneg _, fun a x => ⟨h4.1 n a x, ?_⟩⟩
  exact (hB a x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |B a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)))

/-- `Mₐ^k` is a bounded symbol at a large `n`. -/
lemma bdd_M_pow {w : ℝ → ℝ} (hreg : R.RegEnv w) {n : ℕ} {B : ℝ}
    (hB : ∀ a x, 0 ≤ R.M n a x ∧ R.M n a x ≤ B) (a : Fin q) (k : ℕ) :
    BddSymb (R.ν n) (fun x => R.M n a x ^ k) (B ^ k) :=
  ⟨(hreg.2.2.1 n a).pow k, ae_of_all _ fun x => by
    rw [abs_pow, abs_of_nonneg (hB a x).1]; exact pow_le_pow_left₀ (hB a x).1 (hB a x).2 k⟩

/-- `w(ρ)² ≤ 1` is a bounded symbol. -/
lemma bdd_wsq {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnv w) (n : ℕ) :
    BddSymb (R.ν n) (fun x => w (R.ρ n x) ^ 2) 1 :=
  ⟨(hreg.2.1 n).pow 2, ae_of_all _ fun x => by
    have := hw.1 (R.ρ n x); rw [abs_of_nonneg (sq_nonneg _)]; nlinarith⟩

/-- **`w`-envelopes are square-integrable** ((F5) at `A = 1` and `HW`): `∫ w(ρ)²Π dν ≤ C_w`. -/
lemma int_wsq_le {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w) (hreg : R.RegEnv w) :
    ∃ Cw, ∀ᶠ n in atTop, ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cw := by
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ + C₀ * τ 1, ?_⟩
  filter_upwards [h5.2, hτ] with n h5n hτn
  have hb2 := R.bdd_wsq hw hreg n
  rw [R.integral_split (hreg.1 n) 1 (integrable_bdd_mul_chrW (R.ortho n) hb2)]
  obtain ⟨hint, hτ1⟩ := hτn 1 le_rfl
  refine add_le_add ?_ ?_
  · have := (h5n 1 le_rfl).1 (fun x => w (R.ρ n x) ^ 2) 1 zero_le_one fun x _ => by
      have := hw.1 (R.ρ n x); rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    simpa only [abs_pow, sq_abs, one_pow, mul_one] using this
  · exact ((h5n 1 le_rfl).2 _ hint).trans (mul_le_mul_of_nonneg_left hτ1 h5.1)

/-- **Hilbert–Schmidt boundedness from envelopes**, `L²` form: `|gₙ| ≤ K w(ρ) + K ∑ₐMₐ` ⇒ `HBdd (ΠGₙΠ)`. -/
theorem hBdd_l2Mat_of_env {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnv w) {g : ∀ n, X → ℝ} (hgm : ∀ n, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * w (R.ρ n x) + K * ∑ a, R.M n a x) :
    HBdd (fun n => l2Mat (R.ν n) (R.φ n) (g n)) := by
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le h5 hw hreg
  obtain ⟨C4, hC4⟩ := h4.2.1
  refine ⟨2 * K ^ 2 * Cw + 2 * K ^ 2 * q * ∑ _a : Fin q, C4, ?_⟩
  filter_upwards [hCw, hC4, hg, R.env_bound h4 hreg] with n hCwn hC4n hgn hBn
  obtain ⟨B, hB0, hB⟩ := hBn
  have hw0 : ∀ x, 0 ≤ w (R.ρ n x) := fun x => (hw.1 _).1
  have hw1 : ∀ x, w (R.ρ n x) ≤ 1 := fun x => (hw.1 _).2
  have hM0 : ∀ x, 0 ≤ ∑ a, R.M n a x := fun x => Finset.sum_nonneg fun a _ => (hB a x).1
  have hpt : ∀ x, g n x ^ 2 ≤ 2 * K ^ 2 * w (R.ρ n x) ^ 2 + 2 * K ^ 2 * (q * ∑ a, R.M n a x ^ 2) := fun x => by
    have hx : |g n x| ≤ |K| * w (R.ρ n x) + |K| * ∑ a, R.M n a x :=
      (hgn x).trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 x))
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hM0 x)))
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h1
    have h2 : (∑ a, R.M n a x) ^ 2 ≤ q * ∑ a, R.M n a x ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => R.M n a x)
    have hK2 : |K| ^ 2 = K ^ 2 := sq_abs K
    nlinarith [sq_nonneg (|K| * w (R.ρ n x) - |K| * ∑ a, R.M n a x), sq_nonneg K]
  have hgb : BddSymb (R.ν n) (g n) (|K| * 1 + |K| * (q * B)) := ⟨hgm n, ae_of_all _ fun x => by
    refine (hgn x).trans ?_
    have hs : ∑ a, R.M n a x ≤ q * B := by
      simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (hB a x).2
    exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 x)).trans
      (mul_le_mul_of_nonneg_left (hw1 x) (abs_nonneg _)))
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (hM0 x)).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))⟩
  have iw := integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq hw hreg n)
  have iM : ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) := fun a =>
    integrable_bdd_mul_chrW (R.ortho n) (R.bdd_M_pow hreg hB a 2)
  refine (R.hs2_l2Mat_le hgb).trans ?_
  calc ∫ x, g n x ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, 2 * K ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
          2 * K ^ 2 * q * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))
          ((iw.const_mul _).add ((integrable_finsetSum _ fun a _ => iM a).const_mul _))
          (ae_of_all _ fun x => ?_)
        have hc := chrW_nonneg (R.φ n) x
        have := mul_le_mul_of_nonneg_right (hpt x) hc
        calc g n x ^ 2 * chrW (R.φ n) x ≤ _ := this
          _ = _ := by dsimp only; rw [← Finset.sum_mul]; ring
    _ = 2 * K ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n +
          2 * K ^ 2 * q * ∑ a, ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
        rw [integral_add (iw.const_mul _) ((integrable_finsetSum _ fun a _ => iM a).const_mul _),
          integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => iM a]
    _ ≤ _ := by
        have hK : 0 ≤ 2 * K ^ 2 := by positivity
        have hKq : 0 ≤ 2 * K ^ 2 * q := by positivity
        gcongr with a
        exact hC4n a

/-- **`∫ Mₐ² w(ρ)² Π dν → 0`** (`lem:lk-bounds`(iv), `L²` form): split at `ρ = A`; below `A`, (F5) and
`sup_{ρ≤A}Mₐ → 0` ((F4)); above `A`, `w ≤ δ` and `∫Mₐ²Π dν ≤ C`. -/
theorem tendsto_int_Msq_wsq {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnv w) (a : Fin q) :
    Tendsto (fun n => ∫ x, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
  obtain ⟨C4, hC4⟩ := h4.2.1
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => integral_nonneg fun x =>
    mul_nonneg (by positivity) (chrW_nonneg _ _)) fun ε hε => ?_
  set δw := ε / (2 * (|C4| + 1)) with hδwdef
  have hδw : 0 < δw := by positivity
  have hw2 : Tendsto (fun x => w x ^ 2) atTop (𝓝 0) := by simpa using hw.2.1.pow 2
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hw2.eventually (gt_mem_nhds hδw))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  set Y := C₀ * A ^ d
  have hY : 0 ≤ Y := by have := h5.1; positivity
  set εM := min 1 (ε / (2 * (Y + 1)))
  have hεM : 0 < εM := lt_min one_pos (by positivity)
  filter_upwards [h5.2, hC4, h4.2.2.2 a A εM hεM, R.env_bound h4 hreg] with n h5n hC4n hMn hBn
  obtain ⟨B, hB0, hB⟩ := hBn
  have hM0 : ∀ x, 0 ≤ R.M n a x := fun x => (hB a x).1
  have hwx : ∀ x, 0 ≤ w (R.ρ n x) ∧ w (R.ρ n x) ≤ 1 := fun x => hw.1 _
  have hbdd : BddSymb (R.ν n) (fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2) (B ^ 2) :=
    ⟨((hreg.2.2.1 n a).pow 2).mul ((hreg.2.1 n).pow 2), ae_of_all _ fun x => by
      have h1 : R.M n a x ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hM0 x) (hB a x).2 2
      have h2 : w (R.ρ n x) ^ 2 ≤ 1 := by nlinarith [hwx x]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (R.M n a x), sq_nonneg (w (R.ρ n x))]⟩
  have iM2 : Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    integrable_bdd_mul_chrW (R.ortho n) (R.bdd_M_pow hreg hB a 2)
  rw [R.integral_split (hreg.1 n) A (integrable_bdd_mul_chrW (R.ortho n) hbdd)]
  have p1 : ∫ x in {x | R.ρ n x ≤ A}, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ε / 2 := by
    have hb := (h5n A hA1).1 (fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2) (εM ^ 2) (sq_nonneg _) fun x hx => by
      have hM := hMn x hx
      have h1 : R.M n a x ^ 2 ≤ εM ^ 2 := pow_le_pow_left₀ (hM0 x) hM 2
      have h2 : w (R.ρ n x) ^ 2 ≤ 1 := by nlinarith [hwx x]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (R.M n a x), sq_nonneg (w (R.ρ n x))]
    have e : (fun x => |R.M n a x ^ 2 * w (R.ρ n x) ^ 2| * chrW (R.φ n) x) =
        fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x :=
      funext fun x => by rw [abs_of_nonneg (by positivity)]
    beta_reduce at hb
    rw [e] at hb
    refine hb.trans ?_
    have h1 : εM ≤ 1 := min_le_left _ _
    have h2 : εM ≤ ε / (2 * (Y + 1)) := min_le_right _ _
    have h3' : (Y + 1) * (ε / (2 * (Y + 1))) = ε / 2 := by field_simp
    calc C₀ * A ^ d * εM ^ 2 = Y * εM ^ 2 := rfl
      _ ≤ Y * εM := by gcongr; nlinarith
      _ ≤ (Y + 1) * (ε / (2 * (Y + 1))) := by nlinarith
      _ = ε / 2 := h3'
  have p2 : ∫ x in {x | A < R.ρ n x}, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ε / 2 := by
    have hT : MeasurableSet {x | A < R.ρ n x} := measurableSet_lt measurable_const (hreg.1 n)
    calc ∫ x in {x | A < R.ρ n x}, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n
        ≤ ∫ x in {x | A < R.ρ n x}, δw * (R.M n a x ^ 2 * chrW (R.φ n) x) ∂R.ν n := by
          refine setIntegral_mono_on (integrable_bdd_mul_chrW (R.ortho n) hbdd).integrableOn
            (iM2.const_mul _).integrableOn hT fun x hx => ?_
          have hwj : w (R.ρ n x) ^ 2 < δw := hA0 _ ((le_max_left _ _).trans (le_of_lt hx))
          have hc := chrW_nonneg (R.φ n) x
          have := mul_le_mul_of_nonneg_left hwj.le (mul_nonneg (sq_nonneg (R.M n a x)) hc)
          nlinarith
      _ ≤ ∫ x, δw * (R.M n a x ^ 2 * chrW (R.φ n) x) ∂R.ν n :=
          setIntegral_le_integral (iM2.const_mul _) (ae_of_all _ fun x =>
            mul_nonneg hδw.le (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _)))
      _ = δw * ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := integral_const_mul _ _
      _ ≤ δw * |C4| := by gcongr; exact (hC4n a).trans (le_abs_self _)
      _ ≤ δw * (|C4| + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hδwdef]; field_simp
  linarith

/-- `∫(∑ₐMₐ)⁴Π dν → 0` ((F4), `L²` form). -/
theorem tendsto_int_sumM4 {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnv w) :
    Tendsto (fun n => ∫ x, (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => (q : ℝ) ^ 3 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun a _ => h4.2.2.1 a).const_mul ((q : ℝ) ^ 3)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => mul_nonneg (by
      have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => h4.1 n a x; positivity) (chrW_nonneg _ _))
    ?_ hl
  filter_upwards [R.env_bound h4 hreg] with n hBn
  obtain ⟨B, hB0, hB⟩ := hBn
  have iM : ∀ a, Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n) := fun a =>
    integrable_bdd_mul_chrW (R.ortho n) (R.bdd_M_pow hreg hB a 4)
  calc ∫ x, (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, (q : ℝ) ^ 3 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (by
            have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => h4.1 n a x; positivity)
            (chrW_nonneg _ _)) ((integrable_finsetSum _ fun a _ => iM a).const_mul _)
          (ae_of_all _ fun x => ?_)
        have := mul_le_mul_of_nonneg_right (FinRep.sum_pow_four_le (fun a => R.M n a x))
          (chrW_nonneg (R.φ n) x)
        calc _ ≤ _ := this
          _ = _ := by rw [mul_assoc, Finset.sum_mul]
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ fun a _ => iM a]

/-- **Hilbert–Schmidt smallness from envelopes**, `L²` form: `|gₙ| ≤ K (∑ₐMₐ) w(ρ) + K (∑ₐMₐ)²` ⇒
`HSmall (ΠGₙΠ)`. -/
theorem hSmall_l2Mat_of_env {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnv w) {g : ∀ n, X → ℝ} (hgm : ∀ n, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * (∑ a, R.M n a x) * w (R.ρ n x) + K * (∑ a, R.M n a x) ^ 2) :
    HSmall (fun n => l2Mat (R.ν n) (R.φ n) (g n)) := by
  have hl1 : Tendsto (fun n => 2 * K ^ 2 * (q * ∑ a, ∫ x, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n) +
      2 * K ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
    simpa using (((tendsto_finsetSum Finset.univ fun a _ => R.tendsto_int_Msq_wsq h4 h5 hw hreg a).const_mul
      (q : ℝ)).const_mul (2 * K ^ 2)).add ((R.tendsto_int_sumM4 h4 hreg).const_mul (2 * K ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hl1
  filter_upwards [hg, R.env_bound h4 hreg] with n hgn hBn
  obtain ⟨B, hB0, hB⟩ := hBn
  have hw0 : ∀ x, 0 ≤ w (R.ρ n x) := fun x => (hw.1 _).1
  have hw1 : ∀ x, w (R.ρ n x) ≤ 1 := fun x => (hw.1 _).2
  have hM0 : ∀ x, 0 ≤ ∑ a, R.M n a x := fun x => Finset.sum_nonneg fun a _ => (hB a x).1
  have hs : ∀ x, ∑ a, R.M n a x ≤ q * B := fun x => by
    simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (hB a x).2
  have hgb : BddSymb (R.ν n) (g n) (|K| * (q * B) * 1 + |K| * (q * B) ^ 2) := ⟨hgm n, ae_of_all _ fun x => by
    have hqB : 0 ≤ (q : ℝ) * B := by positivity
    refine (hgn x).trans (add_le_add ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hM0 x)) (hw0 x)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hs x) (abs_nonneg _)) (hw1 x) (hw0 x)
          (mul_nonneg (abs_nonneg _) hqB))
    · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hM0 x) (hs x) 2) (abs_nonneg _))⟩
  have iMw : ∀ a, Integrable (fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) := fun a =>
    integrable_bdd_mul_chrW (R.ortho n) (h := fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2) (B := B ^ 2)
      ⟨((hreg.2.2.1 n a).pow 2).mul ((hreg.2.1 n).pow 2), ae_of_all _ fun x => by
        have h1 : R.M n a x ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hB a x).1 (hB a x).2 2
        have h2 : w (R.ρ n x) ^ 2 ≤ 1 := by nlinarith [hw0 x, hw1 x]
        rw [abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (R.M n a x), sq_nonneg (w (R.ρ n x))]⟩
  have i4 : Integrable (fun x => (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x) (R.ν n) :=
    integrable_bdd_mul_chrW (R.ortho n) (h := fun x => (∑ a, R.M n a x) ^ 4) (B := (q * B) ^ 4)
      ⟨(Finset.aestronglyMeasurable_fun_sum _ fun a _ => hreg.2.2.1 n a).pow 4, ae_of_all _ fun x => by
        rw [abs_pow, abs_of_nonneg (hM0 x)]; exact pow_le_pow_left₀ (hM0 x) (hs x) 4⟩
  have hpt : ∀ x, g n x ^ 2 ≤ 2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a x ^ 2 * w (R.ρ n x) ^ 2) +
      2 * K ^ 2 * (∑ a, R.M n a x) ^ 4 := fun x => by
    have h := hgn x
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (h.trans (le_abs_self _)) 2
    rw [sq_abs, sq_abs] at hsq
    have h2 : (∑ a, R.M n a x) ^ 2 ≤ q * ∑ a, R.M n a x ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => R.M n a x)
    have h2' : (∑ a, R.M n a x) ^ 2 * w (R.ρ n x) ^ 2 ≤ q * ∑ a, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 := by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    nlinarith [sq_nonneg (K * (∑ a, R.M n a x) * w (R.ρ n x) - K * (∑ a, R.M n a x) ^ 2), sq_nonneg K,
      sq_nonneg (∑ a, R.M n a x)]
  refine (R.hs2_l2Mat_le hgb).trans ?_
  calc ∫ x, g n x ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, 2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
          2 * K ^ 2 * ((∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x) ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))
          ((((integrable_finsetSum _ fun a _ => iMw a).const_mul _).const_mul _).add (i4.const_mul _))
          (ae_of_all _ fun x => ?_)
        have := mul_le_mul_of_nonneg_right (hpt x) (chrW_nonneg (R.φ n) x)
        calc g n x ^ 2 * chrW (R.φ n) x ≤ _ := this
          _ = _ := by dsimp only; simp only [Finset.mul_sum, Finset.sum_mul, add_mul]; congr 1; exacts [Finset.sum_congr rfl fun a _ => by ring, by ring]
    _ = _ := by
        rw [integral_add (((integrable_finsetSum _ fun a _ => iMw a).const_mul _).const_mul _) (i4.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => iMw a]

/-- **The low/high-frequency split**, `L²` form (`sec:lk-proofc`, (c2)): if `|gₙ| ≤ K w(ρ)` with `gₙ` measurable,
`‖Aₙ‖_op → 0` and `‖Aₙ‖_HS` is bounded, then `tr(Aₙ ΠGₙΠ) → 0`: below `ρ = A`,
`|tr| ≤ ‖Aₙ‖_op ∫_{ρ≤A}|g|Π dν ≤ ‖Aₙ‖_op C₀A^dK`; above, `|tr| ≤ ‖Aₙ‖_HS (C₀K² ∫_{ρ>A}w(ρ)² dν)^{1/2}`. -/
theorem tendsto_trace_mul_l2Mat_of_wenv {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hρ : ∀ n, Measurable (R.ρ n)) {g : ∀ n, X → ℝ} (hgm : ∀ n, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * w (R.ρ n x)) {A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hA : OSmall A) (hAb : HBdd A) :
    Tendsto (fun n => (A n * l2Mat (R.ν n) (R.φ n) (g n)).trace) atTop (𝓝 0) := by
  obtain ⟨CA, hCA⟩ := hAb
  obtain ⟨τ, hτ0, hτ⟩ := hw.2.2
  refine squeeze_zero_norm' (a := fun n => |(A n * l2Mat (R.ν n) (R.φ n) (g n)).trace|)
    (Eventually.of_forall fun n => le_of_eq (Real.norm_eq_abs _)) ?_
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => abs_nonneg _) fun ε hε => ?_
  set Y := |CA| * C₀ * K ^ 2
  have hY : 0 ≤ Y := by have := h5.1; positivity
  set δ := ε ^ 2 / (4 * (Y + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hτ0.eventually (gt_mem_nhds hδ))
  set Ar := max A0 1
  have hA1 : 1 ≤ Ar := le_max_right _ _
  have hτA : τ Ar < δ := hA0 Ar (le_max_left _ _)
  have hDn : Tendsto (fun n => ‖A n‖ * (C₀ * Ar ^ d * |K|)) atTop (𝓝 0) := by
    simpa using hA.mul_const (C₀ * Ar ^ d * |K|)
  filter_upwards [h5.2, hg, hCA, hτ, hDn.eventually (gt_mem_nhds (half_pos hε))]
    with n h5n hKn hCAn hτn hDnn
  set r := g n
  set S := {x | R.ρ n x ≤ Ar}
  set T := {x | Ar < R.ρ n x}
  have hS : MeasurableSet S := measurableSet_le (hρ n) measurable_const
  have hT : MeasurableSet T := measurableSet_lt measurable_const (hρ n)
  set rle : X → ℝ := S.indicator r
  set rgt : X → ℝ := T.indicator r
  have hr : ∀ x, r x = rle x + rgt x := fun x => by
    by_cases h : R.ρ n x ≤ Ar
    · simp [rle, rgt, S, T, h, not_lt.2 h]
    · simp [rle, rgt, S, T, h, lt_of_not_ge h]
  have hrK : ∀ x, |r x| ≤ |K| := fun x => (hKn x).trans (by
    have := hw.1 (R.ρ n x)
    calc K * w (R.ρ n x) ≤ |K| * w (R.ρ n x) := mul_le_mul_of_nonneg_right (le_abs_self _) this.1
      _ ≤ |K| := mul_le_of_le_one_right (abs_nonneg _) this.2)
  have hind : ∀ (U : Set X) x, |U.indicator r x| ≤ |K| := fun U x => by
    have := norm_indicator_le_norm_self (s := U) (f := r) (a := x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (hrK x)
  have hble : BddSymb (R.ν n) rle |K| := ⟨(hgm n).indicator hS, ae_of_all _ (hind S)⟩
  have hbgt : BddSymb (R.ν n) rgt |K| := ⟨(hgm n).indicator hT, ae_of_all _ (hind T)⟩
  have e : (A n * l2Mat (R.ν n) (R.φ n) (g n)).trace = (A n * l2Mat (R.ν n) (R.φ n) rle).trace +
      (A n * l2Mat (R.ν n) (R.φ n) rgt).trace := by
    have : l2Mat (R.ν n) (R.φ n) (g n) = l2Mat (R.ν n) (R.φ n) (fun x => rle x + rgt x) := by
      congr 1; funext x; exact hr x
    rw [this, l2Mat_add (R.ortho n) hble hbgt, Matrix.mul_add, trace_add]
  rw [e]
  have p1 : |(A n * l2Mat (R.ν n) (R.φ n) rle).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_l2Mat_le (R.ortho n) hble _).trans ?_
    have hfun : (fun x => |rle x| * chrW (R.φ n) x) = S.indicator (fun x => |r x| * chrW (R.φ n) x) := by
      funext x; by_cases h : x ∈ S <;> simp [rle, h]
    rw [hfun, integral_indicator hS]
    have hb := (h5n Ar hA1).1 r |K| (abs_nonneg _) fun x _ => hrK x
    calc ‖A n‖ * ∫ x in S, |r x| * chrW (R.φ n) x ∂R.ν n ≤ ‖A n‖ * (C₀ * Ar ^ d * |K|) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ε / 2 := hDnn.le
  have p2 : |(A n * l2Mat (R.ν n) (R.φ n) rgt).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_le_hs2' _ _).trans ?_
    have hD : hs2 (A n) ≤ |CA| := hCAn.trans (le_abs_self _)
    obtain ⟨hint, hτA'⟩ := hτn Ar hA1
    have hgt : hs2 (l2Mat (R.ν n) (R.φ n) rgt) ≤ C₀ * K ^ 2 * δ := by
      refine (R.hs2_l2Mat_le hbgt).trans ?_
      have hfun : (fun x => rgt x ^ 2 * chrW (R.φ n) x) = T.indicator (fun x => r x ^ 2 * chrW (R.φ n) x) := by
        funext x; by_cases h : x ∈ T <;> simp [rgt, h]
      rw [hfun, integral_indicator hT]
      have hr2 : ∀ x, r x ^ 2 ≤ K ^ 2 * w (R.ρ n x) ^ 2 := fun x => by
        have h := hKn x; rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have hi : Integrable (fun x => r x ^ 2) ((R.ν n).restrict T) :=
        (hint.const_mul (K ^ 2)).mono' ((hgm n).restrict.pow 2)
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hr2 x)
      refine ((h5n Ar hA1).2 r hi).trans ?_
      have : ∫ x in T, r x ^ 2 ∂R.ν n ≤ K ^ 2 * δ := by
        calc ∫ x in T, r x ^ 2 ∂R.ν n ≤ ∫ x in T, K ^ 2 * w (R.ρ n x) ^ 2 ∂R.ν n :=
              integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hint.const_mul _) (ae_of_all _ hr2)
          _ = K ^ 2 * ∫ x in T, w (R.ρ n x) ^ 2 ∂R.ν n := integral_const_mul _ _
          _ ≤ K ^ 2 * δ := mul_le_mul_of_nonneg_left (hτA'.trans hτA.le) (sq_nonneg _)
      calc C₀ * ∫ x in T, r x ^ 2 ∂R.ν n ≤ C₀ * (K ^ 2 * δ) := mul_le_mul_of_nonneg_left this h5.1
        _ = C₀ * K ^ 2 * δ := by ring
    calc √(hs2 (A n)) * √(hs2 (l2Mat (R.ν n) (R.φ n) rgt)) ≤ √|CA| * √(C₀ * K ^ 2 * δ) := by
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
  linarith [abs_add_le (A n * l2Mat (R.ν n) (R.φ n) rle).trace (A n * l2Mat (R.ν n) (R.φ n) rgt).trace]

end L2Rep

end MLEJets.Bridge
