import MLEJets.Bridge.L2ResSymb
import GaussianLean.Matrices.L2CompressionUnbdd

/-!
# Symbol-level residual estimates with unbounded (log) envelopes, `L²(C_h)` form

`L2Rep.hBdd_l2Mat_of_env`, `L2Rep.tendsto_int_Msq_wsq`, `L2Rep.tendsto_int_sumM4` and `L2Rep.hSmall_l2Mat_of_env`
(`MLEJets.Bridge.L2ResSymb`) take `RegEnv`, whose last clause asks that the envelopes `Mₐ` be bounded at each large `n`.
For a Matérn family with unknown smoothness the envelope of the smoothness score is `Δ·log(a + |ω|²)`, unbounded at
each `n`. The bound is used only for integrability (`BddSymb` ⇒ `L¹(Π)`) and for the Bessel inequality
`‖ΠGΠ‖²_HS ≤ ∫g²Π`, and both hold for square-integrable symbols (`L2CompressionUnbdd`). This file restates the four
estimates under `RegEnvL4` (measurability and `Mₐ²Π`, `Mₐ⁴Π ∈ L¹`, no bound).

* `L2Rep.RegEnvL4`, `L2Rep.RegEnv.toL4` (every bounded envelope is admissible);
* `L2Rep.int_wsq_le_L4`, `L2Rep.hBdd_l2Mat_of_env_L4`;
* `L2Rep.tendsto_int_Msq_wsq_L4`, `L2Rep.tendsto_int_sumM4_L4`, `L2Rep.hSmall_l2Mat_of_env_L4`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.L2Compression MLEJets.DeriveRes

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- Regularity side conditions with unbounded envelopes (`RegEnv` without the bound `Mₐ ≤ B`): measurable `ρ`,
`w(ρ)`, `Mₐ`; for all large `n`, `Mₐ²Π`, `Mₐ⁴Π ∈ L¹`. -/
def RegEnvL4 (w : ℝ → ℝ) : Prop :=
  (∀ n, Measurable (R.ρ n)) ∧ (∀ n, AEStronglyMeasurable (fun x => w (R.ρ n x)) (R.ν n)) ∧
    (∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)) ∧
    ∀ᶠ n in atTop, ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)

/-- Bounded envelopes are admissible: `RegEnv ⇒ RegEnvL4`. -/
lemma RegEnv.toL4 {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnv w) : R.RegEnvL4 w :=
  ⟨hreg.1, hreg.2.1, hreg.2.2.1, (R.env_bound h4 hreg).mono fun n hn a => by
    obtain ⟨B, -, hB⟩ := hn
    exact ⟨integrable_bdd_mul_chrW (R.ortho n) (R.bdd_M_pow hreg hB a 2),
      integrable_bdd_mul_chrW (R.ortho n) (R.bdd_M_pow hreg hB a 4)⟩⟩

/-- `w(ρ)² ≤ 1` is a bounded symbol (measurability only). -/
lemma bdd_wsq_L4 {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnvL4 w) (n : ℕ) :
    BddSymb (R.ν n) (fun x => w (R.ρ n x) ^ 2) 1 :=
  ⟨(hreg.2.1 n).pow 2, ae_of_all _ fun x => by
    have := hw.1 (R.ρ n x); rw [abs_of_nonneg (sq_nonneg _)]; nlinarith⟩

/-- `∫ w(ρ)²Π dν ≤ C_w` (as `int_wsq_le`, under `RegEnvL4`). -/
lemma int_wsq_le_L4 {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w) (hreg : R.RegEnvL4 w) :
    ∃ Cw, ∀ᶠ n in atTop, ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cw := by
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ + C₀ * τ 1, ?_⟩
  filter_upwards [h5.2, hτ] with n h5n hτn
  have hb2 := R.bdd_wsq_L4 hw hreg n
  rw [R.integral_split (hreg.1 n) 1 (integrable_bdd_mul_chrW (R.ortho n) hb2)]
  obtain ⟨hint, hτ1⟩ := hτn 1 le_rfl
  refine add_le_add ?_ ?_
  · have := (h5n 1 le_rfl).1 (fun x => w (R.ρ n x) ^ 2) 1 zero_le_one fun x _ => by
      have := hw.1 (R.ρ n x); rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    simpa only [abs_pow, sq_abs, one_pow, mul_one] using this
  · exact ((h5n 1 le_rfl).2 _ hint).trans (mul_le_mul_of_nonneg_left hτ1 h5.1)

/-- `Mₐ²w(ρ)²Π ∈ L¹` from `Mₐ²Π ∈ L¹` (`w ≤ 1`). -/
lemma integrable_Msq_wsq_L4 {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnvL4 w) {n : ℕ} {a : Fin q}
    (iM2 : Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n)) :
    Integrable (fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) := by
  refine iM2.mono' ((((hreg.2.2.1 n a).pow 2).mul ((hreg.2.1 n).pow 2)).mul
    (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hc := chrW_nonneg (R.φ n) x
  have hwx := hw.1 (R.ρ n x)
  have h2 : w (R.ρ n x) ^ 2 ≤ 1 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : R.M n a x ^ 2 * w (R.ρ n x) ^ 2 ≤ R.M n a x ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) h2
  exact mul_le_mul_of_nonneg_right this hc

/-- `(∑ₐMₐ)⁴Π ∈ L¹` from `Mₐ⁴Π ∈ L¹`. -/
lemma integrable_sumM4_L4 {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnvL4 w) {n : ℕ}
    (iM4 : ∀ a, Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)) :
    Integrable (fun x => (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x) (R.ν n) := by
  have iS : Integrable (fun x => (q : ℝ) ^ 3 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n) :=
    (integrable_finsetSum Finset.univ fun a _ => iM4 a).const_mul ((q : ℝ) ^ 3)
  have hSm : AEStronglyMeasurable (fun x => ∑ a, R.M n a x) (R.ν n) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => hreg.2.2.1 n a
  refine iS.mono' ((hSm.pow 4).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  have hc := chrW_nonneg (R.φ n) x
  have hs : 0 ≤ ∑ a, R.M n a x := Finset.sum_nonneg fun a _ => h4.1 n a x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right (FinRep.sum_pow_four_le (fun a => R.M n a x)) hc
  calc _ ≤ _ := this
    _ = _ := by rw [mul_assoc, Finset.sum_mul]

/-- `‖ΠGΠ‖²_HS ≤ ∫g²Π` for a square-integrable symbol. -/
lemma hs2_l2Mat_le_of_sq {n : ℕ} {g : X → ℝ} (hgm : AEStronglyMeasurable g (R.ν n))
    (hg2 : Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n)) :
    hs2 (l2Mat (R.ν n) (R.φ n) g) ≤ ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  rw [hs2_of_symm (l2Mat_transpose _ _)]
  exact trace_sq_l2Mat_le_of_sq (R.ortho n) hgm hg2

/-- **Hilbert–Schmidt boundedness from envelopes, unbounded envelopes**: as `hBdd_l2Mat_of_env`, with `RegEnvL4`. -/
theorem hBdd_l2Mat_of_env_L4 {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnvL4 w) {g : ∀ n, X → ℝ} (hgm : ∀ n, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * w (R.ρ n x) + K * ∑ a, R.M n a x) :
    HBdd (fun n => l2Mat (R.ν n) (R.φ n) (g n)) := by
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le_L4 h5 hw hreg
  obtain ⟨C4, hC4⟩ := h4.2.1
  refine ⟨2 * K ^ 2 * Cw + 2 * K ^ 2 * q * ∑ _a : Fin q, C4, ?_⟩
  filter_upwards [hCw, hC4, hg, hreg.2.2.2] with n hCwn hC4n hgn hIn
  have hw0 : ∀ x, 0 ≤ w (R.ρ n x) := fun x => (hw.1 _).1
  have hM0 : ∀ x, 0 ≤ ∑ a, R.M n a x := fun x => Finset.sum_nonneg fun a _ => h4.1 n a x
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
  have iw := integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq_L4 hw hreg n)
  have iM : ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) := fun a => (hIn a).1
  have iF : Integrable (fun x => 2 * K ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
      2 * K ^ 2 * q * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    (iw.const_mul _).add ((integrable_finsetSum _ fun a _ => iM a).const_mul _)
  have hptc : ∀ x, g n x ^ 2 * chrW (R.φ n) x ≤ 2 * K ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
      2 * K ^ 2 * q * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x := fun x => by
    have hc := chrW_nonneg (R.φ n) x
    have := mul_le_mul_of_nonneg_right (hpt x) hc
    calc g n x ^ 2 * chrW (R.φ n) x ≤ _ := this
      _ = _ := by rw [← Finset.sum_mul]; ring
  have ig : Integrable (fun x => g n x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    iF.mono' (((hgm n).pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]; exact hptc x)
  refine (R.hs2_l2Mat_le_of_sq (hgm n) ig).trans ?_
  calc ∫ x, g n x ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, 2 * K ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
          2 * K ^ 2 * q * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n :=
        integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ _)) iF
          (ae_of_all _ hptc)
    _ = 2 * K ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n +
          2 * K ^ 2 * q * ∑ a, ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
        rw [integral_add (iw.const_mul _) ((integrable_finsetSum _ fun a _ => iM a).const_mul _),
          integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => iM a]
    _ ≤ 2 * K ^ 2 * Cw + 2 * K ^ 2 * q * ∑ _a : Fin q, C4 := by
        have hK : 0 ≤ 2 * K ^ 2 := by positivity
        have hKq : 0 ≤ 2 * K ^ 2 * q := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hCwn hK)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hC4n a) hKq)

/-- `∫ Mₐ² w(ρ)² Π dν → 0` (as `tendsto_int_Msq_wsq`, under `RegEnvL4`; split at `ρ = A`). -/
theorem tendsto_int_Msq_wsq_L4 {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnvL4 w) (a : Fin q) :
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
  filter_upwards [h5.2, hC4, h4.2.2.2 a A εM hεM, hreg.2.2.2] with n h5n hC4n hMn hIn
  have hM0 : ∀ x, 0 ≤ R.M n a x := fun x => h4.1 n a x
  have hwx : ∀ x, 0 ≤ w (R.ρ n x) ∧ w (R.ρ n x) ≤ 1 := fun x => hw.1 _
  have iM2 : Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) := (hIn a).1
  have iMw := R.integrable_Msq_wsq_L4 hw hreg iM2
  rw [R.integral_split (hreg.1 n) A iMw]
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
          refine setIntegral_mono_on iMw.integrableOn (iM2.const_mul _).integrableOn hT fun x hx => ?_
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

/-- `∫(∑ₐMₐ)⁴Π dν → 0` (as `tendsto_int_sumM4`, under `RegEnvL4`). -/
theorem tendsto_int_sumM4_L4 {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnvL4 w) :
    Tendsto (fun n => ∫ x, (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => (q : ℝ) ^ 3 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun a _ => h4.2.2.1 a).const_mul ((q : ℝ) ^ 3)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => mul_nonneg (by
      have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => h4.1 n a x; positivity) (chrW_nonneg _ _))
    ?_ hl
  filter_upwards [hreg.2.2.2] with n hIn
  have iM : ∀ a, Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n) := fun a => (hIn a).2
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

/-- **Hilbert–Schmidt smallness from envelopes, unbounded envelopes**: as `hSmall_l2Mat_of_env`, with
`RegEnvL4`. -/
theorem hSmall_l2Mat_of_env_L4 {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnvL4 w) {g : ∀ n, X → ℝ} (hgm : ∀ n, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * (∑ a, R.M n a x) * w (R.ρ n x) + K * (∑ a, R.M n a x) ^ 2) :
    HSmall (fun n => l2Mat (R.ν n) (R.φ n) (g n)) := by
  have hl1 : Tendsto (fun n => 2 * K ^ 2 * (q * ∑ a, ∫ x, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n) +
      2 * K ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0) := by
    simpa using (((tendsto_finsetSum Finset.univ fun a _ => R.tendsto_int_Msq_wsq_L4 h4 h5 hw hreg a).const_mul
      (q : ℝ)).const_mul (2 * K ^ 2)).add ((R.tendsto_int_sumM4_L4 h4 hreg).const_mul (2 * K ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hl1
  filter_upwards [hg, hreg.2.2.2] with n hgn hIn
  have iMw : ∀ a, Integrable (fun x => R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) := fun a =>
    R.integrable_Msq_wsq_L4 hw hreg (hIn a).1
  have i4 := R.integrable_sumM4_L4 h4 hreg fun a => (hIn a).2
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
  have iF : Integrable (fun x => 2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
      2 * K ^ 2 * ((∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x)) (R.ν n) :=
    (((integrable_finsetSum _ fun a _ => iMw a).const_mul _).const_mul _).add (i4.const_mul _)
  have hptc : ∀ x, g n x ^ 2 * chrW (R.φ n) x ≤ 2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 *
      chrW (R.φ n) x) + 2 * K ^ 2 * ((∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x) := fun x => by
    have := mul_le_mul_of_nonneg_right (hpt x) (chrW_nonneg (R.φ n) x)
    calc g n x ^ 2 * chrW (R.φ n) x ≤ _ := this
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, add_mul]
        congr 1
        exacts [Finset.sum_congr rfl fun a _ => by ring, by ring]
  have ig : Integrable (fun x => g n x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    iF.mono' (((hgm n).pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]; exact hptc x)
  refine (R.hs2_l2Mat_le_of_sq (hgm n) ig).trans ?_
  calc ∫ x, g n x ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, 2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a x ^ 2 * w (R.ρ n x) ^ 2 * chrW (R.φ n) x) +
          2 * K ^ 2 * ((∑ a, R.M n a x) ^ 4 * chrW (R.φ n) x) ∂R.ν n :=
        integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ _)) iF
          (ae_of_all _ hptc)
    _ = _ := by
        rw [integral_add (((integrable_finsetSum _ fun a _ => iMw a).const_mul _).const_mul _) (i4.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => iMw a]

end L2Rep

end MLEJets.Bridge
