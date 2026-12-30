import MLEJets.Bridge.L2ConditionsC
import MLEJets.Bridge.L2LogEnvelope
import MLEJets.Bridge.RepMatEntry

/-!
# `thm:lk-main`(c) conditions with UNBOUNDED envelopes and integrated nuisance bounds

Paper: `supp/part2.tex` l.570–571 (`prop:nlbeta`(b): "the stability in the nuisance on which they rest (Theorem
thm:lk-main (a), (c1)–(c3))"), l.596–602 (proof: (F1)–(F5), (E), (N), (B) by thm:lk-verify, truncated case, with the
logarithmic envelope of `β`; "At `(ϑ₀,η)`, `η ∈ H`, `f_{ϑ₀,η} ≍ f₀` uniformly"). `L2Rep.conditions_c_of_hyps` needs
`Reg` (bounded envelopes, `Mₐ ≤ B`) and the pointwise `η`-derivative bounds `HN1seg`; the unknown-smoothness model has
the unbounded envelope `m_β = 1 + |log((1+|ω|)/N_n)|` and the derivative symbol at `η` need not be the representation's
`Dr` (the concrete representations of the noisy model carry the derivative at `η₀` only). Here:

* `L2Rep.HypCL4 w C₀ d η b c`: the hypotheses of (c) at `η` in integrated form, for a GIVEN derivative symbol `b n a`
  at `(0,η)`: measurability, (F5), the nuisance envelope `HW w`, the spectrum of `I + E_{0,η}` (`HSpec`), and
  `|r_{0,η}| ≤ Kw(ρ)`, `|bₐ − ∂ₐr_{0,η₀}| ≤ K(Mₐ + cₙₐ)w(ρ)` with `cₙₐ → 0`;
* `trace_Eeta_le_L4` (item 2), `tendsto_trace_bsub_L4` (item 4, unbounded `Mₐ`, `RegL4`),
  `tendsto_trace_D_mul_Eeta_L4` (item 5, unbounded `Mₐ`);
* **`L2Rep.repMatConcl_L4c`**: `RepMatConcl R.E R.D R.Eeta B H` with `B n a η = Π bₐ(η) Π`, from `LocalM`, `RegL4`
  and `HypCL4` at every `η ∈ H`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] (R : L2Rep q N m X)

/-- **The hypotheses of `thm:lk-main`(c) at `η`, unbounded envelopes, integrated form**, for a given derivative symbol
`b n a` of `R_{u,η}` at `u = 0`. -/
structure HypCL4 (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ) (η : N) (b : ℕ → Fin q → X → ℝ) (c : ℕ → Fin q → ℝ) : Prop where
  rho : ∀ n, Measurable (R.ρ n)
  rm : ∀ n, AEStronglyMeasurable (R.r n 0 η) (R.ν n)
  bm : ∀ n a, AEStronglyMeasurable (b n a) (R.ν n)
  h5 : R.HF5 C₀ d
  hw : R.HW w
  spec : R.HSpec η
  c0 : ∀ a, Tendsto (fun n => c n a) atTop (𝓝 0)
  cnn : ∀ n a, 0 ≤ c n a
  nuis : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ x, |R.r n 0 η x| ≤ K * w (R.ρ n x) ∧
    ∀ a, |b n a x - R.dr n a 0 R.η₀ x| ≤ K * ((R.M n a x + c n a) * w (R.ρ n x))

variable {R}

/-- **Item 2**: `tr(E_{0,η}²) ≤ C` for large `n` (integrated nuisance bound). -/
theorem trace_Eeta_le_L4 {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N} {b : ℕ → Fin q → X → ℝ} {c : ℕ → Fin q → ℝ}
    (h : R.HypCL4 w C₀ d η b c) : ∃ CE, ∀ᶠ n in atTop, (R.Eeta n η * R.Eeta n η).trace ≤ CE := by
  obtain ⟨K, hK, hKev⟩ := h.nuis
  have hw := h.hw
  have h5 := h.h5
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ * K ^ 2 + C₀ * (K ^ 2 * τ 1), ?_⟩
  filter_upwards [h5.2, hKev, hτ] with n h5n hKn hτn
  have hr2 : ∀ x, R.r n 0 η x ^ 2 ≤ K ^ 2 * w (R.ρ n x) ^ 2 := fun x => by
    have h := (hKn x).1; rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hw1 : ∀ x, w (R.ρ n x) ^ 2 ≤ 1 := fun x => by have := hw.1 (R.ρ n x); nlinarith
  have hrK : ∀ x, |R.r n 0 η x| ≤ K := fun x =>
    (hKn x).1.trans (by nlinarith [(hw.1 (R.ρ n x)).2, (hw.1 (R.ρ n x)).1])
  have hb : BddSymb (R.ν n) (R.r n 0 η) K := ⟨h.rm n, ae_of_all _ hrK⟩
  have hb2 : BddSymb (R.ν n) (fun x => R.r n 0 η x ^ 2) (K ^ 2) :=
    ⟨(h.rm n).pow 2, ae_of_all _ fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hrK x) 2⟩
  refine (trace_sq_l2Mat_le (R.ortho n) hb).trans ?_
  rw [R.integral_split (h.rho n) 1 (integrable_bdd_mul_chrW (R.ortho n) hb2)]
  obtain ⟨hint, hτ1⟩ := hτn 1 le_rfl
  refine add_le_add ?_ ?_
  · have := (h5n 1 le_rfl).1 (fun x => R.r n 0 η x ^ 2) (K ^ 2) (sq_nonneg _) fun x _ => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hr2 x, hw1 x, sq_nonneg K]
    simp only [abs_pow, sq_abs, one_pow, mul_one] at this
    exact this
  · have hi : Integrable (fun x => R.r n 0 η x ^ 2) ((R.ν n).restrict {x | 1 < R.ρ n x}) :=
      (hint.const_mul (K ^ 2)).mono' ((h.rm n).restrict.pow 2)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hr2 x)
    refine ((h5n 1 le_rfl).2 _ hi).trans (mul_le_mul_of_nonneg_left ?_ h5.1)
    calc ∫ x in {x | 1 < R.ρ n x}, R.r n 0 η x ^ 2 ∂R.ν n
        ≤ ∫ x in {x | 1 < R.ρ n x}, K ^ 2 * w (R.ρ n x) ^ 2 ∂R.ν n :=
          integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hint.const_mul _) (ae_of_all _ hr2)
      _ = K ^ 2 * ∫ x in {x | 1 < R.ρ n x}, w (R.ρ n x) ^ 2 ∂R.ν n := integral_const_mul _ _
      _ ≤ K ^ 2 * τ 1 := mul_le_mul_of_nonneg_left hτ1 (sq_nonneg _)

/-- **Item 4, unbounded envelopes**: `tr((Πbₐ(η)Π − Dₐ)²) → 0`. Splitting at `ρ = A`: on `{ρ ≤ A}`,
`|δ| ≤ K(sup_{ρ≤A}Mₐ + cₙₐ)` and (F5); on `{ρ > A}`, `δ² ≤ 2K²(Mₐ²w² + cₙₐ²w²)` with `w² ≤ δ_w` there,
`∫Mₐ²Π ≤ C₄` and `∫_{ρ>A}w²Π ≤ C₀τ(A)`. -/
theorem tendsto_trace_bsub_L4 {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N} {b : ℕ → Fin q → X → ℝ}
    {c : ℕ → Fin q → ℝ} (hL : R.LocalM) (hR : R.RegL4) (h : R.HypCL4 w C₀ d η b c) (a : Fin q) :
    Tendsto (fun n => ((l2Mat (R.ν n) (R.φ n) (b n a) - R.D n a) *
      (l2Mat (R.ν n) (R.φ n) (b n a) - R.D n a)).trace) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKev⟩ := h.nuis
  have h4 := hL.2.1
  have hw := h.hw
  have h5 := h.h5
  obtain ⟨C4, hC4⟩ := h4.2.1
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => ?_) fun ε hε => ?_
  · have hs : (l2Mat (R.ν n) (R.φ n) (b n a) - R.D n a)ᵀ = l2Mat (R.ν n) (R.φ n) (b n a) - R.D n a := by
      rw [transpose_sub, l2Mat_transpose, R.D_symm]
    rw [← hs2_of_symm hs]; exact hs2_nonneg _
  -- choose `A`
  set δw := ε / (8 * (K ^ 2 + 1) * (|C4| + 1)) with hδwdef
  have hδw : 0 < δw := by positivity
  have hw2 : Tendsto (fun x => w x ^ 2) atTop (𝓝 0) := by simpa using hw.2.1.pow 2
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hw2.eventually (gt_mem_nhds hδw))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  set Y := C₀ * A ^ d * K ^ 2
  have hY : 0 ≤ Y := by have := h5.1; positivity
  -- choose the low-frequency smallness
  set εM := min 1 (Real.sqrt (ε / (4 * (Y + 1))) / 2)
  have hεM : 0 < εM := lt_min one_pos (by positivity)
  have hcn : Tendsto (fun n => c n a) atTop (𝓝 0) := h.c0 a
  have hcl : Tendsto (fun n => 2 * K ^ 2 * (c n a ^ 2 * (C₀ * |τ A|))) atTop (𝓝 0) := by
    simpa using ((hcn.pow 2).mul_const (C₀ * |τ A|)).const_mul (2 * K ^ 2)
  filter_upwards [h5.2, hKev, hC4, h4.2.2.2 a A εM hεM, hR.2.2.2, hL.2.2 0, hτ,
    hcn.eventually (ge_mem_nhds hεM), hcl.eventually (ge_mem_nhds (show 0 < ε / 4 by positivity))]
    with n h5n hKn hC4n hMn hRn hEn hτn hcnn hcln
  have hE' := hEn 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl
  obtain ⟨hM2, -⟩ := hRn a
  have hM0 : ∀ x, 0 ≤ R.M n a x := h4.1 n a
  have hc0 : 0 ≤ c n a := h.cnn n a
  set δ : X → ℝ := fun x => b n a x - R.dr n a 0 R.η₀ x with hδdef
  have hδ : ∀ x, |δ x| ≤ K * ((R.M n a x + c n a) * w (R.ρ n x)) := fun x => (hKn x).2 a
  have hδm : AEStronglyMeasurable δ (R.ν n) := (h.bm n a).sub (hR.2.1 n a)
  have hchr := integrable_chrW (R.ortho n)
  -- `δ² ≤ 2K²(M² + c²)` pointwise
  have hδ2 : ∀ x, δ x ^ 2 ≤ 2 * K ^ 2 * (R.M n a x ^ 2 * w (R.ρ n x) ^ 2 + c n a ^ 2 * w (R.ρ n x) ^ 2) :=
    fun x => by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hδ x) 2
      rw [sq_abs] at h1
      refine h1.trans ?_
      have := sq_nonneg (R.M n a x - c n a)
      have hw0 := (hw.1 (R.ρ n x)).1
      nlinarith [sq_nonneg (w (R.ρ n x)), mul_nonneg (sq_nonneg K) (mul_nonneg this (sq_nonneg (w (R.ρ n x))))]
  have hδ2' : ∀ x, δ x ^ 2 ≤ 2 * K ^ 2 * (R.M n a x ^ 2 + c n a ^ 2) := fun x => by
    refine (hδ2 x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hw1 : w (R.ρ n x) ^ 2 ≤ 1 := by have := hw.1 (R.ρ n x); nlinarith
    nlinarith [sq_nonneg (R.M n a x), sq_nonneg (c n a)]
  have hδ2i : Integrable (fun x => δ x ^ 2 * chrW (R.φ n) x) (R.ν n) := by
    refine ((hM2.add (hchr.const_mul (c n a ^ 2))).const_mul (2 * K ^ 2)).mono'
      ((hδm.pow 2).mul hchr.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hP := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hP)]
    calc δ x ^ 2 * chrW (R.φ n) x ≤ 2 * K ^ 2 * (R.M n a x ^ 2 + c n a ^ 2) * chrW (R.φ n) x :=
          mul_le_mul_of_nonneg_right (hδ2' x) hP
      _ = _ := by simp only [Pi.add_apply]; ring
  -- linearity: `Πb Π − D = ΠδΠ`
  have hdr2 : Integrable (fun x => R.dr n a 0 R.η₀ x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    hM2.mono' (((hR.2.1 n a).pow 2).mul hchr.aestronglyMeasurable) (ae_of_all _ fun x => by
      have hP := chrW_nonneg (R.φ n) x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hP)]
      refine mul_le_mul_of_nonneg_right ?_ hP
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hE' x).2.2.1 a) 2)
  have hb2 : Integrable (fun x => b n a x ^ 2 * chrW (R.φ n) x) (R.ν n) := by
    refine ((hδ2i.add hdr2).const_mul 2).mono' (((h.bm n a).pow 2).mul hchr.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have hP := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hP)]
    have e : b n a x = δ x + R.dr n a 0 R.η₀ x := by simp [hδdef]
    show _ ≤ 2 * (δ x ^ 2 * chrW (R.φ n) x + R.dr n a 0 R.η₀ x ^ 2 * chrW (R.φ n) x)
    rw [e]
    nlinarith [sq_nonneg (δ x - R.dr n a 0 R.η₀ x), mul_nonneg (sq_nonneg (δ x - R.dr n a 0 R.η₀ x)) hP]
  have hsub : l2Mat (R.ν n) (R.φ n) (b n a) - R.D n a = l2Mat (R.ν n) (R.φ n) δ := by
    have := l2Mat_sub_lincomb_of_int (R.ortho n) (h.bm n a)
      (integrable_abs_mul_chrW_of_sq (R.ortho n) (h.bm n a) hb2) (q := 1) (fun _ => 1)
      (fun _ => R.dr n a 0 R.η₀) (fun _ => hR.2.1 n a)
      (fun _ => integrable_abs_mul_chrW_of_sq (R.ortho n) (hR.2.1 n a) hdr2)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, one_smul] at this
    rw [L2Rep.D, ← this]
  rw [hsub]
  refine (trace_sq_l2Mat_le_of_sq (R.ortho n) hδm hδ2i).trans ?_
  rw [R.integral_split (h.rho n) A hδ2i]
  -- low frequencies
  have p1 : ∫ x in {x | R.ρ n x ≤ A}, δ x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ε / 4 := by
    have hb := (h5n A hA1).1 (fun x => δ x ^ 2) (K ^ 2 * (2 * εM) ^ 2) (by positivity) fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hM := hMn x hx
      have hw1 := hw.1 (R.ρ n x)
      have h1 : (R.M n a x + c n a) * w (R.ρ n x) ≤ 2 * εM := by nlinarith
      have h0 : 0 ≤ (R.M n a x + c n a) * w (R.ρ n x) := mul_nonneg (by linarith [hM0 x]) hw1.1
      have := pow_le_pow_left₀ (abs_nonneg _) (hδ x) 2
      rw [sq_abs] at this
      refine this.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
    simp only [abs_pow, sq_abs] at hb
    refine hb.trans ?_
    have h2 : εM ≤ Real.sqrt (ε / (4 * (Y + 1))) / 2 := min_le_right _ _
    have h3 : (2 * εM) ^ 2 ≤ ε / (4 * (Y + 1)) := by
      have h0 : 0 ≤ 2 * εM := by positivity
      have h4 : 2 * εM ≤ Real.sqrt (ε / (4 * (Y + 1))) := by linarith
      calc (2 * εM) ^ 2 ≤ Real.sqrt (ε / (4 * (Y + 1))) ^ 2 := pow_le_pow_left₀ h0 h4 2
        _ = ε / (4 * (Y + 1)) := Real.sq_sqrt (by positivity)
    calc C₀ * A ^ d * (K ^ 2 * (2 * εM) ^ 2) = Y * (2 * εM) ^ 2 := by ring
      _ ≤ (Y + 1) * (ε / (4 * (Y + 1))) := mul_le_mul (by linarith) h3 (by positivity) (by linarith)
      _ = ε / 4 := by field_simp
  -- high frequencies
  have hT : MeasurableSet {x | A < R.ρ n x} := measurableSet_lt measurable_const (h.rho n)
  obtain ⟨hwi, hτA⟩ := hτn A hA1
  have hw2T : ∫ x in {x | A < R.ρ n x}, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C₀ * |τ A| :=
    ((h5n A hA1).2 (fun x => w (R.ρ n x)) hwi).trans (mul_le_mul_of_nonneg_left (hτA.trans (le_abs_self _)) h5.1)
  have p2 : ∫ x in {x | A < R.ρ n x}, δ x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ε / 4 + ε / 4 := by
    have hwchr : Integrable (fun x => w (R.ρ n x) ^ 2 * chrW (R.φ n) x) ((R.ν n).restrict {x | A < R.ρ n x}) := by
      refine (hchr.restrict).mono' ((hwi.aestronglyMeasurable).mul hchr.restrict.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      have hP := chrW_nonneg (R.φ n) x
      have hw1 : w (R.ρ n x) ^ 2 ≤ 1 := by have := hw.1 (R.ρ n x); nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hP)]
      nlinarith
    calc ∫ x in {x | A < R.ρ n x}, δ x ^ 2 * chrW (R.φ n) x ∂R.ν n
        ≤ ∫ x in {x | A < R.ρ n x}, (2 * K ^ 2 * δw * (R.M n a x ^ 2 * chrW (R.φ n) x) +
            2 * K ^ 2 * c n a ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x)) ∂R.ν n := by
          refine setIntegral_mono_on hδ2i.integrableOn
            (((hM2.const_mul _).integrableOn).add (hwchr.const_mul _)) hT fun x hx => ?_
          have hwj : w (R.ρ n x) ^ 2 < δw := hA0 _ ((le_max_left _ _).trans (le_of_lt hx))
          have hP := chrW_nonneg (R.φ n) x
          have hM2' : R.M n a x ^ 2 * w (R.ρ n x) ^ 2 ≤ R.M n a x ^ 2 * δw :=
            mul_le_mul_of_nonneg_left hwj.le (sq_nonneg _)
          calc δ x ^ 2 * chrW (R.φ n) x
              ≤ 2 * K ^ 2 * (R.M n a x ^ 2 * w (R.ρ n x) ^ 2 + c n a ^ 2 * w (R.ρ n x) ^ 2) * chrW (R.φ n) x :=
                mul_le_mul_of_nonneg_right (hδ2 x) hP
            _ ≤ 2 * K ^ 2 * (R.M n a x ^ 2 * δw + c n a ^ 2 * w (R.ρ n x) ^ 2) * chrW (R.φ n) x := by
                gcongr
            _ = _ := by ring
      _ = 2 * K ^ 2 * δw * ∫ x in {x | A < R.ρ n x}, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n +
            2 * K ^ 2 * c n a ^ 2 * ∫ x in {x | A < R.ρ n x}, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n := by
          rw [integral_add ((hM2.const_mul _).integrableOn) (hwchr.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * K ^ 2 * δw * |C4| + 2 * K ^ 2 * c n a ^ 2 * (C₀ * |τ A|) := by
          gcongr
          · exact (setIntegral_le_integral hM2 (ae_of_all _ fun x =>
              mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))).trans ((hC4n a).trans (le_abs_self _))
      _ ≤ ε / 4 + ε / 4 := by
          refine add_le_add ?_ (by linarith [hcln])
          rw [hδwdef]
          have hK1 : 0 < K ^ 2 + 1 := by positivity
          have hC1 : 0 < |C4| + 1 := by positivity
          rw [show 2 * K ^ 2 * (ε / (8 * (K ^ 2 + 1) * (|C4| + 1))) * |C4| =
              (ε / 4) * ((K ^ 2 / (K ^ 2 + 1)) * (|C4| / (|C4| + 1))) by field_simp; ring]
          have : K ^ 2 / (K ^ 2 + 1) * (|C4| / (|C4| + 1)) ≤ 1 := by
            have h1 : K ^ 2 / (K ^ 2 + 1) ≤ 1 := (div_le_one hK1).2 (by linarith)
            have h2 : |C4| / (|C4| + 1) ≤ 1 := (div_le_one hC1).2 (by linarith)
            have h1' : 0 ≤ K ^ 2 / (K ^ 2 + 1) := by positivity
            have h2' : 0 ≤ |C4| / (|C4| + 1) := by positivity
            nlinarith
          nlinarith
  linarith

/-- **Item 5, unbounded envelopes**: `tr(DₐE_{0,η}) → 0`. -/
theorem tendsto_trace_D_mul_Eeta_L4 {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N} {b : ℕ → Fin q → X → ℝ}
    {c : ℕ → Fin q → ℝ} (hL : R.LocalM) (hR : R.RegL4) (h : R.HypCL4 w C₀ d η b c) (a : Fin q) :
    Tendsto (fun n => (R.D n a * R.Eeta n η).trace) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKev⟩ := h.nuis
  have hw := h.hw
  have h5 := h.h5
  obtain ⟨CD, hCD⟩ := R.trace_D_sq_le_C_L4 hR hL.2.1 (hL.2.2 0)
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
    simpa using (R.tendsto_norm_D hL.1 a).mul_const (C₀ * A ^ d * K)
  filter_upwards [h5.2, hKev, hCD, hτ, hDn.eventually (gt_mem_nhds (half_pos hε))]
    with n h5n hKn hCDn hτn hDnn
  set r := R.r n 0 η
  set S := {x | R.ρ n x ≤ A}
  set T := {x | A < R.ρ n x}
  have hS : MeasurableSet S := measurableSet_le (h.rho n) measurable_const
  have hT : MeasurableSet T := measurableSet_lt measurable_const (h.rho n)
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
  have hble : BddSymb (R.ν n) rle K := ⟨(h.rm n).indicator hS, ae_of_all _ (hind S)⟩
  have hbgt : BddSymb (R.ν n) rgt K := ⟨(h.rm n).indicator hT, ae_of_all _ (hind T)⟩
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
        (hint.const_mul (K ^ 2)).mono' ((h.rm n).restrict.pow 2)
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

end L2Rep

/-- **`RepMatConcl` with unbounded envelopes and given derivative symbols at the nuisance values**: from `LocalM`,
`RegL4` (part (a), `conditions_a_of_hyps_L4`) and `HypCL4` at every `η ∈ H` (part (c), `trace_core`), with
`B n a η = Π b(η)ₙₐ Π`. -/
theorem L2Rep.repMatConcl_L4c {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X) {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    {H : Set N} (b : N → ℕ → Fin q → X → ℝ) (c : N → ℕ → Fin q → ℝ) (hL : R.LocalM) (hR : R.RegL4)
    (hC : ∀ η ∈ H, R.HypCL4 w C₀ d η (b η) (c η)) :
    RepMatConcl R.E R.D R.Eeta (fun n a η => l2Mat (R.ν n) (R.φ n) (b η n a)) H := by
  obtain ⟨h1, h2, h3, h4⟩ := R.conditions_a_of_hyps_L4 hL hR
  have core : ∀ η ∈ H,
      (∀ a, Tendsto (fun n => (((1 + R.Eeta n η)⁻¹ * l2Mat (R.ν n) (R.φ n) (b η n a) * (1 + R.Eeta n η)⁻¹ -
        R.D n a) * ((1 + R.Eeta n η)⁻¹ * l2Mat (R.ν n) (R.φ n) (b η n a) * (1 + R.Eeta n η)⁻¹ - R.D n a)).trace)
        atTop (𝓝 0)) ∧
      (∀ a, Tendsto (fun n => ((1 + R.Eeta n η)⁻¹ * l2Mat (R.ν n) (R.φ n) (b η n a)).trace -
        ((1 + R.Eeta n η)⁻¹ * l2Mat (R.ν n) (R.φ n) (b η n a) * (1 + R.Eeta n η)⁻¹).trace) atTop (𝓝 0)) ∧
      (∀ a a', Tendsto (fun n => ((1 + R.Eeta n η)⁻¹ * l2Mat (R.ν n) (R.φ n) (b η n a) * (1 + R.Eeta n η)⁻¹ *
        l2Mat (R.ν n) (R.φ n) (b η n a')).trace / 2 - (R.D n a * R.D n a').trace / 2) atTop (𝓝 0)) :=
    fun η hη => by
    have h := hC η hη
    obtain ⟨c', C', hc', hev⟩ := h.spec
    obtain ⟨CE, hCE⟩ := L2Rep.trace_Eeta_le_L4 h
    obtain ⟨CB, hCB⟩ := R.trace_D_sq_le_C_L4 hR hL.2.1 (hL.2.2 0)
    exact trace_core (fun n => R.Eeta n η) (fun n a => l2Mat (R.ν n) (R.φ n) (b η n a)) R.D
      (fun n => R.Eeta_symm n η) (fun n a => l2Mat_transpose _ _) R.D_symm hc' (hev.mono fun n hn i => (hn i).1)
      hCE hCB (R.tendsto_norm_D hL.1) (L2Rep.tendsto_trace_bsub_L4 hL hR h)
      (L2Rep.tendsto_trace_D_mul_Eeta_L4 hL hR h)
  refine ⟨R.E_symm, R.D_symm, R.Eeta_symm, fun n a η => l2Mat_transpose _ _, h1, h2, h3, h4,
    fun η hη => (core η hη).1, fun η hη => (core η hη).2.1, fun η hη => (core η hη).2.2,
    fun η hη => (hC η hη).spec, fun η hη => L2Rep.trace_Eeta_le_L4 (hC η hη)⟩

end MLEJets.Bridge
