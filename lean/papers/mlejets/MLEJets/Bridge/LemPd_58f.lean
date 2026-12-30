import MLEJets.Bridge.PdGram_56f
import MLEJets.Bridge.PdNoise_56f
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# `lem:pd-mono`, `lem:pd-weights`, `lem:pd-gram` (`supp/part2.tex`), each as one theorem

* **`lem_pd_mono_paper_58f`**: `tr(Σ⁻¹BΣ⁻¹B) ≤ tr(Σ'⁻¹BΣ'⁻¹B)` for `Σ ⪰ Σ' ≻ 0`, `B` symmetric (real), Hermitian (complex).
* **`lem_pd_weights_paper_58f`**: `ε_n → 0`, and `eq:pd-AA` for `g, g' ∈ C¹_c(K₀)`.
* **`lem_pd_gram_paper_58f`**: the operator norm of the Gram matrix of several tapers.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.DensityR56f

/-! ### `lem:pd-mono` -/

section Mono

open Matrix
open scoped ComplexOrder MatrixOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_mul_nonneg_58f {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same C).trace_nonneg

lemma inv_sub_inv_58f {S S' : Matrix n n 𝕜} (hS' : S'.PosDef) (hle : (S - S').PosSemidef) : (S'⁻¹ - S⁻¹).PosSemidef := by
  have hS : S.PosDef := by simpa using hS'.add_posSemidef hle
  have u := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have u' := (Matrix.isUnit_iff_isUnit_det _).1 hS'.isUnit
  have hSi : (S⁻¹)ᴴ = S⁻¹ := hS.inv.isHermitian
  have hΔ : (S - S')ᴴ = S - S' := hle.isHermitian
  have e1 : S⁻¹ * (S - S') * S'⁻¹ = S'⁻¹ - S⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ u, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ u', Matrix.mul_one]
  have e2 : S'⁻¹ * (S - S') * S⁻¹ = S'⁻¹ - S⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ u', Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
  have e : S'⁻¹ - S⁻¹ = (S⁻¹)ᴴ * (S - S') * S⁻¹ + ((S - S') * S⁻¹)ᴴ * S'⁻¹ * ((S - S') * S⁻¹) := by
    rw [conjTranspose_mul, hSi, hΔ]
    have h1 : S⁻¹ * (S - S') * S'⁻¹ * ((S - S') * S⁻¹) = S⁻¹ * (S - S') * (S'⁻¹ - S⁻¹) := by
      rw [← e2]; simp only [Matrix.mul_assoc]
    rw [h1, ← Matrix.mul_add, add_sub_cancel, e1]
  rw [e]
  exact (hle.conjTranspose_mul_mul_same _).add (hS'.inv.posSemidef.conjTranspose_mul_mul_same _)

lemma trace_mono_58f {S S' B : Matrix n n 𝕜} (hS' : S'.PosDef) (hle : (S - S').PosSemidef) (hB : B.IsHermitian) :
    (S⁻¹ * B * S⁻¹ * B).trace ≤ (S'⁻¹ * B * S'⁻¹ * B).trace := by
  have hS : S.PosDef := by simpa using hS'.add_posSemidef hle
  have h := inv_sub_inv_58f hS' hle
  set X := S⁻¹
  set Y := S'⁻¹
  have c : ∀ {M : Matrix n n 𝕜}, M.PosSemidef → (B * M * B).PosSemidef := fun {M} hM => by
    have := hM.conjTranspose_mul_mul_same B
    rwa [hB.eq] at this
  have h1 := trace_mul_nonneg_58f h (c hS'.inv.posSemidef)
  have h2 := trace_mul_nonneg_58f h (c hS.inv.posSemidef)
  have e1 : (X * B * Y * B).trace = (Y * B * X * B).trace := by
    rw [show X * B * Y * B = (X * B) * (Y * B) by simp only [Matrix.mul_assoc], trace_mul_comm]; simp only [Matrix.mul_assoc]
  have e : (Y * B * Y * B).trace - (X * B * X * B).trace = ((Y - X) * (B * Y * B)).trace + ((Y - X) * (B * X * B)).trace := by
    simp only [Matrix.sub_mul, trace_sub, ← Matrix.mul_assoc]
    rw [e1]; ring
  rw [← sub_nonneg, e]
  exact add_nonneg h1 h2

/-- **`lem:pd-mono`** (`supp/part2.tex`): if `Σ ⪰ Σ' ≻ 0` and `B` is symmetric, then `tr(Σ⁻¹BΣ⁻¹B) ≤ tr(Σ'⁻¹BΣ'⁻¹B)`. First part: real
matrices, the paper's statement; second part: complex Hermitian matrices (the order of `ℂ`: both traces differ by a real `≥ 0`). -/
theorem lem_pd_mono_paper_58f :
    (∀ {S S' B : Matrix n n ℝ}, S'.PosDef → (S - S').PosSemidef → B.IsSymm →
      (S⁻¹ * B * S⁻¹ * B).trace ≤ (S'⁻¹ * B * S'⁻¹ * B).trace) ∧
    ∀ {S S' B : Matrix n n ℂ}, S'.PosDef → (S - S').PosSemidef → B.IsHermitian →
      (S⁻¹ * B * S⁻¹ * B).trace ≤ (S'⁻¹ * B * S'⁻¹ * B).trace :=
  ⟨fun h1 h2 h3 => trace_mono_58f h1 h2 (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h3),
    fun h1 h2 h3 => trace_mono_58f h1 h2 h3⟩

end Mono

open MeasureTheory Filter Topology Set Metric Module GaussianLean GaussianLean.Taper GaussianLean.TaperGrid GaussianLean.WeightedL2
open scoped ENNReal ComplexConjugate InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### `lem:pd-weights` -/

lemma sq_int_le_58f {h : ℝ → ℝ} (hh : Continuous h) : (∫ s in Ioc (0 : ℝ) 1, h s) ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, h s ^ 2 := by
  have i1 : IntegrableOn h (Ioc 0 1) := (hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun s => h s ^ 2) (Ioc 0 1) := ((hh.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  set c := ∫ s in Ioc (0 : ℝ) 1, h s with hc
  have h0 : 0 ≤ ∫ s in Ioc (0 : ℝ) 1, (h s - c) ^ 2 := integral_nonneg fun s => sq_nonneg _
  have e : ∫ s in Ioc (0 : ℝ) 1, (h s - c) ^ 2 = (∫ s in Ioc (0 : ℝ) 1, h s ^ 2) - c ^ 2 := by
    have e1 : ∀ s, (h s - c) ^ 2 = h s ^ 2 - 2 * c * h s + c ^ 2 := fun s => by ring
    simp_rw [e1]
    have a1 : ∫ s in Ioc (0 : ℝ) 1, (h s ^ 2 - 2 * c * h s + c ^ 2) =
        (∫ s in Ioc (0 : ℝ) 1, (h s ^ 2 - 2 * c * h s)) + ∫ _s in Ioc (0 : ℝ) 1, c ^ 2 :=
      integral_add (i2.sub (i1.const_mul (2 * c))) (integrable_const _)
    have a2 : ∫ s in Ioc (0 : ℝ) 1, (h s ^ 2 - 2 * c * h s) = (∫ s in Ioc (0 : ℝ) 1, h s ^ 2) - 2 * c * c := by
      rw [integral_sub i2 (i1.const_mul (2 * c)), integral_const_mul]
    rw [a1, a2, setIntegral_const]
    simp; ring
  rw [e] at h0; linarith

/-- `∫|H(x+z)-H(x)|²dx ≤ |z|²∫|∇H|²`. -/
theorem shift_grad_58f {H : E → ℂ} (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H) (z : E) :
    ∫ x, ‖H (x + z) - H x‖ ^ 2 ≤ ‖z‖ ^ 2 * ∫ x, ‖fderiv ℝ H x‖ ^ 2 := by
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have hDc : HasCompactSupport (fderiv ℝ H) := hHc.fderiv ℝ
  have hD2c : HasCompactSupport fun x => ‖fderiv ℝ H x‖ ^ 2 := hDc.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hD2 : Integrable fun x => ‖fderiv ℝ H x‖ ^ 2 := (hD.norm.pow 2).integrable_of_hasCompactSupport hD2c
  have hjoint : Continuous fun p : E × ℝ => ‖fderiv ℝ H (p.1 + p.2 • z)‖ ^ 2 := by fun_prop
  have hint : Integrable (Function.uncurry fun (x : E) (s : ℝ) => ‖fderiv ℝ H (x + s • z)‖ ^ 2)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_prod_iff' hjoint.aestronglyMeasurable).2 ⟨Eventually.of_forall fun s => hD2.comp_add_right (s • z), ?_⟩
    have e : ∀ s : ℝ, ∫ x, ‖Function.uncurry (fun (x : E) (s : ℝ) => ‖fderiv ℝ H (x + s • z)‖ ^ 2) (x, s)‖ = ∫ x, ‖fderiv ℝ H x‖ ^ 2 := fun s => by
      simp only [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_add_right_eq_self (fun x => ‖fderiv ℝ H x‖ ^ 2) (s • z)
    exact (integrable_const (∫ x, ‖fderiv ℝ H x‖ ^ 2)).congr (Eventually.of_forall fun s => (e s).symm)
  have hpt : ∀ x, ‖H (x + z) - H x‖ ^ 2 ≤ ‖z‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ H (x + s • z)‖ ^ 2 := fun x => by
    have hcs : Continuous fun s : ℝ => fderiv ℝ H (x + s • z) := hD.comp (by fun_prop)
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => H (x + s • z)) (fderiv ℝ H (x + s • z) z) s := fun s => by
      have h1 : HasFDerivAt H (fderiv ℝ H (x + s • z)) (x + s • z) := (hH.differentiable one_ne_zero _).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => x + s • z) z s := by simpa using ((hasDerivAt_id s).smul_const z).const_add x
      exact h1.comp_hasDerivAt s h2
    have h1 : ∫ s in (0 : ℝ)..1, fderiv ℝ H (x + s • z) z = H (x + z) - H x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) ((hcs.clm_apply continuous_const).intervalIntegrable _ _)]
      simp
    rw [← h1, intervalIntegral.integral_of_le zero_le_one]
    have h2 : ‖∫ s in Ioc (0 : ℝ) 1, fderiv ℝ H (x + s • z) z‖ ≤ ‖z‖ * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ H (x + s • z)‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono (((hcs.clm_apply continuous_const).norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (((hcs.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _) fun s => ?_
      rw [mul_comm]; exact ContinuousLinearMap.le_opNorm _ _
    calc _ ≤ (‖z‖ * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ H (x + s • z)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_int_le_58f hcs.norm) (sq_nonneg _)
  have hsw : ∫ x, ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ H (x + s • z)‖ ^ 2 = ∫ x, ‖fderiv ℝ H x‖ ^ 2 := by
    rw [integral_integral_swap hint]
    have e : ∀ s : ℝ, ∫ x, ‖fderiv ℝ H (x + s • z)‖ ^ 2 = ∫ x, ‖fderiv ℝ H x‖ ^ 2 := fun s =>
      integral_add_right_eq_self (fun x => ‖fderiv ℝ H x‖ ^ 2) (s • z)
    simp_rw [e]; simp
  have hHm := hH.continuous
  have hsub : HasCompactSupport fun x => H (x + z) - H x := (hHc.comp_homeomorph (Homeomorph.addRight z)).sub hHc
  have hL : Integrable fun x => ‖H (x + z) - H x‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hsub.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  calc _ ≤ ∫ x, ‖z‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ H (x + s • z)‖ ^ 2 :=
        integral_mono hL (hint.integral_prod_left.const_mul _) hpt
    _ = _ := by rw [integral_const_mul, hsw]

lemma cs_58f {F G : E → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F) (hG : Continuous G) (hGc : HasCompactSupport G) :
    ∫ x, ‖F x‖ * ‖G x‖ ≤ Real.sqrt (∫ x, ‖F x‖ ^ 2) * Real.sqrt (∫ x, ‖G x‖ ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E)) (p := 2) (q := 2) (by constructor <;> norm_num)
    (Eventually.of_forall fun x => norm_nonneg (F x)) (Eventually.of_forall fun x => norm_nonneg (G x))
    (by simpa using (hF.memLp_of_hasCompactSupport hFc (p := 2)).norm) (by simpa using (hG.memLp_of_hasCompactSupport hGc (p := 2)).norm)
  refine h.trans (le_of_eq ?_)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]

/-- The double integral of the shift, two functions. -/
lemma shift_double_58f {F H : E → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F) (hH : Continuous H) (hHc : HasCompactSupport H)
    {R s : ℝ} (hs : 0 ≤ s) (hsh : ∀ z : E, ‖z‖ ≤ R → ∫ x, ‖H (x + z) - H x‖ ^ 2 ≤ s ^ 2) :
    Integrable (fun x => ‖F x‖ * ∫ z in closedBall (0 : E) R, ‖H (x + z) - H x‖) ∧
    ∫ x, ‖F x‖ * ∫ z in closedBall (0 : E) R, ‖H (x + z) - H x‖ ≤
      volume.real (closedBall (0 : E) R) * (Real.sqrt (∫ x, ‖F x‖ ^ 2) * s) := by
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous hH
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfin : volume (closedBall (0 : E) R) < ⊤ := measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : E) R)) := ⟨by simpa using hfin⟩
  have hi0 : Integrable fun x => ‖F x‖ := (hF.norm).integrable_of_hasCompactSupport hFc.norm
  have hint : Integrable (Function.uncurry fun (x z : E) => ‖F x‖ * ‖H (x + z) - H x‖)
      (volume.prod (volume.restrict (closedBall (0 : E) R))) := by
    have hb : Integrable (fun p : E × E => ‖F p.1‖ * (2 * M)) (volume.prod (volume.restrict (closedBall (0 : E) R))) :=
      Integrable.mul_prod (f := fun x => ‖F x‖) (g := fun _ => 2 * M) hi0 (integrable_const _)
    refine hb.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith [norm_sub_le (H (p.1 + p.2)) (H p.1), hM (p.1 + p.2), hM p.1]
  have e : ∀ x, ‖F x‖ * ∫ z in closedBall (0 : E) R, ‖H (x + z) - H x‖ =
      ∫ z in closedBall (0 : E) R, ‖F x‖ * ‖H (x + z) - H x‖ := fun x => (integral_const_mul _ _).symm
  simp_rw [e]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  have hcs : ∀ z : E, ‖z‖ ≤ R → ∫ x, ‖F x‖ * ‖H (x + z) - H x‖ ≤ Real.sqrt (∫ x, ‖F x‖ ^ 2) * s := by
    intro z hz
    refine (cs_58f hF hFc (by fun_prop : Continuous fun x => H (x + z) - H x)
      ((hHc.comp_homeomorph (Homeomorph.addRight z)).sub hHc)).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt (hsh z hz)).trans (le_of_eq (Real.sqrt_sq hs))
  calc ∫ z in closedBall (0 : E) R, ∫ x, ‖F x‖ * ‖H (x + z) - H x‖ ≤
      ∫ z in closedBall (0 : E) R, Real.sqrt (∫ x, ‖F x‖ ^ 2) * s := by
        refine setIntegral_mono_on hint.integral_prod_right (integrable_const _) isClosed_closedBall.measurableSet fun z hz => ?_
        exact hcs z (by simpa using hz)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- **`eq:pd-AA`** for weights with the properties of `lem:nllpr`, multiplied by `n`. -/
theorem noise_bilin_58f {N : ℕ} {t : Fin N → E} {u : Fin N → E → ℝ} (hum : ∀ j, Measurable (u j)) {b CW r : ℝ} (hb0 : 0 ≤ b)
    (hub : ∀ j y, |u j y| ≤ b) (hus : ∀ y, ∑ j, |u j y| ≤ CW) (hsu : ∀ j y, r < dist (t j) y → u j y = 0) {ρ : E → ℝ}
    {K₀ : Set E} {cρ ε : ℝ} (hcρ : 0 < cρ) (hρ : ∀ z ∈ K₀, cρ ≤ ρ z) (hε0 : 0 ≤ ε)
    (hε : ∀ z ∈ K₀, |N * ρ z * (∑ j, u j z * ∫ y, u j y) - 1| ≤ ε)
    {F H : E → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F) (hFK : ∀ x, x ∉ K₀ → F x = 0)
    (hH : Continuous H) (hHc : HasCompactSupport H)
    (hFρ : Integrable fun x => F x * conj (H x) / (ρ x : ℂ)) {s : ℝ} (hs : 0 ≤ s)
    (hsh : ∀ z : E, ‖z‖ ≤ 2 * r → ∫ x, ‖H (x + z) - H x‖ ^ 2 ≤ s ^ 2) :
    ‖(N : ℂ) * ∑ j, lprCoef u F j * conj (lprCoef u H j) - ∫ x, F x * conj (H x) / (ρ x : ℂ)‖ ≤
      ε / cρ * (Real.sqrt (∫ x, ‖F x‖ ^ 2) * Real.sqrt (∫ x, ‖H x‖ ^ 2)) +
        N * (b * CW * (volume.real (closedBall (0 : E) (2 * r)) * (Real.sqrt (∫ x, ‖F x‖ ^ 2) * s))) := by
  classical
  have hCW : 0 ≤ CW := (Finset.sum_nonneg fun j _ => abs_nonneg (u j 0)).trans (hus 0)
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous hH
  have hui : ∀ j, Integrable (u j) := by
    intro j
    have h1 : IntegrableOn (fun _ : E => b) (closedBall (t j) r) := integrableOn_const measure_closedBall_lt_top.ne
    have h2 := (integrable_indicator_iff isClosed_closedBall.measurableSet).2 h1
    refine h2.mono' (hum j).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ closedBall (t j) r
    · rw [indicator_of_mem hy]; exact hub j y
    · rw [indicator_of_notMem hy, hsu j y (by rw [dist_comm]; simpa using hy)]; simp
  have huci : ∀ j, Integrable fun y => (u j y : ℂ) := fun j => (hui j).ofReal
  have hum' : ∀ j, AEStronglyMeasurable (fun y => (u j y : ℂ)) volume := fun j =>
    (Complex.measurable_ofReal.comp (hum j)).aestronglyMeasurable
  have hmulI : ∀ (G : E → ℂ), Continuous G → HasCompactSupport G → ∀ j, Integrable fun y => (u j y : ℂ) * G y := fun G h1 h2 j =>
    (h1.integrable_of_hasCompactSupport h2).bdd_mul (c := b) (hum' j) (Eventually.of_forall fun y => by simpa using hub j y)
  have huH := hmulI H hH hHc
  have huF := hmulI F hF hFc
  have hFHc : Continuous fun x => F x * conj (H x) := by fun_prop
  have hFHs : HasCompactSupport fun x => F x * conj (H x) := hFc.mul_right
  have huFH := hmulI _ hFHc hFHs
  have hFHi : Integrable fun x => ‖F x‖ * ‖H x‖ :=
    (hFHc.integrable_of_hasCompactSupport hFHs).norm.congr (Eventually.of_forall fun x => by simp)
  set w : Fin N → ℝ := fun j => ∫ y, u j y with hw
  have hdiff : ∀ j x, Integrable fun y => |u j y| * ‖H y - H x‖ := fun j x => by
    refine ((hui j).abs.mul_const (2 * M)).mono' (((hum j).abs.mul (hH.measurable.sub_const _).norm).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (H y) (H x), hM y, hM x]) (abs_nonneg _)
  have hwa : ∀ j x, ‖(w j : ℂ) * H x - lprCoef u H j‖ ≤ ∫ y, |u j y| * ‖H y - H x‖ := by
    intro j x
    have e : (w j : ℂ) * H x - lprCoef u H j = ∫ y, (u j y : ℂ) * (H x - H y) := by
      simp only [w, lprCoef]
      rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_sub ((huci j).mul_const _) (huH j)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [mul_sub])
    rw [e]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (H x)]
  set Φ : E → ℝ := fun x => ∫ z in closedBall (0 : E) (2 * r), ‖H (x + z) - H x‖ with hΦ
  obtain ⟨hΦi, hΦle⟩ := shift_double_58f hF hFc hH hHc hs hsh
  have hker : ∀ x, ∑ j, |u j x| * ∫ y, |u j y| * ‖H y - H x‖ ≤ b * CW * Φ x := by
    intro x
    have h1 : ∀ j, |u j x| * ∫ y, |u j y| * ‖H y - H x‖ ≤ |u j x| * (b * Φ x) := by
      intro j
      by_cases hj : u j x = 0
      · simp [hj]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hjx : dist (t j) x ≤ r := by by_contra hc; exact hj (hsu j x (not_le.1 hc))
      have hc : Continuous fun z => ‖H (x + z) - H x‖ := by fun_prop
      have hI : IntegrableOn (fun z => ‖H (x + z) - H x‖) (closedBall (0 : E) (2 * r)) :=
        hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      rw [← integral_add_left_eq_self (fun y => |u j y| * ‖H y - H x‖) x]
      calc ∫ z, |u j (x + z)| * ‖H (x + z) - H x‖ ≤
          ∫ z, (closedBall (0 : E) (2 * r)).indicator (fun z => b * ‖H (x + z) - H x‖) z := by
            refine integral_mono ((hdiff j x).comp_add_left x)
              ((integrable_indicator_iff isClosed_closedBall.measurableSet).2 (hI.const_mul b)) fun z => ?_
            by_cases hz : z ∈ closedBall (0 : E) (2 * r)
            · rw [indicator_of_mem hz]; exact mul_le_mul_of_nonneg_right (hub j _) (norm_nonneg _)
            · rw [indicator_of_notMem hz, hsu j (x + z) ?_]; · simp
              have hz' : 2 * r < ‖z‖ := by simpa using hz
              have : ‖z‖ ≤ dist (x + z) (t j) + dist (t j) x := by
                have := dist_triangle (x + z) (t j) x
                rwa [dist_eq_norm (x + z) x, add_sub_cancel_left] at this
              rw [dist_comm]; linarith
        _ = b * Φ x := by rw [integral_indicator isClosed_closedBall.measurableSet, integral_const_mul]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.sum_mul, mul_comm b CW, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hus x) (mul_nonneg hb0 (integral_nonneg fun _ => norm_nonneg _))
  have hTI : ∀ j, Integrable fun x => ((u j x : ℂ) * F x) * conj ((w j : ℂ) * H x - lprCoef u H j) := by
    intro j
    have hm := hmulI (fun x => F x * conj ((w j : ℂ) * H x - lprCoef u H j)) (by fun_prop) hFc.mul_right j
    exact hm.congr (Eventually.of_forall fun x => by simp only [mul_assoc])
  have hcoef : ∀ j, lprCoef u F j * conj (lprCoef u H j) - (w j : ℂ) * ∫ x, (u j x : ℂ) * (F x * conj (H x)) =
      -∫ x, ((u j x : ℂ) * F x) * conj ((w j : ℂ) * H x - lprCoef u H j) := by
    intro j
    set a := lprCoef u H j with ha
    have h1 : ∀ x, ((u j x : ℂ) * F x) * conj ((w j : ℂ) * H x - a) =
        (w j : ℂ) * ((u j x : ℂ) * (F x * conj (H x))) - ((u j x : ℂ) * F x) * conj a := fun x => by
      simp only [map_sub, map_mul, Complex.conj_ofReal]; ring
    rw [integral_congr_ae (Eventually.of_forall h1), integral_sub ((huFH j).const_mul _) ((huF j).mul_const _), integral_const_mul,
      integral_mul_const]
    simp only [lprCoef]; ring
  have hbd : ∀ j x, ‖((u j x : ℂ) * F x) * conj ((w j : ℂ) * H x - lprCoef u H j)‖ ≤
      ‖F x‖ * (|u j x| * ∫ y, |u j y| * ‖H y - H x‖) := by
    intro j x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have := mul_le_mul_of_nonneg_left (hwa j x) (mul_nonneg (abs_nonneg (u j x)) (norm_nonneg (F x)))
    linarith
  have hsum : ‖∑ j, (lprCoef u F j * conj (lprCoef u H j) - (w j : ℂ) * ∫ x, (u j x : ℂ) * (F x * conj (H x)))‖ ≤
      b * CW * (volume.real (closedBall (0 : E) (2 * r)) * (Real.sqrt (∫ x, ‖F x‖ ^ 2) * s)) := by
    calc _ ≤ ∑ j, ∫ x, ‖((u j x : ℂ) * F x) * conj ((w j : ℂ) * H x - lprCoef u H j)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [hcoef j, norm_neg]
          exact norm_integral_le_integral_norm _
      _ = ∫ x, ∑ j, ‖((u j x : ℂ) * F x) * conj ((w j : ℂ) * H x - lprCoef u H j)‖ :=
          (integral_finsetSum _ fun j _ => (hTI j).norm).symm
      _ ≤ ∫ x, b * CW * (‖F x‖ * Φ x) := by
          refine integral_mono (integrable_finsetSum _ fun j _ => (hTI j).norm) (hΦi.const_mul _) fun x => ?_
          refine (Finset.sum_le_sum fun j _ => hbd j x).trans ?_
          rw [← Finset.mul_sum]
          have := mul_le_mul_of_nonneg_left (hker x) (norm_nonneg (F x))
          linarith
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hΦle (mul_nonneg hb0 hCW)
  have hmain : ‖(N : ℂ) * ∑ j, (w j : ℂ) * (∫ x, (u j x : ℂ) * (F x * conj (H x))) - ∫ x, F x * conj (H x) / (ρ x : ℂ)‖ ≤
      ε / cρ * (Real.sqrt (∫ x, ‖F x‖ ^ 2) * Real.sqrt (∫ x, ‖H x‖ ^ 2)) := by
    have e : (N : ℂ) * ∑ j, (w j : ℂ) * (∫ x, (u j x : ℂ) * (F x * conj (H x))) =
        ∫ x, (N : ℂ) * ∑ j, (w j : ℂ) * ((u j x : ℂ) * (F x * conj (H x))) := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ => (huFH j).const_mul _]
      simp_rw [integral_const_mul]
    have hi : Integrable fun x => (N : ℂ) * ∑ j, (w j : ℂ) * ((u j x : ℂ) * (F x * conj (H x))) :=
      (integrable_finsetSum _ fun j _ => (huFH j).const_mul _).const_mul _
    rw [e, ← integral_sub hi hFρ]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cs_58f hF hFc hH hHc) (div_nonneg hε0 hcρ.le))
    rw [← integral_const_mul]
    refine integral_mono (hi.sub hFρ).norm (hFHi.const_mul _) fun x => ?_
    by_cases hx : x ∈ K₀
    · have h1 := hε x hx
      have hρx := lt_of_lt_of_le hcρ (hρ x hx)
      have hρc : (ρ x : ℂ) ≠ 0 := by exact_mod_cast hρx.ne'
      have e2 : (N : ℂ) * ∑ j, (w j : ℂ) * ((u j x : ℂ) * (F x * conj (H x))) - F x * conj (H x) / (ρ x : ℂ) =
          F x * conj (H x) / (ρ x : ℂ) * ((N * ρ x * (∑ j, u j x * ∫ y, u j y) - 1 : ℝ) : ℂ) := by
        have : ∑ j, (w j : ℂ) * ((u j x : ℂ) * (F x * conj (H x))) = F x * conj (H x) * ((∑ j, u j x * w j : ℝ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; simp only [w]; push_cast; field_simp
      show ‖(N : ℂ) * ∑ j, (w j : ℂ) * ((u j x : ℂ) * (F x * conj (H x))) - F x * conj (H x) / (ρ x : ℂ)‖ ≤ _
      rw [e2, norm_mul, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hρx]
      calc _ ≤ ‖F x‖ * ‖H x‖ / cρ * ε := by
            refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hcρ (hρ x hx)
        _ = _ := by ring
    · simp [hFK x hx]
  have e3 : (N : ℂ) * ∑ j, lprCoef u F j * conj (lprCoef u H j) - ∫ x, F x * conj (H x) / (ρ x : ℂ) =
      (N : ℂ) * ∑ j, (lprCoef u F j * conj (lprCoef u H j) - (w j : ℂ) * ∫ x, (u j x : ℂ) * (F x * conj (H x))) +
        ((N : ℂ) * ∑ j, (w j : ℂ) * (∫ x, (u j x : ℂ) * (F x * conj (H x))) - ∫ x, F x * conj (H x) / (ρ x : ℂ)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, add_comm]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

/-- `ε_n = sup_{x∈K₀}|nρ(x)∑_tu_t(x)∫u_t(y)dy - 1|`, `u_t` the weights of `lem:nllpr` on `K₁`, `n` the number of locations. -/
def epsPd_58f (m : ℕ) (ρ : E → ℝ) (K₀ K₁ : Set E) {N : ℕ} (t : Fin N → E) (r : ℝ) : ℝ :=
  sSup ((fun z => |N * ρ z * (∑ j, uw_56f m K₁ t r j z * ∫ y, uw_56f m K₁ t r j y) - 1|) '' K₀)

set_option maxHeartbeats 800000 in
/-- **`lem:pd-weights`** (`supp/part2.tex`). Under `ass:nlequi` (`AssNlequi_56f`, `K_n` locations with multiplicity, `K_n → ∞`), `K₀ ⊂ K₁°`,
`K₁ ⊂ D°` compact, `u_t(x)` the weights of `lem:nllpr` on `K₁` (`uw_56f`), `a_t(g) = ∫u_tg` (`lprCoef`), `c_ρ` any lower bound of `ρ`:
1. `ε_n → 0`;
2. `eq:pd-AA`: there is `C`, independent of `n`, `g`, `g'`, such that for all large `n` and all `g, g' ∈ C¹_c(K₀)`, complex valued,
   `|∑_ta_t(g)\overline{a_t(g')} - ∫g\overline{g'}/(nρ)| ≤ (ε_n/(c_ρn))‖g‖₂‖g'‖₂ + (Cr_n/n)‖g‖₂‖∇g'‖₂`.
`|∇g'|` is the operator norm of the derivative, at most the Euclidean norm of the gradient. "Large `n`" is where the weights exist. -/
theorem lem_pd_weights_paper_58f {s : ℝ} {D : Set E} (hDb : Bornology.IsBounded D) {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ}
    {x : ∀ n : ℕ, Fin (Kn n) → E} (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) {K₀ K₁ : Set E}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hK01 : K₀ ⊆ interior K₁) (hKD : K₁ ⊆ interior D)
    {cρ : ℝ} (hcρ : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) :
    Tendsto (fun n => epsPd_58f m ρ K₀ K₁ (x n) (rr n)) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ g g' : E → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ K₀ → ContDiff ℝ 1 g' → tsupport g' ⊆ K₀ →
      ‖∑ j, lprCoef (uw_56f m K₁ (x n) (rr n)) g j * conj (lprCoef (uw_56f m K₁ (x n) (rr n)) g' j) -
          ∫ y, g y * conj (g' y) / ((Kn n * ρ y : ℝ) : ℂ)‖ ≤
        epsPd_58f m ρ K₀ K₁ (x n) (rr n) / (cρ * Kn n) * Real.sqrt (∫ y, ‖g y‖ ^ 2) * Real.sqrt (∫ y, ‖g' y‖ ^ 2) +
          C * rr n / Kn n * Real.sqrt (∫ y, ‖g y‖ ^ 2) * Real.sqrt (∫ y, ‖fderiv ℝ g' y‖ ^ 2) := by
  classical
  have hsup0 : ∀ n, 0 ≤ epsPd_58f m ρ K₀ K₁ (x n) (rr n) := fun n =>
    Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact abs_nonneg _)
  have hK01' : K₀ ⊆ closure D := fun y hy => subset_closure (interior_subset (hKD (interior_subset (hK01 hy))))
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (pd_weights_eps_56f hDb h hKn hK₀ hK₁ hK01 hKD (half_pos hε))
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup0 n)]
    refine lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
    rintro _ ⟨z, hz, rfl⟩
    exact hn₀ n hn.le z hz
  obtain ⟨CW, κ', Cu, hκ', hCu, hCW, hwt⟩ := weights_lpr_56f h hKn hK₁ hKD
  have hCW0 : 0 ≤ CW := by linarith
  set V := volume.real (closedBall (0 : E) 1) with hVd
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨Cu * CW * (2 ^ d * V) * 2, by positivity, ?_⟩
  filter_upwards [hwt, pd_weights_eps_56f hDb h hKn hK₀ hK₁ hK01 hKD one_pos, h.r_pos, hKn.eventually_ge_atTop 1]
    with n hw hwe hr hn1 g g' hg hgK hg' hgK'
  obtain ⟨-, hub, hus, hsu, -, hum⟩ := hw
  have hn0 : (0 : ℝ) < Kn n := by exact_mod_cast hn1
  have hbdd : BddAbove ((fun z => |Kn n * ρ z * (∑ j, uw_56f m K₁ (x n) (rr n) j z * ∫ y, uw_56f m K₁ (x n) (rr n) j y) - 1|) '' K₀) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact hwe z hz⟩
  have hgc : HasCompactSupport g := hK₀.of_isClosed_subset (isClosed_tsupport g) hgK
  have hgc' : HasCompactSupport g' := hK₀.of_isClosed_subset (isClosed_tsupport g') hgK'
  have hz : ∀ y, y ∉ K₀ → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hgK h)
  have hcg := hg.continuous
  have hcg' := hg'.continuous
  have hFρ : Integrable fun y => g y * conj (g' y) / (ρ y : ℂ) := by
    have h1 : IntegrableOn (fun y => g y * conj (g' y) / (ρ y : ℂ)) K₀ :=
      ((by fun_prop : Continuous fun y => g y * conj (g' y)).continuousOn.div
        (Complex.continuous_ofReal.comp_continuousOn (h.rho_cont.mono hK01')) fun y hy => by
          have := lt_of_lt_of_le hcρ (hρ y (hK01' hy))
          exact Complex.ofReal_ne_zero.2 this.ne').integrableOn_compact hK₀
    refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
    by_contra hc'
    exact hy (by simp [hz y hc'])
  set G := Real.sqrt (∫ y, ‖fderiv ℝ g' y‖ ^ 2) with hG
  have hG2 : G ^ 2 = ∫ y, ‖fderiv ℝ g' y‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hmain := noise_bilin_58f (t := x n) hum (by positivity : 0 ≤ Cu / (Kn n * rr n ^ d)) hub hus hsu hcρ (fun z hz => hρ z (hK01' hz))
    (hsup0 n) (fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩) hcg hgc hz hcg' hgc' hFρ (s := 2 * rr n * G) (by positivity) (fun z hz => by
      refine (shift_grad_58f hg' hgc' z).trans ?_
      rw [← hG2, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _))
  have hball : volume.real (closedBall (0 : E) (2 * rr n)) = 2 ^ d * rr n ^ d * V := by
    rw [Measure.real, Measure.addHaar_closedBall' _ _ (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin, mul_pow]; rfl
  have hNc : (Kn n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have e1 : ∫ y, g y * conj (g' y) / ((Kn n * ρ y : ℝ) : ℂ) = (Kn n : ℂ)⁻¹ * ∫ y, g y * conj (g' y) / (ρ y : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    push_cast
    simp only [div_eq_mul_inv, mul_inv]; ring
  have e2 : ∀ A B : ℂ, A - (Kn n : ℂ)⁻¹ * B = (Kn n : ℂ)⁻¹ * ((Kn n : ℂ) * A - B) := fun A B => by field_simp
  rw [e1, e2, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hn0.le)).trans (le_of_eq ?_)
  rw [hball]
  have hrd : rr n ^ d ≠ 0 := (pow_pos hr d).ne'
  field_simp

/-! ### `lem:pd-gram` -/

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of a Gram matrix from the synthesis bound. -/
lemma gram_norm_58f {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype κ] [DecidableEq κ] (v : κ → F) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ c : κ → ℂ, ‖∑ i, c i • v i‖ ^ 2 ≤ B * ∑ i, ‖c i‖ ^ 2) : ‖(Matrix.of fun i j => ⟪v i, v j⟫_ℂ : Matrix κ κ ℂ)‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun c => ?_
  show ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of fun i j => ⟪v i, v j⟫_ℂ))) c‖ ≤ B * ‖c‖
  set y : EuclideanSpace ℂ κ := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of fun i j => ⟪v i, v j⟫_ℂ))) c with hy
  have hyi : ∀ i, y i = ⟪v i, ∑ j, c j • v j⟫_ℂ := fun i => by
    rw [inner_sum]
    show (Matrix.of fun i j => ⟪v i, v j⟫_ℂ).mulVec c i = _
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]
  have h1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪∑ i, y i • v i, ∑ j, c j • v j⟫_ℂ := by
    rw [sum_inner, EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, ← hyi, Complex.conj_mul']
  have h2 : ‖y‖ ^ 2 ≤ ‖∑ i, y i • v i‖ * ‖∑ j, c j • v j‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (∑ i, y i • v i) (∑ j, c j • v j)
    rwa [← h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
  have h3 : ∀ z : EuclideanSpace ℂ κ, ‖∑ i, z i • v i‖ ≤ Real.sqrt B * ‖z‖ := fun z => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hB, EuclideanSpace.norm_sq_eq]
    exact hv z
  have h4 : ‖y‖ ^ 2 ≤ B * ‖y‖ * ‖c‖ := by
    refine h2.trans ((mul_le_mul (h3 y) (h3 c) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    calc _ = Real.sqrt B * Real.sqrt B * ‖y‖ * ‖c‖ := by ring
      _ = _ := by rw [Real.mul_self_sqrt hB]
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h5 : ‖y‖ * ‖y‖ ≤ ‖y‖ * (B * ‖c‖) := by
      calc _ = ‖y‖ ^ 2 := (sq _).symm
        _ ≤ _ := h4
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 h0

/-- The taper `χ_i = χ(·-x_i)`. -/
def tap_58f (χ : E → ℝ) (x : E) : E → ℝ := fun y => χ (y - x)

open scoped Matrix.Norms.L2Operator in
/-- **`lem:pd-gram`** (`supp/part2.tex`). `f` with `ass:tr-density`(i)-(ii); `χ` a real taper, not zero, supported in the interior of
`Q_L = [0,L]^d`; `χ_i = χ(·-x_i)`, `i` in a finite set, the cubes `x_i+Q_L` with disjoint interiors; `q_{ik} = 𝓕(χ_ie^{-i⟨k,·⟩})` in `L²(f)`,
`ũ_{ik} = q_{ik}/‖q_{ik}‖`. Then `‖q_{ik}‖ > 0`, so `‖ũ_{ik}‖ = 1`, for every `k`; and for every `η > 0` there is `ρ₀` such that for every
finite `𝒦 ⊂ Λ ∩ {|k| ≥ ρ₀}`, `Λ = (2π/L)ℤ^d`, the Gram matrix of `(ũ_{ik})_{i, k∈𝒦}` has operator norm at most `L^d sup χ²/∫χ² + η`: the
`o(1)` as `ρ₀ → ∞` is uniform in `𝒦`. (For an infinite `𝒦` the norm is the supremum over the finite sections.) -/
theorem lem_pd_gram_paper_58f {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hfi : Integrable f) (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0) {L : ℝ} (hL : 0 < L)
    (hsupp : tsupport χ ⊆ interior (Taper.cube (fun _ => 0) L)) (x : ι → E)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (Taper.cube (fun a => x i a) L)) (interior (Taper.cube (fun a => x j a) L))) :
    (∀ i (k : E), 0 < ‖qVec f (tap_58f χ (x i)) k‖ ∧ ‖ModelClose.nrmz ℂ (qVec f (tap_58f χ (x i)) k)‖ = 1) ∧
    ∀ η > 0, ∃ ρ₀ : ℝ, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ₀ ≤ ‖lat L n‖) →
      ‖(Matrix.of fun p p' : ι × S => ⟪ModelClose.nrmz ℂ (qVec f (tap_58f χ (x p.1)) (lat L p.2)),
          ModelClose.nrmz ℂ (qVec f (tap_58f χ (x p'.1)) (lat L p'.2))⟫_ℂ : Matrix (ι × S) (ι × S) ℂ)‖ ≤
        L ^ d * (⨆ y, χ y ^ 2) / (∫ y, χ y ^ 2) + η := by
  classical
  have hcub : ∀ i, (fun y => y - x i) ⁻¹' interior (Taper.cube (fun _ => 0) L) = interior (Taper.cube (fun a => x i a) L) := fun i => by
    have h1 : (fun y : E => y - x i) ⁻¹' (Taper.cube (fun _ => 0) L) = Taper.cube (fun a => x i a) L := by
      ext y
      simp only [Taper.cube, mem_preimage, mem_ofPred_eq, PiLp.sub_apply]
      exact forall_congr' fun a => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← h1]
    exact (Homeomorph.subRight (x i)).preimage_interior _
  have hT : ∀ i, IsTaper (tap_58f χ (x i)) := fun i =>
    ⟨hχ.smooth.comp (contDiff_id.sub contDiff_const), hχ.compact.comp_homeomorph (Homeomorph.subRight (x i))⟩
  have hs : ∀ i, Function.support (tap_58f χ (x i)) ⊆ interior (Taper.cube (fun a => x i a) L) := fun i y hy => by
    rw [← hcub i]; exact hsupp (subset_tsupport χ hy)
  have hne' : ∀ i, ∃ y, tap_58f χ (x i) y ≠ 0 := fun i => by
    obtain ⟨y, hy⟩ := hne; exact ⟨y + x i, by simpa [tap_58f] using hy⟩
  have hdis' : ∀ i j, i ≠ j → ∀ y, tap_58f χ (x i) y * tap_58f χ (x j) y = 0 := fun i j hij y => by
    by_contra hc
    exact Set.disjoint_left.1 (hdis i j hij) (hs i (left_ne_zero_of_mul hc)) (hs j (right_ne_zero_of_mul hc))
  have hint : ∀ i, ∫ y, tap_58f χ (x i) y ^ 2 = ∫ y, χ y ^ 2 := fun i => integral_sub_right_eq_self (fun y => χ y ^ 2) (x i)
  obtain ⟨M, hM⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
  have hbd : BddAbove (range fun y => χ y ^ 2) := ⟨M ^ 2, by
    rintro _ ⟨y, rfl⟩
    have := hM y; rw [Real.norm_eq_abs] at this
    show χ y ^ 2 ≤ M ^ 2
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2⟩
  set Sg := ⨆ y, χ y ^ 2 with hSg
  have hSg0 : 0 ≤ Sg := Real.iSup_nonneg fun y => sq_nonneg _
  have hB : ∀ i y, |tap_58f χ (x i) y| ≤ Real.sqrt Sg := fun i y => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_ciSup hbd (y - x i))
  have hI0 : 0 ≤ ∫ y, χ y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨fun i k => ?_, fun η hη => ?_⟩
  · have hc : ∃ y, cplx (tap_58f χ (x i)) y ≠ 0 := by
      obtain ⟨y, hy⟩ := hne' i; exact ⟨y, by simpa [cplx] using hy⟩
    obtain ⟨c, hc0, hge⟩ := qnorm_ge hf (hT i).cplx hc
    have hp : 0 < ‖qVec f (tap_58f χ (x i)) k‖ := by
      rw [norm_qVec hf hfi (hT i)]
      exact Real.sqrt_pos.2 ((mul_pos hc0 (hf.pos k)).trans_le (hge k))
    exact ⟨hp, ModelClose.norm_nrmz (norm_pos_iff.1 hp)⟩
  · obtain ⟨ρ₀, hρ⟩ := lem_pd_gram_56f hf hfi hii hT hne' (fun i a => x i a) hL (fun i => (hs i).trans interior_subset) hdis' hB
      (Γ := L ^ d * Sg / ∫ y, χ y ^ 2) (fun i => by rw [hint, Real.sq_sqrt hSg0]) η hη
    refine ⟨ρ₀, fun S hS => gram_norm_58f _ (by positivity) fun c => ?_⟩
    have h1 := hρ S hS fun i k => if hk : k ∈ S then c (i, ⟨k, hk⟩) else 0
    have e1 : ∀ (β : Type _) [AddCommMonoid β] (φ : ι → (Fin d → ℤ) → ℂ → β),
        ∑ i, ∑ k ∈ S, φ i k (if hk : k ∈ S then c (i, ⟨k, hk⟩) else 0) = ∑ p : ι × S, φ p.1 p.2 (c p) := fun β _ φ => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun k _ => by simp
    rw [e1 _ fun i k z => z • ModelClose.nrmz ℂ (qVec f (tap_58f χ (x i)) (lat L k)), e1 _ fun _ _ z => ‖z‖ ^ 2] at h1
    exact h1

end MLEJets.DensityR56f
