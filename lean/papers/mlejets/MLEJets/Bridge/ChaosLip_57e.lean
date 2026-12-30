import AsymptoticStats.MatrixCalculusScore
import AsymptoticStats.ChaosEquicont
import AsymptoticStats.MorreyHolder
import MLEJets.DeriveScoreHS
import MLEJets.DeriveScoreTail

/-!
# Whitened Gaussian chaos fields with a twice differentiable covariance are Lipschitz with an `O_P(1)` constant (57e)

`S : K → Sym(k)` a `C²` field (derivatives within the convex compact `K`), `‖S⁻¹‖ ≤ b`, `‖∂S‖_HS, ‖∂²S‖_HS ≤ C`,
`N = I - S⁻¹`: the field `½{(By)ᵀN(By) - tr N}` has gradient `½{(By)ᵀW(By) - tr W}`, `W = S⁻¹ṠS⁻¹`, whose supremum over
`K` is `O_P(1)` (asymptotic equicontinuity by Morrey, and tightness at a point); so the field is Lipschitz on `K` with an
`O_P(1)` constant (`lem:lk-sup` applied to `∇𝒱`, as in the proof of `thm:lk-main`(d3)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean Set
open AsymptoticStats MLEJets.DeriveRes MLEJets.DeriveScoreHS
open scoped ENNReal Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Asymptotic equicontinuity on a compact set and tightness at each point give tightness of the supremum. -/
theorem sup_tight_of_equicont_57e {X : ∀ n, E → Ω n → ℝ} {K : Set E} (hK : IsCompact K)
    (hEq : AsymptoticStats.AsymEquicontInProb P X K)
    (hpt : ∀ w ∈ K, ∀ γ > (0 : ℝ≥0∞), ∃ B : ℝ, ∀ᶠ n in atTop, P n {ω | B < |X n w ω|} ≤ γ) :
    ∀ γ > (0 : ℝ≥0∞), ∃ B : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ w ∈ K, B < |X n w ω|} ≤ γ := by
  classical
  intro γ hγ
  have h2 : (0 : ℝ≥0∞) < γ / 2 := ENNReal.div_pos hγ.ne' (by norm_num)
  obtain ⟨δ, hδ, hev⟩ := hEq 1 one_pos (γ / 2) h2
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover' (fun w _ => Metric.ball w δ) (fun w _ => Metric.ball_mem_nhds w hδ)
  set γ' : ℝ≥0∞ := γ / 2 / (t.card + 1) with hγ'
  have h3 : 0 < γ' := ENNReal.div_pos h2.ne' (by finiteness)
  choose B hB using fun w : K => hpt w.1 w.2 γ' h3
  refine ⟨∑ w ∈ t, |B w| + 1, ?_⟩
  have hBt : ∀ᶠ n in atTop, ∀ w ∈ t, P n {ω | B w < |X n w.1 ω|} ≤ γ' :=
    (eventually_all_finset t).2 fun w _ => hB w
  filter_upwards [hev, hBt] with n h1 hn
  have hsub : {ω | ∃ w ∈ K, ∑ w ∈ t, |B w| + 1 < |X n w ω|} ⊆
      {ω | ∃ η ∈ K, ∃ η' ∈ K, dist η η' < δ ∧ 1 ≤ |X n η ω - X n η' ω|} ∪ ⋃ w ∈ t, {ω | B w < |X n w.1 ω|} := by
    rintro ω ⟨w, hw, hlt⟩
    obtain ⟨c, hct, hc⟩ := mem_iUnion₂.1 (hcov hw)
    by_cases hd : 1 ≤ |X n w ω - X n c.1 ω|
    · exact Or.inl ⟨w, hw, c.1, c.2, hc, hd⟩
    · refine Or.inr (mem_iUnion₂.2 ⟨c, hct, ?_⟩)
      have h4 : |B c| ≤ ∑ w ∈ t, |B w| := Finset.single_le_sum (f := fun w => |B w|) (fun _ _ => abs_nonneg _) hct
      have h5 := abs_sub_abs_le_abs_sub (X n w ω) (X n c.1 ω)
      show B c < |X n c.1 ω|
      push Not at hd
      linarith [le_abs_self (B c)]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ γ / 2 + ∑ w ∈ t, γ' := (measure_union_le _ _).trans (add_le_add h1 ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun w hw => hn w hw)))
    _ ≤ γ / 2 + γ / 2 := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_const, nsmul_eq_mul, hγ']
        calc (t.card : ℝ≥0∞) * (γ / 2 / (t.card + 1)) ≤ (t.card + 1) * (γ / 2 / (t.card + 1)) := by gcongr; simp
          _ ≤ γ / 2 := ENNReal.mul_div_le
    _ = γ := ENNReal.add_halves γ

variable {k : ℕ → ℕ}

/-- A whitened chaos with bounded Hilbert–Schmidt norm is tight (Chebyshev). -/
theorem chaos_tight_57e {y : ∀ n, Ω n → EuclideanSpace ℝ (Fin (k n))} (hy : ∀ n, AEMeasurable (y n) (P n))
    {Sg B : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ} (hlaw : ∀ n, (P n).map (y n) = multivariateGaussian 0 (Sg n))
    (hSg : ∀ n, (Sg n).PosSemidef) (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1) {W : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ}
    {C : ℝ} (hW : ∀ᶠ n in atTop, (W n)ᵀ = W n ∧ hs2 (W n) ≤ C) (γ : ℝ≥0∞) (hγ : 0 < γ) :
    ∃ b : ℝ, ∀ᶠ n in atTop,
      P n {ω | b < |(1 / 2) * (quadForm ((B n)ᵀ * W n * B n) (y n ω) - (W n).trace)|} ≤ γ := by
  set Kc : ℝ≥0∞ := ENNReal.ofReal (chaosConst 2) * ENNReal.ofReal (√(2 * |C|)) ^ (2 : ℝ) with hKc
  have hKt : Kc ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  set γ₁ := min γ 1
  have hγ1 : 0 < γ₁ := lt_min hγ one_pos
  have hγt : γ₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set q0 : ℝ := (Kc / γ₁).toReal + 1 with hq0
  have hq1 : 1 ≤ q0 := by rw [hq0]; linarith [ENNReal.toReal_nonneg (a := Kc / γ₁)]
  refine ⟨q0, ?_⟩
  filter_upwards [hW] with n hn
  set M := (B n)ᵀ * W n * B n with hM
  have hMs : Mᵀ = M := by simp only [hM, transpose_mul, transpose_transpose, hn.1, Matrix.mul_assoc]
  have hBS : Sg n * (B n)ᵀ * B n = 1 := by
    have h1 : B n * (Sg n * (B n)ᵀ) = 1 := by rw [← Matrix.mul_assoc]; exact hB n
    exact mul_eq_one_comm.1 h1
  have hBS' : B n * Sg n * (B n)ᵀ = 1 := hB n
  have htr : (M * Sg n).trace = (W n).trace := by
    rw [hM, show (B n)ᵀ * W n * B n * Sg n = (B n)ᵀ * (W n * (B n * Sg n)) by simp only [Matrix.mul_assoc],
      trace_mul_comm, Matrix.mul_assoc, hBS', Matrix.mul_one]
  have htr2 : (M * Sg n * M * Sg n).trace = hs2 (W n) := by
    have e : M * Sg n * M * Sg n = (B n)ᵀ * (W n * (B n * Sg n * (B n)ᵀ) * W n * (B n * Sg n)) := by
      simp only [hM, Matrix.mul_assoc]
    rw [e, hBS', Matrix.mul_one, trace_mul_comm, Matrix.mul_assoc, hBS', Matrix.mul_one, hs2_of_symm hn.1]
  have hmom := lintegral_enorm_quadForm_sub_rpow_le (Sg n) M (hSg n) hMs (p := 2) (by norm_num)
  rw [htr, htr2] at hmom
  have hmom' : ∫⁻ x, ‖quadForm M x - (W n).trace‖ₑ ^ (2 : ℝ) ∂multivariateGaussian 0 (Sg n) ≤ Kc := by
    refine hmom.trans ?_
    rw [hKc]
    gcongr
    exact hn.2.trans (le_abs_self C)
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin (k n)) => ‖quadForm M x - (W n).trace‖ₑ ^ (2 : ℝ) := by
    have := (continuous_quadForm M).measurable
    fun_prop
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin (k n)) |
      ENNReal.ofReal q0 ≤ ‖quadForm M x - (W n).trace‖ₑ ^ (2 : ℝ)} := measurableSet_le measurable_const hmeas
  have hq0' : (0 : ℝ) < q0 := by linarith
  calc P n {ω | q0 < |(1 / 2) * (quadForm M (y n ω) - (W n).trace)|}
      ≤ P n (y n ⁻¹' {x | ENNReal.ofReal q0 ≤ ‖quadForm M x - (W n).trace‖ₑ ^ (2 : ℝ)}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, mem_preimage] at hω ⊢
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hω
        have h1 : q0 ≤ |quadForm M (y n ω) - (W n).trace| := by linarith
        rw [Real.rpow_two]
        nlinarith
    _ ≤ multivariateGaussian 0 (Sg n) {x | ENNReal.ofReal q0 ≤ ‖quadForm M x - (W n).trace‖ₑ ^ (2 : ℝ)} := by
        rw [← hlaw n, Measure.map_apply_of_aemeasurable (hy n) hset]
    _ ≤ Kc / ENNReal.ofReal q0 := by
        refine (meas_ge_le_lintegral_div hmeas.aemeasurable ?_ ENNReal.ofReal_ne_top).trans (by gcongr)
        exact (ENNReal.ofReal_pos.2 hq0').ne'
    _ ≤ γ₁ := by
        refine ENNReal.div_le_of_le_mul ?_
        have hfin : Kc / γ₁ ≠ ⊤ := ENNReal.div_ne_top hKt hγ1.ne'
        calc Kc = γ₁ * (Kc / γ₁) := (ENNReal.mul_div_cancel hγ1.ne' hγt).symm
          _ = γ₁ * ENNReal.ofReal (Kc / γ₁).toReal := by rw [ENNReal.ofReal_toReal hfin]
          _ ≤ γ₁ * ENNReal.ofReal q0 := by gcongr; linarith
    _ ≤ γ := min_le_left _ _

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- **The chaos field of a `C²` covariance field is Lipschitz with an `O_P(1)` constant** (see the module docstring). -/
theorem lipInProb_chaos_57e {y : ∀ n, Ω n → EuclideanSpace ℝ (Fin (k n))} (hy : ∀ n, AEMeasurable (y n) (P n))
    {Sg B : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ} (hlaw : ∀ n, (P n).map (y n) = multivariateGaussian 0 (Sg n))
    (hSg : ∀ n, (Sg n).PosSemidef) (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1) (μ : Measure E) [μ.IsAddHaarMeasure]
    (bE : Module.Basis ι ℝ E) {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    {S : ∀ n, E → Matrix (Fin (k n)) (Fin (k n)) ℝ} {S' : ∀ n, E → Fin (k n) → Fin (k n) → E →L[ℝ] ℝ}
    {A' : ∀ n, ι → E → Fin (k n) → Fin (k n) → E →L[ℝ] ℝ} {b C : ℝ}
    (hS : ∀ᶠ n in atTop, ∀ w ∈ K, MatDerivWithin (S n) (S' n w) K w)
    (hA : ∀ᶠ n in atTop, ∀ i, ∀ w ∈ K, MatDerivWithin (fun w => dirMat (S' n w) (bE i)) (A' n i w) K w)
    (hSc : ∀ᶠ n in atTop, ∀ a c, ContinuousOn (fun w => S' n w a c) K)
    (hAc : ∀ᶠ n in atTop, ∀ i a c, ContinuousOn (fun w => A' n i w a c) K)
    (hSs : ∀ᶠ n in atTop, ∀ w ∈ K, (S n w)ᵀ = S n w) (hS's : ∀ᶠ n in atTop, ∀ w ∈ K, ∀ a c, S' n w a c = S' n w c a)
    (hA's : ∀ᶠ n in atTop, ∀ i, ∀ w ∈ K, ∀ a c, A' n i w a c = A' n i w c a)
    (hu : ∀ᶠ n in atTop, ∀ w ∈ K, IsUnit (S n w).det ∧ ‖(S n w)⁻¹‖ ≤ b)
    (hS2 : ∀ᶠ n in atTop, ∀ w ∈ K, ∀ i, hs2 (dirMat (S' n w) (bE i)) ≤ C)
    (hA2 : ∀ᶠ n in atTop, ∀ w ∈ K, ∀ i j, hs2 (dirMat (A' n i w) (bE j)) ≤ C) :
    LipInProb P (fun n w ω => (1 / 2) * (quadForm ((B n)ᵀ * (1 - (S n w)⁻¹) * B n) (y n ω) -
      (1 - (S n w)⁻¹).trace)) K := by
  classical
  have hC1 : ∀ᶠ n in atTop, MatC1On K (fun w => 1 - (S n w)⁻¹) (fun w => -invDer (S n w) (S' n w)) (fun _ => 0)
      (fun _ => 0) := by
    filter_upwards [hS, hSc, hSs, hS's, hu] with n h1 h2 h3 h4 h5
    have hSi : ∀ w ∈ K, ((S n w)⁻¹)ᵀ = (S n w)⁻¹ := fun w hw => by rw [transpose_nonsing_inv, h3 w hw]
    refine
      { deriv_mat := fun a c w hw => ?_
        deriv_const := fun w _ => hasFDerivWithinAt_const _ _ _
        cont_mat := fun a c => ?_
        cont_const := continuousOn_const
        symm := fun w hw => by rw [transpose_sub, transpose_one, hSi w hw]
        symm' := fun w hw => symm_of_dirMat fun v => ?_ }
    · exact (((h1 w hw).inv (h5 w hw).1) a c).const_sub _
    · exact (continuousOn_invDer h1 (fun w hw => (h5 w hw).1) h2 a c).neg
    · have hSd := dirMat_transpose_of_symm (h4 w hw) v
      rw [dirMat_neg, dirMat_invDer]
      simp only [Matrix.transpose_mul, hSi w hw, hSd, Matrix.mul_assoc, neg_neg]
  set W : ∀ n, ι → E → Matrix (Fin (k n)) (Fin (k n)) ℝ := fun n i w =>
    (S n w)⁻¹ * dirMat (S' n w) (bE i) * (S n w)⁻¹ with hWdef
  set W' : ∀ n, ι → E → Fin (k n) → Fin (k n) → E →L[ℝ] ℝ := fun n i w =>
    wDer (S n w) (dirMat (S' n w) (bE i)) (S' n w) (A' n i w) with hW'def
  have hC2 : ∀ i, ∀ᶠ n in atTop, MatC1On K (W n i) (W' n i) (fun _ => 0) (fun _ => 0) := fun i => by
    filter_upwards [hS, hA, hSc, hAc, hSs, hS's, hA's, hu] with n h1 h2 h3 h4 h5 h6 h7 h8
    have h := matC1On_score h1 (h2 i) (fun w hw => (h8 w hw).1) h3 (h4 i) h5
      (fun w hw => dirMat_transpose_of_symm (h6 w hw) _) h6 (h7 i) 0 (transpose_zero) (0 : E →L[ℝ] ℝ)
    simp only [sub_zero] at h
    exact ⟨h.deriv_mat, fun w _ => hasFDerivWithinAt_const _ _ _, h.cont_mat, continuousOn_const, h.symm, h.symm'⟩
  set Cb : ℝ := |b| ^ 4 * |C| with hCb
  have hWb : ∀ i, ∀ᶠ n in atTop, ∀ w ∈ K, hs2 (W n i w) ≤ Cb := fun i => by
    filter_upwards [hu, hS2] with n h1 h2 w hw
    have hb := (h1 w hw).2.trans (le_abs_self b)
    refine (hs2_mul3_le' _ _ _).trans ?_
    have := (h2 w hw i).trans (le_abs_self C)
    have h0 := hs2_nonneg (dirMat (S' n w) (bE i))
    calc _ ≤ |b| ^ 2 * |b| ^ 2 * |C| := by gcongr
      _ = Cb := by rw [hCb]; ring
  set Cw : ℝ := 2 * (2 * (|b| ^ 4 * |C|) + 2 * (|b| ^ 6 * |C| ^ 2)) + 2 * (|b| ^ 6 * |C| ^ 2) with hCw
  have hW'b : ∀ i, ∀ᶠ n in atTop, ∀ w ∈ K, ∀ j, hs2 (dirMat (W' n i w) (bE j)) ≤ Cw := fun i => by
    filter_upwards [hu, hS2, hA2] with n h1 h2 h3 w hw j
    have hb := (h1 w hw).2.trans (le_abs_self b)
    have hj := (h2 w hw j).trans (le_abs_self C)
    have hi := (h2 w hw i).trans (le_abs_self C)
    have hij := (h3 w hw i j).trans (le_abs_self C)
    have hoi : ‖dirMat (S' n w) (bE i)‖ ^ 2 ≤ |C| := (opNorm_sq_le_hs2 _).trans hi
    set Pi := (S n w)⁻¹
    set Ai := dirMat (S' n w) (bE i)
    set Aj := dirMat (S' n w) (bE j)
    have n1 := hs2_nonneg (dirMat (A' n i w) (bE j))
    have n2 := hs2_nonneg Aj
    have t1 : hs2 (Pi * dirMat (A' n i w) (bE j) * Pi) ≤ |b| ^ 4 * |C| := by
      refine (hs2_mul3_le' _ _ _).trans ?_
      calc _ ≤ |b| ^ 2 * |b| ^ 2 * |C| := by gcongr
        _ = _ := by ring
    have t2 : hs2 (Pi * Aj * Pi * Ai * Pi) ≤ |b| ^ 6 * |C| ^ 2 := by
      refine (hs2_mul_right _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right ((hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_right
        (hs2_mul3_le' Pi Aj Pi) (sq_nonneg _))) (sq_nonneg _)).trans ?_
      calc ‖Pi‖ ^ 2 * ‖Pi‖ ^ 2 * hs2 Aj * ‖Ai‖ ^ 2 * ‖Pi‖ ^ 2 ≤ |b| ^ 2 * |b| ^ 2 * |C| * |C| * |b| ^ 2 := by
            have := hs2_nonneg Aj
            gcongr
        _ = _ := by ring
    have t3 : hs2 (Pi * Ai * (Pi * Aj * Pi)) ≤ |b| ^ 6 * |C| ^ 2 := by
      refine (hs2_mul_left _ _).trans ?_
      have h4 : ‖Pi * Ai‖ ^ 2 ≤ |b| ^ 2 * |C| := by
        calc _ ≤ (‖Pi‖ * ‖Ai‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mul _ _) 2
          _ = ‖Pi‖ ^ 2 * ‖Ai‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ |b| ^ 2 * |C| * (‖Pi‖ ^ 2 * ‖Pi‖ ^ 2 * hs2 Aj) :=
            mul_le_mul h4 (hs2_mul3_le' Pi Aj Pi) (hs2_nonneg _) (by positivity)
        _ ≤ |b| ^ 2 * |C| * (|b| ^ 2 * |b| ^ 2 * |C|) := by gcongr
        _ = _ := by ring
    rw [hW'def]
    simp only
    rw [dirMat_wDer]
    refine (hs2_sub_le _ _).trans ?_
    have := hs2_sub_le (Pi * dirMat (A' n i w) (bE j) * Pi) (Pi * Aj * Pi * Ai * Pi)
    rw [hCw]; linarith
  -- tight suprema of the directional derivatives
  set s : ℝ := (Module.finrank ℝ E : ℝ) + 2 with hs
  have hs0 : 0 < s := by positivity
  have hsup : ∀ i, ∀ γ > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ w ∈ K,
      T < |(1 / 2) * (quadForm ((B n)ᵀ * W n i w * B n) (y n ω) - (W n i w).trace)|} ≤ γ := fun i => by
    have hEq := asymEquicontInProb_whitenedQuad hy hlaw hSg hB μ bE hK hKc hKi (hC2 i) (s := s)
      (by rw [hs]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ))]) (by rw [hs]; linarith)
      (Cg := ENNReal.ofReal (Real.sqrt (2 * Cw)) ^ s) (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top) (by
        filter_upwards [hW'b i, hC2 i] with n h1 h2 w hw j
        change chaosMom s (dirMat (W' n i w) (bE j)) 0 ≤ _
        refine chaosMom_zero_le hs0 ?_
        have hsy := h2.dirMat_symm hw (bE j)
        rw [← hs2_of_symm hsy]; exact h1 w hw j)
    simp only [add_zero] at hEq
    refine sup_tight_of_equicont_57e hKc hEq fun w hw γ hγ => ?_
    exact chaos_tight_57e hy hlaw hSg hB (W := fun n => W n i w) (C := Cb) (by
      filter_upwards [hWb i, hC2 i] with n h1 h2
      exact ⟨h2.symm w hw, h1 w hw⟩) γ hγ
  refine lipInProb_of_fderiv_tight (D := fun n ω w => whQuadDer (B n) (-invDer (S n w) (S' n w)) 0 (y n ω)) hK ?_ ?_
  · filter_upwards [hC1] with n hn ω w hw
    simpa using hn.hasFDerivWithinAt_whitenedQuad (B n) (y n ω) hw
  · intro γ hγ
    set γ' : ℝ≥0∞ := γ / (Fintype.card ι + 1) with hγ'
    have h3 : 0 < γ' := ENNReal.div_pos hγ.ne' (by finiteness)
    choose T hT using fun i => hsup i γ' h3
    refine ⟨basisConst bE * ∑ i, |T i|, ?_⟩
    filter_upwards [eventually_all.2 hT] with n hn
    have hsub : {ω | ∃ w ∈ K, basisConst bE * ∑ i, |T i| < ‖whQuadDer (B n) (-invDer (S n w) (S' n w)) 0 (y n ω)‖} ⊆
        ⋃ i, {ω | ∃ w ∈ K, T i < |(1 / 2) * (quadForm ((B n)ᵀ * W n i w * B n) (y n ω) - (W n i w).trace)|} := by
      rintro ω ⟨w, hw, hlt⟩
      by_contra hcon
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
      have h1 := norm_le_basisConst_mul_sum bE (whQuadDer (B n) (-invDer (S n w) (S' n w)) 0 (y n ω))
      have h2 : ∑ i, |whQuadDer (B n) (-invDer (S n w) (S' n w)) 0 (y n ω) (bE i)| ≤ ∑ i, |T i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [whQuadDer_apply, dirMat_neg, dirMat_invDer]
        have h4 := (hcon i w hw).trans (le_abs_self (T i))
        simpa [hWdef, Matrix.neg_mul, Matrix.mul_assoc] using h4
      have h5 := mul_le_mul_of_nonneg_left h2 (basisConst_nonneg bE)
      linarith
    calc _ ≤ _ := measure_mono hsub
      _ ≤ ∑ i, γ' := (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hn i)
      _ ≤ γ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hγ']
          calc (Fintype.card ι : ℝ≥0∞) * (γ / (Fintype.card ι + 1)) ≤
              (Fintype.card ι + 1) * (γ / (Fintype.card ι + 1)) := by gcongr; simp
            _ ≤ γ := ENNReal.mul_div_le

end MLEJets.Bridge
#print axioms MLEJets.Bridge.lipInProb_chaos_57e
