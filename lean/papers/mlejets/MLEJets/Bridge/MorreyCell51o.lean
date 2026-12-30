import MLEJets.DeriveScoreTail
import MLEJets.DeriveResCore

/-!
# Morrey–Markov on a small cell (scaled basis)

a building block for the equicontinuity of the chaos field (`LkChaosEqui`). Applying
`measure_exists_whitenedQuad_within_le` with the basis scaled by the diameter `d` of the cell makes the derivative term
carry the factor `d^s`: for a `C¹` whitened chaos field `½((By)ᵀM(w)(By) − tr M(w))` on a convex cell `K` of diameter
`≤ d` with `tr M(w)² ≤ A` and `tr(∂ᵢM(w))² ≤ G` on `K`,

`P(∃ w ∈ K, |½((By)ᵀM(w)(By) − tr M(w))| ≥ t) ≤ C_{s,b}((2A)^{s/2} + |ι|(2d²G)^{s/2})/t^s`,

with `C_{s,b}` independent of `K` and `d` (`measure_exists_cell_le`). With `M = N − N(w_c)` (so `A ≤ C d²` by
`trace_sq_sub_le_of_matC1On`: `tr((M w − M w₀)²) ≤ (|ι|C_b‖w − w₀‖)²G`) this is `≤ C d^s/t^s`, the per-cell bound of
lem:lk-sup (supp/tool_lik.tex l.131-139) on `δ`-cells.

No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Matrix ProbabilityTheory GaussianLean Set
open AsymptoticStats (chaosMom dirMat MatC1On whMomConst basisConst)
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] {k : ℕ}

/-- The basis constant of a basis scaled by `d > 0` is `d⁻¹` times the original one. -/
lemma basisConst_isUnitSMul (bE : Module.Basis ι ℝ E) {d : ℝ} (hd : 0 < d) :
    basisConst (bE.isUnitSMul (w := fun _ => d) (fun _ => isUnit_iff_ne_zero.2 hd.ne')) = d⁻¹ * basisConst bE := by
  simp only [basisConst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : LinearMap.toContinuousLinearMap ((bE.isUnitSMul (w := fun _ => d)
      (fun _ => isUnit_iff_ne_zero.2 hd.ne')).coord i) = d⁻¹ • LinearMap.toContinuousLinearMap (bE.coord i) := by
    ext x
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_isUnitSMul]
    rw [Units.smul_def, Units.val_inv_eq_inv_val, IsUnit.unit_spec, smul_eq_mul]
    rfl
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]

/-- **Morrey–Markov on a cell of diameter `≤ d`** (scaled basis): the bound is uniform in the cell, the derivative
term carrying `d²`. -/
theorem measure_exists_cell_le (bE : Module.Basis ι ℝ E) {Sg B : Matrix (Fin k) (Fin k) ℝ} (hSg : Sg.PosSemidef)
    (hB : B * Sg * Bᵀ = 1) {M : E → Matrix (Fin k) (Fin k) ℝ} {M' : E → Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ} (hd0 : 0 < d)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) (hreg : MatC1On K M M' (fun _ => 0) (fun _ => 0)) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) {t : ℝ} (ht : 0 < t) {A G : ℝ}
    (hA : ∀ w ∈ K, (M w * M w).trace ≤ A)
    (hG : ∀ w ∈ K, ∀ i, (dirMat (M' w) (bE i) * dirMat (M' w) (bE i)).trace ≤ G) :
    multivariateGaussian 0 Sg {y | ∃ w ∈ K, t ≤ |(1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace)|} ≤
      2 ^ (s - 1) * whMomConst s *
        (1 + ENNReal.ofReal (s / (s - Module.finrank ℝ E)) ^ s * ENNReal.ofReal (basisConst bE) ^ s *
          (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) *
        (ENNReal.ofReal (Real.sqrt (2 * A)) ^ s +
          (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s) / ENNReal.ofReal t ^ s := by
  set bE' := bE.isUnitSMul (w := fun _ => d) (fun _ => isUnit_iff_ne_zero.2 hd0.ne') with hbE'
  have h := measure_exists_whitenedQuad_within_le μ bE' hSg hB hK hKm hK0 hKt hd hreg hs1 hsk ht
  simp only [add_zero] at h
  refine h.trans ?_
  have hs0 : 0 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have hdir : ∀ w i, dirMat (M' w) (bE' i) = d • dirMat (M' w) (bE i) := fun w i => by
    ext a b
    simp only [dirMat, of_apply, hbE', Module.Basis.isUnitSMul_apply, map_smul, smul_eq_mul]
    rfl
  have hz : ‖(0 : ℝ)‖ₑ ^ s = 0 := by rw [eNorm_zero, ENNReal.zero_rpow_of_pos hspos]
  have i1 : ∫⁻ w in K, chaosMom s (M w) 0 ∂μ ≤ ENNReal.ofReal (Real.sqrt (2 * A)) ^ s * μ K := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hKm fun w hw => ?_
    simp only [chaosMom, hz, add_zero]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) hs0
    linarith [hA w hw]
  have i2 : ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' w) (bE' i)) 0 ∂μ ≤
      ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s) * μ K := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hKm fun w hw => ?_
    have hsum : ∀ i, chaosMom s (dirMat (M' w) (bE' i)) 0 ≤
        ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s := fun i => by
      simp only [chaosMom, hz, add_zero, hdir]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) hs0
      have e : (d • dirMat (M' w) (bE i) * d • dirMat (M' w) (bE i)).trace =
          d ^ 2 * (dirMat (M' w) (bE i) * dirMat (M' w) (bE i)).trace := by
        rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (hG w hw i) (sq_nonneg d)
      linarith
    calc ∑ i, chaosMom s (dirMat (M' w) (bE' i)) 0
        ≤ ∑ _i : ι, ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s := Finset.sum_le_sum fun i _ => hsum i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCb : basisConst bE' = d⁻¹ * basisConst bE := basisConst_isUnitSMul bE hd0
  have hcst : ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ENNReal.ofReal (basisConst bE') ^ s =
      ENNReal.ofReal (s / (s - Module.finrank ℝ E)) ^ s * ENNReal.ofReal (basisConst bE) ^ s := by
    have hsk' : 0 ≤ s / (s - Module.finrank ℝ E) := div_nonneg hs0 (by linarith)
    have hCb0 : 0 ≤ basisConst bE := AsymptoticStats.basisConst_nonneg bE
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hs0, ← ENNReal.mul_rpow_of_nonneg _ _ hs0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hsk', hCb]
    congr 2
    field_simp
  unfold morreyChaosConst
  rw [hcst]
  set Cc := 2 ^ (s - 1) * whMomConst s *
    (1 + ENNReal.ofReal (s / (s - Module.finrank ℝ E)) ^ s * ENNReal.ofReal (basisConst bE) ^ s *
      (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) with hCc
  have e2 : 2 ^ (s - 1) * (μ K)⁻¹ * whMomConst s *
      (1 + ENNReal.ofReal (s / (s - Module.finrank ℝ E)) ^ s * ENNReal.ofReal (basisConst bE) ^ s *
        (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) = (μ K)⁻¹ * Cc := by simp only [hCc]; ring
  rw [e2]
  refine ENNReal.div_le_div_right ?_ _
  calc (μ K)⁻¹ * Cc * ((∫⁻ w in K, chaosMom s (M w) 0 ∂μ) +
        ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' w) (bE' i)) 0 ∂μ)
      ≤ (μ K)⁻¹ * Cc * (ENNReal.ofReal (Real.sqrt (2 * A)) ^ s * μ K +
          ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s) * μ K) :=
        by gcongr
    _ = ((μ K)⁻¹ * μ K) * (Cc * (ENNReal.ofReal (Real.sqrt (2 * A)) ^ s +
          (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s)) := by ring
    _ = Cc * (ENNReal.ofReal (Real.sqrt (2 * A)) ^ s +
          (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * (d ^ 2 * G))) ^ s) := by
        rw [ENNReal.inv_mul_cancel hK0 hKt, one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Mean-value bound in Hilbert–Schmidt norm for a `C¹` matrix field**: on a convex `K`, if
`tr(∂_{bᵢ}M)² ≤ G` for every basis direction, `tr((M w − M w₀)²) ≤ (|ι| C_b ‖w − w₀‖)² G`. -/
theorem trace_sq_sub_le_of_matC1On (bE : Module.Basis ι ℝ E) {M : E → Matrix (Fin k) (Fin k) ℝ}
    {M' : E → Fin k → Fin k → E →L[ℝ] ℝ} {c : E → ℝ} {c' : E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K)
    (hreg : MatC1On K M M' c c') {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x ∈ K, ∀ i, (dirMat (M' x) (bE i) * dirMat (M' x) (bE i)).trace ≤ G) {w w₀ : E} (hw : w ∈ K)
    (hw₀ : w₀ ∈ K) :
    ((M w - M w₀) * (M w - M w₀)).trace ≤ ((Fintype.card ι : ℝ) * basisConst bE * ‖w - w₀‖) ^ 2 * G := by
  set v := w - w₀ with hv
  set Y := M w - M w₀ with hY
  have hYs : Yᵀ = Y := by rw [hY, transpose_sub, hreg.symm w hw, hreg.symm w₀ hw₀]
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, w₀ + t • v ∈ K := fun t ht => hK.add_smul_sub_mem hw₀ hw ht
  set φ : ℝ → ℝ := fun t => ∑ b, ∑ a, Y b a * M (w₀ + t • v) a b with hφ
  set φ' : ℝ → ℝ := fun t => ∑ b, ∑ a, Y b a * M' (w₀ + t • v) a b v with hφ'
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w₀ + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add w₀
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht => by
    have hm : MapsTo (fun t : ℝ => w₀ + t • v) (Icc 0 1) K := fun t ht => hγ t ht
    have he : ∀ a b, HasDerivWithinAt (fun t => M (w₀ + t • v) a b) (M' (w₀ + t • v) a b v) (Icc 0 1) t :=
      fun a b => by
        have := (hreg.deriv_mat a b (w₀ + t • v) (hγ t ht)).comp_hasDerivWithinAt t (hl t).hasDerivWithinAt hm
        exact this
    refine HasDerivWithinAt.fun_sum fun b _ => HasDerivWithinAt.fun_sum fun a _ => (he a b).const_mul (Y b a)
  have hφtr : ∀ t, φ t = (Y * M (w₀ + t • v)).trace := fun t => by
    simp only [φ, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hφ'tr : ∀ t, φ' t = (Y * dirMat (M' (w₀ + t • v)) v).trace := fun t => by
    simp only [φ', Matrix.trace, Matrix.diag, Matrix.mul_apply, dirMat, of_apply]
  have hYY : φ 1 - φ 0 = (Y * Y).trace := by
    rw [hφtr, hφtr, one_smul, zero_smul, add_zero, hv, add_sub_cancel, ← trace_sub, ← Matrix.mul_sub]
  -- the derivative bound
  have hc : ∀ i, |bE.repr v i| ≤ basisConst bE * ‖v‖ := fun i => by
    have h1 : |bE.repr v i| = ‖LinearMap.toContinuousLinearMap (bE.coord i) v‖ := by
      simp [Real.norm_eq_abs]
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap (bE.coord j)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hYY0 : 0 ≤ (Y * Y).trace := by
    have := hs2_nonneg Y; rwa [hs2_of_symm hYs] at this
  set Cv := (Fintype.card ι : ℝ) * basisConst bE * ‖v‖ with hCv
  have hCv0 : 0 ≤ Cv := by
    have := AsymptoticStats.basisConst_nonneg bE; positivity
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ Cv * (Real.sqrt G * Real.sqrt ((Y * Y).trace)) := fun t ht => by
    have htK := hγ t (Ico_subset_Icc_self ht)
    set x := w₀ + t • v
    have hdec : dirMat (M' x) v = ∑ i, bE.repr v i • dirMat (M' x) (bE i) := by
      ext a b
      have := congrArg (M' x a b) (bE.sum_repr v)
      rw [map_sum] at this
      simp only [dirMat, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← this]
      simp [map_smul, smul_eq_mul]
    rw [hφ'tr, hdec, Matrix.mul_sum, trace_sum, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i, |(Y * bE.repr v i • dirMat (M' x) (bE i)).trace| ≤
        basisConst bE * ‖v‖ * (Real.sqrt G * Real.sqrt ((Y * Y).trace)) := fun i => by
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, abs_mul]
      have h1 := MLEJets.DeriveRes.abs_trace_mul_le_hs2' Y (dirMat (M' x) (bE i))
      rw [hs2_of_symm hYs, hs2_of_symm (hreg.dirMat_symm htK _)] at h1
      have h2 : Real.sqrt ((dirMat (M' x) (bE i) * dirMat (M' x) (bE i)).trace) ≤ Real.sqrt G :=
        Real.sqrt_le_sqrt (hG x htK i)
      have h3 : |(Y * dirMat (M' x) (bE i)).trace| ≤ Real.sqrt G * Real.sqrt ((Y * Y).trace) := by
        calc _ ≤ _ := h1
          _ ≤ Real.sqrt ((Y * Y).trace) * Real.sqrt G := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
          _ = _ := mul_comm _ _
      exact mul_le_mul (hc i) h3 (abs_nonneg _)
        (mul_nonneg (AsymptoticStats.basisConst_nonneg bE) (norm_nonneg _))
    calc ∑ i, |(Y * bE.repr v i • dirMat (M' x) (bE i)).trace|
        ≤ ∑ _i : ι, basisConst bE * ‖v‖ * (Real.sqrt G * Real.sqrt ((Y * Y).trace)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = Cv * (Real.sqrt G * Real.sqrt ((Y * Y).trace)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCv]; ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound 1 (right_mem_Icc.2 zero_le_one)
  rw [sub_zero, mul_one, Real.norm_eq_abs, hYY, abs_of_nonneg hYY0] at hmvt
  -- solve `x² ≤ a x`
  set z := Real.sqrt ((Y * Y).trace) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzz : z * z = (Y * Y).trace := Real.mul_self_sqrt hYY0
  set a := Cv * Real.sqrt G with ha
  have ha0 : 0 ≤ a := mul_nonneg hCv0 (Real.sqrt_nonneg _)
  have h1 : z * z ≤ a * z := by rw [hzz, ha, mul_assoc]; exact hmvt
  have h2 : z * z ≤ a * a := by
    by_cases hza : z ≤ a
    · exact mul_le_mul hza hza hz0 ha0
    · exfalso
      rw [not_le] at hza
      have hzpos : 0 < z := lt_of_le_of_lt ha0 hza
      have : a * z < z * z := mul_lt_mul_of_pos_right hza hzpos
      linarith
  have haa : a * a = Cv ^ 2 * G := by
    rw [ha, mul_mul_mul_comm, Real.mul_self_sqrt hG0]; ring
  rw [← hzz]
  linarith

omit [FiniteDimensional ℝ E] in
/-- **Cells of a convex body have positive measure**: if `K` is convex with nonempty interior and `x ∈ K`, every
`closedBall x r ∩ K`, `r > 0`, has positive Haar measure (it contains a ball around a point of the open segment from
`x` to an interior point). -/
theorem measure_closedBall_inter_ne_zero {K : Set E} (hK : Convex ℝ K) (hKi : (interior K).Nonempty) {x : E}
    (hx : x ∈ K) {r : ℝ} (hr : 0 < r) : μ (Metric.closedBall x r ∩ K) ≠ 0 := by
  obtain ⟨y, hy⟩ := hKi
  set l : ℝ := min 1 (r / (2 * (‖y - x‖ + 1))) with hl
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  have hl1 : l ≤ 1 := min_le_left _ _
  set z := x + l • (y - x) with hz
  have hzi : z ∈ interior K := hK.add_smul_sub_mem_interior' (subset_closure hx) hy ⟨hl0, hl1⟩
  have hzx : ‖z - x‖ < r := by
    have e : z - x = l • (y - x) := by simp [hz]
    rw [e, norm_smul, Real.norm_of_nonneg hl0.le]
    have h1 : l ≤ r / (2 * (‖y - x‖ + 1)) := min_le_right _ _
    have h2 : l * ‖y - x‖ ≤ r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (y - x)]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hzi
  set ε' := min ε (r - ‖z - x‖) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hsub : Metric.ball z ε' ⊆ Metric.closedBall x r ∩ K := fun w hw => by
    have hw1 : dist w z < ε := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : dist w z < r - ‖z - x‖ := lt_of_lt_of_le hw (min_le_right _ _)
    refine ⟨?_, interior_subset (hball hw1)⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub w z x
    rw [dist_eq_norm] at hw2
    linarith
  exact ((Metric.measure_ball_pos μ z hε'0).trans_le (measure_mono hsub)).ne'

section Packing

omit [FiniteDimensional ℝ E] in
/-- **Volumetric packing bound**: a `ρ`-separated finite subset of `closedBall 0 R` has at most `((2R+ρ)/ρ)^k`
points, `k = dim E`. -/
theorem card_le_of_separated [FiniteDimensional ℝ E] {F : Finset E} {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hF : ∀ x ∈ F, ‖x‖ ≤ R) (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ρ < ‖x - y‖) :
    (F.card : ℝ) ≤ ((2 * R + ρ) / ρ) ^ Module.finrank ℝ E := by
  set k := Module.finrank ℝ E
  set ν : Measure E := Measure.addHaar with hν
  have hρ2 : 0 < ρ / 2 := by positivity
  have hdisj : (↑F : Set E).PairwiseDisjoint fun c => Metric.ball c (ρ / 2) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
    have h1 := hsep x hx y hy hxy
    rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev x z] at this
    linarith
  have hsub : (⋃ c ∈ F, Metric.ball c (ρ / 2)) ⊆ Metric.ball (0 : E) (R + ρ / 2) := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 hz
    rw [Metric.mem_ball, dist_eq_norm] at hzc
    rw [mem_ball_zero_iff]
    have := norm_le_insert' z c
    linarith [hF c hc]
  have hU : ν (⋃ c ∈ F, Metric.ball c (ρ / 2)) = F.card * ν (Metric.ball (0 : E) (ρ / 2)) := by
    rw [measure_biUnion_finset hdisj (fun c _ => measurableSet_ball)]
    simp only [Measure.addHaar_ball_center]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hle := measure_mono (μ := ν) hsub
  rw [hU, Measure.addHaar_ball_of_pos ν (0 : E) (r := R + ρ / 2) (by positivity),
    Measure.addHaar_ball_of_pos ν (0 : E) hρ2] at hle
  have h1 : 0 < ν (Metric.ball (0 : E) 1) := Metric.measure_ball_pos ν 0 one_pos
  have h1t : ν (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hle
  have hle3 := mul_le_mul_left hle (ν (Metric.ball (0 : E) 1))⁻¹
  simp only [mul_assoc, ENNReal.mul_inv_cancel h1.ne' h1t, mul_one] at hle3
  have hle2 := hle3
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle2
  have hpow : 0 < (ρ / 2) ^ k := by positivity
  have e : ((2 * R + ρ) / ρ) ^ k = (R + ρ / 2) ^ k / (ρ / 2) ^ k := by
    rw [← div_pow]; congr 1; field_simp
  rw [e, le_div_iff₀ hpow]
  exact hle2

omit [FiniteDimensional ℝ E] in
/-- **Covers with a volumetric count**: a set `A ⊆ closedBall 0 R` has a finite `ρ`-cover by points of `A` with at most
`((2R+ρ)/ρ)^k` points (a maximal `ρ`-separated subset). -/
theorem exists_cover_card_le [FiniteDimensional ℝ E] {A : Set E} {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ C : Finset E, (↑C : Set E) ⊆ A ∧ (∀ x ∈ A, ∃ c ∈ C, ‖x - c‖ ≤ ρ) ∧
      (C.card : ℝ) ≤ ((2 * R + ρ) / ρ) ^ Module.finrank ℝ E := by
  classical
  set P : Finset E → Prop := fun F => (↑F : Set E) ⊆ A ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ρ < ‖x - y‖ with hP
  set N0 : ℕ := ⌊((2 * R + ρ) / ρ) ^ Module.finrank ℝ E⌋₊ with hN0
  have hbd : ∀ F, P F → F.card ≤ N0 := fun F hF => by
    rw [hN0]
    exact Nat.le_floor (card_le_of_separated hR hρ (fun x hx => hA x (hF.1 hx)) hF.2)
  set S : Set ℕ := {c | ∃ F, P F ∧ F.card = c} with hS
  have hS0 : (0 : ℕ) ∈ S := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  have hSb : BddAbove S := ⟨N0, fun c ⟨F, hF, hc⟩ => hc ▸ hbd F hF⟩
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem ⟨0, hS0⟩ hSb
  refine ⟨F, hF.1, fun x hx => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hxF : x ∉ F := fun h => by
      have := hno x h
      rw [sub_self, norm_zero] at this
      linarith
    have hP' : P (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hx
        · exact hF.1 hz
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hab
        · rw [h1]; exact hno b h2
        · rw [h2, norm_sub_rev]; exact hno a h1
        · exact hF.2 a h1 b h2 hab
    have hle : (insert x F).card ≤ sSup S := le_csSup hSb ⟨_, hP', rfl⟩
    rw [Finset.card_insert_of_notMem hxF, ← hcard] at hle
    omega
  · exact card_le_of_separated hR hρ (fun x hx => hA x (hF.1 hx)) hF.2

end Packing

section Equi

/-- `MatC1On` is preserved by subtracting a constant matrix. -/
lemma MatC1On.sub_const' {K : Set E} {M : E → Matrix (Fin k) (Fin k) ℝ} {M' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    (h : MatC1On K M M' (fun _ => 0) (fun _ => 0)) (M₀ : Matrix (Fin k) (Fin k) ℝ) (hM₀ : M₀ᵀ = M₀) :
    MatC1On K (fun w => M w - M₀) M' (fun _ => 0) (fun _ => 0) where
  deriv_mat a b w hw := by
    have := (h.deriv_mat a b w hw).sub_const (M₀ a b)
    simpa only [Matrix.sub_apply] using this
  deriv_const w hw := h.deriv_const w hw
  cont_mat a b := h.cont_mat a b
  cont_const := h.cont_const
  symm w hw := by rw [transpose_sub, h.symm w hw, hM₀]
  symm' w hw := h.symm' w hw

lemma quadForm_sandwich_sub (B M₁ M₂ : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    quadForm (Bᵀ * (M₁ - M₂) * B) y = quadForm (Bᵀ * M₁ * B) y - quadForm (Bᵀ * M₂ * B) y := by
  simp only [quadForm, Matrix.mul_sub, Matrix.sub_mul, sub_mulVec, dotProduct_sub]

/-- **Asymptotic-equicontinuity bound for a whitened chaos field** (lem:lk-sup on `ρ`-cells, supp/tool_lik.tex
l.131-139): for a `C¹` field on a compact convex body `K ⊆ closedBall 0 R` with `tr(∂_{bᵢ}M)² ≤ G`,
`P(∃ p, p' ∈ K, ‖p − p'‖ ≤ ρ, |X(p) − X(p')| ≥ t)` is at most the number `((2R+ρ)/ρ)^k` of cells times the cell
bound of `measure_exists_cell_le` (of order `ρ^s/t^s`), so `O(ρ^{s−k})` for `s > k`. -/
theorem measure_exists_close_le (bE : Module.Basis ι ℝ E) {Sg B : Matrix (Fin k) (Fin k) ℝ}
    (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1) {Kp : Set E} (hKc : Convex ℝ Kp) (hKk : IsCompact Kp)
    (hKi : (interior Kp).Nonempty) {M : E → Matrix (Fin k) (Fin k) ℝ} {M' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    (hreg : MatC1On Kp M M' (fun _ => 0) (fun _ => 0)) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x ∈ Kp, ∀ i, (dirMat (M' x) (bE i) * dirMat (M' x) (bE i)).trace ≤ G) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ Kp, ‖x‖ ≤ R) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) :
    multivariateGaussian 0 Sg {y | ∃ p ∈ Kp, ∃ p' ∈ Kp, ‖p - p'‖ ≤ ρ ∧
        t ≤ |(1 / 2) * (quadForm (Bᵀ * M p * B) y - (M p).trace) -
          (1 / 2) * (quadForm (Bᵀ * M p' * B) y - (M p').trace)|} ≤
      ENNReal.ofReal (((2 * R + ρ) / ρ) ^ Module.finrank ℝ E) *
        (2 ^ (s - 1) * whMomConst s *
          (1 + ENNReal.ofReal (s / (s - Module.finrank ℝ E)) ^ s * ENNReal.ofReal (basisConst bE) ^ s *
            (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) *
          (ENNReal.ofReal (Real.sqrt (2 * (((Fintype.card ι : ℝ) * basisConst bE * (3 * ρ)) ^ 2 * G))) ^ s +
            (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * ((6 * ρ) ^ 2 * G))) ^ s) /
          ENNReal.ofReal (t / 2) ^ s) := by
  classical
  obtain ⟨C, hCK, hcov, hcard⟩ := exists_cover_card_le hR hρ hKR
  set X : E → EuclideanSpace ℝ (Fin k) → ℝ := fun p y => (1 / 2) * (quadForm (Bᵀ * M p * B) y - (M p).trace)
    with hX
  set bnd := 2 ^ (s - 1) * whMomConst s *
    (1 + ENNReal.ofReal (s / (s - Module.finrank ℝ E)) ^ s * ENNReal.ofReal (basisConst bE) ^ s *
      (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) *
    (ENNReal.ofReal (Real.sqrt (2 * (((Fintype.card ι : ℝ) * basisConst bE * (3 * ρ)) ^ 2 * G))) ^ s +
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * ((6 * ρ) ^ 2 * G))) ^ s) /
    ENNReal.ofReal (t / 2) ^ s with hbnd
  set cell : E → Set E := fun c => Metric.closedBall c (3 * ρ) ∩ Kp with hcell
  -- the per-cell bound
  set ν : Measure E := Measure.addHaar with hν
  have h3ρ : 0 < 3 * ρ := by positivity
  have hcellb : ∀ c ∈ C, multivariateGaussian 0 Sg {y | ∃ p ∈ cell c, t / 2 ≤ |X p y - X c y|} ≤ bnd := by
    intro c hc
    have hcK : c ∈ Kp := hCK hc
    have hsub : cell c ⊆ Kp := Set.inter_subset_right
    have hconv : Convex ℝ (cell c) := (convex_closedBall c (3 * ρ)).inter hKc
    have hmeas : MeasurableSet (cell c) := measurableSet_closedBall.inter hKk.isClosed.measurableSet
    have h0 : ν (cell c) ≠ 0 := measure_closedBall_inter_ne_zero ν hKc hKi hcK h3ρ
    have htop : ν (cell c) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
    have hdiam : ∀ x ∈ cell c, ∀ y ∈ cell c, ‖y - x‖ ≤ 6 * ρ := fun x hx y hy => by
      have hx' := hx.1
      have hy' := hy.1
      rw [Metric.mem_closedBall, dist_eq_norm] at hx' hy'
      have := norm_sub_le_norm_sub_add_norm_sub y c x
      rw [norm_sub_rev c x] at this
      linarith
    have hMc : (M c)ᵀ = M c := hreg.symm c hcK
    have hreg' := MLEJets.Bridge.MatC1On.sub_const' (hreg.mono hsub) (M c) hMc
    have hA : ∀ w ∈ cell c, ((M w - M c) * (M w - M c)).trace ≤
        ((Fintype.card ι : ℝ) * basisConst bE * (3 * ρ)) ^ 2 * G := fun w hw => by
      refine (trace_sq_sub_le_of_matC1On bE hKc hreg hG0 hG (hsub hw) hcK).trans ?_
      have hd : ‖w - c‖ ≤ 3 * ρ := by have := hw.1; rwa [Metric.mem_closedBall, dist_eq_norm] at this
      have hCb := AsymptoticStats.basisConst_nonneg bE
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hG0
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    have hc' := measure_exists_cell_le ν bE hSg hB hconv hmeas h0 htop (by positivity : (0 : ℝ) < 6 * ρ) hdiam
      hreg' hs1 hsk (by positivity : (0 : ℝ) < t / 2) hA (fun w hw i => hG w (hsub hw) i)
    refine le_trans (measure_mono fun y hy => ?_) hc'
    obtain ⟨p, hp, hpt⟩ := hy
    refine ⟨p, hp, ?_⟩
    have e : (1 / 2) * (quadForm (Bᵀ * (M p - M c) * B) y - (M p - M c).trace) = X p y - X c y := by
      simp only [X, quadForm_sandwich_sub, trace_sub]; ring
    show t / 2 ≤ |(1 / 2) * (quadForm (Bᵀ * (M p - M c) * B) y - (M p - M c).trace)|
    rw [e]; exact hpt
  -- the inclusion into the union of the cell events
  have hincl : {y | ∃ p ∈ Kp, ∃ p' ∈ Kp, ‖p - p'‖ ≤ ρ ∧
        t ≤ |(1 / 2) * (quadForm (Bᵀ * M p * B) y - (M p).trace) -
          (1 / 2) * (quadForm (Bᵀ * M p' * B) y - (M p').trace)|} ⊆
      ⋃ c ∈ C, {y | ∃ p ∈ cell c, t / 2 ≤ |X p y - X c y|} := by
    intro y hy
    obtain ⟨p, hp, p', hp', hd, htt⟩ := hy
    obtain ⟨c, hc, hpc⟩ := hcov p hp
    have hp'c : ‖p' - c‖ ≤ 2 * ρ := by
      have := norm_sub_le_norm_sub_add_norm_sub p' p c
      rw [norm_sub_rev p' p] at this
      linarith
    have hpcell : p ∈ cell c := ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, hp⟩
    have hp'cell : p' ∈ cell c := ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, hp'⟩
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    by_contra hno
    have n1 : |X p y - X c y| < t / 2 := lt_of_not_ge fun h => hno ⟨p, hpcell, h⟩
    have n2 : |X p' y - X c y| < t / 2 := lt_of_not_ge fun h => hno ⟨p', hp'cell, h⟩
    have : |X p y - X p' y| ≤ |X p y - X c y| + |X p' y - X c y| := by
      have := abs_sub_le (X p y) (X c y) (X p' y)
      rw [abs_sub_comm (X c y) (X p' y)] at this
      exact this
    change t ≤ |X p y - X p' y| at htt
    linarith
  refine (measure_mono hincl).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ c ∈ C, multivariateGaussian 0 Sg {y | ∃ p ∈ cell c, t / 2 ≤ |X p y - X c y|}
      ≤ ∑ _c ∈ C, bnd := Finset.sum_le_sum hcellb
    _ = (C.card : ℝ≥0∞) * bnd := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (((2 * R + ρ) / ρ) ^ Module.finrank ℝ E) * bnd := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard

end Equi

end MLEJets.Bridge
