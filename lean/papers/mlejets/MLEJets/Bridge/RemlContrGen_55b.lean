import MLEJets.Bridge.RemlAffKJointPt_53n
import MLEJets.Bridge.RemlAffKContrChaos_53j

/-!
# equicontinuity of the contrast chaos field and of the contrast `𝒦`, any covariance data

Paper: `supp/tool_lik.tex` l.317–322 and l.342 (Step 3 of `thm:lk-main`(d) for `(V_A, Π_A)`).

The affine-model proofs of 53j (`affK_contr_KEqui_53j`, `affK_contr_chaosEqui_53j`) in generic form: for any `CovData C`
and any injective contrasts `A`,

* **`covKEqui_contr_55b`**: `CovKEqui (contrCov C A hA) H` from the FULL-data Loewner bracket and the FULL-data
  Hilbert–Schmidt Lipschitz bound of `Eₙ` on `{‖u‖ ≤ T} × H`;
* **`covChaosEqui_contr_55b`**: `CovChaosEqui (contrCov C A hA) H` from full-data pointwise Step-2 data (`Σ` is `C¹`, the
  bracket, `tr(Σ₀⁻¹∂ᵢΣΣ₀⁻¹∂ᵢΣ) ≤ C_d`) on `𝒰ₙ × H`, through `R53f.trace_compress_53f`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55b

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open MLEJets.Bridge.R52j
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open scoped ENNReal

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **The contrast `𝒦` is equicontinuous on `{‖u‖ ≤ T} × H`** (see the module docstring). -/
theorem covKEqui_contr_55b (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) {H : Set N} (hHc : IsCompact H) (hη0 : C.η₀ ∈ H)
    {c C' : ℝ} (hc : 0 < c)
    (hbrf : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, ∀ x : Fin (m n) → ℝ,
      c * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n z.1 z.2 *ᵥ x) ∧
        x ⬝ᵥ (C.Sig n z.1 z.2 *ᵥ x) ≤ C' * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)))
    (hLip : ∀ T : ℝ, ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, hs2 (C.Ef n z.1 z.2 - C.Ef n z'.1 z'.2) ≤ CL * dist z z' ^ 2) :
    CovKEqui (contrCov C A hA) H := by
  intro T t ht
  set Cv := contrCov C A hA
  set T' := |T| with hT'
  have hT'0 : 0 ≤ T' := abs_nonneg T
  have hsubB : Metric.closedBall (0 : Fin q → ℝ) T ⊆ Metric.closedBall 0 T' :=
    Metric.closedBall_subset_closedBall (le_abs_self T)
  obtain ⟨CL, hCL0, hCLf⟩ := hLip T'
  obtain ⟨R, hR⟩ := hHc.isBounded.exists_norm_le
  set Rd := max T' (R + ‖C.η₀‖) with hRd
  have hRd0 : 0 ≤ Rd := hT'0.trans (le_max_left _ _)
  set S := CL * Rd ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set Kc := 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt CL with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨t / (Kc + 1), div_pos ht (by linarith), ?_⟩
  filter_upwards [hCLf, hbrf T'] with n hCLf' hbn z hz z' hz' hd
  have hCLn : ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H,
        hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2) ≤ CL * dist z z' ^ 2 := fun z hz z' hz' =>
    (R53j.contr_hs2_Ef_sub_le_53j _ A hA n z.1 z.2 z'.1 z'.2).trans (hCLf' z hz z' hz')
  have hzB : z ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H := ⟨hsubB hz.1, hz.2⟩
  have hz'B : z' ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H := ⟨hsubB hz'.1, hz'.2⟩
  have h0B : ((0 : Fin q → ℝ), C.η₀) ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H :=
    ⟨Metric.mem_closedBall_self hT'0, hη0⟩
  have hEf0 : Cv.Ef n 0 C.η₀ = 0 := by
    show Cv.wh n Cv.η₀ * Cv.Sig n 0 Cv.η₀ * (Cv.wh n Cv.η₀)ᵀ - 1 = 0
    rw [Cv.wh_whiten, sub_self]
  have hdist0 : ∀ y ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H, dist y ((0 : Fin q → ℝ), C.η₀) ≤ Rd :=
    fun y hy => by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [dist_zero_right]; exact (mem_closedBall_zero_iff.1 hy.1).trans (le_max_left _ _)
      · rw [dist_eq_norm]
        have h1 := norm_sub_le y.2 C.η₀
        have h2 := hR _ hy.2
        have h3 : R + ‖C.η₀‖ ≤ Rd := le_max_right _ _
        show ‖y.2 - C.η₀‖ ≤ Rd
        linarith
  have hSz : ∀ y ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H, hs2 (Cv.Ef n y.1 y.2) ≤ S := fun y hy => by
    have h := hCLn y hy _ h0B
    rw [show ((0 : Fin q → ℝ), C.η₀).1 = 0 from rfl, show ((0 : Fin q → ℝ), C.η₀).2 = C.η₀ from rfl,
      hEf0, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hCL0)
    exact pow_le_pow_left₀ dist_nonneg (hdist0 y hy) 2
  have hherm : ∀ y : (Fin q → ℝ) × N, (Cv.Ef n y.1 y.2).IsHermitian := fun y => by
    have h := Cv.St_symm n y.1 y.2
    rw [Cv.St_eq] at h
    have : (Cv.Ef n y.1 y.2)ᵀ = Cv.Ef n y.1 y.2 := by
      have h2 := congrArg (fun X => X - 1) h
      simpa [Matrix.transpose_add] using h2
    exact this
  have heig : ∀ y ∈ Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ H, ∀ i, c ≤ 1 + (hherm y).eigenvalues i :=
    fun y hy i => (GaussianLean.eigenvalues_one_add_mem_of_quad' (hherm y)
      (St_quad_bracket_52j Cv n y.1 y.2 (fun x => R53j.contr_bracket_53j C A hA (hbn y hy) x)) i).1
  have hkl := abs_klPart_sub_le (hherm z') (hherm z) hc (heig z' hz'B) (heig z hzB) (hSz z' hz'B) (hSz z hzB)
  rw [← CovData.klM_eq_klPart, ← CovData.klM_eq_klPart] at hkl
  have hlip := hCLn z hzB z' hz'B
  have hsq : Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) ≤ Real.sqrt CL * dist z z' := by
    calc Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) ≤ Real.sqrt (CL * dist z z' ^ 2) :=
          Real.sqrt_le_sqrt hlip
      _ = Real.sqrt CL * dist z z' := by
          rw [Real.sqrt_mul hCL0, Real.sqrt_sq dist_nonneg]
  have hdd : dist z z' * (Kc + 1) < t := by rwa [lt_div_iff₀ (by linarith)] at hd
  calc |Cv.klM n z.1 z.2 - Cv.klM n z'.1 z'.2|
      ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) := hkl
    _ ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * (Real.sqrt CL * dist z z') :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Kc * dist z z' := by rw [hKc]; ring
    _ ≤ dist z z' * (Kc + 1) := by nlinarith [dist_nonneg (x := z) (y := z')]
    _ < t := hdd

set_option maxHeartbeats 1000000 in
/-- **The contrast chaos field is equicontinuous on `{‖u‖ ≤ T} × H`** (see the module docstring). `D n z` is the
derivative of `z ↦ Σₙ(z.1, L_H z.2 + η₀)`. -/
theorem covChaosEqui_contr_55b [FiniteDimensional ℝ N] (C : CovData m q N)
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) {H : Set N}
    {𝒰 : ℕ → Set (Fin q → ℝ)} (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {rH : ℕ} (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] N) (hAP : GaussianLean.AffParam H C.η₀ Lp)
    (D : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH) → Fin (m n) → Fin (m n) →
      ((Fin q → ℝ) × EuclideanSpace ℝ (Fin rH)) →L[ℝ] ℝ)
    (hD : ∀ n, ∀ z : (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH), z.1 ∈ 𝒰 n → Lp z.2 + C.η₀ ∈ H → ∀ a b,
      HasFDerivAt (fun z : (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH) => C.Sig n z.1 (Lp z.2 + C.η₀) a b) (D n z a b) z)
    (hDc : ∀ n a b, ContinuousOn (fun z => D n z a b) (𝒰 n ×ˢ {p | Lp p + C.η₀ ∈ H}))
    (hDs : ∀ n z a b, D n z a b = D n z b a) {cb C₁ Cd : ℝ} (hcb : 0 < cb)
    (hpt : ∀ᶠ n in atTop, ∀ z : (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH), z.1 ∈ 𝒰 n → Lp z.2 + C.η₀ ∈ H →
      (∀ x : Fin (m n) → ℝ, cb * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n z.1 (Lp z.2 + C.η₀) *ᵥ x) ∧
        x ⬝ᵥ (C.Sig n z.1 (Lp z.2 + C.η₀) *ᵥ x) ≤ C₁ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x))) ∧
      ∀ i, ((C.Sig n 0 C.η₀)⁻¹ * dirMat (D n z) (stdBasis q rH i) * (C.Sig n 0 C.η₀)⁻¹ *
        dirMat (D n z) (stdBasis q rH i)).trace ≤ Cd) :
    CovChaosEqui (contrCov C A hA) H := by
  intro T t ε ht hε
  set Cv := contrCov C A hA with hCv
  have hψ : (fun p => Lp p + Cv.η₀) 0 = Cv.η₀ := by simp
  refine chaosEqui_of_C1 (C := Cv) h𝒰b ⟨rH, Lp, fun n => chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
      (fun z => R53f.contrDer_53f (A n) (D n z)), cb⁻¹ ^ 4 * Cd, hAP, ?_⟩ T t ε ht hε
  filter_upwards [hpt] with n hn Kc hKcv hKsub
  refine ⟨chaosMat_matC1On_of_Sig_52j Cv (fun p => Lp p + Cv.η₀) hψ n _ (fun z hz i l => ?_) (fun i l => ?_)
    (fun z hz i l => ?_), fun z hz i => ?_⟩
  · have e : (fun z : (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH) => Cv.Sig n z.1 (Lp z.2 + Cv.η₀) i l) =
        fun z => ∑ k', ∑ j', (A n j' i * A n k' l) * C.Sig n z.1 (Lp z.2 + C.η₀) j' k' := by
      funext z
      exact R53f.AtSA_apply_53f (A n) _ i l
    show HasFDerivWithinAt (fun z : (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH) => Cv.Sig n z.1 (Lp z.2 + Cv.η₀) i l)
      _ Kc z
    rw [e]
    exact HasFDerivWithinAt.fun_sum fun k' _ => HasFDerivWithinAt.fun_sum fun j' _ =>
      ((hD n z (hKsub hz).1 (hKsub hz).2 j' k').hasFDerivWithinAt).const_mul (A n j' i * A n k' l)
  · exact continuousOn_finsetSum _ fun k' _ => continuousOn_finsetSum _ fun j' _ =>
      ((hDc n j' k').mono hKsub).const_smul (A n j' i * A n k' l)
  · simp only [R53f.contrDer_53f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [hDs n z k' j']; congr 1; ring
  · obtain ⟨hbr, hdd⟩ := hn z (hKsub hz).1 (hKsub hz).2
    have hDsym : (dirMat (D n z) (stdBasis q rH i))ᵀ = dirMat (D n z) (stdBasis q rH i) := by
      ext a b
      exact congrArg (fun T : ((Fin q → ℝ) × EuclideanSpace ℝ (Fin rH)) →L[ℝ] ℝ => T (stdBasis q rH i)) (hDs n z b a)
    have hDsA : (dirMat (R53f.contrDer_53f (A n) (D n z)) (stdBasis q rH i))ᵀ =
        dirMat (R53f.contrDer_53f (A n) (D n z)) (stdBasis q rH i) := by
      rw [R53f.dirMat_contrDer_53f, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDsym,
        Matrix.mul_assoc]
    have h1 := trace_dirMat_chaosDer_le_52j Cv (fun p => Lp p + Cv.η₀) hψ n
      (fun z => R53f.contrDer_53f (A n) (D n z)) z (stdBasis q rH i) hcb
      (fun x => R53j.contr_bracket_53j C A hA hbr x) hDsA
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [R53f.dirMat_contrDer_53f]
    exact (R53f.trace_compress_53f (R53f.sig_symm_53f C n 0 C.η₀) hDsym (C.wh_whiten n C.η₀)
      (Cv.wh_whiten n Cv.η₀)).trans (hdd i)

end MLEJets.Bridge.R55b
