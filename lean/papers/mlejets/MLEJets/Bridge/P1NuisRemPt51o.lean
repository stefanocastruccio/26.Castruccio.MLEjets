import MLEJets.Bridge.P1NuisRemNet51o

/-!
# Pointwise nuisance remainder for a Gaussian experiment: reduction to matrix statements

For the Gaussian experiment of covariance data `C`, the nuisance remainder at a fixed `(u,η)` is the
whitened second chaos of `Dₙ = Nₙ(u,η) − Nₙ(0,η) − Nₙ(u,η₀) + Nₙ(0,η₀)` minus the deterministic
`Kₙ = 𝒦ₙ(u,η) − 𝒦ₙ(0,η) − 𝒦ₙ(u,η₀) + 𝒦ₙ(0,η₀)` (`Lₙ = 𝒱 − 𝒦`, `logLik_eq_chaos_sub_kl`). By Chebyshev
(`chaos_moment_le`, `E(Q − tr)² = 2tr Dₙ²`), `LkNuisRemPt` follows from the probability-free statements
`tr Dₙ² → 0`, `Kₙ → 0` at every `u` and `η ∈ H₁` (the matrix content of thm:lk-main(c1)–(c2), (c4) at `η`):

* `nuisDm`, `nuisK`, `nuisRem_eq_chaos`;
* `LkNuisRemPtMat` (named, deterministic);
* **`lkNuisRemPt_of_mat`**; `lkNuisRem_of_mat_lip` (with `LkNuisRemLip`, `lkNuisRem_of_pt_lip`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton.LK
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- `Dₙ(u,η) = Nₙ(u,η) − Nₙ(0,η) − Nₙ(u,η₀) + Nₙ(0,η₀)`. -/
def nuisDm (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.chaosMat n u η - C.chaosMat n 0 η - C.chaosMat n u C.η₀ + C.chaosMat n 0 C.η₀

/-- `Kₙ(u,η) = 𝒦ₙ(u,η) − 𝒦ₙ(0,η) − 𝒦ₙ(u,η₀) + 𝒦ₙ(0,η₀)`. -/
def nuisK (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) : ℝ :=
  C.klM n u η - C.klM n 0 η - C.klM n u C.η₀ + C.klM n 0 C.η₀

lemma chaosMat_transpose (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (C.chaosMat n u η)ᵀ = C.chaosMat n u η := by
  rw [chaosMat_eq_one_sub_inv, transpose_sub, transpose_one, transpose_nonsing_inv, C.St_symm]

lemma nuisDm_transpose (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) : (nuisDm C n u η)ᵀ = nuisDm C n u η := by
  simp only [nuisDm, transpose_add, transpose_sub, chaosMat_transpose]

/-- **The nuisance remainder is a whitened second chaos minus a constant.** -/
lemma logLik_nuisRem_eq (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.logLik n u η y - C.logLik n 0 η y - (C.logLik n u C.η₀ y - C.logLik n 0 C.η₀ y) =
      (1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * nuisDm C n u η * C.wh n C.η₀) y - (nuisDm C n u η).trace) -
        nuisK C n u η := by
  rw [C.logLik_eq_chaos_sub_kl n u η, C.logLik_eq_chaos_sub_kl n 0 η, C.logLik_eq_chaos_sub_kl n u C.η₀,
    C.logLik_eq_chaos_sub_kl n 0 C.η₀]
  simp only [nuisDm, nuisK, quadForm, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, trace_add, trace_sub]
  ring

/-- **Pointwise nuisance remainder, matrix form** (named, deterministic): under `AllHyp`, for every `u` and
`η ∈ H₁`, `tr Dₙ(u,η)² → 0` and `Kₙ(u,η) → 0`. -/
def LkNuisRemPtMat {d : ℕ} [MeasurableSpace N]
    (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → ∀ (u : Fin q → ℝ), ∀ η ∈ H₁,
    Tendsto (fun n => (nuisDm C n u η * nuisDm C n u η).trace) atTop (𝓝 0) ∧
      Tendsto (fun n => nuisK C n u η) atTop (𝓝 0)

/-- **`LkNuisRemPt` from its matrix form** (Chebyshev for the whitened second chaos). -/
theorem lkNuisRemPt_of_mat {d : ℕ} [MeasurableSpace N]
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {R : Rep q N d}
    (hX : IsCovExper X C) (h : LkNuisRemPtMat X R C) : LkNuisRemPt X R := by
  intro U 𝒰 H H₁ hA u η hη ε hε
  obtain ⟨hD, hK⟩ := h U 𝒰 H H₁ hA u η hη
  set B := fun n => C.wh n C.η₀
  set Mn := fun n => (B n)ᵀ * nuisDm C n u η * B n
  have hMs : ∀ n, (Mn n)ᵀ = Mn n := fun n => by
    simp only [Mn, transpose_mul, transpose_transpose, nuisDm_transpose, Matrix.mul_assoc]
  have htr : ∀ n, (Mn n * C.Sig n 0 C.η₀).trace = (nuisDm C n u η).trace := fun n => by
    have hw : B n * C.Sig n 0 C.η₀ * (B n)ᵀ = 1 := C.wh_whiten n C.η₀
    simp only [Mn]
    calc ((B n)ᵀ * nuisDm C n u η * B n * C.Sig n 0 C.η₀).trace
        = ((B n)ᵀ * (nuisDm C n u η * (B n * C.Sig n 0 C.η₀))).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η * (B n * C.Sig n 0 C.η₀) * (B n)ᵀ).trace := trace_mul_comm _ _
      _ = (nuisDm C n u η * (B n * C.Sig n 0 C.η₀ * (B n)ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η).trace := by rw [hw, Matrix.mul_one]
  have htr2 : ∀ n, (Mn n * C.Sig n 0 C.η₀ * Mn n * C.Sig n 0 C.η₀).trace =
      (nuisDm C n u η * nuisDm C n u η).trace := fun n => by
    have hw : B n * C.Sig n 0 C.η₀ * (B n)ᵀ = 1 := C.wh_whiten n C.η₀
    simp only [Mn]
    have e : (B n)ᵀ * nuisDm C n u η * B n * C.Sig n 0 C.η₀ * ((B n)ᵀ * nuisDm C n u η * B n) * C.Sig n 0 C.η₀ =
        (B n)ᵀ * (nuisDm C n u η * (B n * C.Sig n 0 C.η₀ * (B n)ᵀ) * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀) := by
      simp only [Matrix.mul_assoc]
    rw [e, hw, Matrix.mul_one]
    calc ((B n)ᵀ * (nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀)).trace
        = ((B n)ᵀ * ((nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀) * (B n)ᵀ).trace := trace_mul_comm _ _
      _ = ((nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀ * (B n)ᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η * nuisDm C n u η).trace := by rw [hw, Matrix.mul_one]
  -- the Chebyshev bound
  have hcheb : ∀ n, Pb X X.η₀ n {y | ε / 2 ≤ |(1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace)|} ≤
      ENNReal.ofReal (AsymptoticStats.chaosConst 2) * ENNReal.ofReal (2 * (nuisDm C n u η * nuisDm C n u η).trace) /
        ENNReal.ofReal (ε ^ 2) := fun n => by
    have hPb : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
      simp only [Pb, hX.P_eq, hX.η₀_eq]
    rw [hPb]
    have hS : (C.Sig n 0 C.η₀).PosSemidef := (C.Sig_pd n 0 C.η₀).posSemidef
    obtain ⟨h2, hp⟩ := AsymptoticStats.chaos_moment_le hS (hMs n) (p := 2) two_pos
    rw [h2, htr2 n, htr n] at hp
    have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hsub : {y : EuclideanSpace ℝ (Fin (m n)) | ε / 2 ≤ |(1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace)|} ⊆
        {y | ENNReal.ofReal (ε ^ 2) ≤ ‖quadForm (Mn n) y - (nuisDm C n u η).trace‖ₑ ^ (2 : ℝ)} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hy
      have h1 : ε ≤ |quadForm (Mn n) y - (nuisDm C n u η).trace| := by linarith
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ hε.le h1 2
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div ?_ hε2 ENNReal.ofReal_ne_top).trans ?_)
    · exact (((continuous_quadForm _).sub continuous_const).measurable.eNorm.pow_const _).aemeasurable
    · refine ENNReal.div_le_div_right (hp.trans (le_of_eq ?_)) _
      congr 1
      have h0 : 0 ≤ 2 * (nuisDm C n u η * nuisDm C n u η).trace := by
        rw [← htr2 n]
        have := (AsymptoticStats.chaos_moment_le hS (hMs n) (p := 2) two_pos).1
        rw [← this]; exact integral_nonneg fun _ => sq_nonneg _
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two, Real.sq_sqrt h0]
  have hlim : Tendsto (fun n => ENNReal.ofReal (AsymptoticStats.chaosConst 2) * ENNReal.ofReal (2 * (nuisDm C n u η *
      nuisDm C n u η).trace) / ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (2 * (nuisDm C n u η * nuisDm C n u η).trace)) atTop (𝓝 0) := by
      have := (hD.const_mul 2)
      rw [mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (AsymptoticStats.chaosConst 2))
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.div_const (b := ENNReal.ofReal (ε ^ 2)) h2 (Or.inr (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity))
    rw [ENNReal.zero_div] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hK.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hn
  refine (measure_mono fun y hy => ?_).trans (hcheb n)
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have e : nuisRem X n u η y = (1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace) - nuisK C n u η := by
    simp only [nuisRem, hX.L_eq, hX.η₀_eq, Mn, B]
    exact logLik_nuisRem_eq C n u η y
  rw [e] at hy
  have hn' : |nuisK C n u η| < ε / 2 := by simpa [Real.dist_eq] using hn
  have h' := abs_sub ((1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace)) (nuisK C n u η)
  linarith

/-- **The nuisance remainder for a Gaussian experiment from the deterministic pointwise statement and the stochastic
Lipschitz bound** (`lkNuisRem_of_pt_lip` ∘ `lkNuisRemPt_of_mat`). -/
theorem lkNuisRem_of_mat_lip {d : ℕ} [MeasurableSpace N]
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {R : Rep q N d}
    (hX : IsCovExper X C) (hpt : LkNuisRemPtMat X R C) (hlip : LkNuisRemLip X R) : LkNuisRem X R :=
  lkNuisRem_of_pt_lip (lkNuisRemPt_of_mat hX hpt) hlip

end MLEJets.Bridge
