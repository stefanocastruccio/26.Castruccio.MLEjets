import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiating `u ↦ ∫ c·e^{a₀u₀ + a₁u₁ℓ}` under the integral (toward `hSig` of `affFamilyK_nlbeta_c_box_SigD`)

* `hasFDerivAt_integral_expAff` (general): for `u : Fin q → ℝ`, if `|c|e^{a₀u₀+a₁u₁ℓ}(|a₀|+|a₁||ℓ|)` is dominated by
  an integrable `bound` on a neighbourhood `s` of `u⁰` and the integrand is integrable at `u⁰`, then
  `u ↦ ∫ c e^{a₀u₀+a₁u₁ℓ}` has a Fréchet derivative `D` at `u⁰` with `D v = ∫ c e^{a₀u⁰₀+a₁u⁰₁ℓ}(a₀v₀ + a₁v₁ℓ)`.
-/

open MeasureTheory Filter Topology

namespace MLEJets.NlBeta

/-- The linear form `v ↦ a₀v_{i₀} + a₁v_{i₁}`. -/
noncomputable def affForm {q : ℕ} (i0 i1 : Fin q) (a0 a1 : ℝ) : (Fin q → ℝ) →L[ℝ] ℝ :=
  a0 • ContinuousLinearMap.proj i0 + a1 • ContinuousLinearMap.proj i1

theorem affForm_apply {q : ℕ} (i0 i1 : Fin q) (a0 a1 : ℝ) (v : Fin q → ℝ) :
    affForm i0 i1 a0 a1 v = a0 * v i0 + a1 * v i1 := by
  simp [affForm]

theorem norm_affForm_le {q : ℕ} (i0 i1 : Fin q) (a0 a1 : ℝ) :
    ‖affForm i0 i1 a0 a1‖ ≤ |a0| + |a1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [affForm_apply, Real.norm_eq_abs]
  have h0 : |v i0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i0
  have h1 : |v i1| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i1
  calc |a0 * v i0 + a1 * v i1| ≤ |a0| * |v i0| + |a1| * |v i1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a0| * ‖v‖ + |a1| * ‖v‖ := by gcongr
    _ = (|a0| + |a1|) * ‖v‖ := by ring

set_option maxHeartbeats 800000 in
/-- **Differentiation under the integral for an exponential-affine integrand** (general). -/
theorem hasFDerivAt_integral_expAff {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℕ}
    (i0 i1 : Fin q) (c ℓ : α → ℝ) (hc : AEStronglyMeasurable c μ) (hℓ : AEStronglyMeasurable ℓ μ)
    (a0 a1 : ℝ) {s : Set (Fin q → ℝ)} {u0 : Fin q → ℝ} (hs : s ∈ 𝓝 u0) (bound : α → ℝ)
    (hb : Integrable bound μ)
    (hbd : ∀ ω, ∀ u ∈ s, |c ω| * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω) * (|a0| + |a1| * |ℓ ω|) ≤ bound ω)
    (hint : Integrable (fun ω => c ω * Real.exp (a0 * u0 i0 + a1 * u0 i1 * ℓ ω)) μ) :
    ∃ D : (Fin q → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun u : Fin q → ℝ => ∫ ω, c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω) ∂μ) D u0 ∧
      ∀ v, D v = ∫ ω, c ω * Real.exp (a0 * u0 i0 + a1 * u0 i1 * ℓ ω) * (a0 * v i0 + a1 * v i1 * ℓ ω) ∂μ := by
  set F' : (Fin q → ℝ) → α → (Fin q → ℝ) →L[ℝ] ℝ := fun u ω =>
    (c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω)) • affForm i0 i1 a0 (a1 * ℓ ω)
  have hFapp : ∀ u ω v, F' u ω v = c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω) * (a0 * v i0 + a1 * v i1 * ℓ ω) :=
    fun u ω v => by
      simp only [F']
      change (c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω)) * affForm i0 i1 a0 (a1 * ℓ ω) v = _
      rw [affForm_apply]; ring
  have hmeasE : ∀ u : Fin q → ℝ, AEStronglyMeasurable (fun ω => c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω)) μ :=
    fun u => hc.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const).add (aestronglyMeasurable_const.mul hℓ)))
  have hfc : Continuous fun p : ℝ => affForm i0 i1 a0 p := by
    have : (fun p : ℝ => affForm i0 i1 a0 p) =
        fun p => a0 • (ContinuousLinearMap.proj i0 : (Fin q → ℝ) →L[ℝ] ℝ) + p • ContinuousLinearMap.proj i1 := rfl
    rw [this]; fun_prop
  have hF'm : AEStronglyMeasurable (F' u0) μ :=
    (hmeasE u0).smul (hfc.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hℓ))
  have hnorm : ∀ u ω, ‖F' u ω‖ ≤ |c ω| * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω) * (|a0| + |a1| * |ℓ ω|) :=
    fun u ω => by
      simp only [F']
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ((norm_affForm_le _ _ _ _).trans_eq ?_) (by positivity)
      rw [abs_mul]
  have hderiv : ∀ ω, ∀ u : Fin q → ℝ, HasFDerivAt (fun u : Fin q → ℝ => c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω))
      (F' u ω) u := fun ω u => by
    have hL := (affForm i0 i1 a0 (a1 * ℓ ω)).hasFDerivAt (x := u)
    have h := (hL.exp).const_mul (c ω)
    have he : (fun u : Fin q → ℝ => c ω * Real.exp (affForm i0 i1 a0 (a1 * ℓ ω) u)) =
        fun u => c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω) := by
      funext u; rw [affForm_apply]; ring_nf
    rw [he] at h
    convert h using 1
    simp only [F']
    rw [smul_smul, affForm_apply]
    congr 2
    ring_nf
  have hbd' : ∀ᵐ ω ∂μ, ∀ u ∈ s, ‖F' u ω‖ ≤ bound ω :=
    Eventually.of_forall fun ω u hu => (hnorm u ω).trans (hbd ω u hu)
  have hdiff' : ∀ᵐ ω ∂μ, ∀ u ∈ s, HasFDerivAt (fun u : Fin q → ℝ => c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω))
      (F' u ω) u :=
    Eventually.of_forall fun ω u _ => hderiv ω u
  have hmeas' : ∀ᶠ u in 𝓝 u0, AEStronglyMeasurable (fun ω => c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω)) μ :=
    Eventually.of_forall fun u => hmeasE u
  have H : HasFDerivAt (fun u : Fin q → ℝ => ∫ ω, c ω * Real.exp (a0 * u i0 + a1 * u i1 * ℓ ω) ∂μ)
      (∫ ω, F' u0 ω ∂μ) u0 :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) hs hmeas' hint hF'm hbd' hb hdiff'
  refine ⟨_, H, fun v => ?_⟩
  have hF'i : Integrable (F' u0) μ := by
    refine Integrable.mono' hb hF'm (Eventually.of_forall fun ω => ?_)
    exact (hnorm u0 ω).trans (hbd ω u0 (mem_of_mem_nhds hs))
  rw [ContinuousLinearMap.integral_apply hF'i]
  exact integral_congr_ae (Eventually.of_forall fun ω => hFapp u0 ω v)

end MLEJets.NlBeta
