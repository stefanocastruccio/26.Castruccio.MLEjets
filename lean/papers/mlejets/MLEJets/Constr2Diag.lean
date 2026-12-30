import MLEJets.Constr2Quad
import GaussianLean.Tapers.PVecEpsU

/-!
# Item (3) of `constr2HypC_of_L2` for the LPR coefficients

`quad_pCoef_paper`: under the hypotheses of `quad_close_power_paper` for `p = 𝓜(χe^{-i⟨k,·⟩})`, and `p ≠ 0`,
the normalized coefficients `pCoef` (`p/‖p‖ = ∑_j pCoef_j e^{i⟨t_j,·⟩}`) satisfy
`|∫ g f |∑_j pCoef_j e^{i⟨t_j,·⟩}|² − g(k)| ≤ e_k(g) + Cε∑_a B_a w_{γ_a}(k)`
(`∫ f |u|² = 1` turns `∫ f (g − g(k))|u|²` into `∫ g f|u|² − g(k)`).
-/

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose GaussianLean.R1

namespace MLEJets.TvClose

universe u

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_sum_mul_wave_le {τ : Type*} [Fintype τ] (a : τ → ℂ) (t : τ → E) (ω : E) :
    ‖∑ j, a j * GaussianLean.Christoffel.wave (t j) ω‖ ≤ ∑ j, ‖a j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  simp [GaussianLean.Christoffel.wave, Complex.norm_exp_ofReal_mul_I]

/-- **Item (3) of `constr2HypC_of_L2`** (diagonal term of `lem:tv-generic`) for the LPR coefficients. -/
theorem quad_pCoef_paper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ a ∈ s, 0 ≤ γ a) :
    ∃ C, 0 ≤ C ∧ ∀ {τ : Type u} [Fintype τ] (t : τ → E) (u : τ → E → ℝ) (k : E) (Bw : ι → ℝ) {ε : ℝ},
      (∀ a ∈ s, 0 ≤ Bw a) → 0 ≤ ε → ε ≤ 1 / 4 →
      ∀ {g : E → ℝ}, Measurable g → (∀ ω, |g ω| ≤ ∑ a ∈ s, Bw a * (1 + ‖ω‖) ^ (-γ a)) →
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((ε * (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal) ^ 2) →
      (∀ a ∈ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ a)) * f ω) *
          ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2 * (1 + ‖k‖) ^ (-(2 * γ a)) * f k)) →
      pVec f χ t u k ≠ 0 →
      |(∫ ω, g ω * f ω * ‖∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖ ^ 2) - g k| ≤
        ekC f χ g k + C * ε * ∑ a ∈ s, Bw a * (1 + ‖k‖) ^ (-γ a) := by
  obtain ⟨C, hC, H⟩ := quad_close_power_paper hf hfi hχ hne s γ hγ
  refine ⟨C, hC, fun {τ} _ t u k Bw ε hB hε0 hε g hg hgB h1 hW hp0 => ?_⟩
  set p := lprM t u (modul k (cplx χ))
  have hp := memLp_p hfi χ t u k
  have hD := H k Bw hB hε0 hε hg hgB p hp h1 hW
  set U : E → ℝ := fun ω => ‖∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖
  have hPn : (eLpNorm p 2 (wμ volume f)).toReal = ‖pVec f χ t u k‖ := (norm_vec_eq hp).symm
  have hU : ∀ ω, ‖((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω‖ = U ω := fun ω => by
    simp only [U]; rw [sum_pCoef_wave, hPn]
  simp_rw [hU] at hD
  -- `∫ f U² = 1`
  have hunit : ‖∑ j, pCoef f χ t u k j • vec volume f (GaussianLean.Christoffel.wave (t j))‖ = 1 := by
    rw [sum_pCoef_vec hfi]; exact norm_nrmz hp0
  have hint1 : ∫ ω, f ω * U ω ^ 2 = 1 :=
    integral_norm_sq_wave_sum hf.meas (fun ω => (hf.pos ω).le) hfi t _ hunit
  -- integrability
  set B := ∑ j, ‖pCoef f χ t u k j‖
  have hUb : ∀ ω, U ω ≤ B := fun ω => norm_sum_mul_wave_le _ t ω
  have hUm : AEStronglyMeasurable (fun ω => U ω ^ 2) volume := by
    have : Continuous fun ω => ∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω := by
      unfold GaussianLean.Christoffel.wave; fun_prop
    exact (this.norm.pow 2).aestronglyMeasurable
  have hfU : Integrable (fun ω => f ω * U ω ^ 2) :=
    hfi.mul_bdd hUm (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hUb ω) 2)
  have hgb : ∀ ω, ‖g ω‖ ≤ ∑ a ∈ s, Bw a := fun ω => by
    rw [Real.norm_eq_abs]
    refine (hgB ω).trans (Finset.sum_le_sum fun a ha => ?_)
    have h1' : (1 + ‖ω‖) ^ (-γ a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ a ha])
    nlinarith [hB a ha, Real.rpow_nonneg (by linarith [norm_nonneg ω] : (0 : ℝ) ≤ 1 + ‖ω‖) (-γ a)]
  have hgfU : Integrable (fun ω => g ω * (f ω * U ω ^ 2)) :=
    hfU.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall hgb)
  have heq : (∫ ω, g ω * f ω * U ω ^ 2) - g k = ∫ ω, f ω * (g ω - g k) * U ω ^ 2 := by
    have : (fun ω => f ω * (g ω - g k) * U ω ^ 2) =
        fun ω => g ω * (f ω * U ω ^ 2) - g k * (f ω * U ω ^ 2) := by funext ω; ring
    rw [this, integral_sub hgfU (hfU.const_mul _), integral_const_mul, hint1, mul_one]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
  rw [heq]
  exact hD

end MLEJets.TvClose
