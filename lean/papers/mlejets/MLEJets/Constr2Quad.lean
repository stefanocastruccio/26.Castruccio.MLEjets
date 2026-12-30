import MLEJets.TvClosePaper
import MLEJets.TVSum
import GaussianLean.Tapers.PVecWave

/-!
# `lem:tv-generic` diagonal term from `lem:tv-close`(a): `|⟨(g − g(k))u_k, u_k⟩| ≤ e_k(g) + Cεm(k)`

`quad_close_power_paper`: with `u_k = p_k/‖p_k‖`, `ũ_k = q_k/‖q_k‖` in `L²(f)`, the closeness hypotheses of
`tv_close_a_power_paper` (`‖p_k − q_k‖ ≤ ε‖q_k‖`, `gd-lem:close`(a) for each power weight) and `|g| ≤ ∑_a B_a w_{γ_a}`
give `|∫ f (g − g(k))|u_k|²| ≤ e_k(g) + Cε∑_aB_aw_{γ_a}(k)` (`ekC`). Proof: `abs_integral_quad_le`
(`⟨Gu,u⟩ = ⟨Gũ,ũ⟩ + ⟨Gδ,u⟩ + ⟨Gũ,δ⟩`, `δ = u − ũ`) and `d_k(g) ≤ Cε…` (`tv_close_a_power_paper`); `⟨Gũ,ũ⟩ = e_k`
up to sign by `‖q_k‖² = qnorm` (`taper_qnorm_eq`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TvClose

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_vec_eq {f : E → ℝ} {F : E → ℂ} (h : MemLp F 2 (wμ volume f)) :
    ‖vec volume f F‖ = (eLpNorm F 2 (wμ volume f)).toReal := by
  rw [vec_eq h, Lp.norm_toLp]

/-- **Diagonal term of `lem:tv-generic` from `lem:tv-close`(a), power envelope.** -/
theorem quad_close_power_paper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ a ∈ s, 0 ≤ γ a) :
    ∃ C, 0 ≤ C ∧ ∀ (k : E) (Bw : ι → ℝ) {ε : ℝ}, (∀ a ∈ s, 0 ≤ Bw a) → 0 ≤ ε → ε ≤ 1 / 4 →
      ∀ {g : E → ℝ}, Measurable g → (∀ ω, |g ω| ≤ ∑ a ∈ s, Bw a * (1 + ‖ω‖) ^ (-γ a)) →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) →
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((ε * (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal) ^ 2) →
      (∀ a ∈ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ a)) * f ω) * ‖p ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2 * (1 + ‖k‖) ^ (-(2 * γ a)) * f k)) →
      |∫ ω, f ω * (g ω - g k) * ‖((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω‖ ^ 2| ≤
        ekC f χ g k + C * ε * ∑ a ∈ s, Bw a * (1 + ‖k‖) ^ (-γ a) := by
  obtain ⟨C, hC, H⟩ := tv_close_a_power_paper hf hfi hχ hne s γ hγ
  refine ⟨C, hC, fun k Bw ε hB hε0 hε g hg hgB p hp h1 hW => ?_⟩
  have hD := H k Bw hB hε0 hε hg hgB p hp h1 hW
  set ν := wμ volume f
  set q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
  set P := (eLpNorm p 2 ν).toReal
  set Q := (eLpNorm q 2 ν).toReal
  have hq : MemLp q 2 ν := memLp_q hfi hχ k
  set u : E → ℂ := fun ω => P⁻¹ • p ω
  set ut : E → ℂ := fun ω => Q⁻¹ • q ω
  have hu : MemLp u 2 ν := hp.const_smul P⁻¹
  have hut : MemLp ut 2 ν := hq.const_smul Q⁻¹
  set G : E → ℝ := fun ω => g ω - g k
  set Bg := 2 * ∑ a ∈ s, Bw a
  have hg1 : ∀ ω, |g ω| ≤ ∑ a ∈ s, Bw a := fun ω => (hgB ω).trans (Finset.sum_le_sum fun a ha => by
    have : (1 + ‖ω‖) ^ (-γ a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ a ha])
    nlinarith [hB a ha])
  have hG : ∀ ω, |G ω| ≤ Bg := fun ω => by
    simp only [G, Bg]
    have := abs_sub (g ω) (g k)
    linarith [hg1 ω, hg1 k]
  have hGm : AEStronglyMeasurable (fun ω => ((G ω : ℝ) : ℂ)) ν :=
    (Complex.measurable_ofReal.comp (hg.sub_const _)).aestronglyMeasurable
  have hmul : ∀ F : E → ℂ, MemLp F 2 ν → MemLp (fun ω => ((G ω : ℝ) : ℂ) * F ω) 2 ν := fun F hF =>
    hF.of_le_mul (c := Bg) (hGm.mul hF.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hG ω) (norm_nonneg _))
  have hd : MemLp (fun ω => u ω - ut ω) 2 ν := hu.sub hut
  have hGu := hmul _ hd
  have hGut := hmul _ hut
  have hQ := abs_integral_quad_le hf.meas (fun ω => (hf.pos ω).le) G hu hut hGu hGut
  rw [norm_vec_eq hGu, norm_vec_eq hu, norm_vec_eq hGut, norm_vec_eq hd] at hQ
  have e1 : (fun ω => ((G ω : ℝ) : ℂ) * (u ω - ut ω)) =
      fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω) := by
    funext ω; simp only [G, u, ut, Complex.real_smul]
  have e2 : (fun ω => ((G ω : ℝ) : ℂ) * ut ω) = fun ω => (g ω - g k) • (Q⁻¹ • q ω) := by
    funext ω; simp only [G, ut, Complex.real_smul]
  rw [e1, e2] at hQ
  have hP1 : (eLpNorm u 2 ν).toReal ≤ 1 := by
    have : (eLpNorm u 2 ν).toReal = |P⁻¹| * P := by
      rw [show u = P⁻¹ • p from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
        Real.norm_eq_abs]
    rw [this]
    have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
    rcases hP0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
  have hn0 : 0 ≤ (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal :=
    ENNReal.toReal_nonneg
  -- the model term is `e_k`
  have hQpos : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hek : |∫ ω, f ω * G ω * ‖ut ω‖ ^ 2| = ekC f χ g k := by
    have hint : (∫ ω, f ω * G ω * ‖ut ω‖ ^ 2) =
        (Q ^ 2)⁻¹ * ∫ ω, f ω * (g ω - g k) * ‖angFT (cplx χ) (ω - k)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [G, ut, q, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hQpos]
      ring
    rw [hint, abs_mul, abs_of_pos (by positivity), ekC, ← taper_qnorm_eq hf hfi hχ k]
    simp only [q, Q, ν]
    ring
  have hfin : |∫ ω, f ω * G ω * ‖u ω‖ ^ 2| ≤ ekC f χ g k + C * ε * ∑ a ∈ s, Bw a * (1 + ‖k‖) ^ (-γ a) := by
    refine hQ.trans ?_
    rw [hek]
    have := mul_le_of_le_one_right hn0 hP1
    linarith
  exact hfin
