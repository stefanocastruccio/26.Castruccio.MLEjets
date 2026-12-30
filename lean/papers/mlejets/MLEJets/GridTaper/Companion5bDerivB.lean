import MLEJets.GridTaper.Companion5bStatement
/-!
# Companion Theorem 5(b): `∂_β B^h_j = B^h_{∂_β b_j}` (Lemma `gridlambda`, step 1)

(companion paper: `supplement_aos_flat.tex`, Section `app:gridbeta`, proof of Lemma `gridlambda`: "differentiating under
the finite sum and the integral, `∂_β B^h_j(k; β) = B^h(k; ∂_β b_j)`".)

* `gridB_eq_sum`: `B^h_b(k) = ∑_{i,j} Re(w_i \bar w_j) K_b(t_i - t_j)` (a finite combination of spectral covariances).
* `hasDerivAt_specCov`, `hasDerivAt_gridB` (general): differentiation under the integral with an integrable dominating
  bound on a ball.
* `slope_measurable_limit` (general): the parameter derivative of a family of measurable functions is measurable.
* **`AssD.dBh_eq`**: under Assumption 4, at `β₀ ∈ 𝓑` with `d < 2β₀` and `γ ≥ 0`,
  `dBh = B^h(·; ∂_β b_j(·; β₀))`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology RealInnerProductSpace ComplexConjugate

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- `B^h_b(k)` as a finite combination of spectral covariances. -/
lemma gridB_eq_sum {n : ℕ} (b : Freq d → ℝ) (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    gridB b χ h t k = ∑ i, ∑ j, (gridWeights χ h t k i * conj (gridWeights χ h t k j)).re *
      specCov b (t i - t j) := by
  simp only [gridB, coefCov, gridCov, Complex.re_sum, Complex.re_mul_ofReal]

/-- **Differentiation of the spectral covariance in a parameter**, under an integrable dominating bound. -/
theorem hasDerivAt_specCov {F F' : ℝ → Freq d → ℝ} {β₀ ε : ℝ} (hε : 0 < ε) {bound : Freq d → ℝ}
    (hbi : Integrable bound) (hFm : ∀ β' ∈ ball β₀ ε, AEStronglyMeasurable (F β'))
    (hF0 : Integrable (F β₀)) (hF'm : AEStronglyMeasurable (F' β₀))
    (hb : ∀ ω, ∀ β' ∈ ball β₀ ε, |F' β' ω| ≤ bound ω)
    (hd : ∀ ω, ∀ β' ∈ ball β₀ ε, HasDerivAt (fun b => F b ω) (F' β' ω) β') (x : Freq d) :
    HasDerivAt (fun β' => specCov (F β') x) (specCov (F' β₀) x) β₀ := by
  have hcos : Continuous fun ω : Freq d => Real.cos ⟪ω, x⟫ :=
    Real.continuous_cos.comp (continuous_id.inner continuous_const)
  have hcb : ∀ ω : Freq d, |Real.cos ⟪ω, x⟫| ≤ 1 := fun ω => Real.abs_cos_le_one _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds β₀ hε)
    (F := fun β' ω => F β' ω * Real.cos ⟪ω, x⟫) (F' := fun β' ω => F' β' ω * Real.cos ⟪ω, x⟫) (bound := bound)
    ?_ ?_ ?_ ?_ hbi ?_).2
  · filter_upwards [ball_mem_nhds β₀ hε] with β' hβ'
    exact (hFm β' hβ').mul hcos.aestronglyMeasurable
  · refine hF0.norm.mono' ((hFm β₀ (mem_ball_self hε)).mul hcos.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcb ω)
  · exact hF'm.mul hcos.aestronglyMeasurable
  · refine Eventually.of_forall fun ω β' hβ' => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hcb ω)).trans (hb ω β' hβ')
  · exact Eventually.of_forall fun ω β' hβ' => (hd ω β' hβ').mul_const _

/-- **Differentiation of `B^h` in a parameter of the symbol.** -/
theorem hasDerivAt_gridB {n : ℕ} {F F' : ℝ → Freq d → ℝ} {β₀ ε : ℝ} (hε : 0 < ε) {bound : Freq d → ℝ}
    (hbi : Integrable bound) (hFm : ∀ β' ∈ ball β₀ ε, AEStronglyMeasurable (F β'))
    (hF0 : Integrable (F β₀)) (hF'm : AEStronglyMeasurable (F' β₀))
    (hb : ∀ ω, ∀ β' ∈ ball β₀ ε, |F' β' ω| ≤ bound ω)
    (hd : ∀ ω, ∀ β' ∈ ball β₀ ε, HasDerivAt (fun b => F b ω) (F' β' ω) β')
    (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    HasDerivAt (fun β' => gridB (F β') χ h t k) (gridB (F' β₀) χ h t k) β₀ := by
  simp_rw [gridB_eq_sum]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_specCov hε hbi hFm hF0 hF'm hb hd _).const_mul _

/-- The parameter derivative of a family of measurable functions is measurable. -/
lemma measurable_deriv_param {F : ℝ → Freq d → ℝ} {β₀ δ : ℝ} (hδ : 0 < δ)
    (hFm : ∀ β' ∈ ball β₀ δ, Measurable (F β')) (hd : ∀ ω, DifferentiableAt ℝ (fun b => F b ω) β₀) :
    Measurable fun ω => deriv (fun b => F b ω) β₀ := by
  set u : ℕ → ℝ := fun n => β₀ + δ / 2 * (1 / ((n : ℝ) + 1))
  have hu : Tendsto u atTop (𝓝[≠] β₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
      simpa [u] using (tendsto_const_nhds (x := β₀)).add this
    · simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]; positivity
  have hun : ∀ n, u n ∈ ball β₀ δ := fun n => by
    rw [mem_ball, Real.dist_eq]
    simp only [u, add_sub_cancel_left]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  refine measurable_of_tendsto_metrizable (f := fun n ω => slope (fun b => F b ω) β₀ (u n)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ((hd ω).hasDerivAt.tendsto_slope).comp hu)
  simp only [slope_def_field]
  exact ((hFm _ (hun n)).sub (hFm _ (mem_ball_self hδ))).div_const _

/-- **`∂_β B^h_j = B^h(∂_β b_j)`** under Assumption 4, at `β₀ ∈ 𝓑` with `d < 2β₀` (`γ ≥ 0`, `b_j(·; β₀)` integrable). -/
theorem AssD.dBh_eq {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {lo hi β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ioo lo hi)
    (hd2 : (d : ℝ) < 2 * β₀) (j : Fin (J + 1)) (hint : Integrable (bβ β₀ j)) (D : GridDesign d J) (N : ℕ)
    (m : Fin d → ℤ) :
    dBh D bβ N β₀ j m = gridB (fun ω => deriv (fun β'' => bβ β'' j ω) β₀) D.χ (D.h N) (D.t N) (freqPt D.L m) := by
  obtain ⟨hlo, hhi⟩ := hβ₀
  set ε := min (min (β₀ - lo) (hi - β₀) / 2) ((2 * β₀ - d) / 8)
  have hε : 0 < ε := lt_min (by have := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi); positivity) (by linarith)
  have hε1 : ε ≤ min (β₀ - lo) (hi - β₀) / 2 := min_le_left _ _
  have hε2 : ε ≤ (2 * β₀ - d) / 8 := min_le_right _ _
  have hm1 := min_le_left (β₀ - lo) (hi - β₀)
  have hm2 := min_le_right (β₀ - lo) (hi - β₀)
  set K := closedBall β₀ ε
  have hKsub : K ⊆ Set.Ioo lo hi := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hballK : ball β₀ ε ⊆ K := ball_subset_closedBall
  have hballI : ball β₀ ε ⊆ Set.Ioo lo hi := hballK.trans hKsub
  obtain ⟨C₁, hC₁⟩ := A.deriv_bdd K hKsub (isCompact_closedBall _ _)
  obtain ⟨C₂, hC₂⟩ := A.deriv_symbol K hKsub (isCompact_closedBall _ _)
  have hC₁0 : 0 ≤ C₁ := by
    have := hC₁ β₀ (mem_closedBall_self hε.le) 1 (by norm_num) j 0; exact (abs_nonneg _).trans this
  set C₂' := max C₂ 0
  set t₀ := 2 * (β₀ - ε)
  set η := (2 * β₀ - d) / 4
  have hη : 0 < η := by simp only [η]; linarith
  have hdt : (d : ℝ) < t₀ - η := by simp only [t₀, η]; linarith
  have ht₀ : 0 < t₀ - η := lt_of_le_of_lt (Nat.cast_nonneg d) hdt
  set F : ℝ → Freq d → ℝ := fun b ω => bβ b j ω
  set F' : ℝ → Freq d → ℝ := fun b ω => deriv (fun β'' => bβ β'' j ω) b
  set bound : Freq d → ℝ := fun ω => (C₁ + C₂' * (1 + 1 / η)) * (2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η))
  have hbi : Integrable bound := (integrable_bracket hdt).const_mul _
  have hdiff : ∀ ω, ∀ β' ∈ Set.Ioo lo hi, HasDerivAt (fun b => F b ω) (F' β' ω) β' := by
    intro ω β' hβ'
    have h1 := (A.smooth_beta j ω).differentiableOn (by norm_num) β' hβ'
    exact (h1.differentiableAt (isOpen_Ioo.mem_nhds hβ')).hasDerivAt
  have hb : ∀ ω, ∀ β' ∈ ball β₀ ε, |F' β' ω| ≤ bound ω := by
    intro ω β' hβ'
    have hβ'K := hballK hβ'
    have hβ'lo : β₀ - ε ≤ β' := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hβ'; linarith [hβ'.1]
    have h2t : 0 ≤ (2:ℝ) ^ t₀ := by positivity
    have hbr0 : 0 ≤ (1 + ‖ω‖) ^ (-(t₀ - η)) := by positivity
    have hcoef : 0 ≤ C₂' * (1 + 1 / η) := by positivity
    by_cases hω : 1 ≤ ‖ω‖
    · have h := hC₂ β' hβ'K 1 (by norm_num) 0 (by norm_num) j ω hω
      rw [norm_iteratedFDeriv_zero, iteratedDeriv_one, Real.norm_eq_abs] at h
      simp only [Nat.cast_zero, sub_zero, pow_one] at h
      have hlog : 1 + Real.log ‖ω‖ ≤ (1 + 1 / η) * ‖ω‖ ^ η := by
        have h1 := Real.log_le_rpow_div (norm_nonneg ω) hη
        have h2 : 1 ≤ ‖ω‖ ^ η := Real.one_le_rpow hω hη.le
        have : Real.log ‖ω‖ ≤ 1 / η * ‖ω‖ ^ η := by rw [div_mul_eq_mul_div, one_mul]; exact h1
        nlinarith
      have hpow : ‖ω‖ ^ (-(2 * β' + γ j)) ≤ ‖ω‖ ^ (-t₀) :=
        Real.rpow_le_rpow_of_exponent_le hω (by simp only [t₀]; linarith [hγ j])
      have hmul : ‖ω‖ ^ (-t₀) * ‖ω‖ ^ η = ‖ω‖ ^ (-(t₀ - η)) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hbr : ‖ω‖ ^ (-(t₀ - η)) ≤ (2:ℝ) ^ (t₀ - η) * (1 + ‖ω‖) ^ (-(t₀ - η)) :=
        GridModelPaper.rpow_le_two_rpow_bracket hω ht₀.le
      have h2le : (2:ℝ) ^ (t₀ - η) ≤ (2:ℝ) ^ t₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlog0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω; linarith
      calc |F' β' ω| ≤ C₂ * ‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖) := h
        _ ≤ C₂' * ‖ω‖ ^ (-t₀) * ((1 + 1 / η) * ‖ω‖ ^ η) := by
            have : C₂ * (‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖)) ≤
                C₂' * (‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖)) :=
              mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (mul_nonneg (Real.rpow_nonneg (norm_nonneg ω) _) hlog0)
            calc C₂ * ‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖)
                = C₂ * (‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖)) := by ring
              _ ≤ C₂' * (‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖)) := this
              _ ≤ C₂' * (‖ω‖ ^ (-t₀) * ((1 + 1 / η) * ‖ω‖ ^ η)) := by gcongr
              _ = _ := by ring
        _ = C₂' * (1 + 1 / η) * ‖ω‖ ^ (-(t₀ - η)) := by rw [← hmul]; ring
        _ ≤ C₂' * (1 + 1 / η) * ((2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η))) :=
            mul_le_mul_of_nonneg_left (hbr.trans (mul_le_mul_of_nonneg_right h2le hbr0)) hcoef
        _ ≤ bound ω := by simp only [bound]; nlinarith [mul_nonneg h2t hbr0]
    · push Not at hω
      have h := hC₁ β' hβ'K 1 (by norm_num) j ω
      rw [iteratedDeriv_one] at h
      have hbig : 1 ≤ (2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η)) := by
        have h1 : (2:ℝ) ^ (-(t₀ - η)) ≤ (1 + ‖ω‖) ^ (-(t₀ - η)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        have h2 : 1 ≤ (2:ℝ) ^ t₀ * (2:ℝ) ^ (-(t₀ - η)) := by
          rw [← Real.rpow_add (by norm_num)]; exact Real.one_le_rpow (by norm_num) (by linarith)
        nlinarith
      calc |F' β' ω| ≤ C₁ := h
        _ ≤ C₁ * ((2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η))) := le_mul_of_one_le_right hC₁0 hbig
        _ ≤ bound ω := by simp only [bound]; nlinarith [mul_nonneg h2t hbr0]
  have hHD := hasDerivAt_gridB (F := F) (F' := F') hε hbi
    (fun β' hβ' => ((A.assC β' (hballI hβ')).meas j).aestronglyMeasurable) hint
    (measurable_deriv_param hε (fun β' hβ' => (A.assC β' (hballI hβ')).meas j)
      (fun ω => (hdiff ω β₀ ⟨hlo, hhi⟩).differentiableAt)).aestronglyMeasurable hb
    (fun ω β' hβ' => hdiff ω β' (hballI hβ')) D.χ (D.h N) (D.t N) (freqPt D.L m)
  exact hHD.deriv

end Microergodic.C5b
