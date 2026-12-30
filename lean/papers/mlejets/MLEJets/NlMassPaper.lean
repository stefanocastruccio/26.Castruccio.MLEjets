import MLEJets.GdhsPaper
import GaussianLean.Traces.NoisyDesignChristoffel

/-!
# `lem:nlmass` (mass of the noisy spectral measure)

On `ℝ^d` (`Freq d`), `f₀` with `ass:tr-density`(i) (positive, even, measurable, integrable, ratio bound) and
`f₀ ≤ C_f(1+|ω|)^{-2β}`, `2β > d`, `D` bounded, noise variance `σ² > 0`, **any** `n ≥ 1` locations in `D` (repeated
locations allowed), `N_n = n^{1/(2β)}` (`nN_n^{-2β} = 1`), `μ^ε_T = k^ε_Tf₀ dω` (`gramDensEps`), `Σ₀ = Σ_f + σ²I`:

* `μ^ε_T(ℝ^d) = tr(Σ_fΣ₀⁻¹) ≤ CN_n^d`;
* `∫|s_a|dμ^ε_T ≤ C C_s K(γ_a)∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` for measurable `|s_a| ≤ C_s(1+|ω|)^{-γ_a}`, `γ_a ≥ 0`.

`C` depends only on `D`, the ratio-bound constants, `C_f`, `σ²`; `K(γ_a) = 1 + d|B₁|/(2β+γ_a-d)·2^{γ_a}/|B₁|`.
The lower bound `c(1+|ω|)^{-2β} ≤ f₀` of the paper is not needed. Repeated locations: `k^ε_T ≤ k_{T'}`
(`gramDensEps_le_christDens`, `T'` the distinct locations), then `gd-lem:christ` (`christDens_le`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlMass

open MeasureTheory Set Module Metric GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real Classical

variable {d : ℕ} [Nontrivial (Freq d)]

/-- The constant `K(γ) = 1 + d|B₁|/(2β+γ-d) · 2^γ/|B₁|` of the integral bound. -/
def nlmassK (d' : ℕ) (vB β γ : ℝ) : ℝ := 1 + d' * vB / (2 * β + γ - d') * (2 ^ γ / vB)

/-- **`eq:tr-noisyk` for any locations**: `k^ε_Tf ≤ max(C₀, C_f/σ²) min{1, n(1+|ω|)^{-2β}}`. -/
lemma gramDensEps_le_min_any {D : Set (Freq d)} {C₀ Cf σ2 β : ℝ} (hC₀ : 0 ≤ C₀) (hσ : 0 < σ2)
    {f : Freq d → ℝ} (hpos : ∀ x, 0 < f x) (hfe : ∀ ω, f (-ω) = f ω) (hfi : Integrable f)
    (hfu : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (hbd : ∀ (T : Finset (Freq d)), (∀ t ∈ T, t ∈ D) → ∀ ω, christDens f T ω ≤ ENNReal.ofReal C₀)
    {n : ℕ} (x : Fin n → Freq d) (hxD : ∀ j, x j ∈ D) (ω : Freq d) :
    gramDensEps volume x f σ2 ω ≤ max C₀ (Cf / σ2) * min 1 (n * (1 + ‖ω‖) ^ (-(2 * β))) := by
  have hT : ∀ t ∈ Finset.univ.image x, t ∈ D := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD j
  have h1 : gramDensEps volume x f σ2 ω ≤ C₀ :=
    (ENNReal.ofReal_le_ofReal_iff hC₀).1
      ((gramDensEps_le_christDens x hfi (fun ω => (hpos ω).le) hfe hσ ω).trans (hbd _ hT ω))
  have h2 := gramDensEps_le_noise x (fun ω => (hpos ω).le) hfi hσ ω
  have hw : 0 ≤ (n : ℝ) * (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
  rcases le_total 1 ((n : ℝ) * (1 + ‖ω‖) ^ (-(2 * β))) with h | h
  · rw [min_eq_left h, mul_one]; exact h1.trans (le_max_left _ _)
  · rw [min_eq_right h]
    calc gramDensEps volume x f σ2 ω ≤ n * f ω / σ2 := h2
      _ ≤ n * (Cf * (1 + ‖ω‖) ^ (-(2 * β))) / σ2 := by gcongr; exact hfu ω
      _ = Cf / σ2 * (n * (1 + ‖ω‖) ^ (-(2 * β))) := by ring
      _ ≤ max C₀ (Cf / σ2) * (n * (1 + ‖ω‖) ^ (-(2 * β))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hw

/-- **`lem:nlmass`** (any `n ≥ 1` locations in `D`, repeated ones allowed; `N_n = n^{1/(2β)}`). -/
theorem lem_nlmass_paper {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF)
    {β Cf σ2 : ℝ} (hσ : 0 < σ2) (hβ : (finrank ℝ (Freq d) : ℝ) < 2 * β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ {n : ℕ} (x : Fin n → Freq d), (∀ j, x j ∈ D) → 1 ≤ n →
      (∫⁻ ω, ENNReal.ofReal (gramDensEps volume x f σ2 ω) =
          ENNReal.ofReal (specCov volume x f * (specCov volume x f + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).trace) ∧
      (specCov volume x f * (specCov volume x f + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).trace ≤
          C * nlmassK (finrank ℝ (Freq d)) (volume.real (ball (0 : Freq d) 1)) β 0 *
            volume.real (ball (0 : Freq d) 1) * ((n : ℝ) ^ (2 * β)⁻¹) ^ finrank ℝ (Freq d) ∧
      (∀ {γa Cs : ℝ} (sa : Freq d → ℝ), Measurable sa → 0 ≤ γa → 0 ≤ Cs →
        (∀ ω, |sa ω| ≤ Cs * (1 + ‖ω‖) ^ (-γa)) →
        ∫⁻ ω, ENNReal.ofReal |sa ω|
            ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
          ENNReal.ofReal (C * Cs * nlmassK (finrank ℝ (Freq d)) (volume.real (ball (0 : Freq d) 1)) β γa) *
            ∫⁻ ω in closedBall (0 : Freq d) ((n : ℝ) ^ (2 * β)⁻¹), ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa))) := by
  set d' := finrank ℝ (Freq d)
  set vB := volume.real (ball (0 : Freq d) 1)
  have hvB : 0 < vB := ENNReal.toReal_pos (measure_ball_pos volume (0 : Freq d) one_pos).ne'
    measure_ball_lt_top.ne
  have hβ0 : 0 < β := by have : (0 : ℝ) ≤ d' := Nat.cast_nonneg _; linarith
  have hK : ∀ γ : ℝ, 0 ≤ γ → 0 ≤ nlmassK d' vB β γ := fun γ hγ => by
    unfold nlmassK
    have : 0 < 2 * β + γ - d' := by linarith
    positivity
  obtain ⟨C₀, hC₀, hbd⟩ := christDens_le hD CF M hCF
  set C := max C₀ (Cf / σ2) with hCdef
  have hC : 0 ≤ C := le_max_of_le_left hC₀
  -- the `w_γ` integral, for every `γa ≥ 0`
  have key : ∀ (f : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ {n : ℕ} (x : Fin n → Freq d), (∀ j, x j ∈ D) → 1 ≤ n → ∀ {γa : ℝ}, 0 ≤ γa →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa))
            ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
          ENNReal.ofReal (C * nlmassK d' vB β γa) *
            ∫⁻ ω in closedBall (0 : Freq d) ((n : ℝ) ^ (2 * β)⁻¹), ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa)) := by
    intro f hpos hfe hfm hfi hr hfu n x hxD hn γa hγa
    have hDm : Measurable fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω) :=
      ENNReal.measurable_ofReal.comp (measurable_gramDensEps x hfm σ2)
    have hDε : ∀ ω, ENNReal.ofReal (gramDensEps volume x f σ2 ω) ≤
        ENNReal.ofReal (C * min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) := fun ω =>
      ENNReal.ofReal_le_ofReal (gramDensEps_le_min_any hC₀ hσ hpos hfe hfi hfu (hbd f hpos hfm hr) x hxD ω)
    have h := gdhs_d_noise _ hDm hC hDε
    set N := (n : ℝ) ^ (2 * β)⁻¹ with hNdef
    have hN : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hN0 : 0 < N := by linarith
    have hnN : (n : ℝ) = N ^ (2 * β) := (Real.rpow_inv_rpow (Nat.cast_nonneg n) (by positivity)).symm
    set γ := γa / 2 with hγdef
    have h2γ : 2 * γ = γa := by rw [hγdef]; ring
    have hγ : 0 ≤ γ := by positivity
    have hs : (d' : ℝ) < 2 * β + 2 * γ := by linarith
    have hK1 : 0 ≤ (d' : ℝ) * vB / (2 * β + 2 * γ - d') := by
      have : 0 < 2 * β + 2 * γ - d' := by linarith
      positivity
    have h' := h.2 (γ := γ) hN0 hnN hK1 (by positivity : (0 : ℝ) ≤ 2 ^ (2 * γ) / vB) ?_ ?_
    · rw [h2γ] at h'
      refine h'.trans (le_of_eq ?_)
      congr 1
      have hK1a : 0 ≤ (d' : ℝ) * vB / (2 * β + γa - d') := by rw [← h2γ]; exact hK1
      rw [← ENNReal.ofReal_mul hK1a, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hK1a (by positivity)), ← ENNReal.ofReal_mul hC]
      simp only [nlmassK]
    · have := lintegral_tail_rpow_le volume (E := Freq d) hs hN0
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [show (d' : ℝ) - (2 * β + 2 * γ) = d' - 2 * β - 2 * γ by ring]; ring
    · exact rpow_le_lintegral_ball volume (E := Freq d) hγ hN
  refine ⟨C, hC,
    fun f hpos hfe hfm hfi hr hfu n x hxD hn => ?_⟩
  have hmass := lintegral_gramDensEps (μ := volume) x (fun ω => (hpos ω).le) hfi hfm hσ
  refine ⟨hmass, ?_, ?_⟩
  · -- the mass bound: `γa = 0`
    have h0 := key f hpos hfe hfm hfi hr hfu x hxD hn (γa := 0) le_rfl
    simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, lintegral_one] at h0
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass, Measure.restrict_apply_univ,
      Measure.addHaar_closedBall _ _ (by positivity)] at h0
    have hB : volume (ball (0 : Freq d) 1) = ENNReal.ofReal vB := by
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      rfl
    rw [hB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by have := hK 0 le_rfl; positivity)] at h0
    refine (ENNReal.ofReal_le_ofReal_iff (by have := hK 0 le_rfl; positivity)).1 (h0.trans (le_of_eq ?_))
    congr 1; ring
  · intro γa Cs sa hsm hγa hCs hsa
    have hw : Measurable fun ω : Freq d => ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const _)
    calc ∫⁻ ω, ENNReal.ofReal |sa ω|
          ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω))
        ≤ ∫⁻ ω, ENNReal.ofReal Cs * ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa))
          ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul hCs]; exact ENNReal.ofReal_le_ofReal (hsa ω)
      _ = ENNReal.ofReal Cs * ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa))
          ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) :=
          lintegral_const_mul _ hw
      _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal (C * nlmassK d' vB β γa) *
            ∫⁻ ω in closedBall (0 : Freq d) ((n : ℝ) ^ (2 * β)⁻¹), ENNReal.ofReal ((1 + ‖ω‖) ^ (-γa))) := by
          gcongr; exact key f hpos hfe hfm hfi hr hfu x hxD hn hγa
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCs]
          congr 2; ring

end MLEJets.NlMass
