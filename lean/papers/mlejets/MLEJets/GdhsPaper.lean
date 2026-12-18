import GaussianLean.Traces.DesignMeasurePower
import GaussianLean.Traces.DesignMeasureChristoffel
import GaussianLean.Traces.GramChristoffel
import GaussianLean.Traces.NoisyDesign
import GaussianLean.Lattice.RadialOrders

/-!
# `lem:gdhs`(d) for the design measure, with and without noise

On `ℝ^d` (`Freq d`), `f` with `ass:tr-density`(i) (positive, even, measurable, integrable, ratio bound), `D`
bounded, `n` distinct locations in `D`; `μ_T = k_Tf dω` (`gramDens`), `μ^ε_T = k^ε_Tf dω` (`gramDensEps`):

* `gdhs_d_paper`: without noise: `∫a dμ_T ≤ C∫_{|ω|≤n^{1/d}}a` for radial nonincreasing `a`; for `|g| ≤ Bw_γ`,
  `∫|g|dμ_T ≤ CBn^{1-γ/d}` (`0 ≤ γ < d`), `∫g²dμ_T ≤ CB²(1 + log n/d)` (`γ = d/2`, the order
  `∫_{|ω|<R}w_{d/2}² ≤ K(1+log R)` now proved: `lintegral_ball_inv_dim_le`), `∫g²dμ_T ≤ CB²` (`γ > d/2`);
* `gdhs_b_noise_paper`: (b) with noise (`k^ε_Tf ≤ k_Tf ≤ C₀`);
* `gdhs_d_noise_paper`: with noise of variance `σ² > 0` and `f ≤ C_f(1+|ω|)^{-2β}` (`2β > d` for the second claim):
  `k^ε_Tf ≤ C min{1, n(1+|ω|)^{-2β}}` (`eq:tr-noisyk`, from `gramDensEps_le_gramDens`, `gramDensEps_le_noise`), hence
  `∫a dμ^ε_T ≤ ∫a·C min{1, n(1+|ω|)^{-2β}}` and `∫w_γ² dμ^ε_T ≤ C_γ∫_{|ω|≤N_n}w_γ²` for `γ ≥ 0`, `n = N_n^{2β}`
  (orders `lintegral_tail_rpow_le`, `rpow_le_lintegral_ball`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Gdhs

open MeasureTheory Set Module Metric GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real Classical

variable {d : ℕ} [Nontrivial (Freq d)]

/-- The design density is bounded by `C₀` and has mass `n` (from `gd-lem:christ`, `gramDens_le_christDens`). -/
lemma gramDens_facts {D : Set (Freq d)} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {f : Freq d → ℝ} (hpos : ∀ x, 0 < f x)
    (hfe : ∀ ω, f (-ω) = f ω) (hfm : Measurable f) (hfi : Integrable f)
    (hbd : ∀ (T : Finset (Freq d)), (∀ t ∈ T, t ∈ D) → ∀ ω, christDens f T ω ≤ ENNReal.ofReal C₀)
    {n : ℕ} (x : Fin n → Freq d) (hx : Function.Injective x) (hxD : ∀ j, x j ∈ D) :
    Measurable (fun ω => ENNReal.ofReal (gramDens volume x f ω)) ∧
      (∀ ω, ENNReal.ofReal (gramDens volume x f ω) ≤ ENNReal.ofReal C₀) ∧
      ∫⁻ ω, ENNReal.ofReal (gramDens volume x f ω) = n ∧ ∀ ω, gramDens volume x f ω ≤ C₀ := by
  have hT : ∀ t ∈ Finset.univ.image x, t ∈ D := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD j
  have hle : ∀ ω, ENNReal.ofReal (gramDens volume x f ω) ≤ ENNReal.ofReal C₀ := fun ω =>
    (gramDens_le_christDens hx hfi hpos hfe ω).trans (hbd _ hT ω)
  refine ⟨ENNReal.measurable_ofReal.comp (measurable_gramDens x hfm), hle,
    lintegral_gramDens x (fun ω => (hpos ω).le) hfm hfi (specCov_det_isUnit hx hfi hpos),
    fun ω => (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hle ω)⟩

/-- **`lem:gdhs`(d), without noise**, for the design density. -/
theorem gdhs_d_paper {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (f : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)) →
      ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → 1 ≤ n →
      (∀ φ : ℝ → ℝ≥0∞, Antitone φ →
        ∫⁻ ω, φ ‖ω‖ ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) ≤
          max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ *
            ∫⁻ ω in ball (0 : Freq d) ((n : ℝ) ^ ((finrank ℝ (Freq d) : ℝ)⁻¹)), φ ‖ω‖) ∧
      (∀ {γ B : ℝ} (g : Freq d → ℝ), 0 ≤ γ → γ < finrank ℝ (Freq d) → 0 ≤ B →
        (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
        ∫⁻ ω, ENNReal.ofReal |g ω| ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) ≤
          max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ *
            ENNReal.ofReal (B * ((n : ℝ) ^ (1 - γ / finrank ℝ (Freq d)) * Taper.ballRpowConst (Freq d) (-γ)))) ∧
      (∀ {B : ℝ} (g : Freq d → ℝ), (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-((finrank ℝ (Freq d) : ℝ) / 2))) →
        ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) ≤
          max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ *
            ENNReal.ofReal (B ^ 2 * (max (volume.real (ball (0 : Freq d) 1))
              (finrank ℝ (Freq d) * volume.real (ball (0 : Freq d) 1)) *
                (1 + Real.log n / finrank ℝ (Freq d))))) ∧
      (∀ {γ B : ℝ} (g : Freq d → ℝ), (finrank ℝ (Freq d) : ℝ) < 2 * γ → (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
        ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) ≤
          ENNReal.ofReal C₀ * ENNReal.ofReal (B ^ 2 * ∫ ω : Freq d, (1 + ‖ω‖) ^ (-(2 * γ)))) := by
  obtain ⟨C₀, hC₀, hbd⟩ := christDens_le hD CF M hCF
  refine ⟨C₀, hC₀, fun f hpos hfe hfm hfi hr n x hx hxD hn => ?_⟩
  obtain ⟨hDm, hDC, hmass, -⟩ := gramDens_facts hC₀ hpos hfe hfm hfi (hbd f hpos hfm hr) x hx hxD
  have hmass' : ∫⁻ ω, ENNReal.ofReal (gramDens volume x f ω) ≤ ENNReal.ofReal n := by
    rw [hmass, ENNReal.ofReal_natCast]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun φ hφ => gdhs_d_ball volume _ hDm hφ _ ENNReal.ofReal_ne_top hn0 hDC hmass',
    fun g hγ hγd hB hg => gdhs_d_abs_power _ hDm _ ENNReal.ofReal_ne_top hn0 hDC hmass' hγ hγd hB g hg,
    fun g hg => ?_, fun g hγd hg => gdhs_d_sq_gt _ hDm _ hDC hγd g hg⟩
  exact gdhs_d_sq_log _ hDm _ ENNReal.ofReal_ne_top (by exact_mod_cast hn) hDC hmass' g hg
    (fun R hR => lintegral_ball_inv_dim_le volume hR)

/-- **`eq:tr-noisyk`** in the form used by `lem:gdhs`(d): `k^ε_Tf ≤ max(C₀, C_f/σ²) min{1, n(1+|ω|)^{-2β}}`. -/
lemma gramDensEps_le_min {C₀ Cf σ2 β : ℝ} (hC₀ : 0 ≤ C₀) (hCf : 0 ≤ Cf) (hσ : 0 < σ2) {f : Freq d → ℝ}
    (hpos : ∀ x, 0 < f x) (hfi : Integrable f) (hfu : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    {n : ℕ} (x : Fin n → Freq d) (hS : (specCov volume x f).PosDef) (hkC : ∀ ω, gramDens volume x f ω ≤ C₀)
    (ω : Freq d) :
    gramDensEps volume x f σ2 ω ≤ max C₀ (Cf / σ2) * min 1 (n * (1 + ‖ω‖) ^ (-(2 * β))) := by
  have h1 := (gramDensEps_le_gramDens x (fun ω => (hpos ω).le) hS hσ.le ω).trans (hkC ω)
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

/-- **`lem:gdhs`(d), with noise**. -/
theorem gdhs_d_noise_paper {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF)
    {β Cf σ2 : ℝ} (hCf : 0 ≤ Cf) (hσ : 0 < σ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      (∀ a : Freq d → ℝ≥0∞, Measurable a →
        ∫⁻ ω, a ω ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
          ∫⁻ ω, ENNReal.ofReal (C * min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) * a ω) ∧
      (∀ {γ N : ℝ}, (finrank ℝ (Freq d) : ℝ) < 2 * β → 0 ≤ γ → 1 ≤ N → (n : ℝ) = N ^ (2 * β) →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)))
            ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
          ENNReal.ofReal C * (1 + ENNReal.ofReal (finrank ℝ (Freq d) * volume.real (ball (0 : Freq d) 1) /
              (2 * β + 2 * γ - finrank ℝ (Freq d))) *
            ENNReal.ofReal (2 ^ (2 * γ) / volume.real (ball (0 : Freq d) 1))) *
            ∫⁻ ω in closedBall (0 : Freq d) N, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)))) := by
  obtain ⟨C₀, hC₀, hbd⟩ := christDens_le hD CF M hCF
  refine ⟨max C₀ (Cf / σ2), le_max_of_le_left hC₀, fun f hpos hfe hfm hfi hr hfu n x hx hxD => ?_⟩
  obtain ⟨-, -, -, hkC⟩ := gramDens_facts hC₀ hpos hfe hfm hfi (hbd f hpos hfm hr) x hx hxD
  have hS := specCov_posDef hx hfi hpos
  have hDm : Measurable fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω) :=
    ENNReal.measurable_ofReal.comp (measurable_gramDensEps x hfm σ2)
  have hDε : ∀ ω, ENNReal.ofReal (gramDensEps volume x f σ2 ω) ≤
      ENNReal.ofReal (max C₀ (Cf / σ2) * min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) := fun ω =>
    ENNReal.ofReal_le_ofReal (gramDensEps_le_min hC₀ hCf hσ hpos hfi hfu x hS hkC ω)
  have h := gdhs_d_noise _ hDm (le_max_of_le_left hC₀) hDε
  refine ⟨h.1, fun {γ N} hβ hγ hN hnN => ?_⟩
  set d' := finrank ℝ (Freq d)
  have hN0 : 0 < N := by linarith
  have hs : (d' : ℝ) < 2 * β + 2 * γ := by linarith
  refine h.2 hN0 hnN (by positivity) (by positivity) ?_ ?_
  · have := lintegral_tail_rpow_le volume (E := Freq d) hs hN0
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [show (d' : ℝ) - (2 * β + 2 * γ) = d' - 2 * β - 2 * γ by ring]; ring
  · exact rpow_le_lintegral_ball volume (E := Freq d) hγ hN

/-- **`lem:gdhs`(b) with noise**: under `ass:tr-density`(i) the noisy design density is at most `C₀` too
(`k^ε_Tf ≤ k_Tf ≤ C₀`), so `∫_{|ω|≤A}G dμ^ε ≤ C₀|B_A| sup G` and `∫_{|ω|>A}G dμ^ε ≤ C₀∫_{|ω|>A}G`. -/
theorem gdhs_b_noise_paper {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (f : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)) →
      ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → ∀ {σ2 : ℝ}, 0 ≤ σ2 →
      ∀ (G : Freq d → ℝ≥0∞), Measurable G → ∀ {A : ℝ} {Mg : ℝ≥0∞}, 0 ≤ A → (∀ ω ∈ closedBall (0 : Freq d) A, G ω ≤ Mg) →
        ∫⁻ ω in closedBall (0 : Freq d) A, G ω
            ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
          ENNReal.ofReal C₀ * (ENNReal.ofReal (A ^ finrank ℝ (Freq d)) * volume (closedBall (0 : Freq d) 1)) * Mg ∧
        ∫⁻ ω in {ω : Freq d | A < ‖ω‖}, G ω
            ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
          ENNReal.ofReal C₀ * ∫⁻ ω in {ω : Freq d | A < ‖ω‖}, G ω := by
  obtain ⟨C₀, hC₀, hbd⟩ := christDens_le hD CF M hCF
  refine ⟨C₀, hC₀, fun f hpos hfe hfm hfi hr n x hx hxD σ2 hσ G hG A Mg hA hGM => ?_⟩
  obtain ⟨-, -, -, hkC⟩ := gramDens_facts hC₀ hpos hfe hfm hfi (hbd f hpos hfm hr) x hx hxD
  have hS := specCov_posDef hx hfi hpos
  exact gdhs_b volume _ G (ENNReal.measurable_ofReal.comp (measurable_gramDensEps x hfm σ2)) hG _ Mg
    (fun ω => ENNReal.ofReal_le_ofReal ((gramDensEps_le_gramDens x (fun ω => (hpos ω).le) hS hσ ω).trans (hkC ω)))
    hA hGM

end MLEJets.Gdhs
