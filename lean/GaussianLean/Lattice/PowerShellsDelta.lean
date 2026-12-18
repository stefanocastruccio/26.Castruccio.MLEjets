import GaussianLean.Lattice.PowerShells

/-!
# Power weights on closed annuli: the `E_lat` orders of `lem:tv-sum` for power envelopes

For an additive Haar measure `μ` on a space of dimension `d` and `w_s(ω) = (1+|ω|)^{-s}`:

* `integral_wpow_half_crit_bdd`: `∫_{1/2≤|ω|≤T} w_{d+δ} ≤ C_δ := d|B₁|4^δ/δ` for every `T` (`δ > 0`);
* `tendsto_integral_wpow_half_ratio`: `∫_{1/2≤|ω|≤2K} w_{2γ+δ} / ∫_{1≤|ω|≤K} w_{2γ} → 0` as `K → ∞`, for
  `0 ≤ 2γ < d`, `δ > 0` (split at a fixed radius `T`; the inner part is fixed and `∫_{1≤|ω|≤K}w_{2γ} → ∞`, the outer
  part is at most `(1+T)^{-δ}` times `∫_{1/2≤|ω|≤2K} w_{2γ} ≤ D ∫_{1≤|ω|≤K} w_{2γ}`).

With `δ = 1` these are the two orders used for the term `∫ o·m` of `E_lat` in the proof of `gd-thm:lower`:
`∫_{|ω|≥ρ/2} w_{d/2}²w_1 ≤ C` and `∫_{1≤|ω|≤2K} w_{γ_a}²w_1 = o(b_a(K)²)` for `γ_a < d/2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Critical order**: `∫_{1/2≤|ω|≤T} w_{d+δ} ≤ d|B₁|(1/4)^{-δ}/δ` for every `T`, `δ > 0`. -/
theorem integral_wpow_half_crit_bdd [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∫ x in closedAnnulus (1 / 2) T, (1 + ‖x‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂μ ≤
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) * ((1 / 4 : ℝ) ^ (-δ) / δ) := by
  set d := Module.finrank ℝ E
  have ht := lintegral_tail_rpow_le μ (s := (d : ℝ) + δ) (N := 1 / 4) (by linarith) (by norm_num)
  have hsub : (closedAnnulus (1 / 2) T : Set E) ⊆ {x : E | 1 / 4 < ‖x‖} := fun x hx => by
    show 1 / 4 < ‖x‖; linarith [hx.1]
  have hi := integrableOn_wpow_closedAnnulus μ ((d : ℝ) + δ) (1 / 2) T
  have e : ((1 / 4 : ℝ) ^ ((d : ℝ) - (d + δ)) / (d + δ - d)) = (1 / 4 : ℝ) ^ (-δ) / δ := by
    rw [show (d : ℝ) - (d + δ) = -δ by ring, show (d : ℝ) + δ - d = δ by ring]
  rw [e] at ht
  have hV : 0 ≤ μ.real (ball (0 : E) 1) := measureReal_nonneg
  have hle : ENNReal.ofReal (∫ x in closedAnnulus (1 / 2) T, (1 + ‖x‖) ^ (-((d : ℝ) + δ)) ∂μ) ≤
      ENNReal.ofReal (d * μ.real (ball (0 : E) 1) * ((1 / 4 : ℝ) ^ (-δ) / δ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => wpow_nonneg _ x)]
    exact (lintegral_mono_set hsub).trans ht
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

/-- **Subcritical order**: for `0 ≤ γ`, `2γ < d`, `δ > 0`,
`∫_{1/2≤|ω|≤2K} w_{2γ+δ} / ∫_{1≤|ω|≤K} w_{2γ} → 0` as `K → ∞`. -/
theorem tendsto_integral_wpow_half_ratio [Nontrivial E] {γ δ : ℝ} (hγ : 0 ≤ γ)
    (hγd : 2 * γ < Module.finrank ℝ E) (hδ : 0 < δ) :
    Tendsto (fun K : ℝ => (∫ x in closedAnnulus (1 / 2) (2 * K), (1 + ‖x‖) ^ (-(2 * γ + δ)) ∂μ) /
      ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) atTop (𝓝 0) := by
  set d := Module.finrank ℝ E
  set b : ℝ → ℝ := fun K => ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ
  set θ : ℝ → ℝ := fun T => ∫ x in closedAnnulus (1 / 2) T, (1 + ‖x‖) ^ (-(2 * γ + δ)) ∂μ
  have hb := integral_wpow_tendsto_atTop μ hγ hγd
  have hθ0 : ∀ K, 0 ≤ θ K := fun K => setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => wpow_nonneg _ x
  set D : ℝ := 2 ^ (2 * γ) + 1 + 2 ^ d
  have hD : 0 < D := by positivity
  have hsplit : ∀ T : ℝ, 1 ≤ T → ∀ K : ℝ, 2 ≤ K → T ≤ 2 * K →
      θ (2 * K) ≤ θ T + (1 + T) ^ (-δ) * (D * b K) := by
    intro T hT K hK hTK
    have h1 := setIntegral_closedAnnulus_split_le μ (wpow_nonneg (2 * γ + δ))
      (integrableOn_wpow_closedAnnulus μ _ (1 / 2) (2 * K)) (by linarith : (1 / 2 : ℝ) ≤ T) hTK
    have h2 : ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ + δ)) ∂μ ≤
        (1 + T) ^ (-δ) * ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_wpow_closedAnnulus μ _ _ _)
        ((integrableOn_wpow_closedAnnulus μ _ _ _).const_mul _) (closedAnnulus_measurableSet _ _) fun x hx => ?_
      have hxT : T ≤ ‖x‖ := hx.1
      rw [show -(2 * γ + δ) = -δ + -(2 * γ) by ring, Real.rpow_add (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (by linarith)) (wpow_nonneg _ x)
    have h3 : ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤ D * b K := by
      have hA : ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤
          ∫ x in closedAnnulus (1 / 2) (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ :=
        setIntegral_mono_set (integrableOn_wpow_closedAnnulus μ _ _ _) (Eventually.of_forall fun x => wpow_nonneg _ x)
          (Eventually.of_forall fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      exact hA.trans (integral_wpow_enlarge_le μ (by positivity) hK)
    have hT2 : 0 ≤ (1 + T) ^ (-δ) := by positivity
    show θ (2 * K) ≤ θ T + (1 + T) ^ (-δ) * (D * b K)
    nlinarith [mul_le_mul_of_nonneg_left h3 hT2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT1, hTε⟩ : ∃ T : ℝ, 1 ≤ T ∧ (1 + T) ^ (-δ) * D < ε / 2 := by
    have ht : Tendsto (fun T : ℝ => (1 + T) ^ (-δ) * D) atTop (𝓝 (0 * D)) :=
      ((tendsto_rpow_neg_atTop hδ).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).mul_const D
    rw [zero_mul] at ht
    obtain ⟨T, hT⟩ := ((ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨T, hT.2, hT.1⟩
  obtain ⟨K₀, hK₀⟩ := (eventually_atTop.1 ((hb.eventually_gt_atTop (2 * θ T / ε + 1))))
  refine ⟨max K₀ (max 2 T), fun K hK => ?_⟩
  have hKK₀ : K₀ ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKT : T ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hbK := hK₀ K hKK₀
  have hθT0 := hθ0 T
  have hbpos : 0 < b K := by
    have : 0 ≤ 2 * θ T / ε := by positivity
    linarith
  have hs := hsplit T hT1 K hK2 (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hθ0 (2 * K)) hbpos.le), div_lt_iff₀ hbpos]
  have hθTb : θ T < ε / 2 * b K := by
    have h1 : 2 * θ T / ε < b K := by linarith
    rw [div_lt_iff₀ hε] at h1
    nlinarith
  have : (1 + T) ^ (-δ) * (D * b K) < ε / 2 * b K := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hTε hbpos
  show θ (2 * K) < ε * b K
  linarith

end GaussianLean
