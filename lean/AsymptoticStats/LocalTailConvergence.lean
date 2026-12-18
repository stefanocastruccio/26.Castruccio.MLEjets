import Mathlib

/-!
# Convergence of integrals from local convergence and uniform tails

Interchange of limits used in Step 4 of `prop:secondlimit` (MLE-jets supplement, `supp/part2.tex`): if nonnegative
integrands `b_h` are uniformly bounded, converge pointwise to `b`, and their mass outside an exhausting sequence of
finite-measure sets `Q_n` is small uniformly in `h` for large `n` (`lim_n limsup_h ∫_{Q_nᶜ} b_h = 0`), then `b` is
integrable and `∫ b_h → ∫ b`.

* `tendsto_integral_of_local_tail`: the general statement, for any filter `l` that is countably generated.
-/

noncomputable section
set_option autoImplicit false

namespace AsymptoticStats.LocalTail

open MeasureTheory Set Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Local convergence plus uniform tails.** `b_h ≥ 0`, `b_h ≤ C`, `b_h → b` pointwise, `Q_n` increasing,
measurable, of finite measure, exhausting `α`, and `lim_n limsup_h ∫_{Q_nᶜ} b_h = 0`. Then `b` is integrable and
`∫ b_h → ∫ b`. -/
theorem tendsto_integral_of_local_tail {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {b : ι → α → ℝ} {bD : α → ℝ} {Q : ℕ → Set α} {C : ℝ}
    (hQm : ∀ n, MeasurableSet (Q n)) (hQmono : Monotone Q) (hQfin : ∀ n, μ (Q n) < ⊤)
    (hQU : (⋃ n, Q n) = univ)
    (hmeas : ∀ h, AEStronglyMeasurable (b h) μ) (hint : ∀ h, Integrable (b h) μ)
    (hnn : ∀ h x, 0 ≤ b h x) (hbdd : ∀ h x, b h x ≤ C)
    (hlim : ∀ x, Tendsto (fun h => b h x) l (𝓝 (bD x)))
    (htail : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ᶠ h in l, ∫ x in (Q n)ᶜ, b h x ∂μ ≤ ε) :
    Integrable bD μ ∧ Tendsto (fun h => ∫ x, b h x ∂μ) l (𝓝 (∫ x, bD x ∂μ)) := by
  have hDm : AEStronglyMeasurable bD μ :=
    aestronglyMeasurable_of_tendsto_ae l hmeas (Eventually.of_forall hlim)
  have hDnn : ∀ x, 0 ≤ bD x := fun x => ge_of_tendsto (hlim x) (Eventually.of_forall fun h => hnn h x)
  have hDle : ∀ x, bD x ≤ C := fun x => le_of_tendsto (hlim x) (Eventually.of_forall fun h => hbdd h x)
  -- local integrability and convergence on each `Q n`
  have hlocD : ∀ n, IntegrableOn bD (Q n) μ := by
    intro n
    have : IsFiniteMeasure (μ.restrict (Q n)) := ⟨by rw [Measure.restrict_apply_univ]; exact hQfin n⟩
    refine (integrable_const C).mono' hDm.restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn x)]; exact hDle x
  have hloc : ∀ n, Tendsto (fun h => ∫ x in Q n, b h x ∂μ) l (𝓝 (∫ x in Q n, bD x ∂μ)) := by
    intro n
    have : IsFiniteMeasure (μ.restrict (Q n)) := ⟨by rw [Measure.restrict_apply_univ]; exact hQfin n⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun h => (hmeas h).restrict) (Eventually.of_forall fun h =>
        Eventually.of_forall fun x => ?_) (integrable_const C) (Eventually.of_forall hlim)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn h x)]; exact hbdd h x
  -- split `∫ b_h = ∫_{Q n} b_h + ∫_{Q nᶜ} b_h`
  have hsplit : ∀ h n, ∫ x, b h x ∂μ = ∫ x in Q n, b h x ∂μ + ∫ x in (Q n)ᶜ, b h x ∂μ :=
    fun h n => (integral_add_compl (hQm n) (hint h)).symm
  -- uniform bound on the local integrals of `bD`
  obtain ⟨N1, hN1⟩ := htail 1 one_pos
  set K := ∫ x in Q N1, bD x ∂μ + 1
  have hlocle : ∀ n, ∫ x in Q n, bD x ∂μ ≤ K := by
    intro n
    have hev : ∀ᶠ h in l, ∫ x in Q n, b h x ∂μ ≤ ∫ x in Q N1, b h x ∂μ + 1 := by
      filter_upwards [hN1 N1 le_rfl] with h hh
      have h1 : ∫ x in Q n, b h x ∂μ ≤ ∫ x, b h x ∂μ :=
        setIntegral_le_integral (hint h) (Eventually.of_forall fun x => hnn h x)
      rw [hsplit h N1] at h1; linarith
    exact le_of_tendsto_of_tendsto (hloc n) ((hloc N1).add_const 1) hev
  -- integrability of `bD` by monotone convergence of the lower integrals
  have hDint : Integrable bD μ := by
    refine ⟨hDm, ?_⟩
    have hlin : ∀ n, ∫⁻ x in Q n, ‖bD x‖ₑ ∂μ ≤ ENNReal.ofReal K := by
      intro n
      have h1 : ∫⁻ x in Q n, ‖bD x‖ₑ ∂μ = ENNReal.ofReal (∫ x in Q n, bD x ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hlocD n) (Eventually.of_forall fun x => hDnn x)]
        refine lintegral_congr fun x => ?_
        rw [Real.eNorm_eq_ofReal (hDnn x)]
      rw [h1]; exact ENNReal.ofReal_le_ofReal (hlocle n)
    have hU : ∫⁻ x, ‖bD x‖ₑ ∂μ = ⨆ n, ∫⁻ x in Q n, ‖bD x‖ₑ ∂μ := by
      rw [← setLIntegral_univ, ← hQU]
      exact setLIntegral_iUnion_of_directed _ hQmono.directed_le
    rw [HasFiniteIntegral, hU]
    exact lt_of_le_of_lt (iSup_le hlin) ENNReal.ofReal_lt_top
  refine ⟨hDint, ?_⟩
  have hmono : Tendsto (fun n => ∫ x in Q n, bD x ∂μ) atTop (𝓝 (∫ x, bD x ∂μ)) := by
    have := tendsto_setIntegral_of_monotone (μ := μ) (f := bD) hQm hQmono (by rw [hQU]; exact hDint.integrableOn)
    rwa [hQU, setIntegral_univ] at this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N2, hN2⟩ := htail (ε / 3) (by positivity)
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.1 hmono) (ε / 3) (by positivity)
  set n := max N2 N3
  filter_upwards [hN2 n (le_max_left _ _), (Metric.tendsto_nhds.1 (hloc n)) (ε / 3) (by positivity)]
    with h htl hcl
  have h3 := hN3 n (le_max_right _ _)
  have htnn : 0 ≤ ∫ x in (Q n)ᶜ, b h x ∂μ := setIntegral_nonneg_of_ae_restrict
    (Eventually.of_forall fun x => hnn h x)
  rw [Real.dist_eq] at hcl h3 ⊢
  rw [hsplit h n]
  have := abs_sub_lt_iff.1 hcl; have := abs_sub_lt_iff.1 h3
  rw [abs_sub_lt_iff]; constructor <;> linarith

end AsymptoticStats.LocalTail
