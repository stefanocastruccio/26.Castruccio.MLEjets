import MLEJets.GaussianF

/-!
# Bernstein–von Mises with a far region: the posterior mean (, for `thm:far-U`(d))

`bvmLikTV_far_of_parts` (`GaussianF.lean`) gives the total-variation statement for the posterior on `Uₙ` from the hypotheses on a
near region and `P(sup_{far}Lₙ ≥ -tₙ) → 0`. If `‖u‖ ≤ e^{lrₙ}` on `Uₙ` and `tₙ - lrₙ + log det Δₙ → ∞`, the first moment of the
posterior over the far region is negligible too, and the posterior mean is `Γₙ⁻¹Zₙ + o_P(1)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set GaussianLean.Skeleton.LK
open scoped ENNReal

namespace MLEJets.Bridge

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [MeasurableSpace N]
  {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {H₁ : Set N} {πH : Measure N}
  {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)}
  {p : ℕ → (Fin q → ℝ) → ℝ}

/-- First-moment tails over a near and a far region. -/
theorem postTail1_far_58c (hpr : BvMPrior U H₁ p πH)
    (hint1 : ∀ n ω, Integrable fun u => ‖u‖ * margPost L p πH n u ω) {Unear : ℕ → Set (Fin q → ℝ)}
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ Unear n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {t logdet lr : ℕ → ℝ} (hr : ∀ᶠ n in atTop, ∀ u ∈ U n, ‖u‖ ≤ Real.exp (lr n))
    (hfar : Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ L n u η ω}) atTop (𝓝 0))
    (ht : Tendsto (fun n => t n - lr n + logdet n) atTop atTop)
    (hvol : ∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) :
    AsymptoticStats.PostTail P (fun n u ω => ‖u‖ * (AsymptoticStats.margRatio L πH n u ω * p n u)) := by
  obtain ⟨⟨p₀, B, hPL, hpB⟩, hsupp, hpint, hprob, hH⟩ := hpr
  set w := fun n u ω => ‖u‖ * (AsymptoticStats.margRatio L πH n u ω * p n u)
  have hw0 : ∀ n u ω, 0 ≤ w n u ω := fun n u ω =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (AsymptoticStats.margRatio_nonneg L πH n u ω) (hpB n u).1)
  have hwi : ∀ n ω, Integrable fun u => w n u ω := integrable_norm_margRatio_mul hint1
  have hnear := AsymptoticStats.postTail_of_quadBound hUnm hwi (quadTailBound_margRatio hH hpB hd2 hnuis).norm_mul
  have hY := bddP_inv_baseMass hH hnuis (P := P)
  obtain ⟨C, hC⟩ := hvol
  have hV0 : ∀ n, 0 ≤ ∫ u in (Unear n)ᶜ, p n u := fun n => setIntegral_nonneg (hUnm n).compl fun u _ => (hpB n u).1
  have hVle : ∀ᶠ n in atTop, ∫ u in (Unear n)ᶜ, p n u ≤ |B| * |C| * Real.exp (-logdet n) := by
    filter_upwards [hC] with n hn
    have hfin : volume (U n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
    have hind : Integrable ((U n).indicator fun _ => |B|) := (integrable_indicator_iff (hUm n)).2 (integrableOn_const hfin)
    calc ∫ u in (Unear n)ᶜ, p n u ≤ ∫ u, p n u :=
          setIntegral_le_integral (hpint n) (Eventually.of_forall fun u => (hpB n u).1)
      _ ≤ ∫ u, (U n).indicator (fun _ => |B|) u := by
          refine integral_mono (hpint n) hind fun u => ?_
          by_cases hu : u ∈ U n
          · rw [Set.indicator_of_mem hu]; exact (hpB n u).2.trans (le_abs_self B)
          · rw [Set.indicator_of_notMem hu, hsupp n u hu]
      _ = (volume (U n)).toReal * |B| := by
          rw [integral_indicator_const _ (hUm n), smul_eq_mul, Measure.real]
      _ ≤ (|C| * Real.exp (-logdet n)) * |B| := by
          refine mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity)
            (hn.trans (ENNReal.ofReal_le_ofReal ?_))) (abs_nonneg B)
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ = |B| * |C| * Real.exp (-logdet n) := by ring
  have hrate := AsymptoticStats.tendsto_exp_neg_mul_of_le hV0 hVle ht
  have hfarmass := AsymptoticStats.farMass_tendsto (F := fun n => (Unear n)ᶜ) (w := w) (p := p) (t := fun n => t n - lr n)
    (Y := fun n ω => (baseMass L πH n ω)⁻¹) (fun n => (hUnm n).compl) (fun n ω => (hwi n ω).integrableOn)
    (fun n => (hpint n).integrableOn) hY hrate (by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      obtain ⟨M, hM⟩ := hnuis _ hε2
      filter_upwards [hM, ENNReal.tendsto_nhds_zero.1 hfar _ hε2, hr] with n h1 h2 h3
      refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
        ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε)))
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨hL0, hfarω⟩ := hcon
      apply hω
      intro u hu
      have hb := baseMass_bounds hH hL0
      have hpos : 0 < baseMass L πH n ω := lt_of_lt_of_le (Real.exp_pos _) hb.1
      by_cases hU : u ∈ U n
      · have hs : ∀ η ∈ H₁, L n u η ω ≤ -t n := fun η hη => (hfarω u ⟨hU, hu⟩ η hη).le
        have hup : ∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH ≤ ENNReal.ofReal (Real.exp (-t n)) := by
          have := AsymptoticStats.lintegral_exp_le_of_le (f := fun η => L n u η ω) (g := fun _ => 0)
            (a := -t n) hH (fun η hη => by have := hs η hη; linarith)
          simpa using this
        have h1 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)
          ENNReal.ofReal_ne_top).2 hup
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
        change ‖u‖ * ((∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH).toReal / baseMass L πH n ω * p n u) ≤
          Real.exp (-(t n - lr n)) * p n u * (baseMass L πH n ω)⁻¹
        rw [div_eq_mul_inv, show -(t n - lr n) = lr n + -t n by ring, Real.exp_add]
        have hq := (hpB n u).1
        have hbi := (inv_pos.2 hpos).le
        calc _ = (‖u‖ * (∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH).toReal) * (p n u * (baseMass L πH n ω)⁻¹) := by ring
          _ ≤ (Real.exp (lr n) * Real.exp (-t n)) * (p n u * (baseMass L πH n ω)⁻¹) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (h3 u hU) h1 ENNReal.toReal_nonneg (Real.exp_pos _).le) (by positivity)
          _ = _ := by ring
      · show w n u ω ≤ _
        simp only [w, hsupp n u hU, mul_zero, zero_mul, le_refl])
  exact AsymptoticStats.postTail_of_near_far hUnm hw0 hwi hnear hfarmass

/-- **Total variation and posterior mean on `Uₙ`** from the hypotheses on `Uₙ^near` and the far bound. -/
theorem bvmLik_far_58c {Unear : ℕ → Set (Fin q → ℝ)}
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hd3 : AsymptoticStats.UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ Unear n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {t logdet lr : ℕ → ℝ} (hr : ∀ᶠ n in atTop, ∀ u ∈ U n, ‖u‖ ≤ Real.exp (lr n))
    (hfar : Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ L n u η ω}) atTop (𝓝 0))
    (ht0 : Tendsto (fun n => t n + logdet n) atTop atTop) (ht : Tendsto (fun n => t n - lr n + logdet n) atTop atTop)
    (hvol : ∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n)))
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) : BvMLik P L Z Γ U H₁ := by
  intro p πH hpr hint hint1
  have := hpr.2.2.2.1
  have h1 := postTail_margRatio_of_far hpr hint hUm hUnm hd2 hnuis hfar ht0 hvol
  have h2 := postTail1_far_58c hpr hint1 hUm hUnm hd2 hnuis hr hfar ht hvol
  exact ⟨bvmTV_marg hpr hint hd3 hnuis h1 hc hsymm hΓ hZ, bvmMean_marg hpr hint hint1 hd3 hnuis h1 h2 hc hsymm hΓ hZ⟩

end MLEJets.Bridge
