import MLEJets.Bridge.PropNl_53x

/-!
# `prop:nlboundary` without the redundant hypothesis `0 < A`

Paper: `supp/part2.tex`, Proposition `prop:nlboundary`. The statement is that of `nlboundary_local_53x`, without `0 < A`:
`A_pos_of_nlNondeg_55e` derives `A > 0` from `ass:nlnondeg` (the lower bound `b_J(K)² ≥ c∫_{1≤|ω|≤K}(1+|ω|)^{-d}` at
`γ_J = d/2` and the logarithmic growth of that integral). Source: the scratch file `rv53x/apos.lean` of review 53x.

* **`P1ScoreLocal'.prop_nlboundary_paper_55e`**: `I_{n,JJ}`, the efficient information about `θ_J` with `σ_ε²` known, and with
  the other jet coordinates and `σ_ε²` unknown, are `|D|A|S^{d-1}|/(2(2π)^d)·log N_n{1+o(1)}`, `log N_n = log n/(2β)`,
  `s = 2β`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 MLEJets.NlMass MLEJets.Part1Lower

namespace P1ScoreLocal'

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`A > 0` is forced by `ass:nlnondeg`** (review C, minor point of B1): if the boundary score has
`|ω|^d s_J² → A` with `γ_J = d/2`, then `A > 0`, since `A ≤ 0` would give `∫_{1≤|ω|≤K'}s_J² ≤ C + (c_b/2)∫_{1≤|ω|≤K'}(1+|ω|)^{-d}`,
against the lower bound `c_b∫_{1≤|ω|≤K'}(1+|ω|)^{-d}` of `ass:nlnondeg` and the logarithmic growth of that integral. -/
theorem A_pos_of_nlNondeg_55e (hd : 1 ≤ d) (hnd : P.NlNondegAt_53x) {J : Fin q} (hγJ : 2 * P.γ J = d) {A : ℝ}
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) :
    0 < A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  by_contra hA
  push Not at hA
  obtain ⟨-, -, -, ⟨cb, hcb, hev⟩, -⟩ := hnd
  set s : E → ℝ := fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) with hs
  set w : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-(d : ℝ)) with hw
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => by positivity
  have hwc : Continuous w :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hsb : ∀ ω, s ω ^ 2 ≤ P.Cℓ ^ 2 := fun ω => by
    have h := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem J ω
    have h1 : |s ω| ≤ P.Cℓ := h.trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg J) _))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsm : Measurable fun ω => s ω ^ 2 := (P.measD P.θ0 P.θ0_mem P.η0 P.η0_mem J).pow_const 2
  set η : ℝ := cb / 2 ^ (d + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η * 2 ^ d = cb / 2 := by rw [hη, pow_succ]; field_simp
  obtain ⟨R, hR⟩ := hlim η hη0
  set R' := max R 1 with hR'
  have htail : ∀ ω : E, R' < ‖ω‖ → s ω ^ 2 ≤ cb / 2 * w ω := by
    intro ω hω
    have hω1 : 1 ≤ ‖ω‖ := (le_max_right _ _).trans hω.le
    have h := hR ω ((le_max_left _ _).trans hω.le)
    have h1 : ‖ω‖ ^ d * s ω ^ 2 ≤ η := by have := (abs_le.1 h).2; linarith
    have hpos : 0 < ‖ω‖ ^ d := by positivity
    have h1p : 0 < (1 + ‖ω‖) ^ d := by positivity
    have h3 : (1 + ‖ω‖) ^ d ≤ 2 ^ d * ‖ω‖ ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hw' : w ω = 1 / (1 + ‖ω‖) ^ d := by
      simp only [w]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    rw [hw']
    have h2 : s ω ^ 2 ≤ η / ‖ω‖ ^ d := by
      rw [le_div_iff₀ hpos]; linarith [mul_comm (‖ω‖ ^ d) (s ω ^ 2)]
    refine h2.trans ?_
    rw [div_le_iff₀ hpos, show cb / 2 * (1 / (1 + ‖ω‖) ^ d) * ‖ω‖ ^ d = cb / 2 * ‖ω‖ ^ d / (1 + ‖ω‖) ^ d by ring,
      le_div_iff₀ h1p]
    calc η * (1 + ‖ω‖) ^ d ≤ η * (2 ^ d * ‖ω‖ ^ d) := mul_le_mul_of_nonneg_left h3 hη0.le
      _ = cb / 2 * ‖ω‖ ^ d := by rw [← hη2]; ring
  set V := volume.real (closedBall (0 : E) R')
  set M := P.Cℓ ^ 2 * V
  -- the integral bound on every annulus
  have hbound : ∀ K' : ℝ, 1 ≤ K' → cb * ∫ ω in (closedAnnulus 1 K' : Set E), w ω ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), s ω ^ 2 →
      cb / 2 * ∫ ω in (closedAnnulus 1 K' : Set E), w ω ≤ M := by
    intro K' hK' hlow
    set Ann : Set E := closedAnnulus 1 K'
    have hAnnB : Ann ⊆ closedBall 0 K' := fun ω hω => mem_closedBall_zero_iff.2 hω.2
    have hAnnm : MeasurableSet Ann := by
      have : Ann = (fun ω : E => ‖ω‖) ⁻¹' Icc 1 K' := by ext ω; simp [Ann, closedAnnulus]
      rw [this]; exact measurable_norm measurableSet_Icc
    have hfin : volume Ann < ⊤ := (measure_mono hAnnB).trans_lt measure_closedBall_lt_top
    have hwi : IntegrableOn w Ann := (hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ K')).mono_set hAnnB
    have hii : IntegrableOn ((closedBall (0 : E) R').indicator (1 : E → ℝ)) Ann :=
      IntegrableOn.of_bound hfin ((measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω => by
          by_cases h : ω ∈ closedBall (0 : E) R' <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])
    have hsi : IntegrableOn (fun ω => s ω ^ 2) Ann :=
      IntegrableOn.of_bound hfin hsm.aestronglyMeasurable (P.Cℓ ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsb ω)
    have hpt : ∀ ω ∈ Ann, s ω ^ 2 ≤ cb / 2 * w ω + P.Cℓ ^ 2 * (closedBall (0 : E) R').indicator 1 ω := by
      intro ω _
      by_cases h : ‖ω‖ ≤ R'
      · have hm : ω ∈ closedBall (0 : E) R' := mem_closedBall_zero_iff.2 h
        rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
        have := hw0 ω
        nlinarith [hsb ω]
      · have hm : ω ∉ closedBall (0 : E) R' := fun hm => h (mem_closedBall_zero_iff.1 hm)
        rw [Set.indicator_of_notMem hm, mul_zero, add_zero]
        exact htail ω (not_le.1 h)
    have hup := setIntegral_mono_on hsi ((hwi.const_mul (cb / 2)).add (hii.const_mul (P.Cℓ ^ 2))) hAnnm hpt
    simp only [Pi.add_apply] at hup
    rw [integral_add (hwi.const_mul (cb / 2)) (hii.const_mul (P.Cℓ ^ 2)), integral_const_mul, integral_const_mul,
      integral_indicator_one measurableSet_closedBall, measureReal_restrict_apply measurableSet_closedBall] at hup
    have hV : volume.real (closedBall (0 : E) R' ∩ Ann) ≤ V :=
      measureReal_mono inter_subset_left measure_closedBall_lt_top.ne
    have hC2 : 0 ≤ P.Cℓ ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hV hC2
    simp only [M]
    linarith
  -- logarithmic growth
  have hfin : (Module.finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hvB : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set c := (d : ℝ) * volume.real (ball (0 : E) 1) / 2 ^ d
  have hc : 0 < c := div_pos (mul_pos (by exact_mod_cast hd) hvB) (by positivity)
  have hgrow : ∀ K' : ℝ, 1 ≤ K' → c * Real.log K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), w ω := by
    intro K' hK'
    have h := GaussianLean.log_le_integral_annulus_wpow (volume : Measure E) hK'
    rw [hfin, finrank_euclideanSpace_fin] at h
    refine h.trans (setIntegral_mono_set
      ((hwc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) K')).mono_set
        fun ω hω => mem_closedBall_zero_iff.2 hω.2)
      (Eventually.of_forall fun ω => hw0 ω) (Eventually.of_forall fun ω hω => ?_))
    exact ⟨hω.1, le_of_lt hω.2⟩
  have hevJ : ∀ᶠ K' : ℝ in atTop, cb * ∫ ω in (closedAnnulus 1 K' : Set E), w ω ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), s ω ^ 2 := hev.mono fun K' h => by
    have h' := h J
    rw [hγJ] at h'
    exact h'
  have hlog : ∀ᶠ K' : ℝ in atTop, 2 * M / cb < c * Real.log K' :=
    (Real.tendsto_log_atTop.const_mul_atTop hc).eventually_gt_atTop _
  obtain ⟨K', ⟨h1, h2⟩, h3⟩ := ((hevJ.and hlog).and (eventually_ge_atTop 1)).exists
  have hb := hbound K' h3 h1
  have hg := hgrow K' h3
  have : cb / 2 * (c * Real.log K') ≤ M := (mul_le_mul_of_nonneg_left hg (by positivity)).trans hb
  have h4 : 2 * M / cb * (cb / 2) = M := by field_simp
  nlinarith

/-- **`prop:nlboundary`, paper form**: `nlboundary_local_53x` with `A > 0` derived from `ass:nlnondeg`; see the module
docstring. -/
theorem prop_nlboundary_paper_55e {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    ∀ J : Fin q, 2 * P.γ J = d → (∀ a, a ≠ J → 2 * P.γ a < d) → ∀ A : ℝ,
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) →
      volume (frontier D) = 0 →
      ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n, K n = n) →
        (∀ n j, x n j ∈ D) → MLEJets.Part1Lower.AssDesign D x →
        Tendsto (fun n : ℕ => P.rawInfo_53x K x σ0sq n J.castSucc J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.jetInfo_53x K x σ0sq n) J / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.rawInfo_53x K x σ0sq n) J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) := by
  intro J hγJ hγa A hlim
  exact P.nlboundary_local_53x hσ hd hγd hnd hD hvol J hγJ hγa A (P.A_pos_of_nlNondeg_55e hd hnd hγJ hlim) hlim

end P1ScoreLocal'

end MLEJets.Bridge
