import Mathlib
import MLEJets.Bridge.CorQuadStratFull_53i
import MLEJets.Bridge.CorQuadConditional_53e

/-!
# `cor:quad`, design (II): the coupling and "also conditionally on the design"

* **`coupling_strat_53i`**: `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability on `field × design` for the stratified
  design (all inputs of `lem:quadcoup`/`lem:quadleak` (II) discharged; any number of coordinates);
* `quadDiffII_53i`, `measurable_quadDiffII_53i`;
* **`cor_quad_conditional_strat_53i`**: for every `ε > 0`, `P(‖D_N^{1/2}(μ̂^T_N - μ̂_N)‖ ≥ ε | T) → 0` in probability
  over the design (`MLEJets.Quad.quad_a_conditional`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology ComplexConjugate NNReal

namespace MLEJets.StratInfoR53i

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e AsymptoticStats.RandomDesign

variable {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The coupling, design (II)**: `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability on `field × design`,
`N = h^{-a}`, `0 < a < a_strat`. -/
theorem coupling_strat_53i {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i) {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d) :
    AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) l
      (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrII_53i (D := D) (hs := h) i Y' χ (freqPt L k))
            (cutoff_53b a (h i)) ω -
          contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  obtain ⟨G, hG0, hG⟩ := schur_pathCoeff_53e hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hβ HAB.meas heven
    hχC hsC hχ0' hχi hχc.measurable hYcont hm hmod hL
  have hCf : 0 ≤ Cf := by
    have h1 := (hfb 0).1.trans (hfb 0).2
    simp only [norm_zero, add_zero, one_rpow, mul_one] at h1
    linarith
  obtain ⟨Lc, Mc, h₀, hLc, hh₀, hDII⟩ := designII_cellsF_53i hχ hDb hsupp
  have hMc : ∀ x, |χ x| ≤ Mc := (hDII (h₀ / 2) (by positivity) (by linarith)).bdd
  set σ2 := spectralCov (specMeasure_52s f) 0
  set A := (volume (closure D)).toReal
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hsmall : ∀ᶠ i in l, h i < h₀ := (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds hh₀)
  have hAi : ∀ i, (Fintype.card ↥(cellsF_53i D (h i)) : ℝ) * h i ^ d ≤ A := fun i => by
    rw [Fintype.card_coe]; exact card_cellsF_mul_le_53i hDb (hhpos i)
  set Pr := (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h) with hPr
  set E : ι → (Fin d → ℤ) → (Freq d → ℝ) × StratSpace_53i D h → ℂ :=
    fun i k => quadErrII_53i (D := D) (hs := h) i Y' χ (freqPt L k) with hEdef
  set δ : ι → ℝ := fun i => deltaII_53i f (h i) with hδdef
  set η : ι → ℝ := fun i => h i ^ d * quadIIConstEta A Lc Mc (Real.sqrt d) σ2 G *
    (h i ^ 2 * (h i ^ (-a)) ^ 2 + h i ^ 2 + δ i) with hηdef
  set e2 : ι → (Fin d → ℤ) → ℝ := fun i k => ∫ ω, ‖E i k ω‖ ^ 2 ∂Pr with he2def
  have hEm : ∀ i k, AEStronglyMeasurable (E i k) Pr := fun i k =>
    (measurable_quadErrII_53i hYcont hm hχc.measurable i _).aestronglyMeasurable
  have hKNeq := KNh_eq_53b (d := d) (K₀ := K₀) ha0 hh hL
  have hη0 : ∀ i, 0 ≤ η i := fun i => by
    have h1 := quadIIConstEta_nonneg_53i (L := Lc) (M := Mc) (ρ := Real.sqrt d) (σ2 := σ2) hA0 hG0
    have h2 := deltaII_nonneg_53i (f := f) (h i)
    have h3 := hhpos i
    simp only [η, δ]
    positivity
  have hcross : ∀ᶠ i in l, ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, ‖∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
        c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) * E i k ω‖ ^ 2 ∂Pr ≤
      η i * ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖c k‖ ^ 2 *
        ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2 ∂Pr := by
    filter_upwards [hsmall, hKNeq] with i hi hKN c
    have hN : ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ≤ h i ^ (-a) := fun k hk => by
      rw [← hKN] at hk; exact (Finset.mem_filter.1 hk).2
    exact quadErrII_cross_53i i (hDII (h i) (hhpos i) hi) hLc (hAi i) hYcont hm hmod hL _ c hG0 (hG _) hN
  have hcoupKN := hcoup_contPath_53e HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hχi hχc.measurable hL hK heven
    hYcont hm hmod (stratLaw_53i D h) ha0 hh E η (Eventually.of_forall fun i k _ => hEm i k)
    (Eventually.of_forall fun i k _ => integrable_quadErrII_sq_53i i hMc hχc hχ.compact hYcont hm hmod _)
    (Eventually.of_forall fun i k _ =>
      integrable_pathCoeff_mul_quadErrII_sq_53i i hMc hχc hχ.compact hYcont hm hmod _)
    (Eventually.of_forall hη0) hcross e2 (fun _ _ => rfl)
  have he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KNh_53b d L K₀ a (h i),
      e2 i k ≤ C * h i ^ (d : ℝ) * (min 1 (h i ^ 2 * ‖freqPt L k‖ ^ 2) + h i ^ 2 + δ i) := by
    refine ⟨quadIIConstE A Lc Mc (Real.sqrt d) σ2, ?_⟩
    filter_upwards [hsmall] with i hi k _
    rw [rpow_natCast]
    have := integral_quadErrII_sq_le_53i i (hDII (h i) (hhpos i) hi) hLc (hhpos i).le (hAi i) hYcont hm hmod
      (freqPt L k)
    calc e2 i k ≤ _ := this
      _ = _ := by simp only [δ]; ring
  have hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ) * (h i ^ 2 * (h i ^ (-a)) ^ 2 + h i ^ 2 + δ i) :=
    ⟨quadIIConstEta A Lc Mc (Real.sqrt d) σ2 G, Eventually.of_forall fun i => le_of_eq (by
      rw [rpow_natCast]; simp only [η]; ring)⟩
  have hδ := deltaII_rate_53i hd hβd hCf HAB.meas (fun ω => (hfb ω).2) hh
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hφ := cutoff_tendsto_53b ha0 hh
  have hDlow : ∀ j, ∃ c > 0, ∀ᶠ i in l, c * (h i ^ (-a)) ^ ((d : ℝ) - 2 * γ j) ≤
      contD_53b b χ L K₀ (cutoff_53b a (h i)) j := fun j =>
    diag_lower_rpow_53b H hφ ((cutoff_bounds_53b ha0 hh).mono fun i hi => ⟨hi.1, hi.2.1⟩) j
  refine hcoupKN fun j => ?_
  have hc := MLEJets.Quad.quadcoup_conditions_strat (γ := γ j)
    (D := fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j) hdR hβd (HV.gamma_nonneg j) (hγle j) ha0 ha hh
    (fun i => rfl) (fun i => KNh_53b d L K₀ a (h i)) (fun k => ‖freqPt L k‖) (fun _ _ _ => norm_nonneg _)
    (fun i k hk => (Finset.mem_filter.1 hk).2) (hsum_KN_53b ha0 hh hL _ fun _ => Finset.filter_subset _ _)
    (hDlow j) (fun i => deltaII_nonneg_53i (h i)) hδ e2 (fun i k _ => integral_nonneg fun _ => sq_nonneg _) he
    hη0 hη
  exact ⟨hc.1.congr' (hKNeq.mono fun i hi => by simp only [hi]),
    hc.2.congr' (hKNeq.mono fun i hi => by simp only [hi])⟩

/-- `W_i = D_N^{1/2}(μ̂^T_N - μ̂_N)` for design (II) at the cell size `h_i`, `N = h_i^{-a}`. -/
noncomputable def quadDiffII_53i {J : ℕ} (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (L K₀ : ℝ)
    (Y' : Freq d → (Freq d → ℝ) → ℝ) (D : Set (Freq d)) {ι : Type*} (h : ι → ℝ) (a : ℝ) (i : ι)
    (ω : (Freq d → ℝ) × StratSpace_53i D h) : EuclideanSpace ℝ (Fin (J + 1)) :=
  MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
    (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrII_53i (D := D) (hs := h) i Y' χ (freqPt L k))
        (cutoff_53b a (h i)) ω -
      contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)

lemma measurable_quadDiffII_53i {J : ℕ} {b : Fin (J + 1) → Freq d → ℝ} {χ : Freq d → ℝ} {L K₀ : ℝ}
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hχm : Measurable χ) (D : Set (Freq d)) {ι : Type*} (h : ι → ℝ) (a : ℝ) (i : ι) :
    Measurable (quadDiffII_53i b χ L K₀ Y' D h a i) := by
  have hXm : ∀ x, Measurable fun ω : Freq d → ℝ => pathCoeff_52s volume χ Y' x ω := fun x =>
    (stronglyMeasurable_pathCoeff_53e hYcont hm hχm x).measurable
  exact (MLEJets.Quad.sqrtDiag _).continuous.measurable.comp
    ((measurable_quadMuHat_53e _ _ (fun k => (hXm _).comp measurable_fst)
      (fun k => (measurable_quadErrII_53i hYcont hm hχm i (freqPt L k)).measurable)).sub
      ((measurable_contMuHat_53e _ (fun k => hXm _)).comp measurable_fst))

/-- **"Also conditionally on the design"**, design (II): for every `ε > 0`,
`P(‖D_N^{1/2}(μ̂^T_N - μ̂_N)‖ ≥ ε | T) → 0` in probability over the stratified design. -/
theorem cor_quad_conditional_strat_53i {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i) {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d) :
    ∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) l
      (fun i Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h a i (y, Θ)‖}).toReal) 0 := by
  have hχm : Measurable χ := hχ.smooth.continuous.measurable
  have hWm : ∀ i, Measurable (quadDiffII_53i b χ L K₀ Y' D h a i) := fun i =>
    measurable_quadDiffII_53i hYcont hm hχm D h a i
  have hcoup : AsymptoticStats.TendstoInProb
      (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) l
      (fun i => quadDiffII_53i b χ L K₀ Y' D h a i) 0 :=
    coupling_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hDb hsupp hh hhpos
      ha0 ha
  have hcoup' : AsymptoticStats.TendstoInProb
      (fun _ => (stratLaw_53i D h).prod (gaussianField (specMeasure_52s f))) l
      (fun i (z : StratSpace_53i D h × (Freq d → ℝ)) => quadDiffII_53i b χ L K₀ Y' D h a i z.swap) 0 := by
    intro ε hε
    refine (hcoup ε hε).congr fun i => ?_
    have hs : MeasurableSet {z : (Freq d → ℝ) × StratSpace_53i D h |
        ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h a i z - 0‖} :=
      measurableSet_le measurable_const ((hWm i).sub measurable_const).norm
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hs]
    rfl
  have hWs : ∀ i, Measurable (fun z : StratSpace_53i D h × (Freq d → ℝ) =>
      quadDiffII_53i b χ L K₀ Y' D h a i z.swap) := fun i => (hWm i).comp measurable_swap
  have key := MLEJets.Quad.quad_a_conditional (fun _ => stratLaw_53i D h)
    (fun _ => gaussianField (specMeasure_52s f))
    (W := fun i (z : StratSpace_53i D h × (Freq d → ℝ)) => quadDiffII_53i b χ L K₀ Y' D h a i z.swap) hWs hcoup'
  intro ε hε
  exact key ε hε

end MLEJets.StratInfoR53i
