import Mathlib
import MLEJets.Bridge.QuadleakIIContPath_53i
import MLEJets.Bridge.CorQuadStratInfo_53i
import GaussianLean.Quadrature.DeltaRate

/-!
# `cor:quad`(a) on design (II), concrete quadrature estimator

* `deltaII_rate_53i`: `δ_Y(√d h) ≤ C h^s(1 + log(1/h))^{1{2β-d=2}}`, `s = min(2β-d, 2)`, for
  `f ≤ C(1+|ω|)^{-2β}` (`GaussianLean.deltaRate`);
* **`cor_quad_a_strat_full_53i`**: `cor:quad`(a) on design (II) for the **concrete** quadrature estimator on the
  stratified design (one uniform point in each cube `Q_j ⊆ D`, weights `h^d`), on `field × design`
  (`stratLaw_53i`): the limit of Theorem 3 with `N = h^{-a}`, `0 < a < a_strat`, and, for every realization of the
  points (`Θ i j ∈ Q_j`, which holds almost surely, `ae_mem_strat_53i`), `I^eff_n(τ)V_τ ∼
  (2π)^d/(|D̄| eff χ |B₁|)·n/N^d` and `I^eff_n(θ₁)V₁ → 1/(a eff χ)`, `n = #{j : Q_j ⊆ D}`, `I_n` the Fisher
  information of the family on the realized design. Every design-side input (`lem:quadcoup`, `lem:quadleak` (II),
  `δ_Y`, `n ∼ |D|h^{-d}`, `ass:design`) is discharged.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology ComplexConjugate NNReal ENNReal

namespace MLEJets.StratInfoR53i

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.Bridge AsymptoticStats.RandomDesign

variable {d : ℕ}

/-- **The rate of `δ_Y(√d h)`** along `h → 0+`. -/
theorem deltaII_rate_53i {f : Freq d → ℝ} (hd : 0 < d) {β Cf : ℝ} (hβd : (d : ℝ) < 2 * β) (hCf : 0 ≤ Cf)
    (hfm : Measurable f) (hfb : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) :
    ∃ C, ∀ᶠ i in l, deltaII_53i f (h i) ≤ C * h i ^ MLEJets.Quad.sQ β d *
      (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfr : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have := nontrivial_freq_53e hd
  set g : Freq d → ℝ≥0 := fun ω => (f ω).toNNReal
  have hgm : Measurable g := hfm.real_toNNReal
  have hgb : ∀ ω, (g ω : ℝ) ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    simp only [g, Real.coe_toNNReal']
    exact max_le (hfb ω) (by positivity)
  obtain ⟨K, hK⟩ := deltaRate (μ := (volume : Measure (Freq d))) (p := 2 * β) (by rw [hfr]; exact hβd) hCf hgm hgb
  set s := MLEJets.Quad.sQ β d
  have hsd : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hs0 : 0 ≤ s := le_min (by linarith) (by norm_num)
  refine ⟨max K 0 * Real.sqrt d ^ s, ?_⟩
  have hpos : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  have hsmall : ∀ᶠ i in l, Real.sqrt d * h i ≤ 1 := by
    have : Tendsto (fun i => Real.sqrt d * h i) l (𝓝 (Real.sqrt d * 0)) :=
      (tendsto_nhdsWithin_iff.1 hh).1.const_mul _
    rw [mul_zero] at this
    exact this.eventually (eventually_le_nhds one_pos)
  filter_upwards [hpos, hsmall] with i hi hi1
  have hr : 0 < Real.sqrt d * h i := by positivity
  have h1 := hK (Real.sqrt d * h i) hr hi1
  have e : deltaII_53i f (h i) = ∫ ω, min 4 (‖ω‖ ^ 2 * (Real.sqrt d * h i) ^ 2)
      ∂((volume : Measure (Freq d)).withDensity fun ω => ((g ω : ℝ≥0) : ℝ≥0∞)) := rfl
  rw [e]
  refine h1.trans ?_
  rw [hfr]
  have hmr : (Real.sqrt d * h i) ^ min (2 * β - d) 2 = Real.sqrt d ^ s * h i ^ s :=
    mul_rpow (Real.sqrt_nonneg _) hi.le
  rw [hmr]
  have hX : 0 ≤ Real.sqrt d ^ s * h i ^ s := by positivity
  have hlog : 0 ≤ Real.log (1 / h i) := by
    have hle : h i ≤ 1 := by nlinarith
    rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hi.le hle]
  split_ifs with h2
  · have hl : Real.log (1 / (Real.sqrt d * h i)) ≤ Real.log (1 / h i) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hi (by nlinarith))
    have hl0 : 0 ≤ 1 + Real.log (1 / (Real.sqrt d * h i)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by positivity) hi.ne']
      have : Real.log (Real.sqrt d * h i) ≤ 0 := Real.log_nonpos hr.le hi1
      rw [Real.log_mul (by positivity) hi.ne'] at this
      linarith
    rw [pow_one]
    calc K * (Real.sqrt d ^ s * h i ^ s) * (1 + Real.log (1 / (Real.sqrt d * h i)))
        ≤ max K 0 * (Real.sqrt d ^ s * h i ^ s) * (1 + Real.log (1 / (Real.sqrt d * h i))) := by
          gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (Real.sqrt d ^ s * h i ^ s) * (1 + Real.log (1 / h i)) := by
          gcongr
      _ = _ := by ring
  · rw [pow_zero, mul_one, mul_one]
    calc K * (Real.sqrt d ^ s * h i ^ s) ≤ max K 0 * (Real.sqrt d ^ s * h i ^ s) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(a), design (II), concrete quadrature estimator** (`J = 1`, `γ₁ = d/2`, `σ₁ = ẽ₁`). -/
theorem cor_quad_a_strat_full_53i {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- the domain, `supp χ ⊂ D°`
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    -- the family (`ass:L` in `τ`, `θ₁`), `σ₁ = ẽ₁`
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily 2 N d)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0P : P.γ 0 = 0) (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ (P.sc j.succ)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (P.sc j.succ) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin 1 → Freq d → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j.succ ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : Freq d, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hσe : ∀ y ∈ sphere (0 : Freq d) 1, σ 0 y = e 1 y / e 0 y)
    -- the cell sizes
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i)
    -- the limit law and the variances
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d)
    {V0 V1 : ι → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hV1 : ∀ i, V1 i = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a (h i)) 1) :
    (TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) i Y' χ (freqPt L k)) (cutoff_53b a (h i)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    ∀ Θ : StratSpace_53i D h, ∀ hΘ : (∀ i (j : ↥(cellsF_53i D (h i))), Θ i j ∈ cube (h i) j.1),
      (fun i => 1 / (designInfo_53i P (stratDesign_53i D (h i) (realize_53i Θ i))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) i))⁻¹ 0 0 * V0 i)
        ~[l] (fun i => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure (Freq d)).real (ball 0 1)) *
          ((stratCells_53i D (h i)).ncard / (h i ^ (-a)) ^ (d : ℝ))) ∧
      Tendsto (fun i => 1 / (designInfo_53i P (stratDesign_53i D (h i) (realize_53i Θ i))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) i))⁻¹ 1 1 * V1 i) l
        (𝓝 (1 / (a * eff))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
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
  have hA0 : 0 ≤ A := hvol.le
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
  have hX : ∀ k, AEStronglyMeasurable
      (fun ω : (Freq d → ℝ) × StratSpace_53i D h => pathCoeff_52s volume χ Y' (freqPt L k) ω.1) Pr := fun k =>
    ((stronglyMeasurable_pathCoeff_53e hYcont hm hχc.measurable (freqPt L k)).comp_measurable
      measurable_fst).aestronglyMeasurable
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
  have hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => Pr) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (quadMuHat_53e b χ L K₀ Y' (E i) (cutoff_53b a (h i)) ω -
            contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0 := fun hc =>
    hcoupKN fun j => ⟨(hc j).1.congr' (hKNeq.mono fun i hi => by simp only [hi]),
      (hc j).2.congr' (hKNeq.mono fun i hi => by simp only [hi])⟩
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
  have hmT : ∀ i, AEMeasurable (quadMuHat_53e b χ L K₀ Y' (E i) (cutoff_53b a (h i))) Pr := fun i =>
    aemeasurable_quadMuHat_53e (E i) _ hX (fun k _ => hEm i k)
  obtain ⟨T0, hT0⟩ := exists_realization_53i (D := D) hhpos
  have key := fun (T : ι → (Fin d → ℤ) → Freq d) (hT : ∀ i j, cube (h i) j ⊆ D → T i j ∈ cube (h i) j) =>
    cor_quad_a_strat_info_53i HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hfr hvol
      P hu hγ0P hγP hdiff hgrad hσm hσb hlim hA hslow hσe hh hhpos T hT (stratLaw_53i D h) hmT hZ ha0 ha
      (fun i => deltaII_nonneg_53i (h i)) hδ e2 (fun i k _ => integral_nonneg fun _ => sq_nonneg _) he η hη0 hη
      hcoup heff hV0 hV1
  exact ⟨(key T0 hT0).1, fun Θ hΘ => (key _ (realize_mem_53i hDb hhpos hΘ)).2⟩

end MLEJets.StratInfoR53i
