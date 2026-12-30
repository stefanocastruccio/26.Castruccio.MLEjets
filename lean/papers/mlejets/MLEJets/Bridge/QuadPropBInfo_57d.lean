import Mathlib
import MLEJets.Bridge.CorQuadPaper_53t
import MLEJets.Bridge.CorQuadMinor_53w
import MLEJets.Bridge.QuadPropCBoundary_57d

/-!
# `prop:quad`(b), `J = 1`: the efficient informations themselves

`cor_quad_paper_53q` states the products `I^eff V`; here, under the same hypotheses, the two displayed informations
`I^eff_n(τ) = (n/2){1+o(1)}`, `I^eff_n(θ₁) = κ₁ log n{1+o(1)}`, `κ₁ = |D̄|‖ẽ₁‖²/{2d(2π)^d}`, and `n/N^d`:
**`quad_b_info_paper_57d`**. For `J = 0`, `I^eff_n(τ) = n/2` exactly is in `cor_quad_paper_tau_53q`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadR57d

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.QuadMLR53i MLEJets.StratMLR53k MLEJets.CorQuadR53q MLEJets.CorQuadR53s MLEJets.NRateR53s

/-- From `IV ∼ A(n/M)` and `V ∼ 2A/M`: `I ∼ n/2`. -/
lemma info_of_product_57d {ι : Type*} {l : Filter ι} {I V n M : ι → ℝ} {A B : ℝ} (hA : A ≠ 0) (hB : B = 2 * A)
    (hM : ∀ᶠ i in l, M i ≠ 0) (hp : (fun i => I i * V i) ~[l] fun i => A * (n i / M i))
    (hV : V ~[l] fun i => B / M i) : I ~[l] fun i => n i / 2 := by
  have hV0 : ∀ᶠ i in l, V i ≠ 0 := by
    obtain ⟨u, hu, hVu⟩ := hV.exists_eq_mul
    filter_upwards [hVu, hu.eventually_ne one_ne_zero, hM] with i h1 h2 h3
    rw [h1, Pi.mul_apply]
    exact mul_ne_zero h2 (div_ne_zero (by rw [hB]; exact mul_ne_zero two_ne_zero hA) h3)
  have h := hp.div hV
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [hV0] with i hi
    simp only [Pi.div_apply]; field_simp
  · filter_upwards [hM] with i hi
    simp only [Pi.div_apply]; rw [hB]; field_simp

/-- From `IV → 1/(a eff)`, `V ∼ c/(a log(1/h))` and `log(1/h)/log n → 1/d`: `I/log n → d⁻¹/(c eff)`. -/
lemma info_log_of_product_57d {ι : Type*} {l : Filter ι} {I V h n : ι → ℝ} {a eff c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hp : Tendsto (fun i => I i * V i) l (𝓝 (1 / (a * eff)))) (hV : V ~[l] fun i => c / (a * Real.log (1 / h i)))
    (hlog : Tendsto (fun i => Real.log (1 / h i) / Real.log (n i)) l (𝓝 (1 / d)))
    (hpos : ∀ᶠ i in l, 0 < Real.log (n i) ∧ 0 < Real.log (1 / h i)) :
    Tendsto (fun i => I i / Real.log (n i)) l (𝓝 (1 / (d * c * eff))) := by
  obtain ⟨u, hu, hVu⟩ := hV.exists_eq_mul
  have h1 := ((hp.mul (hu.inv₀ one_ne_zero)).mul (hlog.const_mul (a / c)))
  have e : 1 / (a * eff) * (1 : ℝ)⁻¹ * (a / c * (1 / d)) = 1 / (d * c * eff) := by
    rw [inv_one, mul_one]; field_simp
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [hVu, hu.eventually_ne one_ne_zero, hpos] with i h2 h3 h4
  obtain ⟨h5, h6⟩ := h4
  rw [h2, Pi.mul_apply]
  field_simp

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 8000000 in
/-- **`prop:quad`(b), `J = 1`, the efficient informations and `n/N^d`**, under exactly the hypotheses of
`cor_quad_paper_53q` (which has the products `I^eff V`, the limits and maximum likelihood):
* design (I), almost surely: `I^eff_n(τ) = (n/2){1+o(1)}` and `I^eff_n(θ₁)/log n → κ₁ = |D̄|‖ẽ₁‖²/{2d(2π)^d}`;
* design (II), every realisation: the same, `n = #cells`;
* `n/N^d = n^{1-a}` on design (I), `n/N^d = |D̄|^an^{1-a}{1+o(1)}` on design (II). -/
theorem quad_b_info_paper_57d {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Assumptions A–C of Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    -- the taper and the band
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    -- the domain, `χ ∈ C_c^∞(D°)`
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    -- design (I): i.i.d. points with density `p ≥ p₀` where `χ ≠ 0`, `ρ` supported on `D`, `ρ ≥ c·vol` on `D`
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- design (II): cell sizes `h_m → 0`
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family (`ass:L` in the coordinates `τ`, `θ₁`), `σ₁ = ẽ₁`, no nuisance coordinates
    (P : P1ScoreLocal' 2 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 2 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin 1 → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    (hσe : ∀ y ∈ sphere (0 : E) 1, σ 0 y = e 1 y / e 0 y)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the band exponents and the paper's variances `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d)
    {V0I V1I V0II V1II : ℕ → ℝ}
    (hV0I : ∀ n : ℕ, V0I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1I : ∀ n : ℕ, V1I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 1 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1)
    (hV0II : ∀ m, V0II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0)
    (hV1II : ∀ m, V1II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 1 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 1) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    let κ₁ := (volume (closure D)).toReal * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ))
    (∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      (fun n => 1 / (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n)⁻¹ 0 0) ~[atTop] (fun n : ℕ => (n : ℝ) / 2) ∧
      Tendsto (fun n : ℕ => 1 / (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n)⁻¹ 1 1 / Real.log n) atTop (𝓝 κ₁)) ∧
    (∀ Θ : StratSpace_53i D h, ∀ hΘ : (∀ i (j : ↥(cellsF_53i D (h i))), Θ i j ∈ cube (h i) j.1),
      let I := fun m => designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m)
      (fun m => 1 / (I m)⁻¹ 0 0) ~[atTop] (fun m => ((stratCells_53i D (h m)).ncard : ℝ) / 2) ∧
      Tendsto (fun m => 1 / (I m)⁻¹ 1 1 / Real.log (stratCells_53i D (h m)).ncard) atTop (𝓝 κ₁)) ∧
    (∀ n : ℕ, 0 < n → (n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ) = (n : ℝ) ^ (1 - aI)) ∧
    ((fun m => ((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ~[atTop]
      fun m => (volume (closure D)).toReal ^ aII * ((stratCells_53i D (h m)).ncard : ℝ) ^ (1 - aII)) := by
  intro Pe κ₁
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNF := nontrivial_freq_53e hd
  set eff := MLEJets.TaperEff.effTap volume χ D
  have heff : 0 < eff := effTap_pos_53q hχ hχ0 hfr hvol
  have hB1 : 0 < (volume : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨Y', -, -, -, -, -, -, -, -, -, -, -, ⟨hVI0, hVI1⟩, ⟨hVII0, hVII1⟩, hae, hII, -⟩ :=
    cor_quad_paper_53q HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρD hc hlow
      hh hhpos P hR hΘb hΘU hC2 hu hγ0P hγP hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hσe hH hHR hHc hHv hη₀
      hint hηs haI0 haI haII0 haII hV0I hV1I hV0II hV1II
  have hs1 : 0 < sphNormSq_53e e 1 := by
    have hβ : 0 ≤ β := by linarith
    have hmono : StrictMono γ := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
      linarith
    have hR' : ∀ j, γ j < γR := fun j => by
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
      · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact hγR
    have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR'
    have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR'
    have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ.smooth
    have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
    have hC1 := bdConst_pos_53b HD HV HC.e_even hχC hsC (paperFT_ne_zero_52x hχ hχ0) hd hL hK (K₀ := K₀) HC.e_ne 1 hγ1
    rw [← bdConst_eq_53q hd hL 1]
    positivity
  have hκ : 1 / ((d : ℝ) * (2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff * sphNormSq_53e e 1)) * eff) = κ₁ := by
    have : 0 < (2 * π) ^ (d : ℝ) := by positivity
    simp only [κ₁]; field_simp
  have hAne : (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) ≠ 0 := by
    positivity
  have hcpos : 0 < 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff * sphNormSq_53e e 1) := by positivity
  have hlogpos : ∀ {n : ℕ → ℕ} {hs : ℕ → ℝ}, Tendsto n atTop atTop → Tendsto hs atTop (𝓝[>] 0) →
      ∀ᶠ i in atTop, 0 < Real.log (n i) ∧ 0 < Real.log (1 / hs i) := fun {n hs} hn hhs => by
    have h1 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).eventually_gt_atTop 0
    filter_upwards [h1, hhs self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.1 hhs).1.eventually (gt_mem_nhds one_pos)]
      with i a1 a2 a3
    exact ⟨a1, Real.log_pos (by rw [lt_div_iff₀ a2]; linarith)⟩
  have hhI := tendsto_hIid_53e hd
  refine ⟨?_, fun Θ hΘ => ?_, fun n hn => designI_ratio_53s hd aI hn, strat_ratio_53s hd hDb hfr hvol hh aII⟩
  · filter_upwards [hae] with Θ hΘ
    obtain ⟨hx, ⟨hp0, hp1⟩, -⟩ := hΘ
    refine ⟨hx, ?_, ?_⟩
    · refine info_of_product_57d (M := fun n : ℕ => (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)) hAne rfl ?_ hp0
        (hVI0.congr_right (Eventually.of_forall fun n => by simp only []; rw [← mul_div_assoc, div_div]))
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · have h1 := info_log_of_product_57d (n := fun n : ℕ => (n : ℝ)) (h := fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ)))) (d := (d : ℝ)) haI0 hcpos hp1
        (hVI1.congr_right (Eventually.of_forall fun n => (div_div _ _ _).symm))
        (MLEJets.Quad.log_inv_h_div_log_n (n := fun n : ℕ => (n : ℝ)) (h := fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ)))) hdR one_pos (hhI self_mem_nhdsWithin) tendsto_natCast_atTop_atTop ?_)
        (hlogpos tendsto_id hhI)
      · rwa [hκ] at h1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [← rpow_mul hn0.le, show -(1 / (d : ℝ)) * -(d : ℝ) = 1 by field_simp, rpow_one, div_one, div_self hn0.ne']
  · intro I
    obtain ⟨hp0, hp1⟩ := hII Θ hΘ
    obtain ⟨hn, hnh⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
    refine ⟨?_, ?_⟩
    · refine info_of_product_57d (M := fun m => (h m ^ (-aII)) ^ (d : ℝ)) hAne rfl ?_ hp0
        (hVII0.congr_right (Eventually.of_forall fun n => by simp only []; rw [← mul_div_assoc, div_div]))
      exact Eventually.of_forall fun m => by have := hhpos m; positivity
    · have h1 := info_log_of_product_57d (n := fun m => ((stratCells_53i D (h m)).ncard : ℝ)) (d := (d : ℝ)) haII0 hcpos hp1
        (hVII1.congr_right (Eventually.of_forall fun n => (div_div _ _ _).symm))
        (MLEJets.Quad.log_inv_h_div_log_n hdR hvol (Eventually.of_forall hhpos)
          (tendsto_natCast_atTop_atTop.comp hn) hnh) (hlogpos hn hh)
      rwa [hκ] at h1

end MLEJets.QuadR57d
