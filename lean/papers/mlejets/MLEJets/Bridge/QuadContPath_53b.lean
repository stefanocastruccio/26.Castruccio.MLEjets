import Mathlib
import MLEJets.Bridge.ContPathCLTAll_53b
import MLEJets.QuadCor
import MLEJets.GaussianP2

/-!
# `cor:quad`, Q2 wiring (start): `prop:quad`(a) for the concrete continuous-path estimator

Paper: `part1.tex`, Proposition `prop:quad`(a), Corollary `cor:quad`. `prop_quad_a_iid` / `prop_quad_a_strat`
(`MLEJets/QuadCor.lean`) take Theorem 3 of the companion paper as the named hypothesis `hThm3`, together with
`D_N → ∞`, `D_{N,jj}/D_{N,00} → 0`, the lower rates `D_{N,jj} ≥ cN^{d-2γ_j}` and `κ_χ G⁻¹ ⪰ 0`. Here these are
**discharged for the concrete estimator**: the field is the library's `gaussianField (f dω)`, the data are the
pathwise Fourier coefficients of a continuous modification `Y'`, the design lives on an independent factor
`(Ω_d, ν)` of the product space, `N = h^{-a}` and the cutoff is `⌊N⌋₊ + 1`.

* `tendstoInDistribution_reindex_53b`, `tendstoInDistribution_fst_53b`: reindexing along `φ → ∞`, transport to a
  product space;
* `contReg_zero_53b`, `gramDiag_zero_53b` (`D_{N,00} = #𝒦_N`), **`diag_ratio_tendsto_53b`**
  (`D_{N,jj}/D_{N,00} → 0`, `j ≥ 1`), `diag_lower_rpow_53b` (`D_{N,jj} ≥ c N^{d-2γ_j}`, interior and boundary);
* **`hThm3_contPath_53b`**: the hypothesis `hThm3` of `prop_quad_a_*`, proved;
* **`prop_quad_a_iid_contPath_53b`**, **`prop_quad_a_strat_contPath_53b`**: `prop:quad`(a) for the concrete
  estimator; what remains are the design-side hypotheses (`hcoup` = Lemma `lem:quadcoup` for the concrete tapered
  estimator `μ̂^T`, and the leakage bounds of `lem:quadleak` on `e_k²`, `η_N`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology Asymptotics

namespace MLEJets.ContPathBridgeR53b

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x

section Prob

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → E}

/-- Convergence in distribution along `ℕ` passes to `φ(i)` for `φ → ∞`. -/
theorem tendstoInDistribution_reindex_53b {X : ℕ → Ω₁ → E}
    (h : TendstoInDistribution X atTop Z (fun _ => μ₁) P') {ι : Type*} {l : Filter ι} {φ : ι → ℕ}
    (hφ : Tendsto φ l atTop) : TendstoInDistribution (fun i => X (φ i)) l Z (fun _ => μ₁) P' where
  forall_aemeasurable i := h.forall_aemeasurable (φ i)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hφ

/-- Convergence in distribution of a function of the first factor, under a product with a probability measure. -/
theorem tendstoInDistribution_fst_53b {ι : Type*} {l : Filter ι} {X : ι → Ω₁ → E}
    (h : TendstoInDistribution X l Z (fun _ => μ₁) P') {Ω₂ : Type*} [MeasurableSpace Ω₂] (ν : Measure Ω₂)
    [IsProbabilityMeasure ν] :
    TendstoInDistribution (fun i (ω : Ω₁ × Ω₂) => X i ω.1) l Z (fun _ => μ₁.prod ν) P' := by
  have hmap : ∀ _i : ι, (μ₁.prod ν).map Prod.fst = μ₁ := fun _ => by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact GaussianLean.Skeleton.tendstoInDistribution_comp_of_map_eq (z := fun _ => Prod.fst)
    (fun _ => measurable_fst.aemeasurable) hmap h

end Prob

section Diag

variable {d J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}

/-- `a₀ ≡ 1`. -/
lemma contReg_zero_53b (HD : ContBasisDecay_52s f b μ β γ γR)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (a : ℝ) (m : Fin d → ℤ) :
    contReg_52s b χ a m 0 = 1 := by
  have hA : RapidDecay (paperFT fun t => (χ t : ℂ)) := paperFT_rapidDecay hχ hcs
  have hAc : Continuous (paperFT fun t => (χ t : ℂ)) := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨c0, hc0, hB0⟩ := HD.B0_lower hA hAc hχ0
  have hB0ne : contB0_52s (b 0) χ a m ≠ 0 :=
    (lt_of_lt_of_le (mul_pos hc0 (rpow_pos_of_pos (by positivity) _)) (hB0 _)).ne'
  exact div_self hB0ne

/-- `D_{N,00} = #𝒦_N`. -/
lemma gramDiag_zero_53b (HD : ContBasisDecay_52s f b μ β γ γR)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (a : ℝ) (K : Finset (Fin d → ℤ)) :
    gramDiag K (contReg_52s b χ a) 0 = K.card := by
  simp [gramDiag, contReg_zero_53b HD hχ hcs hχ0]

/-- **`D_{N,jj}/D_{N,00} → 0` for `j ≥ 1`** (`γ_j > 0`: the regressor `a_j(k) = O(|k|^{-γ_j})` is small off a fixed
ball, and the ball is a vanishing fraction of `𝒦_N`). -/
theorem diag_ratio_tendsto_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hγle : ∀ j, γ j ≤ d / 2)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀) (j : Fin (J + 1))
    (hj : j ≠ 0) :
    Tendsto (fun N => gramDiag (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) j /
      gramDiag (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) 0) atTop (𝓝 0) := by
  classical
  set a := contReg_52s b χ (2 * π / L) with ha_def
  have H := step2GenHyp_cont_53b HD HV hd he_even hne hγle hχ hcs hχ0 hL hK
  have hγj : 0 < γ j := HD.gamma_pos j hj
  obtain ⟨C, hC⟩ := H.a_sq_le_52y
  obtain ⟨A, hA⟩ := H.reg_bdd
  have hcard : Tendsto (fun N => ((KN_52s d L K₀ N).card : ℝ)) atTop atTop :=
    (H.diag_tendsto_52y 0).congr fun N => gramDiag_zero_53b HD hχ hcs hχ0 _ _
  refine tendsto_zero_of_eventually_le_53b (fun N => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) fun ε hε => ?_
  have hlim : Tendsto (fun x : ℝ => C ^ 2 * x ^ (-(2 * γ j))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * γ j)).const_mul (C ^ 2)
  obtain ⟨ρ, hρ1, hρK, hρ⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop K₀).and
    (hlim.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 2 by positivity))))).exists
  set Cb := (ρ * L / π + 1) ^ d
  have hCb : 0 ≤ Cb := by
    have : 0 ≤ ρ * L / π + 1 := by have := hρ1; positivity
    positivity
  filter_upwards [hcard.eventually_ge_atTop (2 * Cb * A ^ 2 / ε + 1)] with N hN
  set KN := KN_52s d L K₀ N
  have hc : 0 < (KN.card : ℝ) := by
    have : 0 ≤ 2 * Cb * A ^ 2 / ε := by positivity
    linarith
  rw [gramDiag_zero_53b HD hχ hcs hχ0, div_le_iff₀ hc]
  have hsplit := Finset.sum_filter_add_sum_filter_not KN (fun k => ‖freqPt L k‖ < ρ) (fun k => a k j ^ 2)
  have h1 : ∑ k ∈ KN.filter (fun k => ‖freqPt L k‖ < ρ), a k j ^ 2 ≤ Cb * A ^ 2 := by
    have hcb : ((KN.filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) ≤ Cb :=
      TaperGrid.card_lat_le_of_norm_le hL (by linarith) fun m hm => (Finset.mem_filter.1 hm).2.le
    calc ∑ k ∈ KN.filter (fun k => ‖freqPt L k‖ < ρ), a k j ^ 2
        ≤ ∑ _k ∈ KN.filter (fun k => ‖freqPt L k‖ < ρ), A ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA k j) 2
      _ = ((KN.filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) * A ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cb * A ^ 2 := mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
  have h2 : ∑ k ∈ KN.filter (fun k => ¬ ‖freqPt L k‖ < ρ), a k j ^ 2 ≤ KN.card * (ε / 2) := by
    calc ∑ k ∈ KN.filter (fun k => ¬ ‖freqPt L k‖ < ρ), a k j ^ 2
        ≤ ∑ _k ∈ KN.filter (fun k => ¬ ‖freqPt L k‖ < ρ), ε / 2 := Finset.sum_le_sum fun k hk => by
          have hk' := Finset.mem_filter.1 hk
          have hkρ : ρ ≤ ‖freqPt L k‖ := not_lt.1 hk'.2
          refine (hC N k hk'.1 j).trans (le_trans ?_ hρ)
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith) hkρ (by linarith))
            (sq_nonneg _)
      _ = ((KN.filter fun k => ¬ ‖freqPt L k‖ < ρ).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ KN.card * (ε / 2) := by
          gcongr
          exact Finset.filter_subset _ _
  have h3 : Cb * A ^ 2 ≤ KN.card * (ε / 2) := by
    have e1 : 2 * Cb * A ^ 2 / ε * (ε / 2) = Cb * A ^ 2 := by field_simp
    nlinarith
  show ∑ k ∈ KN, a k j ^ 2 ≤ ε * KN.card
  rw [← hsplit]
  linarith

/-- **Lower rates along a real cutoff**: `D_{N,jj} ≥ c N^{d-2γ_j}` along `φ(i) → ∞` with `0 ≤ N_i ≤ 2(φ(i) + 1)`
(interior: `envRate`; boundary `2γ_j = d`: `N^0 = 1 ≤ D_{N,jj}` eventually). -/
theorem diag_lower_rpow_53b {p : ℕ} {a : (Fin d → ℤ) → Fin p → ℝ} {γ : Fin p → ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ}
    (H : Step2GenHyp_52y L K₀ (fun N : ℕ => (N : ℝ) + 1) a γ G) {ι : Type*} {l : Filter ι}
    {Nr : ι → ℝ} {φ : ι → ℕ} (hφ : Tendsto φ l atTop) (hNr : ∀ᶠ i in l, 0 ≤ Nr i ∧ Nr i ≤ 2 * ((φ i : ℝ) + 1))
    (j : Fin p) :
    ∃ c > 0, ∀ᶠ i in l, c * Nr i ^ ((d : ℝ) - 2 * γ j) ≤ gramDiag (freqSet d L K₀ ((φ i : ℝ) + 1)) a j := by
  by_cases h : 2 * γ j < d
  · obtain ⟨c, hc, hev⟩ := H.diag_rate j
    set x := (d : ℝ) - 2 * γ j
    have hx : 0 ≤ x := by simp only [x]; linarith
    have h2 : 0 < (2 : ℝ) ^ x := by positivity
    refine ⟨c / 2 ^ x, div_pos hc h2, ?_⟩
    filter_upwards [hφ.eventually hev, hNr] with i hi hN
    simp only [envRate, h, ite_true] at hi
    have hφ0 : (0 : ℝ) ≤ (φ i : ℝ) + 1 := by positivity
    have h1 : Nr i ^ x ≤ 2 ^ x * ((φ i : ℝ) + 1) ^ x := by
      rw [← mul_rpow (by norm_num) hφ0]
      exact rpow_le_rpow hN.1 hN.2 hx
    calc c / 2 ^ x * Nr i ^ x ≤ c / 2 ^ x * (2 ^ x * ((φ i : ℝ) + 1) ^ x) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hc.le h2.le)
      _ = c * ((φ i : ℝ) + 1) ^ x := by field_simp
      _ ≤ _ := hi
  · have he : (d : ℝ) - 2 * γ j = 0 := by linarith [H.gamma_le j]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hφ.eventually ((H.diag_tendsto_52y j).eventually_ge_atTop 1)] with i hi
    rw [he, rpow_zero, mul_one]
    exact hi

end Diag

section Thm3

variable {d J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}

/-- **The hypothesis `hThm3` of `prop_quad_a_*`, proved** for the concrete continuous-path estimator: on the
product `(field) × (design)`, along any `φ(i) → ∞`,
`sqrtDiag(D_{φ(i)})(μ̂_{φ(i)} - μ) ⇒ Z ~ N(0, μ₀² κ_χ G⁻¹)`. -/
theorem hThm3_contPath_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} {φ : ι → ℕ} (hφ : Tendsto φ l atTop)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hZ : HasLaw Z (multivariateGaussian 0
      ((μ 0 ^ 2 * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)) • (GcContBd_52y e γ)⁻¹)) P') :
    TendstoInDistribution (fun i (ω : (Freq d → ℝ) × Ωd) =>
        MLEJets.Quad.sqrtDiag (gramDiag (KN_52s d L K₀ (φ i)) (contReg_52s b χ (2 * π / L)))
          (toLp 2 (contEst_52s (KN_52s d L K₀ (φ i)) (contReg_52s b χ (2 * π / L))
            (contB0_52s (b 0) χ (2 * π / L)) (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω.1)) - toLp 2 μ))
      l Z (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' := by
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  rw [← kappaLat_eq_52x hχ hL hbox] at hZ
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have hT := thm_clt_contPath_all_53b (contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR)
    (contBasisValue_of_assC_52s HC hβ hγ0 hmono hR) hd (by linarith) hγle heven HC.e_even HC.e_ne hχC hsC
    (paperFT_ne_zero_52x hχ hχ0) hL hK (K₀ := K₀) hcont hm hmod hZ
  exact tendstoInDistribution_fst_53b (tendstoInDistribution_reindex_53b hT hφ) ν

end Thm3

section PropQuad

variable {d J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}

/-- The cutoff index `⌊h^{-a}⌋₊ - 1`: the frequency set `KN_52s d L K₀ (cutoff)` is `{K₀ ≤ |k| ≤ ⌊N⌋₊}`,
`N = h^{-a}` (for `N ≥ 1`). -/
noncomputable def cutoff_53b (a h : ℝ) : ℕ := ⌊h ^ (-a)⌋₊ - 1

/-- `D_{N,jj}` of the continuous-path regressors. -/
noncomputable def contD_53b (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (L K₀ : ℝ) (N : ℕ) :
    Fin (J + 1) → ℝ :=
  gramDiag (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L))

/-- The continuous-path estimator `μ̂_N` computed from the path of `Y'` (a function of the field coordinate). -/
noncomputable def contMuHat_53b (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (L K₀ : ℝ)
    (Y' : Freq d → (Freq d → ℝ) → ℝ) (N : ℕ) (ω : Freq d → ℝ) : EuclideanSpace ℝ (Fin (J + 1)) :=
  toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
    (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω))

/-- The paper's `κ_χ = L^d ∫χ⁴/(∫χ²)²`. -/
noncomputable def kappaChi_53b (L : ℝ) (χ : Freq d → ℝ) : ℝ := L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2

lemma kappaChi_nonneg_53b (hL : 0 < L) (χ : Freq d → ℝ) : 0 ≤ kappaChi_53b L χ := by
  unfold kappaChi_53b
  have h4 : 0 ≤ ∫ x, χ x ^ 4 := integral_nonneg fun x => by positivity
  positivity

/-- `N = h^{-a} → ∞` along `h → 0⁺`, hence the cutoff index too. -/
lemma cutoff_tendsto_53b {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) : Tendsto (fun i => cutoff_53b a (h i)) l atTop :=
  (tendsto_sub_atTop_nat 1).comp
    (tendsto_nat_floor_atTop.comp ((tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).comp hh))

/-- For `N = h^{-a} ≥ 1`: `1 ≤ cutoff + 1 = ⌊N⌋₊ ≤ N ≤ 2(cutoff + 1)`. -/
lemma cutoff_bounds_53b {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) :
    ∀ᶠ i in l, 0 ≤ h i ^ (-a) ∧ h i ^ (-a) ≤ 2 * ((cutoff_53b a (h i) : ℝ) + 1) ∧
      (cutoff_53b a (h i) : ℝ) + 1 ≤ h i ^ (-a) ∧ 1 ≤ (cutoff_53b a (h i) : ℝ) + 1 := by
  have hN1 : ∀ᶠ i in l, 1 ≤ h i ^ (-a) :=
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).comp hh).eventually_ge_atTop 1
  filter_upwards [hN1] with i h1
  set N := h i ^ (-a)
  have hf1 : 1 ≤ ⌊N⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
  have he : (cutoff_53b a (h i) : ℝ) + 1 = (⌊N⌋₊ : ℝ) := by
    simp only [cutoff_53b, N]
    rw [Nat.cast_sub hf1, Nat.cast_one]; ring
  have hf1' : (1 : ℝ) ≤ ⌊N⌋₊ := by exact_mod_cast hf1
  rw [he]
  refine ⟨by linarith, ?_, Nat.floor_le (by linarith), hf1'⟩
  have := Nat.lt_floor_add_one N
  linarith

/-- **The lattice bound** `∑_{k ∈ S} |k|^r ≤ C N^{r+d}` for `S ⊆ 𝒦_{cutoff}`, `N = h^{-a}` (the hypothesis
`hsum`). -/
lemma hsum_KN_53b {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hL : 0 < L) (S : ι → Finset (Fin d → ℤ)) (hS : ∀ i, S i ⊆ KN_52s d L K₀ (cutoff_53b a (h i))) :
    ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ᶠ i in l, ∑ k ∈ S i, ‖freqPt L k‖ ^ r ≤ C * (h i ^ (-a)) ^ (r + d) := by
  intro r hr
  refine ⟨(L / π + 1) ^ d, ?_⟩
  filter_upwards [cutoff_bounds_53b ha0 hh] with i hb
  set M : ℝ := (cutoff_53b a (h i) : ℝ) + 1
  have hS' : ∀ z ∈ S i, ‖latticePt d (2 * π / L) z‖ ≤ M := fun z hz =>
    ((mem_freqSet hL).1 (hS i hz)).2.2
  have h1' := lattice_sum_rpow_le hL hb.2.2.2 hr _ hS'
  have hrd : 0 ≤ r + d := by positivity
  calc ∑ k ∈ S i, ‖freqPt L k‖ ^ r ≤ (L / π + 1) ^ d * M ^ (r + d) := h1'
    _ ≤ (L / π + 1) ^ d * (h i ^ (-a)) ^ (r + d) := by
        have hM0 : 0 ≤ M := by linarith [hb.2.2.2]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow hM0 hb.2.2.1 hrd) (by positivity)

/-- `κ_χ G⁻¹ ⪰ 0` (the hypothesis `hS` of `prop_quad_a_*`). -/
lemma covLimit_posSemidef_53b {b e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
    (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y) (hd : 0 < d)
    (hγle : ∀ j, γ j ≤ d / 2) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    (c • (GcContBd_52y e γ)⁻¹).PosSemidef :=
  ((gcContBd_posDef_53b HV he_even hd hγle hne).inv.posSemidef).smul hc

/-- **`prop:quad`(a), design (I), for the concrete continuous-path estimator.** The field is
`gaussianField (f dω)` (Assumptions A–C: `AssC`, `AssAB`), the design is an independent factor `(Ω_d, ν)`,
`μ̂_N` is computed from the path of a continuous modification `Y'`, `N = h^{-a}`, `𝒦 = 𝒦_{⌊N⌋₊}`. Discharged here:
`hThm3` (companion Theorem 3), `D_N → ∞`, `D_{N,jj}/D_{N,00} → 0`, `κ_χ G⁻¹ ⪰ 0`, `D_{N,jj} ≥ cN^{d-2γ_j}`, the
lattice bound. Remaining (design side): Lemma `lem:quadcoup` for the tapered estimator `μ̂^T` (`hcoup`) and the
leakage bounds of `lem:quadleak`(I) on `e_k²`, `η_N`. -/
theorem prop_quad_a_iid_contPath_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μT : ι → (Freq d → ℝ) × Ωd → EuclideanSpace ℝ (Fin (J + 1))}
    (hmT : ∀ i, AEMeasurable (μT i) ((gaussianField (specMeasure_52s f)).prod ν))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (e2 : ι → (Fin d → ℤ) → ℝ)
    (he0 : ∀ i, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), e2 i k ≤ C * h i ^ (d : ℝ))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i) (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ))
    (hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (μT i ω - contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0) :
    TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (μT i ω) - MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P' := by
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hφ := cutoff_tendsto_53b ha0 hh
  have hThm3 := hThm3_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK (K₀ := K₀)
    hcont hm hmod ν hφ hZ
  have hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ (d : ℝ) / 2 := fun j => ⟨HV.gamma_nonneg j, hγle j⟩
  have hDlow : ∀ j, ∃ c > 0, ∀ᶠ i in l, c * (h i ^ (-a)) ^ ((d : ℝ) - 2 * γ j) ≤
      contD_53b b χ L K₀ (cutoff_53b a (h i)) j := fun j =>
    diag_lower_rpow_53b H hφ ((cutoff_bounds_53b ha0 hh).mono fun i hi => ⟨hi.1, hi.2.1⟩) j
  exact MLEJets.Quad.prop_quad_a_iid (μ := toLp 2 μ) (HAB.mu0_pos)
    (fun j => (H.diag_tendsto_52y j).comp hφ)
    (fun j hj => (diag_ratio_tendsto_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK j hj).comp hφ)
    (covLimit_posSemidef_53b HV HC.e_even hd hγle HC.e_ne
      (mul_nonneg (sq_nonneg _) (kappaChi_nonneg_53b hL χ))) hZ hThm3 hmT
    (by exact_mod_cast hd) hβd hγ ha0 ha hh (fun i => rfl) (fun i => KN_52s d L K₀ (cutoff_53b a (h i)))
    (fun k => ‖freqPt L k‖) (fun _ _ _ => norm_nonneg _)
    (hsum_KN_53b ha0 hh hL _ fun _ => subset_rfl) hDlow e2 he0 he η hη0 hη hcoup

/-- The frequency set `𝒦_N = {k ∈ 𝒦_{cutoff} : |k| ≤ N}`, `N = h^{-a}`; it equals `𝒦_{cutoff}` once `N ≥ 1`
(`KNh_eq_53b`). -/
noncomputable def KNh_53b (d : ℕ) (L K₀ a h : ℝ) : Finset (Fin d → ℤ) :=
  (KN_52s d L K₀ (cutoff_53b a h)).filter fun k => ‖freqPt L k‖ ≤ h ^ (-a)

lemma KNh_eq_53b {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hL : 0 < L) : ∀ᶠ i in l, KNh_53b d L K₀ a (h i) = KN_52s d L K₀ (cutoff_53b a (h i)) := by
  filter_upwards [cutoff_bounds_53b ha0 hh] with i hb
  refine Finset.filter_true_of_mem fun k hk => ?_
  exact ((mem_freqSet hL).1 hk).2.2.trans hb.2.2.1

/-- **`prop:quad`(a), design (II), for the concrete continuous-path estimator** (as
`prop_quad_a_iid_contPath_53b`; the frequency set is written `KNh_53b`, equal to `𝒦_{cutoff}` once `N ≥ 1`).
Remaining (design side): `hcoup` (Lemma `lem:quadcoup` for `μ̂^T`) and the leakage bounds of `lem:quadleak`(II). -/
theorem prop_quad_a_strat_contPath_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μT : ι → (Freq d → ℝ) × Ωd → EuclideanSpace ℝ (Fin (J + 1))}
    (hmT : ∀ i, AEMeasurable (μT i) ((gaussianField (specMeasure_52s f)).prod ν))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d) {h δ : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∃ C, ∀ᶠ i in l, δ i ≤ C * h i ^ MLEJets.Quad.sQ β d *
      (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0))
    (e2 : ι → (Fin d → ℤ) → ℝ) (he0 : ∀ i, ∀ k ∈ KNh_53b d L K₀ a (h i), 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KNh_53b d L K₀ a (h i),
      e2 i k ≤ C * h i ^ (d : ℝ) * (min 1 (h i ^ 2 * ‖freqPt L k‖ ^ 2) + h i ^ 2 + δ i))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ) * (h i ^ 2 * (h i ^ (-a)) ^ 2 + h i ^ 2 + δ i))
    (hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (μT i ω - contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0) :
    TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (μT i ω) - MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P' := by
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hφ := cutoff_tendsto_53b ha0 hh
  have hThm3 := hThm3_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK (K₀ := K₀)
    hcont hm hmod ν hφ hZ
  have hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ (d : ℝ) / 2 := fun j => ⟨HV.gamma_nonneg j, hγle j⟩
  have hDlow : ∀ j, ∃ c > 0, ∀ᶠ i in l, c * (h i ^ (-a)) ^ ((d : ℝ) - 2 * γ j) ≤
      contD_53b b χ L K₀ (cutoff_53b a (h i)) j := fun j =>
    diag_lower_rpow_53b H hφ ((cutoff_bounds_53b ha0 hh).mono fun i hi => ⟨hi.1, hi.2.1⟩) j
  exact MLEJets.Quad.prop_quad_a_strat (μ := toLp 2 μ) (HAB.mu0_pos)
    (fun j => (H.diag_tendsto_52y j).comp hφ)
    (fun j hj => (diag_ratio_tendsto_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK j hj).comp hφ)
    (covLimit_posSemidef_53b HV HC.e_even hd hγle HC.e_ne
      (mul_nonneg (sq_nonneg _) (kappaChi_nonneg_53b hL χ))) hZ hThm3 hmT
    (by exact_mod_cast hd) hβd hγ ha0 ha hh (fun i => rfl) (fun i => KNh_53b d L K₀ a (h i))
    (fun k => ‖freqPt L k‖) (fun _ _ _ => norm_nonneg _) (fun i k hk => (Finset.mem_filter.1 hk).2)
    (hsum_KN_53b ha0 hh hL _ fun _ => Finset.filter_subset _ _) hDlow hδ0 hδ e2 he0 he η hη0 hη hcoup

end PropQuad

section Equiv

variable {d J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}
  {χ : Freq d → ℝ}

/-- `cutoff + 1 = ⌊N⌋₊ ∼ N`. -/
lemma cutoff_ratio_tendsto_53b {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) :
    Tendsto (fun i => ((cutoff_53b a (h i) : ℝ) + 1) / h i ^ (-a)) l (𝓝 1) := by
  have hNt : Tendsto (fun i => h i ^ (-a)) l atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).comp hh
  refine ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hNt).congr' ?_
  filter_upwards [hNt.eventually_ge_atTop 1] with i h1
  have hf1 : 1 ≤ ⌊h i ^ (-a)⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
  simp only [Function.comp_apply, cutoff_53b]
  rw [Nat.cast_sub hf1, Nat.cast_one, sub_add_cancel]

/-- **`quad-eq:DN`, interior coordinates, scaled form**: along `N = h^{-a}`,
`D_{N,jj} ∼ (L/2π)^d (∫_{B₁}F_j²/2) N^{d-2γ_j}` for `2γ_j < d` (`F_j(v) = ẽ_j(v̂)|v|^{-γ_j}`; by polar coordinates
`∫_{B₁}F_j² = ‖ẽ_j‖²/(d-2γ_j)`, the paper's constant). -/
theorem contD_equiv_53b (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (j : Fin (J + 1)) (hj : 2 * γ j < d) :
    (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j) ~[l] fun i =>
      (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u) / 2 *
        (h i ^ (-a)) ^ ((d : ℝ) - 2 * γ j) := by
  set c := (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u) / 2
  set x := (d : ℝ) - 2 * γ j with hx_def
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hc : 0 < c := by
    have : 0 < (L / (2 * π)) ^ d := by positivity
    positivity
  have hs := (gram_scaled_tendsto_52s HV he_even hχ hcs hχ0 hd hL hK j j (by linarith)).comp
    (cutoff_tendsto_53b ha0 hh)
  have hpow := (cutoff_ratio_tendsto_53b ha0 hh).rpow_const (p := x) (Or.inl one_ne_zero)
  rw [one_rpow] at hpow
  have hprod := (hs.mul hpow).div_const c
  rw [mul_one, div_self hc.ne'] at hprod
  refine isEquivalent_of_tendsto_one (hprod.congr' ?_)
  filter_upwards [cutoff_bounds_53b ha0 hh] with i hb
  have hN : 0 < h i ^ (-a) := by linarith [hb.2.2.1, hb.2.2.2]
  set M : ℝ := (cutoff_53b a (h i) : ℝ) + 1
  have hM : 0 < M := by linarith [hb.2.2.2]
  have e1 : (d : ℝ) - (γ j + γ j) = x := by simp only [x]; ring
  simp only [Function.comp_apply, Pi.div_apply, contD_53b, KN_52s]
  rw [e1, gramOn_apply_diag, inv_rpow hM.le, div_rpow hM.le hN.le]
  have hMx : 0 < M ^ x := rpow_pos_of_pos hM _
  have hNx : 0 < (h i ^ (-a)) ^ x := rpow_pos_of_pos hN _
  field_simp

end Equiv

end MLEJets.ContPathBridgeR53b
