import Mathlib
import MLEJets.Bridge.QuadCoupFilter_53e

/-!
# `hcoup` for the concrete continuous-path estimator: the estimator side of `lem:quadcoup`

`hcoup_of_quadcoup_53e` (`QuadCoupFilter_53e.lean`) is `lem:quadcoup` for regressors on finite frequency sets.
Here every **estimator-side** input is discharged for the concrete objects (field
`gaussianField (specMeasure_52s f)`, path coefficients `X_k = pathCoeff_52s` of a continuous modification `Y'`,
regressors `contReg_52s`, normalizations `contB0_52s`, `𝒦_N = KN_52s`, cutoff `N = ⌊h^{-a}⌋₊ - 1`), on the product
space `field × design`:

* measurability of `X_k` on the product (`aestronglyMeasurable_pathCoeff_fst_53e`);
* `v_k = E|X_k|² = locVar f χ̂ k` (`integral_norm_sq_pathCoeff_53e`, from `covCoeff_eq` and the a.s. identity of
  the pathwise and mean-square coefficients) and `v_k ≤ C|k|^{-2β}` (`quad-eq:sizes`);
* `B₀(k) ≥ c|k|^{-2β}` and `|a_j(k)| ≤ C|k|^{-γ_j}` on `𝒦_N` (`quad-eq:sizes`);
* `D_{N,jj} > 0` eventually (`diag_tendsto_52y`) — the index shift the abstract lemma needs;
* `‖H̃_N⁻¹‖ = O(1)`: `H̃_N → G` with `G ≻ 0` (`normGram_tendsto`, `gcContBd_posDef_53b`), and inversion is
  continuous at `G` (`hHt_of_tendsto_53e`);
* the identification of the abstract (`quadEst` over `↥𝒦_N`) and concrete (`contEst_52s`) estimators.

Result: **`hcoup_contPath_53e`**: for every family of quadrature errors `E_i(k)` on the product space
(`μ̂^T = contEst_52s(X + E)`, i.e. `E_k = X^T_k - X_k`) satisfying the **design-side** inputs only — measurability,
square integrability of `E_k` and `X_kE_k`, the cross-term bound of `lem:quadleak`, `e_k² = E|E_k|²` — the
hypothesis `hcoup` of `prop_quad_a_*_contPath_53b`/`cor_quad_a_*` holds for `μT = μ̂^T`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Matrix WithLp Metric
open scoped Topology ComplexConjugate InnerProductSpace

namespace MLEJets.QuadCoupR53e

open AsymptoticStats GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR52y MLEJets.ContPathBridgeR53b

/-- `quadNormGram` over `↥K` is `normGram` over `K`. -/
lemma quadNormGram_subtype_53e {ι' : Type*} {m : ℕ} (K : Finset ι') (a : ι' → Fin m → ℝ) :
    quadNormGram (regSub_53e K a) = normGram K a := by
  unfold quadNormGram normGram invSqrtD
  simp_rw [quadGram_diag_subtype_53e, quadGram_subtype_53e]

/-- **`‖H̃⁻¹‖ = O(1)`** from `H̃ → G` with `det G ≠ 0`. -/
theorem hHt_of_tendsto_53e {ι : Type*} {l : Filter ι} {p : ℕ} {A : ι → Matrix (Fin p) (Fin p) ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.det ≠ 0) (hA : Tendsto A l (𝓝 G)) :
    ∃ M, ∀ᶠ i in l, ∀ j j', |(A i)⁻¹ j j'| ≤ M := by
  have hYcont : ContinuousAt Inv.inv G := by
    refine continuousAt_matrix_inv G ?_
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hG
  have hinv : Tendsto (fun i => (A i)⁻¹) l (𝓝 G⁻¹) := hYcont.tendsto.comp hA
  refine ⟨∑ j, ∑ j', |G⁻¹ j j'| + 1, ?_⟩
  rw [eventually_all]; intro j
  rw [eventually_all]; intro j'
  have hent : Tendsto (fun i => (A i)⁻¹ j j') l (𝓝 (G⁻¹ j j')) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv j) j'
  have hle : |G⁻¹ j j'| ≤ ∑ j, ∑ j', |G⁻¹ j j'| :=
    (Finset.single_le_sum (f := fun j' => |G⁻¹ j j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j')).trans
      (Finset.single_le_sum (f := fun j => ∑ j', |G⁻¹ j j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  filter_upwards [hent.eventually (Ioo_mem_nhds (sub_one_lt (G⁻¹ j j')) (lt_add_one (G⁻¹ j j')))]
    with i hi
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2, le_abs_self (G⁻¹ j j'), neg_abs_le (G⁻¹ j j')]

section Field

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]

/-- The path coefficient is a strongly measurable function of the field path. -/
lemma stronglyMeasurable_pathCoeff_53e {Y' : Freq d → (Freq d → ℝ) → ℝ}
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t)) (hχm : Measurable χ) (x : Freq d) :
    StronglyMeasurable fun ω => pathCoeff_52s volume χ Y' x ω := by
  have hY := (stronglyMeasurable_uncurry_of_continuous hYcont hm).comp_measurable measurable_swap
  have hF : StronglyMeasurable (Function.uncurry fun (ω : Freq d → ℝ) (t : Freq d) =>
      (χ t : ℂ) * Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) * (Y' t ω : ℂ)) := by
    refine StronglyMeasurable.mul ?_ ?_
    · refine (Measurable.stronglyMeasurable ?_)
      exact ((Complex.measurable_ofReal.comp (hχm.comp measurable_snd)).mul
        (Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp
          ((measurable_const.inner measurable_id).comp measurable_snd)).neg).mul_const _)))
    · exact (Complex.continuous_ofReal.comp_stronglyMeasurable hY)
  exact hF.integral_prod_right

/-- **`v_k = E|X_k|² = locVar f χ̂ k`** for the pathwise coefficient of a continuous modification. -/
theorem integral_norm_sq_pathCoeff_53e {c C : ℝ} {β : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : 0 ≤ β) (hfm : Measurable f) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχi : Integrable χ volume)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) {L : ℝ} (k : Fin d → ℤ) :
    ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) =
      locVar f (paperFT fun t => (χ t : ℂ)) (freqPt L k) := by
  set x := freqPt L k
  have hae := pathIntegral_ae_eq_fourierCoeff_of_continuous (specMeasure_52s f) volume hYcont hm hmod hχi x
  set F := (fourierCoeff (specMeasure_52s f) volume χ x : (Freq d → ℝ) → ℂ)
  have h1 : ∫ ω, ‖pathCoeff_52s volume χ Y' x ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) =
      ∫ ω, ‖F ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) :=
    integral_congr_ae (hae.mono fun ω h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
  have h2 : ((∫ ω, ‖F ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) : ℝ) : ℂ) =
      ∫ ω, F ω * conj (F ω) ∂(gaussianField (specMeasure_52s f)) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 := covCoeff_eq (specMeasure_52s f) (ν := volume) (map_neg_specMeasure_52s heven) hχi x x
  have h4 := specVar_eq_locVar'_52s hc hlow hup (by linarith) hfm hχ hcs (freqPt L) k
  rw [h1, ← h4, specVar_52s, specSigma_52s]
  rw [h3] at h2
  rw [← h2, Complex.ofReal_re]

end Field

section Main

variable {d J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}

/-- The quadrature estimator `μ̂^T_N = H_N⁻¹ Σ_{k ∈ 𝒦_N} a(k)|X_k + E_k|²/B₀(k)` (with `E_k = X^T_k - X_k`). -/
noncomputable def quadMuHat_53e (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (L K₀ : ℝ)
    (Y' : Freq d → (Freq d → ℝ) → ℝ) {Ωd : Type*} (Ek : (Fin d → ℤ) → (Freq d → ℝ) × Ωd → ℂ) (N : ℕ)
    (ω : (Freq d → ℝ) × Ωd) : EuclideanSpace ℝ (Fin (J + 1)) :=
  toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
    (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω.1 + Ek k ω))

/-- `(1+x)^{-p} ≥ (1+1/K₀)^{-p} x^{-p}` for `x ≥ K₀ > 0`, `p ≥ 0`. -/
lemma bracket_lower_53e {x K₀ p : ℝ} (hK : 0 < K₀) (hx : K₀ ≤ x) (hp : 0 ≤ p) :
    (1 + 1 / K₀) ^ (-p) * x ^ (-p) ≤ (1 + x) ^ (-p) := by
  have hx0 : 0 < x := lt_of_lt_of_le hK hx
  rw [← mul_rpow (by positivity) hx0.le]
  refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have : 1 ≤ x / K₀ := (one_le_div hK).2 hx
  calc 1 + x ≤ x / K₀ + x := by linarith
    _ = (1 + 1 / K₀) * x := by ring

/-- **`hcoup` for the concrete continuous-path estimator** (all estimator-side inputs discharged). For any
quadrature errors `E_i(k)` on `field × design` with the design-side inputs of `lem:quadleak` (measurability,
`E|E_k|² < ∞`, `E|X_kE_k|² < ∞`, the cross-term bound with constants `η_i ≥ 0`, `e_k² = E|E_k|²`), conditions (i),
(ii) of `lem:quadcoup` imply `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability, for `μ̂^T = quadMuHat_53e`. This is the
hypothesis `hcoup` of `prop_quad_a_iid_contPath_53b`, `cor_quad_a_iid_contPath_53b`, `cor_quad_a_iid_paper_53e`. -/
theorem hcoup_contPath_53e [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR) (hd : 0 < d)
    (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hγle : ∀ j, γ j ≤ d / 2)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hχi : Integrable χ volume) (hχm : Measurable χ)
    (hL : 0 < L) (hK : 0 < K₀) (heven : ∀ ω, f (-ω) = f ω)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0))
    (E : ι → (Fin d → ℤ) → (Freq d → ℝ) × Ωd → ℂ) (η : ι → ℝ)
    (hEm : ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      AEStronglyMeasurable (E i k) ((gaussianField (specMeasure_52s f)).prod ν))
    (hEi : ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      Integrable (fun ω => ‖E i k ω‖ ^ 2) ((gaussianField (specMeasure_52s f)).prod ν))
    (hXEi : ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      Integrable (fun ω => ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1 * E i k ω‖ ^ 2)
        ((gaussianField (specMeasure_52s f)).prod ν))
    (hη0 : ∀ᶠ i in l, 0 ≤ η i)
    (hcross : ∀ᶠ i in l, ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, ‖∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
        c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) * E i k ω‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod ν) ≤
      η i * ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖c k‖ ^ 2 *
        ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod ν))
    (e2 : ι → (Fin d → ℤ) → ℝ)
    (he2 : ∀ i k, e2 i k = ∫ ω, ‖E i k ω‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod ν)) :
    (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (quadMuHat_53e b χ L K₀ Y' (E i) (cutoff_53b a (h i)) ω -
            contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0 := by
  intro hcond
  set P := (gaussianField (specMeasure_52s f)).prod ν with hP
  set A := paperFT fun t => (χ t : ℂ) with hAdef
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  have hβ := HD.beta_nonneg
  have H := step2GenHyp_cont_53b HD HV hd he_even hne hγle hχ hcs hχ0 hL hK
  have hcut := cutoff_tendsto_53b ha0 hh
  have hmemK : ∀ N : ℕ, ∀ k ∈ KN_52s d L K₀ N, K₀ ≤ ‖freqPt L k‖ := fun N k hk =>
    ((mem_freqSet hL).1 hk).2.1
  -- `‖H̃_N⁻¹‖ = O(1)`
  obtain ⟨M, hM⟩ := hHt_of_tendsto_53e H.gram_posDef.det_pos.ne' (H.normGram_tendsto.comp hcut)
  -- `D_{N,jj} > 0` eventually
  have hDpos : ∀ᶠ i in l, ∀ j, 0 < gramDiag (KN_52s d L K₀ (cutoff_53b a (h i))) (contReg_52s b χ (2 * π / L)) j :=
    eventually_all.2 fun j => ((H.diag_tendsto_52y j).comp hcut).eventually_gt_atTop 0
  -- `B₀(k) ≥ c|k|^{-2β}`
  obtain ⟨c0, hc0, hB0l⟩ := HD.B0_lower hA hAc hχ0
  -- `|a_j(k)| ≤ C|k|^{-γ_j}`
  obtain ⟨Ca, hCa⟩ := contReg_C1_52y HD hχ hcs hχ0 (2 * π / L)
  -- `v_k ≤ C|k|^{-2β}`
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω =>
    le_trans (mul_nonneg hcf.le (rpow_nonneg (by positivity) _)) (hfb ω).1
  have hfabs : ∀ ω, |f ω| ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_nonneg (hf0 ω)]; exact (hfb ω).2
  set Cv := Cf * (∫ η : Freq d, (1 + ‖η‖) ^ |2 * β| * ‖A η‖ ^ 2)
  have hv : ∀ k : Fin d → ℤ, 0 < ‖freqPt L k‖ →
      ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2 ∂P ≤ Cv * ‖freqPt L k‖ ^ (-2 * β) := by
    intro k hk
    rw [hP, integral_fun_fst (fun ω => ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2), probReal_univ,
      one_smul, integral_norm_sq_pathCoeff_53e hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hβ HD.f_meas heven
        hχ hcs hχi hYcont hm hmod k]
    have h1 := le_of_abs_le (abs_locVar_le_of_decay_52s hfabs hA hAc (freqPt L k))
    have hCv : 0 ≤ Cv := by
      have h0 := (abs_nonneg _).trans (abs_locVar_le_of_decay_52s hfabs hA hAc (freqPt L k))
      have hp : 0 < (1 + ‖freqPt L k‖) ^ (-(2 * β)) := rpow_pos_of_pos (by positivity) _
      exact nonneg_of_mul_nonneg_left h0 hp
    refine h1.trans ?_
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hk (by linarith) (by linarith)) hCv
  have hcond' := fun j => (hcond j)
  have key := hcoup_of_quadcoup_53e (P := fun _ => P) (fun i => KN_52s d L K₀ (cutoff_53b a (h i)))
    (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L)) (fun k => ‖freqPt L k‖)
    (fun _ k ω => pathCoeff_52s volume χ Y' (freqPt L k) ω.1) E β γ Ca (c0 * (1 + 1 / K₀) ^ (-(2 * β))) Cv M η
    (Eventually.of_forall fun i k _ =>
      ((stronglyMeasurable_pathCoeff_53e hYcont hm hχm (freqPt L k)).comp_measurable
        measurable_fst).aestronglyMeasurable)
    hEm hEi hXEi hDpos
    (hM.mono fun i hi => by rw [quadNormGram_subtype_53e]; exact hi)
    (Eventually.of_forall fun i k hk => lt_of_lt_of_le hK (hmemK _ k hk)) (by positivity)
    (Eventually.of_forall fun i k hk => hv k (lt_of_lt_of_le hK (hmemK _ k hk)))
    (Eventually.of_forall fun i k hk => by
      have hx := hmemK _ k hk
      have h1 := hB0l (freqPt L k)
      have h2 := bracket_lower_53e hK hx (by linarith : 0 ≤ 2 * β)
      show _ ≤ locVar (b 0) A (freqPt L k)
      rw [neg_mul]
      calc c0 * (1 + 1 / K₀) ^ (-(2 * β)) * ‖freqPt L k‖ ^ (-(2 * β))
          = c0 * ((1 + 1 / K₀) ^ (-(2 * β)) * ‖freqPt L k‖ ^ (-(2 * β))) := by ring
        _ ≤ c0 * (1 + ‖freqPt L k‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h2 hc0.le
        _ ≤ _ := h1)
    (Eventually.of_forall fun i k hk j => hCa k j (lt_of_lt_of_le hK (hmemK _ k hk)))
    hη0 hcross
    (fun j => (hcond j).1.congr fun i => by
      simp only [contD_53b, he2]
      rw [rpow_neg (show 0 ≤ gramDiag (KN_52s d L K₀ (cutoff_53b a (h i))) (contReg_52s b χ (2 * π / L)) j from
        Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_eq_rpow])
    (fun j => (hcond j).2)
  exact key

end Main

end MLEJets.QuadCoupR53e
