import MLEJets.Bridge.RatesUnifAB_56b
import AsymptoticStats.GaussLocCurve_56b

/-!
# `ass:tr-density` for a parametric family, and the Gaussian submodel in a direction

* **`TrDensityAt_56b f Cf Mf δ θ`**: Assumption `ass:tr-density` (i)-(iii) at `θ`, for the family `f`, with constants
  `C_f, M_f` and the function `δ_R(ρ)` (`δ R ρ`) of (ii);
* `scoreDir_56b f v θ ω = ∂_v log f_θ(ω)`;
* `TrDensityAt_56b.ratesPaper`: it gives `RatesPaper` (the hypotheses of `gd-cor:rates` in the library);
* **`curve_56b`**: along `θ₀ + tv`, `|t| ≤ ρ`, the laws `N(0, Σ_{θ₀+tv})` of the data on any design are a submodel
  regular in the sense of the van Trees inequality (`DensReg`), with Fisher information `vᵀI_T(θ₀+tv)v` (`designInfo`).
  Only `ass:tr-density` near `θ₀` is used (its constants may depend on `θ`): no continuity of `∇_θ f_θ` in `θ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Metric ProbabilityTheory GaussianLean MLEJets.Partials19c
open AsymptoticStats AsymptoticStats.GaussSub GaussianLean.Christoffel Module
open scoped ENNReal RealInnerProductSpace

variable {p d : ℕ}

/-- The score symbol `s_{θ,v}(ω) = ∂_v log f_θ(ω)`. -/
def scoreDir_56b (f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ) (v θ : EuclideanSpace ℝ (Fin p)) (ω : Freq d) : ℝ :=
  fderiv ℝ (fun θ' => Real.log (f θ' ω)) θ v

/-- **Assumption `ass:tr-density` at `θ`** (`δ R ρ` bounds `sup{f(ω)/f(ω+ζ) : |ω| ≥ ρ, |ζ| ≤ R}`; that `δ R ρ → 1` as
`ρ → ∞` is a hypothesis on `δ` in the theorems):
(i) `f_θ` positive, even, integrable, `f_θ(ω)/f_θ(η) ≤ C_f(1+|ω-η|)^{M_f}`; (ii) the bound by `δ`;
(iii) for `θ'` near `θ`: `f_{θ'}` measurable, even, `θ' ↦ f_{θ'}(ω)` differentiable, `|∇_θf_{θ'}| ≤ F` integrable; and
`∫ s_v² f_θ < ∞` for every direction `v`. -/
structure TrDensityAt_56b (f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ) (Cf Mf : ℝ) (δ : ℝ → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : Prop where
  meas : Measurable (f θ)
  pos : ∀ ω, 0 < f θ ω
  even : ∀ ω, f θ (-ω) = f θ ω
  int : Integrable (f θ)
  ratio : ∀ ω η, f θ ω / f θ η ≤ Cf * (1 + ‖ω - η‖) ^ Mf
  slow : ∀ R > 0, ∀ ρ, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R → f θ ω / f θ (ω + ζ) ≤ δ R ρ
  deriv : ∃ F : Freq d → ℝ, Integrable F ∧ ∀ᶠ θ' in 𝓝 θ, (∀ ω, f θ' (-ω) = f θ' ω) ∧
    ∀ ω, DifferentiableAt ℝ (fun t => f t ω) θ' ∧ ‖fderiv ℝ (fun t => f t ω) θ'‖ ≤ F ω
  near : ∀ᶠ θ' in 𝓝 θ, Measurable (f θ')
  score : ∀ v, Integrable fun ω => scoreDir_56b f v θ ω ^ 2 * f θ ω

variable {f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ} {Cf Mf : ℝ} {δ : ℝ → ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin p)}

lemma TrDensityAt_56b.diffAt (H : TrDensityAt_56b f Cf Mf δ θ) (ω : Freq d) :
    DifferentiableAt ℝ (fun t => f t ω) θ := by
  obtain ⟨F, -, h⟩ := H.deriv
  exact (h.self_of_nhds.2 ω).1

/-- `s_v f = ∂_v f`. -/
lemma TrDensityAt_56b.score_mul (H : TrDensityAt_56b f Cf Mf δ θ) (v : EuclideanSpace ℝ (Fin p)) (ω : Freq d) :
    scoreDir_56b f v θ ω * f θ ω = fderiv ℝ (fun t => f t ω) θ v := by
  have h := ((H.diffAt ω).hasFDerivAt.log (H.pos ω).ne').fderiv
  unfold scoreDir_56b
  rw [h]
  have := (H.pos ω).ne'
  show (f θ ω)⁻¹ * fderiv ℝ (fun t => f t ω) θ v * f θ ω = _
  field_simp

/-- The directional derivative `∂_v f_θ` is a measurable function of `ω`. -/
lemma measurable_dir_56b (hm : ∀ᶠ θ' in 𝓝 θ, Measurable (f θ')) (hd : ∀ ω, DifferentiableAt ℝ (fun t => f t ω) θ)
    (v : EuclideanSpace ℝ (Fin p)) : Measurable fun ω => fderiv ℝ (fun t => f t ω) θ v := by
  have hc : Tendsto (fun n : ℕ => θ + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 θ) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.add (h1.smul_const v)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually hm)
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω =>
    (((n + N : ℕ) : ℝ) + 1) * (f (θ + (((n + N : ℕ) : ℝ) + 1)⁻¹ • v) ω - f θ ω)) (fun n => ?_) ?_
  · exact ((hN _ (Nat.le_add_left N n)).sub hm.self_of_nhds).const_mul _
  · refine tendsto_pi_nhds.2 fun ω => ?_
    have hl := (hd ω).hasFDerivAt.lim v (α := ℕ) (c := fun n : ℕ => ((n + N : ℕ) : ℝ) + 1) (l := atTop) ?_
    · exact hl
    · have h2 : Tendsto (fun n : ℕ => ((n + N : ℕ) : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
      exact tendsto_norm_atTop_atTop.comp h2

/-- **`ass:tr-density` gives `RatesPaper`** for the density `f_θ` and the score `s_v`. -/
theorem TrDensityAt_56b.ratesPaper (H : TrDensityAt_56b f Cf Mf δ θ)
    (hδ : ∀ R > 0, Tendsto (δ R) atTop (𝓝 1)) {D : Set (Freq d)} (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume (closure D)).toReal) (v : EuclideanSpace ℝ (Fin p)) :
    RatesPaper D (f θ) (scoreDir_56b f v θ) Cf Mf := by
  have hdm := measurable_dir_56b H.near H.diffAt v
  have hse : scoreDir_56b f v θ = fun ω => fderiv ℝ (fun t => f t ω) θ v / f θ ω := by
    funext ω; rw [← H.score_mul v ω, mul_div_cancel_right₀ _ (H.pos ω).ne']
  obtain ⟨F, hF, hF'⟩ := H.deriv
  have h1 : (1 : ℝ) ≤ Cf := by
    have := H.ratio 0 0
    rwa [div_self (H.pos 0).ne', sub_self, norm_zero, add_zero, Real.one_rpow, mul_one] at this
  refine ⟨hD, hvol, by linarith, H.pos, H.even, H.meas, by rw [hse]; exact hdm.div H.meas, fun ω ζ => ?_,
    fun R η hη => ?_, H.int, ?_, H.score v⟩
  · have := H.ratio ω (ω - ζ)
    rwa [sub_sub_cancel, div_le_iff₀ (H.pos _)] at this
  · obtain ⟨ρ, hρ⟩ := ((hδ (max R 1) (by positivity)).eventually (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))).exists
    refine ⟨ρ, fun ω hω ζ hζ => ?_⟩
    have := H.slow (max R 1) (by positivity) ρ ω (-ζ) hω (by rw [norm_neg]; exact hζ.trans (le_max_left _ _))
    rw [← sub_eq_add_neg, div_le_iff₀ (H.pos _)] at this
    exact this.trans (mul_le_mul_of_nonneg_right hρ.le (H.pos _).le)
  · simp only [H.score_mul]
    refine (hF.mul_const ‖v‖).mono' hdm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hF'.self_of_nhds.2 ω).2 (norm_nonneg _))

/-- `SlowUnif` for a family with the same `δ`. -/
theorem slowUnif_56b {ι : Type*} {θs : ι → EuclideanSpace ℝ (Fin p)} (H : ∀ i, TrDensityAt_56b f Cf Mf δ (θs i))
    (hδ : ∀ R > 0, Tendsto (δ R) atTop (𝓝 1)) : SlowUnif fun i => f (θs i) := by
  intro R η hη
  obtain ⟨ρ, hρ⟩ := ((hδ (max R 1) (by positivity)).eventually (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))).exists
  refine ⟨ρ, fun i ω hω ζ hζ => ?_⟩
  have := (H i).slow (max R 1) (by positivity) ρ ω (-ζ) hω (by rw [norm_neg]; exact hζ.trans (le_max_left _ _))
  rw [← sub_eq_add_neg, div_le_iff₀ ((H i).pos _)] at this
  exact this.trans (mul_le_mul_of_nonneg_right hρ.le ((H i).pos _).le)

/-- **The Gaussian submodel `θ₀ + tv` for the data on a design**: regular for the van Trees inequality on `[-ρ, ρ]`
(`ρ` not depending on the design), with Fisher information `vᵀI_T(θ₀+tv)v`, and risk the Gaussian expectation. -/
theorem curve_56b {U : Set (EuclideanSpace ℝ (Fin p))} {θ0 : EuclideanSpace ℝ (Fin p)} (hU : U ∈ 𝓝 θ0)
    {Cf Mf : EuclideanSpace ℝ (Fin p) → ℝ} {δ : EuclideanSpace ℝ (Fin p) → ℝ → ℝ → ℝ}
    (H : ∀ θ ∈ U, TrDensityAt_56b f (Cf θ) (Mf θ) (δ θ) θ) (v : EuclideanSpace ℝ (Fin p)) :
    ∃ ρ > 0, (∀ t ∈ Icc (-ρ) ρ, θ0 + t • v ∈ U ∧ U ∈ 𝓝 (θ0 + t • v)) ∧
      ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x →
        ∃ q q' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, DensReg volume q q' ρ ∧
          ∀ t ∈ Icc (-ρ) ρ,
            fisherInfo volume q q' t = designInfo x (f (θ0 + t • v)) (scoreDir_56b f v (θ0 + t • v)) ∧
            ∀ (T : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ), riskE volume q T c t =
              ∫⁻ y, ENNReal.ofReal ((T y - c - t) ^ 2) ∂(multivariateGaussian 0 (specCov volume x (f (θ0 + t • v)))) := by
  obtain ⟨F, hF, hF'⟩ := (H θ0 (mem_of_mem_nhds hU)).deriv
  have hcv : Continuous fun t : ℝ => θ0 + t • v := by fun_prop
  have hnh : ∀ᶠ t : ℝ in 𝓝 0, U ∈ 𝓝 (θ0 + t • v) ∧ ∀ ω, DifferentiableAt ℝ (fun t => f t ω) (θ0 + t • v) ∧
      ‖fderiv ℝ (fun t => f t ω) (θ0 + t • v)‖ ≤ F ω := by
    have h1 : ∀ᶠ θ' in 𝓝 θ0, U ∈ 𝓝 θ' := eventually_mem_nhds_iff.2 hU
    have h2 := h1.and (hF'.mono fun θ' h => h.2)
    have h3 : Tendsto (fun t : ℝ => θ0 + t • v) (𝓝 0) (𝓝 θ0) := by
      simpa using hcv.tendsto 0
    exact h3.eventually h2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnh
  have hb : ∀ t : ℝ, |t| < r → U ∈ 𝓝 (θ0 + t • v) ∧ ∀ ω, DifferentiableAt ℝ (fun t => f t ω) (θ0 + t • v) ∧
      ‖fderiv ℝ (fun t => f t ω) (θ0 + t • v)‖ ≤ F ω := fun t ht =>
    hball t (by rwa [mem_ball, dist_zero_right, Real.norm_eq_abs])
  have hin : ∀ t : ℝ, |t| < r → θ0 + t • v ∈ U := fun t ht => mem_of_mem_nhds (hb t ht).1
  set fd : ℝ → Freq d → ℝ := fun t ω => fderiv ℝ (fun t => f t ω) (θ0 + t • v) v with hfd
  -- derivative in `t` and domination
  have hder : ∀ t : ℝ, |t| < r → ∀ ω, HasDerivAt (fun s : ℝ => f (θ0 + s • v) ω) (fd t ω) t := fun t ht ω => by
    have h1 : HasDerivAt (fun s : ℝ => θ0 + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add θ0
    exact ((hb t ht).2 ω).1.hasFDerivAt.comp_hasDerivAt t h1
  have hfdb : ∀ t : ℝ, |t| < r → ∀ ω, |fd t ω| ≤ F ω * ‖v‖ := fun t ht ω =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hb t ht).2 ω).2 (norm_nonneg _))
  have hfdm : ∀ t : ℝ, |t| < r → Measurable (fd t) := fun t ht =>
    measurable_dir_56b (by filter_upwards [(hb t ht).1] with θ' h using (H θ' h).meas) (fun ω => ((hb t ht).2 ω).1) v
  have hlip : ∀ s t : ℝ, |s| < r → |t| < r → ∀ ω, |f (θ0 + t • v) ω - f (θ0 + s • v) ω| ≤ F ω * ‖v‖ * |t - s| :=
    fun s t hs ht ω => by
      have h := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => f (θ0 + s • v) ω) (f' := fun s => fd s ω) (C := F ω * ‖v‖)
        (fun z hz => (hder z (by simpa [Real.norm_eq_abs] using hz) ω).hasDerivWithinAt)
        (fun z hz => hfdb z (by simpa [Real.norm_eq_abs] using hz) ω)
        (show s ∈ ball (0 : ℝ) r by simpa [Real.norm_eq_abs] using hs)
        (show t ∈ ball (0 : ℝ) r by simpa [Real.norm_eq_abs] using ht)
      simpa only [Real.norm_eq_abs] using h
  set r1 := r / 2
  set ρ := r / 4
  have hρ : 0 < ρ := by positivity
  have hρr : ∀ t ∈ Icc (-ρ) ρ, |t| ≤ r1 ∧ |t| < r := fun t ht => by
    have := abs_le.2 ht
    constructor <;> simp only [ρ, r1] at * <;> linarith
  refine ⟨ρ, hρ, fun t ht => ⟨hin t (hρr t ht).2, (hb t (hρr t ht).2).1⟩, fun {n} x hx => ?_⟩
  set S : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => specCov volume x (f (θ0 + t • v)) with hS
  -- the covariance curve is differentiable on `|t| < r`
  have hSd : ∀ t : ℝ, |t| < r → ∀ i j, HasDerivAt (fun s => S s i j) (specCov volume x (fd t) i j) t := by
    intro t ht i j
    have hε : 0 < r - |t| := by linarith
    have hin' : ∀ s ∈ ball (0 : ℝ) (r - |t|), |t + s| < r := fun s hs => by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hM := GaussianLean.hasDerivAt_specCov (μ := volume) x (w := fun s => f (θ0 + (t + s) • v)) (w' := fd t)
      (b := fun ω => F ω * ‖v‖) hε (fun s hs => (H _ (hin _ (hin' s hs))).meas.aestronglyMeasurable)
      (by simpa using (H _ (hin _ ht)).int) (hfdm t ht).aestronglyMeasurable (hF.mul_const _)
      (Eventually.of_forall fun ω s hs => by
        have := hlip t (t + s) ht (hin' s hs) ω
        simpa using this)
      (Eventually.of_forall fun ω => by
        have h2 : HasDerivAt (fun s : ℝ => f (θ0 + s • v) ω) (fd t ω) (t + 0) := by rw [add_zero]; exact hder t ht ω
        exact h2.comp_const_add t 0)
    have he : HasDerivAt (fun s => S (t + s) i j) (specCov volume x (fd t) i j) 0 := by
      have := (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM i) j)
      exact this
    have h4 : HasDerivAt (fun s => S (t + s) i j) (specCov volume x (fd t) i j) (t - t) := by rwa [sub_self]
    have h5 := h4.comp_sub_const t t
    simpa using h5
  -- the clamp to `[-r₁, r₁]`
  set cl : ℝ → ℝ := fun t => max (-r1) (min r1 t) with hcl
  have hr1 : 0 < r1 := by positivity
  have hclc : Continuous cl := by fun_prop
  have hclb : ∀ t, |cl t| ≤ r1 := fun t => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hr1r : r1 < r := by simp only [r1]; linarith
  have hclr : ∀ t, |cl t| < r := fun t => (hclb t).trans_lt hr1r
  have hclid : ∀ t ∈ Icc (-ρ) ρ, ∀ᶠ s in 𝓝 t, cl s = s := fun t ht => by
    have h1 : -r1 < t := by have := ht.1; simp only [ρ, r1] at *; linarith
    have h2 : t < r1 := by have := ht.2; simp only [ρ, r1] at *; linarith
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    simp only [cl]; rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
  set Sg : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => S (cl t)
  set Sg' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => specCov volume x (fd (cl t))
  have hpd : ∀ t, (Sg t).PosDef := fun t =>
    GaussianLean.specCov_posDef hx (H _ (hin _ (hclr t))).int (H _ (hin _ (hclr t))).pos
  have hSc : Continuous Sg := by
    refine continuous_matrix fun i j => continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.comp (f := cl) (g := fun s => S s i j) (hSd _ (hclr t) i j).continuousAt hclc.continuousAt
  have hS'm : ∀ i j, Measurable fun t => Sg' t i j := fun i j => by
    have e : (fun t => Sg' t i j) = fun t => _root_.deriv (fun s => S s i j) (cl t) := by
      funext t; exact (hSd _ (hclr t) i j).deriv.symm
    rw [e]
    exact (measurable_deriv _).comp hclc.measurable
  have hS'b : ∀ t ∈ Icc (-ρ) ρ, ∀ i j, |Sg' t i j| ≤ ∫ ω, F ω * ‖v‖ := fun t _ i j => by
    simp only [Sg', specCov, Matrix.of_apply]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hF.mul_const _) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 1 * |fd (cl t) ω| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ F ω * ‖v‖ := by rw [one_mul]; exact hfdb _ (hclr t) ω
  have hS'd : ∀ t ∈ Icc (-ρ) ρ, ∀ i j, HasDerivAt (fun s => Sg s i j) (Sg' t i j) t := fun t ht i j => by
    have e : cl t = t := (hclid t ht).self_of_nhds
    have h1 := hSd t (hρr t ht).2 i j
    have h2 : Sg' t i j = specCov volume x (fd t) i j := by simp only [Sg', e]
    rw [h2]
    exact h1.congr_of_eventuallyEq ((hclid t ht).mono fun s hs => by simp only [Sg, hs])
  have hsym : ∀ t, (Sg' t).transpose = Sg' t := fun t => specCov_symm _ _
  refine ⟨gq Sg, gq' Sg Sg', gaussCurve_densReg_56b hpd hSc hS'd hS'm hS'b hsym, fun t ht => ?_⟩
  have e : cl t = t := (hclid t ht).self_of_nhds
  refine ⟨?_, fun T c => ?_⟩
  · rw [gaussCurve_fisherInfo hpd hsym t]
    have e2 : (fun ω => scoreDir_56b f v (θ0 + t • v) ω * f (θ0 + t • v) ω) = fd t :=
      funext fun ω => (H _ (hin t (hρr t ht).2)).score_mul v ω
    simp only [gInfo, designInfo, Sg, Sg', S, e, e2]
  · rw [riskE_gaussCurve hpd]
    simp only [Sg, S, e]

end MLEJets.Bridge
#print axioms MLEJets.Bridge.curve_56b
