import MLEJets.DesignsConcrete
import MLEJets.RatesUnif

/-!
# Main-text `thm:designs`(iii) on the concrete Part 1 model, from the hypotheses of `gd-cor:minimax`

`designs_iii_concrete` carried the named input `hstab` (local stability of the information along the
submodel). Here it is removed: the information along the submodel `θ₀ + x e_J` is bounded uniformly in `x` by
`gd-cor:rates`(c) made uniform over the family `f_{θ₀+xe_J}` (`gd_cor_rates_c_unif`), exactly as in the proof of
`gd-cor:minimax`. The hypotheses are those of `gd-cor:minimax` on the submodel, for `|x| ≤ δ₀`:

* `ass:tr-density`(i) with the same `C_f`, `M_f` (`DensityRatio`), `f` even, and (ii) with the same `δ_R`;
* the score symbol `s_x = ∂_x log f_{θ₀+xe_J}` bounded by one constant (so `∫_{|ω|<ρ₀}s_x²` is bounded uniformly);
* `s_x² ≤ A(x)|ω|^{-d}` beyond a common `ρ₀` with `A(x) → A = A(θ₀)` (stated as: for every `η > 0`, for `|x|` small,
  `s_x² ≤ (A+η)|ω|^{-d}` beyond some `ρ`), `A > 0` the boundary constant of `θ_J`.

* `ratesPaper_of_bdd`: `RatesPaper` for a density and a measurable bounded score;
* `info_curve_unif`: `sup_{|x| ≤ δ_n} (I_n(θ₀+xe_J))_{JJ} ≤ (κ_J + ε) log n` for every `δ_n → 0`, uniformly over designs;
* **`designs_iii_paper`**: `thm:designs`(iii) for every measurable estimator on every design.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper Set
open scoped InnerProductSpace RealInnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `RatesPaper` (`ass:tr-density`(i)–(iii) for `(f, s)`) for a density with `DensityRatio`, `SlowVar`, even and
integrable, and a measurable bounded score symbol `g`. -/
theorem ratesPaper_of_bdd [Nontrivial (Freq d)] {f : Freq d → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) (heven : ∀ ω, f (-ω) = f ω) (hfi : Integrable f) {D : Set (Freq d)}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) {g : Freq d → ℝ}
    (hgm : Measurable g) {Cb : ℝ} (hCb : ∀ ω, |g ω| ≤ Cb) :
    Partials19c.RatesPaper D f g Cf Mf := by
  refine ⟨hD, hvol, le_trans zero_le_one hf.one_le_Cf, hf.pos, heven, hf.meas, hgm, fun ω ζ => ?_,
    fun R η hη => ?_, hfi, ?_, ?_⟩
  · have := hf.ratio ω (ω - ζ); rwa [sub_sub_cancel] at this
  · obtain ⟨ρ, hρ⟩ := hii R η hη
    exact ⟨ρ, fun ω hω ζ hζ => by
      have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
  · refine (hfi.const_mul Cb).mono' ((hgm.mul hf.meas).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf.pos ω)]
    exact mul_le_mul_of_nonneg_right (hCb ω) (hf.pos ω).le
  · refine (hfi.const_mul (Cb ^ 2)).mono' (((hgm.pow_const 2).mul hf.meas).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf.pos ω), abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (hf.pos ω).le
    have h := hCb ω
    have : 0 ≤ Cb := (abs_nonneg _).trans h
    nlinarith [abs_nonneg (g ω), sq_abs (g ω)]

/-- `∫_{|ω|<ρ} g² ≤ C_b²|B_ρ|` for `|g| ≤ C_b`. -/
lemma lintegral_ball_sq_le {g : Freq d → ℝ} {Cb : ℝ} (hCb : ∀ ω, |g ω| ≤ Cb) (ρ : ℝ) :
    (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ}, ENNReal.ofReal (g ω ^ 2)).toReal ≤
      (ENNReal.ofReal (Cb ^ 2) * volume (Metric.ball (0 : Freq d) ρ)).toReal := by
  have hS : {ω : Freq d | ‖ω‖ < ρ} = Metric.ball 0 ρ := by ext ω; simp
  have hle : ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ}, ENNReal.ofReal (g ω ^ 2) ≤
      ENNReal.ofReal (Cb ^ 2) * volume (Metric.ball (0 : Freq d) ρ) := by
    rw [hS]
    refine (setLIntegral_mono measurable_const fun ω _ => ENNReal.ofReal_le_ofReal ?_).trans
      (setLIntegral_const _ _).le
    have h := hCb ω
    have : 0 ≤ Cb := (abs_nonneg _).trans h
    nlinarith [abs_nonneg (g ω), sq_abs (g ω)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hle

/-- The density along the submodel, `f_{θ₀ + x e_J}` at sample size `n`. -/
abbrev fCurve (C : Bridge.P1CovData q N d) (J : Fin q) (n : ℕ) (x : ℝ) : E → ℝ :=
  C.F n (x • Pi.single J 1) C.η0

/-- **Uniform information bound along the submodel** (proof of `gd-cor:minimax`): under the hypotheses of
`gd-cor:minimax` on `|x| ≤ δ₀`, for every `ε > 0` there are `δ > 0` and `N` such that for all `n ≥ N` and `|x| ≤ δ`,
`½tr(Σ_x⁻¹Σ'_xΣ_x⁻¹Σ'_x) ≤ (κ_J + ε) log n`, `Σ_x = Σₙ(xe_J, η₀)`, `Σ'_x = specCov(Fd n x)`. -/
theorem info_curve_unif (hd : 0 < d) (J : Fin q) {A : ℝ} (hA : 0 < A)
    (C : Bridge.P1CovData q N d) {Fd : ℕ → ℝ → E → ℝ} (hFdm : ∀ n x, Measurable (Fd n x))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hx : ∀ n, Function.Injective (C.x n)) (hxD : ∀ n j, C.x n j ∈ D)
    {δ₀ Cf Mf : ℝ} (hδ₀ : 0 < δ₀)
    (hUf : ∀ n x, |x| ≤ δ₀ → DensityRatio (fCurve C J n x) Cf Mf)
    (hUeven : ∀ n x, |x| ≤ δ₀ → ∀ ω, fCurve C J n x (-ω) = fCurve C J n x ω)
    (hUslow : ∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω ζ : E, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C J n x ω ≤ (1 + η) * fCurve C J n x (ω + ζ))
    (hUbdd : ∃ B : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ B)
    (hUA : ∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E, ρ ≤ ‖ω‖ →
      (Fd n x ω / fCurve C J n x ω) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ x, |x| ≤ δ →
      AsymptoticStats.GaussSub.gInfo (curveSig C J n) (fun t => specCov volume (C.x n) (Fd n t)) x ≤
        ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) * Real.log n := by
  haveI : Nontrivial (Freq d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfr : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  set c : ℝ := (volume (closure D)).toReal * Vd d / (2 * d * (2 * Real.pi) ^ d) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Vd d := by unfold Vd; positivity
    positivity
  set η : ℝ := ε / (2 * (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, ρ₁, hρ₁⟩ := hUA η hη0
  obtain ⟨B, hB⟩ := hUbdd
  set δ := min δ₁ δ₀ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₀
  set ι := {p : ℕ × ℝ // |p.2| ≤ δ}
  have hι0 : ∀ i : ι, |i.1.2| ≤ δ₀ := fun i => i.2.trans (min_le_right _ _)
  have hι1 : ∀ i : ι, |i.1.2| ≤ δ₁ := fun i => i.2.trans (min_le_left _ _)
  set f : ι → Freq d → ℝ := fun i => fCurve C J i.1.1 i.1.2 with hfdef
  set s : ι → Freq d → ℝ := fun i ω => Fd i.1.1 i.1.2 ω / fCurve C J i.1.1 i.1.2 ω with hsdef
  have hsm : ∀ i, Measurable (s i) := fun i => (hFdm _ _).div (hUf _ _ (hι0 i)).meas
  have hH : ∀ i, Partials19c.RatesPaper D (f i) (s i) Cf Mf := fun i =>
    ratesPaper_of_bdd (hUf _ _ (hι0 i)) (fun R η hη => by
        obtain ⟨ρ, hρ⟩ := hUslow R η hη
        exact ⟨ρ, fun ω ζ hω hζ => hρ _ _ (hι0 i) ω ζ hω hζ⟩)
      (hUeven _ _ (hι0 i)) (C.F_int _ _ _) hD hvol (hsm i) (fun ω => hB _ _ (hι0 i) ω)
  have hCF : 0 ≤ Cf := by
    have := (hUf (0 : ℕ) (0 : ℝ) (by rw [abs_zero]; exact hδ₀.le)).one_le_Cf
    linarith
  have hslowU : Christoffel.SlowUnif f := by
    intro R η' hη'
    obtain ⟨ρ, hρ⟩ := hUslow R η' hη'
    refine ⟨ρ, fun i ω hω ζ hζ => ?_⟩
    have := hρ i.1.1 i.1.2 (hι0 i) ω (-ζ) hω (by rwa [norm_neg])
    rwa [← sub_eq_add_neg] at this
  set ρ₀ := max ρ₁ 1
  have hs : ∀ i, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s i ω ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(Module.finrank ℝ (Freq d) : ℝ)) := by
    intro i ω hω
    rw [hfr]
    exact hρ₁ _ _ (hι1 i) ω ((le_max_left _ _).trans hω)
  obtain ⟨N0, hN0⟩ := Partials19c.gd_cor_rates_c_unif hH hD hvol hCF hslowU (add_nonneg hA.le hη0.le)
    (le_max_right ρ₁ 1) hs (fun i => lintegral_ball_sq_le (fun ω => hB _ _ (hι0 i) ω) ρ₀)
    ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) (by
      rw [hfr]
      have e : (volume (closure D)).toReal * (A + η) * (d * volume.real (Metric.ball (0 : Freq d) 1)) /
          (2 * d * (2 * Real.pi) ^ d) =
          (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) + c * η := by
        simp only [hc, Vd]; ring
      rw [e]
      have : c * η < ε := by
        rw [hη, mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith)
  refine ⟨δ, hδ0, N0, fun n hn y hy => ?_⟩
  have h := hN0 ⟨(n, y), hy⟩ (C.x n) (by rw [hKn]; exact hn) (hx n) (hxD n)
  have eK : ((C.K n : ℕ) : ℝ) = n := by exact_mod_cast hKn n
  rw [eK] at h
  refine le_trans (le_of_eq ?_) h
  have hsf : (fun ω => s ⟨(n, y), hy⟩ ω * f ⟨(n, y), hy⟩ ω) = Fd n y := by
    funext ω
    exact div_mul_cancel₀ _ ((hUf n y (hι0 ⟨(n, y), hy⟩)).pos ω).ne'
  rw [Partials19c.designInfo, hsf]
  rfl

/-- **`thm:designs`(iii)** on the concrete model, from the hypotheses of `gd-cor:minimax` (no stability input):
for every measurable estimator `θ̂_n` of the data on any design of `n` points of `D`,
`lim_M liminf_n log n · sup_{|x|≤M(log n)^{-1/2}} E_{θ₀+xe_J}(θ̂_n - θ_{0J} - x)² ≥ 1/κ_J`,
`κ_J = |D̄| A |B₁|/(2(2π)^d)` (`= |D̄|A|S^{d-1}|/(2d(2π)^d)`), the risk being the `[0, ∞]`-valued integral under
`N(0, Σₙ(x e_J, η₀))`. Hypotheses on the submodel `|x| ≤ δ₀`: `ass:tr-density`(i)–(ii) with the same constants,
bounded score symbol `s_x = Fd n x / f_x`, `s_x² ≤ (A+η)|ω|^{-d}` beyond some `ρ(η)` for `|x| ≤ δ(η)`
(`A(θ)` continuous at `θ₀`, `A(θ₀) = A`); differentiability of `t ↦ f_{θ₀+te_J}` with a local Lipschitz bound and an
integrable dominating function for the derivative `Fd` locally in `t` (`Fd` continuous in `t`). -/
theorem designs_iii_paper (hd : 0 < d) (J : Fin q) {A : ℝ} (hA : 0 < A)
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    {Fd : ℕ → ℝ → E → ℝ}
    (hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hFdm : ∀ n x, Measurable (Fd n x)) (hFdc : ∀ n ω, Continuous fun x => Fd n x ω)
    (hdom : ∀ n x₀, ∃ ε > 0, ∃ B : E → ℝ, Integrable B ∧ ∀ x ∈ Metric.ball x₀ ε, ∀ ω, |Fd n x ω| ≤ B ω)
    (hlip : ∀ n x, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |C.F n ((x + t) • Pi.single J 1) C.η0 ω - C.F n (x • Pi.single J 1) C.η0 ω| ≤ b ω * |t|)
    {δ₀ Cf Mf : ℝ} (hδ₀ : 0 < δ₀)
    (hUf : ∀ n x, |x| ≤ δ₀ → DensityRatio (fCurve C J n x) Cf Mf)
    (hUeven : ∀ n x, |x| ≤ δ₀ → ∀ ω, fCurve C J n x (-ω) = fCurve C J n x ω)
    (hUslow : ∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω ζ : E, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C J n x ω ≤ (1 + η) * fCurve C J n x (ω + ζ))
    (hUbdd : ∃ B : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ B)
    (hUA : ∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E, ρ ≤ ‖ω‖ →
      (Fd n x ω / fCurve C J n x ω) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ)))
    {θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ} (hT : ∀ n, Measurable (θhat n)) (θ0 : ℝ)
    {c : ℝ} (hc : c < 1 / ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d))) :
    ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
        ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
          ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
            (C.Sig n (x • Pi.single J 1) C.η0)) := by
  set κ := (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) with hκ
  have hκ0 : 0 < κ := by have := Vd_pos hd; positivity
  set Sd : ∀ n, ℝ → Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := fun n t => specCov volume (C.x n) (Fd n t) with hSd
  have hpd : ∀ n t, (curveSig C J n t).PosDef := fun n t =>
    specCov_posDef (hx n) (C.F_int n _ _) (hpos n _ _)
  have hdv := hasDerivAt_curveSig C J hFd hFdm hlip
  have hcont : ∀ n, Continuous (Sd n) := fun n => by
    refine continuous_matrix fun i j => continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨ε, hε, B, hBi, hBb⟩ := hdom n x₀
    simp only [hSd, specCov, Matrix.of_apply]
    have hev : ∀ᶠ t in 𝓝 x₀, t ∈ Metric.ball x₀ ε := Metric.ball_mem_nhds x₀ hε
    refine continuousAt_of_dominated (bound := B) (Eventually.of_forall fun t => ?_)
      (hev.mono fun t ht => Eventually.of_forall fun ω => ?_) hBi
      (Eventually.of_forall fun ω => ?_)
    · exact ((by fun_prop : Continuous fun ω : E => Real.cos ⟪ω, C.x n i - C.x n j⟫).measurable.mul
        (hFdm n t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hBb t ht ω)
    · exact (continuous_const.mul (hFdc n ω)).continuousAt
  have hsym : ∀ n t, (Sd n t)ᵀ = Sd n t := fun n t => specCov_symm _ _
  have hrate : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine AsymptoticStats.GaussSub.gaussian_minimax_any (Sig := fun n => curveSig C J n) (Sig' := Sd) (fun n => hpd n)
    (fun n x i j => hdv n x i j) hcont hsym hT hκ0 hrate ?_ hc
  intro M hM ε hε
  obtain ⟨δ, hδ, N0, hN0⟩ := info_curve_unif hd J hA C hFdm hD hvol hKn hx hxD hδ₀ hUf hUeven hUslow hUbdd hUA
    (mul_pos hε hκ0)
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop N0, hrate.eventually_ge_atTop ((M / δ) ^ 2)] with n hn hlogn y hy
  have hMδ : 0 ≤ M / δ := by positivity
  have hsq : M / δ ≤ √(Real.log n) := Real.le_sqrt_of_sq_le hlogn
  have hsqpos : 0 < √(Real.log n) := lt_of_lt_of_le (by positivity) hsq
  have hyδ : |y| ≤ δ := by
    refine (abs_le.2 ⟨by linarith [hy.1], hy.2⟩).trans ?_
    rw [div_le_iff₀ hsqpos]
    rw [div_le_iff₀ hδ] at hsq
    linarith
  have h := hN0 n hn y hyδ
  have e : (κ + ε * κ) * Real.log n = (1 + ε) * κ * Real.log n + 0 := by ring
  rw [← e]
  exact h

end MLEJets.Part1Lower
