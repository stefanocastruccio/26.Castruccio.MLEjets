import MLEJets.LowerConcrete
import AsymptoticStats.GaussianSubmodel

/-!
# Main-text `thm:designs` (Theorem `thm:main1`(a)) on the concrete Part 1 model

The concrete model is `Bridge.P1CovData`: `n` design points `C.x n`, covariances `Σₙ(u,η) = specCov(x, F n u η)`,
information `(I_n)_{ab} = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)` at `(0, η₀)` (`(C.toCovData hx hpos DrE).info n C.η0`).

* **(i)** `designs_i_concrete`: `(I_n)_{ττ} = K_n/2` for the leading term (`s_τ ≡ 1`), every design
  (`gd-thm:bound`(a), equality case).
* **(ii), upper bounds below the boundary order** `designs_ii_upper_concrete`: under `gd-ass:boundary`, for every
  term `a ≠ J` (`0 ≤ γ_a < d/2`), `(I_n)_{aa} ≤ C n^{1-2γ_a/d}` for every design of `n` distinct points of `D`
  (`gd-cor:rates`(b)).
* **(ii), boundary order** `designs_ii_boundary_concrete`: `(I_n)_{JJ}/log n → κ_J` and `I^eff_n/log n → κ_J`
  (`gd-cor:universal`, = `gd_cor_universal_P1_concrete`), with `κ_J = |D̄| A |B₁| /(2(2π)^d)` `= |D̄|A|S^{d-1}|/(2d(2π)^d)`.
* **(iii)** `designs_iii_concrete`: no measurable estimator of `θ_J`, on any design, has local minimax risk below
  `1/(κ_J log n)`: `lim_M liminf_n log n · sup_{|x|≤M(log n)^{-1/2}} E_{θ₀+x e_J}(θ̂_n - θ_{0J} - x)² ≥ 1/κ_J`
  (`gd-cor:minimax`, van Trees with the risk in `[0, ∞]`, `AsymptoticStats.GaussSub.gaussian_minimax_any`). Inputs beyond
  `gd-cor:universal`: differentiability of `t ↦ f_{θ₀+te_J}` with a local Lipschitz bound and an integrable
  dominating function for the derivative `Fd` (continuous in `t`), `Fd(0) = s_J f₀`, and the local stability of the
  information along the submodel, `I_n(θ₀ + x e_J)_{JJ} ≤ (1+ε) I_n(θ₀)_{JJ} + C_{ε,M}` for `|x| ≤ M(log n)^{-1/2}`
  (named input `hstab`; the paper obtains the uniform bound from `gd-thm:bound`, `gd-cor:rates`(c) and the continuity
  of `A(θ)`).
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper Set
open scoped InnerProductSpace RealInnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:designs`(i)** on the concrete model: if the score symbol of `τ` is `1` (`f_{θ} = e^τ f`), then
`(I_n)_{ττ} = K_n/2` for every design of `K_n` distinct points. -/
theorem designs_i_concrete (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (τ : Fin q)
    (hτ : ∀ n ω, DrE n 0 C.η0 ω (Pi.single τ 1) = 1) (n : ℕ) :
    (C.toCovData hx hpos DrE).info n C.η0 τ τ = (C.K n : ℝ) / 2 := by
  have hq := C.quad_info_eq_trace hx hpos hdri n (Pi.single τ 1)
  have hsv : (fun ω => Bridge.P1CovData.sv DrE n C.η0 (Pi.single τ 1) ω * C.f0 ω) = fun ω => 1 * C.f0 ω := by
    funext ω; simp only [Bridge.P1CovData.sv, hτ]
  rw [hsv] at hq
  have hl : Pi.single τ (1 : ℝ) ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ Pi.single τ 1) =
      (C.toCovData hx hpos DrE).info n C.η0 τ τ := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hpd : (specCov volume (C.x n) C.f0).PosDef :=
    specCov_posDef (hx n) C.f0_int C.f0_pos
  have hdet : IsUnit (specCov volume (C.x n) C.f0).det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  have h1 := (info_eq_of_const (C.x n) C.f0_int hdet 1).1
  rw [← hl, hq]
  linarith

/-- **`thm:designs`(ii), upper bound below the boundary order** (`gd-cor:rates`(b)) on the concrete model: under
`gd-ass:boundary`, for each term `a ≠ J` (`0 ≤ γ_a < d/2`) there is `C` with `(I_n)_{aa} ≤ C n^{1-2γ_a/d}` for every
`n ≥ 1` (designs of `n` distinct points of a bounded `D`, `|D̄| > 0`). -/
theorem designs_ii_upper_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A)
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0) (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D) (a : Fin q) (ha : a ≠ J) :
    ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 a a ≤ Cu * (n : ℝ) ^ (1 - 2 * γ a / d) := by
  haveI : Nontrivial (Freq d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfr : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  obtain ⟨hγ0, hγd⟩ := hB.γa a ha
  obtain ⟨Ce, hCe⟩ := hB.env
  have hRP := ratesPaper_of_boundary hf hii heven C.f0_int hD hvol (hB.diff a) (by
    obtain ⟨Cb, hCb⟩ := hB.bdd; exact ⟨Cb, fun ω => hCb a ω⟩)
  have hs : ∀ ω : Freq d, 1 ≤ ‖ω‖ → s a ω ^ 2 ≤ Ce ^ 2 * ‖ω‖ ^ (-2 * γ a) := by
    intro ω hω
    have h0 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos hω
    have h1 := hCe a ha ω
    have hw : wP (γ a) ω ≤ ‖ω‖ ^ (-γ a) := by
      unfold wP
      exact Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith)
    have hwn : 0 ≤ wP (γ a) ω := by unfold wP; positivity
    have hCe0 : 0 ≤ Ce := by
      have := (abs_nonneg (s a ω)).trans h1
      by_contra hneg; push Not at hneg
      have : Ce * wP (γ a) ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hwn
      have hwp : 0 < wP (γ a) ω := by unfold wP; positivity
      nlinarith [mul_neg_of_neg_of_pos hneg hwp]
    have h2 : |s a ω| ≤ Ce * ‖ω‖ ^ (-γ a) := h1.trans (mul_le_mul_of_nonneg_left hw hCe0)
    have h3 : s a ω ^ 2 ≤ (Ce * ‖ω‖ ^ (-γ a)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have e : (Ce * ‖ω‖ ^ (-γ a)) ^ 2 = Ce ^ 2 * ‖ω‖ ^ (-2 * γ a) := by
      rw [mul_pow, ← Real.rpow_natCast (‖ω‖ ^ (-γ a)), ← Real.rpow_mul h0.le]; congr 2; push_cast; ring
    linarith
  obtain ⟨Cu, hCu⟩ := Partials19c.gd_cor_rates_b_paper hRP (sq_nonneg Ce) le_rfl hγ0
    (by rw [hfr]; linarith) hs
  refine ⟨Cu, fun n hn => ?_⟩
  have h := hCu (C.x n) (by rw [hKn]; exact hn) (hx n) (hxD n)
  have eK : ((C.K n : ℕ) : ℝ) = n := by exact_mod_cast hKn n
  rw [eK, hfr] at h
  refine le_trans (le_of_eq ?_) h
  have hq := C.quad_info_eq_trace hx hpos hdri n (Pi.single a 1)
  have hsv : (fun ω => Bridge.P1CovData.sv DrE n C.η0 (Pi.single a 1) ω * C.f0 ω) = fun ω => s a ω * C.f0 ω := by
    funext ω; simp only [Bridge.P1CovData.sv, hDs]
  rw [hsv] at hq
  have hl : Pi.single a (1 : ℝ) ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ Pi.single a 1) =
      (C.toCovData hx hpos DrE).info n C.η0 a a := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [← hl, hq, Partials19c.designInfo]
  ring

/-- **`thm:designs`(ii), boundary order** (`gd-cor:universal`; `gd_cor_universal_P1_concrete`). -/
theorem designs_ii_boundary_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) :
    Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d)) :=
  gd_cor_universal_P1_concrete hd J hB hA hseven C hDen heven hx hpos hdrm hdri hDs hD hfr hvol hKn hxD hdes

/-! ## (iii): the minimax bound for arbitrary estimators -/

/-- The covariance along the submodel `θ₀ + t e_J`: `Σₙ(t e_J, η₀)`. -/
abbrev curveSig (C : Bridge.P1CovData q N d) (J : Fin q) (n : ℕ) (t : ℝ) :
    Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  C.Sig n (t • Pi.single J 1) C.η0

open scoped Matrix.Norms.L2Operator in
/-- Entrywise derivative of `t ↦ Σₙ(t e_J, η₀)` from the derivative `Fd n x` of `t ↦ f_{θ₀ + t e_J}` at `x`
(differentiation under the integral, `hasDerivAt_specCov`, with a local Lipschitz bound). -/
theorem hasDerivAt_curveSig (C : Bridge.P1CovData q N d) (J : Fin q) {Fd : ℕ → ℝ → E → ℝ}
    (hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hFdm : ∀ n x, Measurable (Fd n x))
    (hlip : ∀ n x, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |C.F n ((x + t) • Pi.single J 1) C.η0 ω - C.F n (x • Pi.single J 1) C.η0 ω| ≤ b ω * |t|)
    (n : ℕ) (x : ℝ) (i j : Fin (C.K n)) :
    HasDerivAt (fun t => curveSig C J n t i j) (specCov volume (C.x n) (Fd n x) i j) x := by
  obtain ⟨ε, hε, b, hb, hbl⟩ := hlip n x
  have h0 := hasDerivAt_specCov (μ := volume) (C.x n) (w := fun t => C.F n ((x + t) • Pi.single J 1) C.η0)
    (w' := Fd n x) hε (fun t _ => (C.F_meas n _ _).aestronglyMeasurable)
    (by show Integrable (C.F n ((x + 0) • Pi.single J 1) C.η0); rw [add_zero]; exact C.F_int n _ _)
    (hFdm n x).aestronglyMeasurable hb
    (Eventually.of_forall fun ω t ht => by
      show |C.F n ((x + t) • Pi.single J 1) C.η0 ω - C.F n ((x + 0) • Pi.single J 1) C.η0 ω| ≤ b ω * |t|
      rw [add_zero]; exact hbl ω t ht)
    (Eventually.of_forall fun ω =>
      HasDerivAt.comp_const_add x 0 (by rw [add_zero]; exact hFd n x ω))
  have h1 := GaussianLean.Density.hasDerivAt_entry_of_hasDerivAt h0 i j
  have h2 := HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact h1)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show C.Sig n (t • Pi.single J 1) C.η0 i j =
    specCov volume (C.x n) (C.F n ((x + (t - x)) • Pi.single J 1) C.η0) i j
  rw [add_sub_cancel]; rfl

/-- **`thm:designs`(iii)** on the concrete model (`gd-cor:minimax`, any measurable estimator, any design):
`lim_M liminf_n log n · sup_{|x|≤M(log n)^{-1/2}} E_{θ₀+xe_J}(θ̂_n - θ_{0J} - x)² ≥ 1/κ_J`,
`κ_J = |D̄| A |B₁|/(2(2π)^d)` (`= |D̄|A|S^{d-1}|/(2d(2π)^d)`), the risk being the `[0, ∞]`-valued integral under
the Gaussian law `N(0, Σₙ(x e_J, η₀))` of the data on the design. -/
theorem designs_iii_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A)
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hsJ : ∀ n ω, DrE n 0 C.η0 ω (Pi.single J 1) = s J ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0) (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    {Fd : ℕ → ℝ → E → ℝ}
    (hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hFdm : ∀ n x, Measurable (Fd n x)) (hFdc : ∀ n ω, Continuous fun x => Fd n x ω)
    (hdom : ∀ n, ∃ B : E → ℝ, Integrable B ∧ ∀ x ω, |Fd n x ω| ≤ B ω)
    (hlip : ∀ n x, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |C.F n ((x + t) • Pi.single J 1) C.η0 ω - C.F n (x • Pi.single J 1) C.η0 ω| ≤ b ω * |t|)
    (hFd0 : ∀ n ω, Fd n 0 ω = s J ω * C.f0 ω)
    (hstab : ∀ M > 0, ∀ ε > 0, ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
        AsymptoticStats.GaussSub.gInfo (curveSig C J n) (fun t => specCov volume (C.x n) (Fd n t)) x ≤
          (1 + ε) * AsymptoticStats.GaussSub.gInfo (curveSig C J n) (fun t => specCov volume (C.x n) (Fd n t)) 0 + C')
    {θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ} (hT : ∀ n, Measurable (θhat n)) (θ0 : ℝ)
    {c : ℝ} (hc : c < 1 / ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d))) :
    ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
        ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
          ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
            (C.Sig n (x • Pi.single J 1) C.η0)) := by
  set κ := (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) with hκ
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hκ0 : 0 < κ := by have := Vd_pos hd; positivity
  set Sd : ∀ n, ℝ → Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := fun n t => specCov volume (C.x n) (Fd n t) with hSd
  have hpd : ∀ n t, (curveSig C J n t).PosDef := fun n t =>
    specCov_posDef (hx n) (C.F_int n _ _) (hpos n _ _)
  have hdv := hasDerivAt_curveSig C J hFd hFdm hlip
  have hcont : ∀ n, Continuous (Sd n) := fun n => by
    obtain ⟨B, hBi, hBb⟩ := hdom n
    refine continuous_matrix fun i j => ?_
    simp only [hSd, specCov, Matrix.of_apply]
    refine continuous_of_dominated (bound := B) (fun t => ?_) (fun t => Eventually.of_forall fun ω => ?_) hBi
      (Eventually.of_forall fun ω => ?_)
    · exact ((by fun_prop : Continuous fun ω : E => Real.cos ⟪ω, C.x n i - C.x n j⟫).measurable.mul
        (hFdm n t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hBb t ω)
    · exact continuous_const.mul (hFdc n ω)
  have hsym : ∀ n t, (Sd n t)ᵀ = Sd n t := fun n t => specCov_symm _ _
  -- the information at `x = 0` is `(I_n)_{JJ}`
  have hI0 : ∀ n, AsymptoticStats.GaussSub.gInfo (curveSig C J n) (Sd n) 0 = (C.toCovData hx hpos DrE).info n C.η0 J J := by
    intro n
    have hq := C.quad_info_eq_trace hx hpos hdri n (Pi.single J 1)
    have hsv : (fun ω => Bridge.P1CovData.sv DrE n C.η0 (Pi.single J 1) ω * C.f0 ω) = Fd n 0 := by
      funext ω; simp only [Bridge.P1CovData.sv, hsJ, hFd0]
    rw [hsv] at hq
    have hl : Pi.single J (1 : ℝ) ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ Pi.single J 1) =
        (C.toCovData hx hpos DrE).info n C.η0 J J := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hS0 : curveSig C J n 0 = specCov volume (C.x n) C.f0 := by
      simp [curveSig, Bridge.P1CovData.Sig, C.F_zero]
    rw [← hl, hq, AsymptoticStats.GaussSub.gInfo, hS0]
    ring
  have hup := info_JJ_upper hd J hB hA.le C hx hpos hdri hsJ hf hii heven hD hvol hKn hxD
  have hrate : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine AsymptoticStats.GaussSub.gaussian_minimax_any (Sig := fun n => curveSig C J n) (Sig' := Sd) (fun n => hpd n)
    (fun n x i j => hdv n x i j) hcont hsym hT hκ0 hrate ?_ hc
  intro M hM ε hε
  -- `(1+ε₁)(κ+ε₂) ≤ (1+ε)κ` with `ε₁ = ε/3`, `ε₂ = εκ/3/(1+ε/3)`
  set ε₁ := ε / 3 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set ε₂ := ε * κ / 3 / (1 + ε₁) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  obtain ⟨C', hC'⟩ := hstab M hM ε₁ hε₁0
  refine ⟨C', ?_⟩
  filter_upwards [hC', hup ε₂ hε₂0, eventually_ge_atTop 1] with n h1 h2 hn x hxM
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h3 := h1 x hxM
  rw [hI0 n] at h3
  have key : (1 + ε₁) * ((κ + ε₂) * Real.log n) ≤ (1 + ε) * κ * Real.log n := by
    have e : (1 + ε₁) * (κ + ε₂) = κ + ε₁ * κ + ε * κ / 3 := by
      rw [hε₂]; field_simp
    have : (1 + ε₁) * (κ + ε₂) ≤ (1 + ε) * κ := by
      rw [e, hε₁]; nlinarith
    nlinarith
  have h4 : (1 + ε₁) * (C.toCovData hx hpos DrE).info n C.η0 J J ≤ (1 + ε₁) * ((κ + ε₂) * Real.log n) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

end MLEJets.Part1Lower
