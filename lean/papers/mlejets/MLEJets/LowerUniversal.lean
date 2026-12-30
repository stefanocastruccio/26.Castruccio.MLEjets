import MLEJets.LowerTestVecC
import MLEJets.RatesPaper
import MLEJets.Skeleton.Part1

/-!
# `gd-cor:universal` on the concrete information

* `p2effInfo_le_diag`: `I^eff_n(θ_J) ≤ (I_n)_{JJ}` (`I_n ⪰ 0`).
* `ratesPaper_of_boundary`: the hypotheses of `gd-cor:rates` (`RatesPaper`) for `f₀` and the score symbol `s_J`,
  from `DensityRatio f₀`, `SlowVar f₀`, `f₀` even, `D` bounded with `|D̄| > 0`, and `gd-ass:boundary` (`s_J`
  bounded and differentiable).
* `info_JJ_upper`: `gd-cor:rates`(c) with `s_J² ≤ (A+η)|ω|^{-d}` beyond some radius (`gd-ass:boundary`):
  for every `ε > 0`, eventually `(I_n)_{JJ} ≤ (κ + ε)log n`, `κ = |D̄|A|S^{d-1}|/{2d(2π)^d}`.
* **`gd_cor_universal_P1`**: with the lower bound of `gd-thm:lower` (the conclusion of `gd_thm_lower_P1_boundary`),
  `(I_n)_{JJ}/log n → κ` and `I^eff_n/log n → κ`, when `X∞ = |D̄|/{2(2π)^d}`.
* **`gd_cor_universal_P1_boundary`**: the same, with `gd_thm_lower_P1_boundary` composed in.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- `I^eff(θ_J) ≤ I_{JJ}` for the concrete information. -/
theorem p2effInfo_le_diag (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (J : Fin q) (n : ℕ) :
    GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J ≤
      (C.toCovData hx hpos DrE).info n C.η0 J J := by
  have hbdd : BddBelow (Set.range fun w : {w : Fin q → ℝ // w J = 1} =>
      w.1 ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w.1)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact C.quad_info_nonneg hx hpos hdri n w.1⟩
  refine (ciInf_le hbdd ⟨Pi.single J 1, by simp⟩).trans (le_of_eq ?_)
  simp [dotProduct, mulVec, Pi.single_apply]

/-- `RatesPaper` for `f₀` and `s_J` from the boundary assumptions. -/
theorem ratesPaper_of_boundary [Nontrivial (Freq d)] {f : Freq d → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) (heven : ∀ ω, f (-ω) = f ω) (hfi : Integrable f) {D : Set (Freq d)}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) {g : Freq d → ℝ}
    (hg : Differentiable ℝ g) (hgb : ∃ C, ∀ ω, |g ω| ≤ C) :
    Partials19c.RatesPaper D f g Cf Mf := by
  obtain ⟨Cb, hCb⟩ := hgb
  have hgm : Measurable g := hg.continuous.measurable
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

/-- **Upper bound of `gd-cor:universal`** (`gd-cor:rates`(c)): on designs of `n` distinct points in a bounded `D`,
with `θ_J`'s score symbol `s_J` (`DrE n 0 η₀ ω e_J = s_J(ω)`) satisfying `gd-ass:boundary`, for every `ε > 0`
eventually `(I_n)_{JJ} ≤ (|D̄|A|S^{d-1}|/{2d(2π)^d} + ε)log n`. -/
theorem info_JJ_upper (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 ≤ A)
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hsJ : ∀ n ω, DrE n 0 C.η0 ω (Pi.single J 1) = s J ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0) (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (C.toCovData hx hpos DrE).info n C.η0 J J ≤
      ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) * Real.log n := by
  haveI : Nontrivial (Freq d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  intro ε hε
  have hfr : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  set c : ℝ := (volume (closure D)).toReal * Vd d / (2 * d * (2 * Real.pi) ^ d) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Vd d := by unfold Vd; positivity
    positivity
  set η : ℝ := ε / (2 * (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R, hR⟩ := hB.limJ η hη0
  have hs : ∀ ω : Freq d, max R 1 ≤ ‖ω‖ →
      s J ω ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(Module.finrank ℝ (Freq d) : ℝ)) := by
    intro ω hω
    rw [hfr]
    have h1 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hω)
    have h2 := (abs_le.1 (hR ω ((le_max_left _ _).trans hω))).2
    have hp : 0 < ‖ω‖ ^ d := pow_pos h1 d
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  have hRP := ratesPaper_of_boundary hf hii heven C.f0_int hD hvol (hB.diff J) (by
    obtain ⟨Cb, hCb⟩ := hB.bdd; exact ⟨Cb, fun ω => hCb J ω⟩)
  obtain ⟨N0, hN0⟩ := Partials19c.gd_cor_rates_c_paper hRP (add_nonneg hA hη0.le) (le_max_right R 1) hs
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
  filter_upwards [eventually_ge_atTop N0] with n hn
  have h := hN0 (C.x n) (by rw [hKn]; exact hn) (hx n) (hxD n)
  have eK : ((C.K n : ℕ) : ℝ) = n := by exact_mod_cast hKn n
  rw [eK] at h
  refine le_trans (le_of_eq ?_) h
  have hq := C.quad_info_eq_trace hx hpos hdri n (Pi.single J 1)
  have hsv : (fun ω => Bridge.P1CovData.sv DrE n C.η0 (Pi.single J 1) ω * C.f0 ω) = fun ω => s J ω * C.f0 ω := by
    funext ω; simp only [Bridge.P1CovData.sv, hsJ]
  rw [hsv] at hq
  have hl : Pi.single J (1 : ℝ) ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ Pi.single J 1) =
      (C.toCovData hx hpos DrE).info n C.η0 J J := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [← hl, hq, Partials19c.designInfo]
  ring

end MLEJets.Part1Lower

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`gd-cor:universal`** on the concrete information: from the lower bound of `gd-thm:lower` (input `hlow`, the
conclusion of `gd_thm_lower_P1_boundary` with `X∞ = |D̄|/{2(2π)^d}`) and the upper bound `info_JJ_upper`
(`gd-cor:rates`(c)), `(I_n)_{JJ}/log n → κ` and `I^eff_n(θ_J)/log n → κ`, `κ = |D̄|A|S^{d-1}|/{2d(2π)^d}`. -/
theorem gd_cor_universal_P1 (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A)
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hsJ : ∀ n ω, DrE n 0 C.η0 ω (Pi.single J 1) = s J ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0) (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D) {Xinf : ℝ}
    (hXinf : Xinf = (volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d))
    (hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J) :
    Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 (Xinf * (A * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 (Xinf * (A * Vd d) / d)) := by
  set κ := Xinf * (A * Vd d) / d with hκ
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hVd : 0 < Vd d := Vd_pos hd
  have hX0 : 0 < Xinf := by rw [hXinf]; positivity
  have hκ0 : 0 < κ := by positivity
  have hκeq : (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) = κ := by
    rw [hκ, hXinf]; field_simp
  have hup := info_JJ_upper hd J hB hA.le C hx hpos hdri hsJ hf hii heven hD hvol hKn hxD
  rw [hκeq] at hup
  refine GaussianLean.Skeleton.LK.gd_cor_universal (Ieff := fun n =>
      GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J)
    (IJJ := fun n => (C.toCovData hx hpos DrE).info n C.η0 J J) (ℓ := fun n : ℕ => Real.log n)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    (fun n => p2effInfo_le_diag C hx hpos hdri J n) (fun ε hε => ?_) hup
  filter_upwards [hlow (ε / κ) (by positivity)] with n hn
  refine le_trans (le_of_eq ?_) hn
  field_simp

/-- **`gd-cor:universal` from `gd-ass:boundary`, `ass:design` and Construction 2** (`gd_thm_lower_P1_boundary`
composed with `gd_cor_universal_P1`). Inputs beyond `gd_thm_lower_P1_boundary`: `n` distinct observation points in a
bounded `D` with `|D̄| > 0`, `f₀` even, the score symbol of `θ_J` is `s_J`, and `X∞ = |D̄|/{2(2π)^d}`. -/
theorem gd_cor_universal_P1_boundary (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (_ : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (_ : ∀ n ω, DrE n 0 C.η0 ω (Pi.single J 1) = s J ω) (_ : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {D K₂ : Set (EuclideanSpace ℝ (Fin d))} (_ : Bornology.IsBounded D) (_ : 0 < (volume (closure D)).toReal)
    (_ : ∀ n, C.K n = n) (_ : ∀ n j, C.x n j ∈ D) (_ : AssDesign D C.x) (_ : IsCompact K₂)
    (_ : K₂ ⊆ interior D) (_ : ∀ n, 0 < fillDist K₂ (C.x n)) {Xinf : ℝ}
    (_ : Xinf = (volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d))
    {a X : ℕ → ℝ} (_ : Tendsto a atTop (𝓝 0)) (_ : ∀ m, a m < 1)
    (_ : Tendsto X atTop (𝓝 Xinf)) (_ : ∀ j, 0 ≤ X j)
    (χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (_ : ∀ j, IsTaper (χ j)) (_ : ∀ j, ∃ x, χ j x ≠ 0)
    (c0 : ℕ → Fin d → ℝ) (Lc : ℕ → ℝ) (_ : ∀ j, 0 < Lc j)
    (_ : ∀ j, Function.support (χ j) ⊆ cube (c0 j) (Lc j)) (Bχ : ℕ → ℝ) (_ : ∀ j x, |χ j x| ≤ Bχ j)
    (_ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / ((2 * Real.pi) ^ d * Bχ j ^ 2) / 2)
    (_ : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (ρ ε' εU : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      (∀ n, 1 ≤ ρ n) ∧ Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧
      Constr2HypC C k e Wh' DrE J s γ C₀ (χ j) (Lc j) (fun n => fillDist K₂ (C.x n) ^ (-(1 - a m))) ρ ε' εU),
    Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 (Xinf * (A * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 (Xinf * (A * Vd d) / d)) := by
  obtain ⟨C₀, hC₀, hlow⟩ := gd_thm_lower_P1_boundary hd J hB hA C hDen
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  refine ⟨C₀, hC₀, fun hx hpos DrE hdrm hdri hsJ heven D K₂ hD hvol hKn hxD hdes hK₂ hK₂D hh Xinf hXinf a X ha ha1
    hX hX0 χ hχ hne c0 Lc hL hsupp Bχ hBχ hXχ hin => ?_⟩
  have hX0' : 0 < Xinf := by rw [hXinf]; positivity
  have hl := hlow hx hpos hdrm hdri hdes hK₂ hK₂D hh hX0' ha ha1 hX hX0 χ hχ hne c0 Lc hL hsupp Bχ hBχ hXχ hin
  exact gd_cor_universal_P1 hd J hB hA C hx hpos hdri hsJ hf hDen.slowVar heven hD hvol hKn hxD hXinf
    (fun ε hε => (hl ε hε).mono fun n hn => hn.2)

end MLEJets.Part1Lower
