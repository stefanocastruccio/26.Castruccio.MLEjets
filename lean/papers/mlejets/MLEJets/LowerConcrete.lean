import MLEJets.Constr2Concrete
import MLEJets.LowerUniform
import MLEJets.LowerUniversal
import MLEJets.LowerEnvSys
import GaussianLean.Fourier.TaperInterior

/-!
# `gd-thm:lower` and `gd-cor:universal` on the concrete Part 1 model, end to end

`gd_thm_lower_P1_concrete`: from `gd-ass:boundary` (`BoundaryScoreAss`, `BoundaryDensityAss`), `ass:design`
(`AssDesign`), `f₀` even, the score symbols `s_b` even (real field) and equal to the symbols of `DrE` at `η₀`, and a
taper sequence `χ_j` (`|χ_j| ≤ 1`, closed support in `D°`, `X_j ≤ ∫χ_j²/(2(2π)^d)`, `X_j → X_∞ > 0`), the lower
bound of `gd-thm:lower` holds. Construction 2 (`Constr2HypC`) is discharged by `constr2HypC_concrete` on
`K₂ = cthickening_δ(supp χ_j) ⊆ D°`, with the LPR degree `m + d + ⌈β⌉`, `a_m = closeExp d (m + d + ⌈β⌉) → 0`,
`h_n = max(h_n(K₂), (n+1)^{-2})`, `K_n = h_n^{-(1-a_m)}`, `ρ_n = max(1, log n)`. The envelope constant `C₀` of
`envSys_pow` is positive (`envSys_pow_const_pos`).

`gd_cor_universal_P1_concrete`: for `D` bounded with `|∂D| = 0` and `|D̄| > 0`, `n` design points in `D`, the
tapers are produced (`exists_taper_interior`), and `(I_n)_JJ/log n → κ`, `I^eff_n/log n → κ`,
`κ = |D̄|A|S^{d-1}|/{2d(2π)^d}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper
  GaussianLean.WeightedL2 MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On a bounded set, the fill distance of a nonempty design is attained pointwise: every `z ∈ K` is within
`h(K, T)` of a design point. -/
lemma exists_dist_le_fillDist {K : Set E} (hK : Bornology.IsBounded K) {k : ℕ} (hk : 0 < k) (y : Fin k → E) :
    ∀ z ∈ K, ∃ i, dist (y i) z ≤ fillDist K y := by
  intro z hz
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => dist z (y i))
  refine ⟨i, ?_⟩
  rw [dist_comm, hi]
  refine le_csSup ?_ ⟨z, hz, rfl⟩
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine ⟨R + ‖y ⟨0, hk⟩‖, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  refine (ciInf_le (Finite.bddBelow_range _) ⟨0, hk⟩).trans ?_
  have := hR hw
  rw [Metric.mem_closedBall, dist_zero_right] at this
  calc dist w (y ⟨0, hk⟩) ≤ ‖w‖ + ‖y ⟨0, hk⟩‖ := dist_le_norm_add_norm _ _
    _ ≤ R + ‖y ⟨0, hk⟩‖ := by linarith

/-- `log(1/h_n) ≥ (1/d − o)log n` with `h_n > 0` forces `h_n → 0`. -/
lemma tendsto_zero_of_log_bound (hd : 0 < d) {h oh : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hoh : Tendsto oh atTop (𝓝 0))
    (hlog : ∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) :
    Tendsto h atTop (𝓝 0) := by
  have hd' : (0 : ℝ) < 1 / d := by positivity
  have h1 : Tendsto (fun n => 1 / (d : ℝ) - oh n) atTop (𝓝 (1 / d)) := by
    simpa using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub hoh
  have h2 : Tendsto (fun n : ℕ => (1 / (d : ℝ) - oh n) * Real.log n) atTop atTop :=
    h1.pos_mul_atTop hd' (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := tendsto_atTop_mono' _ hlog h2
  have h4 : Tendsto (fun n => 1 / h n) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp h3).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (by have := hh n; positivity)
  refine (tendsto_inv_atTop_zero.comp h4).congr fun n => ?_
  simp

/-- `ρ_n = max(1, log n)`: `ρ_n → ∞` and `log ρ_n / log n → 0`. -/
lemma rhoLog_props :
    (∀ n : ℕ, 1 ≤ max 1 (Real.log n)) ∧ Tendsto (fun n : ℕ => max 1 (Real.log n)) atTop atTop ∧
      Tendsto (fun n : ℕ => Real.log (max 1 (Real.log n)) / Real.log n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => le_max_left _ _, tendsto_atTop_mono (fun n => le_max_right _ _) hlog, ?_⟩
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    refine (this.comp hlog).congr fun n => ?_
    simp
  refine hll.congr' ?_
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  rw [max_eq_right hn]

set_option maxHeartbeats 1000000 in
/-- **`gd-thm:lower` on the concrete information, end to end.** Hypotheses: `gd-ass:boundary` (score part
`BoundaryScoreAss` with `A > 0`, density part `BoundaryDensityAss`), `f₀` even and the score symbols even (real
field), the symbols of `DrE` at `η₀` equal to `s`, `ass:design` (`AssDesign D`, eventually nonempty designs), and a
taper sequence `χ_j ∈ C_c^∞(D°)`, `χ_j ≢ 0`, `|χ_j| ≤ 1`, with `0 ≤ X_j ≤ ∫χ_j²/(2(2π)^d)`, `X_j → X_∞ > 0`. -/
theorem gd_thm_lower_P1_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hdes : AssDesign D C.x) (hKn : ∀ᶠ n in atTop, 0 < C.K n)
    {Xinf : ℝ} (hXinf : 0 < Xinf) {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j)
    (χ : ℕ → E → ℝ) (hχ : ∀ j, IsTaper (χ j)) (hne : ∀ j, ∃ x, χ j x ≠ 0) (h1 : ∀ j x, |χ j x| ≤ 1)
    (hχD : ∀ j, tsupport (χ j) ⊆ interior D)
    (hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  have hd1 : 1 ≤ d := hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C₀, Cs, hC₀, henv⟩ := hB.envSys_pow
  have hC₀p : 0 < C₀ := envSys_pow_const_pos hd hB hA hC₀ henv
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  obtain ⟨cf, Cf', hcf, hbd⟩ := hDen.bounds
  have hCf' : 0 < Cf' := by
    have h0 := hbd 0
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-(2 * β)) := by positivity
    nlinarith [h0.1, h0.2]
  obtain ⟨Ce, hCe, hsenv⟩ := hB.envAll
  have hsm : ∀ b, Measurable (s b) := fun b => (hB.diff b).continuous.measurable
  have hγ : ∀ b, 0 ≤ γ b := fun b => (hB.γ_range b).1
  have hγd : ∀ b, 2 * γ b ≤ d := fun b => by have := (hB.γ_range b).2; linarith
  have hβ := hDen.two_beta
  -- LPR degrees and the exponents `a_m`
  set mL : ℕ → ℕ := fun m => m + d + ⌈β⌉₊ with hmL
  set a : ℕ → ℝ := fun m => closeExp d (mL m) with ha
  have hmd : ∀ m, d ≤ mL m := fun m => by simp only [mL]; omega
  have hβm : ∀ m, 2 * β < 2 * (mL m : ℝ) + 2 + d := fun m => by
    have := Nat.le_ceil β
    simp only [mL]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ m)]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (mL m : ℝ) + 1 + d) atTop atTop := by
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      simp only [mL]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ ⌈β⌉₊)]
    simpa [a, closeExp] using (tendsto_const_nhds (x := 2 * (d : ℝ))).div_atTop hden
  have ha1 : ∀ m, a m < 1 := fun m => by
    simp only [a, closeExp]
    rw [div_lt_one (by positivity)]
    have : (d : ℝ) ≤ mL m := by exact_mod_cast hmd m
    linarith
  obtain ⟨hρ1, hρ, hρlog⟩ := rhoLog_props
  choose Cb Cc hCb hCc hsub using fun j => subHSLowerHyp_of_constr2C C DrE J s γ C₀ hsm hf hDen.slowVar (hχ j)
    (hne j) (Classical.choose (TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded))
    (Classical.choose_spec (Classical.choose_spec
      (TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded))).1
    ((subset_tsupport _).trans (Classical.choose_spec (Classical.choose_spec
      (TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded))).2)
    (h1 j) (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs
  refine gd_thm_lower_P1' (Cc := fun _ j => Cc j) (Cd := fun _ j => Cb j) (C₀ := fun _ _ => C₀)
    (τ := fun _ j R => tauR (angFT (cplx (χ j))) (2 * β + (d : ℝ) / 2) R) hd J hB hA (fun _ j => hCc j)
    (fun _ j => hCb j) C hx hpos hdrm hdri hXinf ha0 ha1 hX hX0 (fun _ j => tauR_taper_tendsto (hχ j) _) ?_
  intro m j η hη hη1 R hR
  set cub := TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded
  -- the compact `K₂ ⊆ D°` around the support of `χ_j`
  obtain ⟨δ, hδ, hδD⟩ := (hχ j).compact.isCompact.exists_cthickening_subset_open isOpen_interior (hχD j)
  set K₂ := Metric.cthickening δ (tsupport (χ j))
  have hK₂c : IsCompact K₂ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hχ j).compact.isCompact.isBounded.cthickening
  have hK₂i : tsupport (χ j) ⊆ interior K₂ := fun x hx =>
    interior_maximal (Metric.thickening_subset_cthickening δ _) Metric.isOpen_thickening
      (Metric.self_subset_thickening hδ _ hx)
  obtain ⟨oh, hoh, hfb⟩ := hdes K₂ hK₂c hδD
  set h : ℕ → ℝ := fun n => max (fillDist K₂ (C.x n)) (((n : ℝ) + 1) ^ (-(2 : ℝ))) with hh_def
  have hh : ∀ n, 0 < h n := fun n => lt_max_of_lt_right (by positivity)
  have hhb : ∀ᶠ n in atTop, h n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n) := by
    filter_upwards [hfb, hoh.eventually (eventually_ge_nhds (by norm_num : (-1 : ℝ) < 0)),
      eventually_ge_atTop 1] with n hn hon hn1
    refine max_le hn ?_
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have e1 : (-(2 : ℝ)) ≤ -(1 / (d : ℝ)) + oh n := by
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact_mod_cast hd1
      linarith
    calc ((n : ℝ) + 1) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1' e1
  have hlog := log_inv_ge_of_fill hh hhb
  have hh0 := tendsto_zero_of_log_bound hd hh hoh hlog
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n := by
    filter_upwards [hKn] with n hn y hy
    obtain ⟨i, hi⟩ := exists_dist_le_fillDist hK₂c.isBounded hn (C.x n) y hy
    exact ⟨i, hi.trans (le_max_left _ _)⟩
  obtain ⟨k, e, he, Wh', ε', εU, hε', hεU0, hεU, hC2⟩ := constr2HypC_concrete C hd1 hcf hCf' hβ
    (fun ω => (hbd ω).1) (fun ω => (hbd ω).2) heven (hχ j) (hne j) (h1 j) _
    (Classical.choose_spec (Classical.choose_spec cub)).1
    ((subset_tsupport _).trans (Classical.choose_spec (Classical.choose_spec cub)).2) hK₂i (mL m) (hmd m)
    (hβm m) s γ hγ hγd hCe hsenv hsm hseven hC₀p hx h hh hh0 hfill DrE J (fun n => max 1 (Real.log n)) hdri hDs
  have hXj : X j ≤ (∫ x, χ j x ^ 2) / ((2 * Real.pi) ^ d * 1 ^ 2) / 2 := by
    rw [one_pow, mul_one, div_div, mul_comm]; exact hXχ j
  exact ⟨√d * (2 * Real.pi / Classical.choose (Classical.choose_spec cub)), h, _, _, ε', oh, k, e, he, Wh',
    by have := (Classical.choose_spec (Classical.choose_spec cub)).1; positivity, hh, fun _ => rfl, hoh, hlog,
    hρ1, hρ, hρlog, hε',
    hsub j k e Wh' R η (X j) _ _ ε' εU (by linarith) hη hη1 (hX0 j) hXj hρ hεU0 hεU
      (Eventually.of_forall fun n v _ => henv _ v) hC2⟩

set_option maxHeartbeats 1000000 in
/-- **`gd-cor:universal` on the concrete information, end to end.** Hypotheses: `gd-ass:boundary`
(`BoundaryScoreAss` with `A > 0`, `BoundaryDensityAss`), `f₀` even, the score symbols even (real field) and equal to
the symbols of `DrE` at `η₀`, `D` bounded with `|∂D| = 0` and `|D̄| > 0`, `n` distinct design points in `D` with
`ass:design`. The tapers are constructed (`exists_taper_interior`). Conclusion: `(I_n)_JJ/log n → κ` and
`I^eff_n/log n → κ` with `κ = X_∞A|S^{d-1}|/d`, `X_∞ = |D̄|/(2(2π)^d)`. -/
theorem gd_cor_universal_P1_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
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
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d)) := by
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  set V := (volume (closure D)).toReal with hV
  set c : ℝ := 2 * (2 * Real.pi) ^ d with hc
  have hc0 : 0 < c := by positivity
  set Xinf := V / c with hXinf
  have hXinf0 : 0 < Xinf := by positivity
  have hεj : ∀ j : ℕ, 0 < V / ((j : ℝ) + 2) := fun j => by positivity
  choose χ hχ hts hbd hint using fun j : ℕ => TaperChristoffel.exists_taper_interior hD hfr (hεj j)
  have hlow0 : ∀ j : ℕ, 0 < V - V / ((j : ℝ) + 2) := fun j => by
    have : V / ((j : ℝ) + 2) < V := div_lt_self hvol (by linarith [(by positivity : (0 : ℝ) ≤ j)])
    linarith
  have hne : ∀ j, ∃ x, χ j x ≠ 0 := fun j => by
    by_contra hcon
    push Not at hcon
    have := hint j
    simp [hcon] at this
    linarith [hlow0 j]
  have h1 : ∀ j x, |χ j x| ≤ 1 := fun j x => abs_le.2 ⟨by linarith [(hbd j x).1], (hbd j x).2⟩
  set X : ℕ → ℝ := fun j => min Xinf ((∫ x, χ j x ^ 2) / c) with hXdef
  have hX0 : ∀ j, 0 ≤ X j := fun j =>
    le_min hXinf0.le (div_nonneg (integral_nonneg fun x => sq_nonneg _) hc0.le)
  have hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d) := fun j => min_le_right _ _
  have hX : Tendsto X atTop (𝓝 Xinf) := by
    have hg : Tendsto (fun j : ℕ => (V - V / ((j : ℝ) + 2)) / c) atTop (𝓝 Xinf) := by
      have h2 : Tendsto (fun j : ℕ => V / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [Xinf] using ((tendsto_const_nhds (x := V)).sub h2).div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds (fun j => ?_) (fun j => min_le_left _ _)
    refine le_min ?_ (div_le_div_of_nonneg_right (hint j) hc0.le)
    exact div_le_div_of_nonneg_right (by linarith [hεj j]) hc0.le
  have hKn' : ∀ᶠ n in atTop, 0 < C.K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hKn n]; omega
  have hlow := gd_thm_lower_P1_concrete hd J hB hA hseven C hDen heven hx hpos hdrm hdri hDs hdes hKn' hXinf0 hX
    hX0 χ hχ hne h1 hts hXχ
  exact gd_cor_universal_P1 hd J hB hA C hx hpos hdri (fun n ω => hDs n J ω) hf hDen.slowVar heven hD hvol hKn
    hxD rfl (fun ε hε => (hlow ε hε).mono fun n hn => hn.2)

end MLEJets.Part1Lower
