import MLEJets.Bridge.QuCommuteNlSym_56d

/-!
# `prop:qucommute` without measurement error, at the truth

Paper: `supp/part1.tex`, `prop:qucommute` ("under the hypotheses of Theorem `thm:designs`(ii) together with Proposition
`prop:quorders` (without noise) […] with the points of `T_n` at least `cn^{-1/d}` apart").

* `NlBetaFamily.AssQuTruth_56d`: `ass:nlbeta`(i)–(ii) at the truth (the hypotheses of `prop:quorders` with the smoothness unknown);
* `info_JJ_56d`: `I_{n,JJ}/log n → κ_J` (`thm:designs`(ii)); `sq_int_J_sharp_56d`: `½∫s_J²dμ_T ≤ (κ_J + ε)log n`;
* **`qucommute_truth_56d`**: the sharp constant, the decoupling, and the efficient information in raw coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Taper MLEJets.Bridge
open MLEJets.Part1Lower
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "wR" => GaussianLean.R1.wP

/-- `κ_J = |D̄|A|S^{d-1}|/(2d(2π)^d)` (`Vd d = |S^{d-1}|`), the constant of `thm:designs`(ii). -/
def kapN_56d (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) (A : ℝ) : ℝ :=
  (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ : Fin q → ℝ}

/-- **The score hypotheses of `prop:quorders` with the smoothness unknown, at the truth** (`ass:nlbeta`(i)–(ii)): orders
`γ_b ∈ [0,d/2]`; `log f₀` slowly varying; scores differentiable in `ω`, `|s_b| ≤ Cw_{γ_b}`, `|∇s_b| ≤ Cw_{γ_b}w₁` for the coordinates
other than `τ`, `β`, `|∇s_β| ≤ Cw₁`; the Gram matrix of `1`, `s_β^{(K)}`, `s_b` nondegenerate, `b_b(K)² ≥ c∫w_{γ_b}²`. (`|s_β +
2log(1+|ω|)| ≤ C`, `∂_τ log f = 1` and the power bounds on `f₀` are fields of `NlBetaFamily`.) -/
structure AssQuTruth_56d (γ : Fin q → ℝ) : Prop where
  γ_rng : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d
  slow : SlowVar P.f0
  sdiff : ∀ b, Differentiable ℝ (P.sc b)
  env : ∃ Ce : ℝ, ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wR (γ b) ω
  grad : ∃ Cg : ℝ, (∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wR (γ b + 1) ω) ∧
    ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹
  gram : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
    lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2
  nondeg : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
    cb * GaussianLean.R1.bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (xd n))

/-- The entries of the information are `trN` of the centred scores. -/
lemma Iβ_eq_trN_56d (n : ℕ) (a b : Fin q) :
    P.Iβ L K xd hx n a b = trN_56d (xd n) P.f0 (P.cs_55g L n a) (P.cs_55g L n b) := by
  have h : ∀ c : Fin q, (P.p1CovC L K xd (fun _ _ => 1)).dSigE (P.DrC L (fun _ _ => 1)) n P.η0 c =
      specCov volume (xd n) (fun ω => P.cs_55g L n c ω * P.f0 ω) := fun c => by
    unfold Bridge.P1CovData.dSigE
    show specCov volume (xd n) _ = _
    congr 1; funext ω
    show P.DrC L (fun _ _ => 1) n 0 P.η0 ω (Pi.single c 1) * P.f0 ω = _
    rw [P.DrC_zero_apply, P.cclm_apply]
    have h1 : Real.exp (P.ℓ P.ϑ0 P.η0 ω) / P.f0 ω = 1 := div_self (Real.exp_pos _).ne'
    rw [h1, one_mul]
    simp only [cmap, one_mul]
    rfl
  have h0 : (P.p1CovC L K xd (fun _ _ => 1)).Sig n 0 P.η0 = specCov volume (xd n) P.f0 := by
    show specCov volume (xd n) ((P.p1CovC L K xd (fun _ _ => 1)).F n 0 P.η0) = _
    have := (P.p1CovC L K xd (fun _ _ => 1)).F_zero n
    rw [show (P.p1CovC L K xd (fun _ _ => 1)).F n 0 P.η0 = P.f0 from this]
  show ((((P.p1CovC L K xd (fun _ _ => 1)).Sig n 0 P.η0)⁻¹ * (P.p1CovC L K xd (fun _ _ => 1)).dSigE
    (P.DrC L (fun _ _ => 1)) n P.η0 a * ((P.p1CovC L K xd (fun _ _ => 1)).Sig n 0 P.η0)⁻¹ *
      (P.p1CovC L K xd (fun _ _ => 1)).dSigE (P.DrC L (fun _ _ => 1)) n P.η0 b).trace / 2) = _
  rw [h, h, h0]; rfl

lemma Iβ_symm_56d (n : ℕ) (a b : Fin q) : P.Iβ L K xd hx n a b = P.Iβ L K xd hx n b a := by
  rw [P.Iβ_eq_trN_56d, P.Iβ_eq_trN_56d, trN_symm_56d]

/-- The one-coordinate data `(f₀, s_J)` on the design. -/
def auxN_56d : Bridge.P1CovData 1 ℝ d where
  K := K
  x := xd
  η0 := 0
  F _ _ _ := P.f0
  f0 := P.f0
  F_zero _ := rfl
  f0_pos _ := Real.exp_pos _
  f0_meas := P.f0_meas
  F_int _ _ _ := P.integrable_exp _ _
  F_meas _ _ _ := P.f0_meas

/-- The derivative symbol of the one-coordinate data: `s_J`. -/
def auxDr_56d (J : Fin q) : ℕ → (Fin 1 → ℝ) → ℝ → E → ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
  fun _ _ _ ω => P.sJ_55g J ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0

lemma auxDr_apply_56d (J : Fin q) (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (ω : E) (a : Fin 1) :
    P.auxDr_56d J n u η ω (Pi.single a 1) = P.sJ_55g J ω := by
  rw [Subsingleton.elim a 0]; simp [auxDr_56d]

/-- The information of the one-coordinate data is `I_{n,JJ}`. -/
lemma auxN_info_56d {J : Fin q} (hJβ : J ≠ P.iβ) (n : ℕ)
    (hpos : ∀ n u η ω, 0 < (P.auxN_56d K xd).F n u η ω) :
    ((P.auxN_56d K xd).toCovData hx hpos (P.auxDr_56d J)).info n (P.auxN_56d K xd).η0 0 0 = P.Iβ L K xd hx n J J := by
  rw [P.Iβ_eq_trN_56d, P.cs_eq_sJ_55g L hJβ]
  have hdS : (P.auxN_56d K xd).dSigE (P.auxDr_56d J) n (P.auxN_56d K xd).η0 0 =
      specCov volume (xd n) (fun ω => P.sJ_55g J ω * P.f0 ω) := by
    unfold Bridge.P1CovData.dSigE
    simp only [auxDr_apply_56d]
    rfl
  show ((((P.auxN_56d K xd).Sig n 0 (P.auxN_56d K xd).η0)⁻¹ *
    (P.auxN_56d K xd).dSigE (P.auxDr_56d J) n (P.auxN_56d K xd).η0 0 *
    ((P.auxN_56d K xd).Sig n 0 (P.auxN_56d K xd).η0)⁻¹ *
    (P.auxN_56d K xd).dSigE (P.auxDr_56d J) n (P.auxN_56d K xd).η0 0).trace / 2) = _
  rw [hdS]; rfl

set_option maxHeartbeats 1000000 in
/-- **`I_{n,JJ}/log n → κ_J`** (`thm:designs`(ii), boundary order, `ass:design`). -/
theorem info_JJ_56d (h : P.AssQuTruth_56d γ) (hd : 1 ≤ d) {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ)
    (hγJ : 2 * γ J = d) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D) (hdes : AssDesign D xd) :
    Tendsto (fun n : ℕ => P.Iβ L K xd hx n J J / Real.log n) atTop (𝓝 (kapN_56d d D A)) := by
  obtain ⟨Ce, hCe⟩ := h.env
  obtain ⟨Cg, hCg, -⟩ := h.grad
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ : (d : ℝ) / 2 = γ J := by linarith
  have hB := oneScore_bdry_55g hd (s := P.sJ_55g J) (C := max Ce 0) (Cg := Cg) (A := A) (le_max_right _ _) (h.sdiff J)
    (fun ω => (hCe J hJτ hJβ ω).trans (by
      rw [hγ]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Part1Lower.wP_nonneg _ _)))
    (fun ω => by rw [hγ]; exact hCg J hJτ hJβ ω) hlim
  have hDen : BoundaryDensityAss d P.f0 P.β0 := ⟨P.dim_lt, ⟨P.c0, P.C0, P.c0_pos, fun ω => ⟨P.lo ω, P.hi ω⟩⟩,
    fun R hR ε hε => by
      obtain ⟨ρ, hρ⟩ := h.slow R ε hε
      exact ⟨ρ, fun ω ζ hω hζ => by
        rw [div_le_iff₀ (P.f0_pos_55g _)]; exact hρ ω ζ hω hζ⟩⟩
  have hs1 : ∀ ω, |P.sJ_55g J ω| ≤ max Ce 0 := fun ω => (hCe J hJτ hJβ ω).trans
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Part1Lower.wP_nonneg _ _)).trans
      (mul_le_of_le_one_right (le_max_right _ _) (Part1Lower.wP_le_one (h.γ_rng J).1 ω)))
  have hsi : Integrable fun ω => P.sJ_55g J ω * P.f0 ω := by
    refine ((P.integrable_exp P.ϑ0 P.η0).const_mul (max Ce 0)).mono' ((P.sJ_meas_55g J).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.f0_pos_55g ω)]
    exact mul_le_mul_of_nonneg_right (hs1 ω) (P.f0_pos_55g ω).le
  have hpos : ∀ n u η ω, 0 < (P.auxN_56d K xd).F n u η ω := fun _ _ _ ω => P.f0_pos_55g ω
  have hev : ∀ ω, (P.auxN_56d K xd).f0 (-ω) = (P.auxN_56d K xd).f0 ω := fun ω => by
    show P.f0 (-ω) = P.f0 ω; simp only [f0]; rw [P.even]
  have hm : ∀ (n : ℕ) (η : ℝ) (a : Fin 1), Measurable fun ω => P.auxDr_56d J n 0 η ω (Pi.single a 1) := fun n η a => by
    simp only [auxDr_apply_56d]; exact P.sJ_meas_55g J
  have hi : ∀ (n : ℕ) (η : ℝ) (a : Fin 1), Integrable fun ω => P.auxDr_56d J n 0 η ω (Pi.single a 1) *
      (P.auxN_56d K xd).f0 ω := fun n η a => by
    simp only [auxDr_apply_56d]; exact hsi
  have key := (designs_ii_boundary_concrete (DrE := P.auxDr_56d J) hd 0 hB hA (fun _ ω => P.sJ_even_55g J ω)
    (P.auxN_56d K xd) hDen hev hx hpos hm hi (fun n b ω => P.auxDr_apply_56d J n 0 _ ω b) hD hfr hvol hKn hxD hdes).1
  have e : (volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d = kapN_56d d D A := by
    unfold kapN_56d; field_simp
  rw [e] at key
  exact key.congr fun n => congrArg (· / Real.log (n : ℝ)) (P.auxN_info_56d L K xd hx hJβ n hpos)

set_option maxHeartbeats 1000000 in
/-- **`½∫s_J²dμ_T ≤ (κ_J + ε)log n`** eventually (`gd-cor:rates`(c)). -/
theorem sq_int_J_sharp_56d (h : P.AssQuTruth_56d γ) (hd : 1 ≤ d) {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ)
    {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n)) {CA : ℝ} (hkb : P.DensB_56d K xd CA) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (∫ ω, P.sJ_55g J ω ^ 2 * P.kN_56d K xd n ω) / 2 ≤
      (kapN_56d d D A + ε) * Real.log n := by
  classical
  intro ε hε
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hfr : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨Ce, hCe⟩ := h.env
  obtain ⟨C₀, hC₀, hkb'⟩ := hkb
  have hs1 : ∀ ω, |P.sJ_55g J ω| ≤ max Ce 0 := fun ω => (hCe J hJτ hJβ ω).trans
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Part1Lower.wP_nonneg _ _)).trans
      (mul_le_of_le_one_right (le_max_right _ _) (Part1Lower.wP_le_one (h.γ_rng J).1 ω)))
  have hbd : ∀ ω : E, P.sJ_55g J ω ^ 2 ≤ max Ce 0 ^ 2 := fun ω => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs1 ω) 2
  set vB := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB := GaussianLean.Christoffel.ball_real_pos
  set c1 := (volume (closure D)).toReal / (2 * Real.pi) ^ d * vB
  have hc1 : 0 ≤ c1 := by positivity
  set η := ε / (2 * (c1 + 1))
  have hη : 0 < η := by positivity
  have hηc : c1 * η < ε := by
    simp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hκ : (volume (closure D)).toReal / (2 * Real.pi) ^ d * (A + η) * vB = 2 * kapN_56d d D A + c1 * η := by
    simp only [kapN_56d, c1, Vd, vB]; field_simp
  obtain ⟨R, hR⟩ := hlim η hη
  set R' := max R 1
  have hs2 : ∀ ω : E, R' ≤ ‖ω‖ → P.sJ_55g J ω ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
    intro ω hω
    rw [hfr]
    have h1 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hω)
    have h2 := (abs_le.1 (hR ω ((le_max_left _ _).trans hω))).2
    have hp : 0 < ‖ω‖ ^ d := pow_pos h1 d
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  have hsm := P.sJ_meas_55g J
  set S : Set E := {ω | R' ≤ ‖ω‖}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set G : E → ℝ≥0∞ := S.indicator fun ω => ENNReal.ofReal (P.sJ_55g J ω ^ 2)
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp (hsm.pow_const 2)).indicator hSm
  have hslow' : ∀ R'' η' : ℝ, 0 < η' → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R'' →
      P.f0 ω ≤ (1 + η') * P.f0 (ω - ζ) := by
    intro R'' η' hη'
    obtain ⟨ρ, hρ⟩ := h.slow R'' η' hη'
    exact ⟨ρ, fun ω hω ζ hζ => by
      have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
  obtain ⟨N, hN⟩ := GaussianLean.Christoffel.design_rate_eq hD hvol (P.C0 / P.c0) (2 * P.β0) (div_nonneg P.C0_pos.le P.c0_pos.le) P.f0
    P.f0_pos_55g P.f0_meas P.ratio0 hslow' (by linarith : 0 ≤ A + η) hGm (fun ω hω => by
      by_cases hωS : ω ∈ S
      · simp only [G, indicator_of_mem hωS]; exact ENNReal.ofReal_le_ofReal (hs2 ω hωS)
      · simp only [G, indicator_of_notMem hωS]; exact zero_le)
    (by
      have h0 : ∫⁻ ω in {ω : E | ‖ω‖ < 1}, G ω = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ => 0) (measurableSet_lt measurable_norm measurable_const) (fun ω hω => by
          have : ω ∉ S := fun h' => by
            have h2 : (1 : ℝ) ≤ R' := le_max_right _ _
            have h3 : R' ≤ ‖ω‖ := h'
            have h4 : ‖ω‖ < 1 := hω
            linarith
          simp only [G, indicator_of_notMem this])]
        simp
      rw [h0]; exact ENNReal.zero_ne_top)
    (2 * kapN_56d d D A + ε) (by rw [hfr, hκ]; linarith)
  -- the low frequencies
  set Lw : ℝ := max Ce 0 ^ 2 * C₀ * volume.real (ball (0 : E) R')
  have hLw : 0 ≤ Lw := by positivity
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ0 : 0 ≤ kapN_56d d D A := by
    have : 0 ≤ Vd d := by unfold Vd; positivity
    unfold kapN_56d; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N, eventually_ge_atTop 1,
    hlogT.eventually_ge_atTop (Lw / ε)] with n hn hn1 hnL
  have hKn1 : 1 ≤ K n := by rw [hKn]; exact hn1
  obtain ⟨Aₙ, -, -, hkC, -⟩ := hkb' n hKn1
  have hk0 := P.kN_nonneg_56d K xd n
  have hkm := P.kN_meas_56d K xd n
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  have hdet : IsUnit (specCov volume (xd n) P.f0).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (specCov_posDef (hx n) hfi P.f0_pos_55g).isUnit
  have h2 := hN n hn (Finset.univ.image (xd n)) (fun t ht => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j)
    (fun ω => ENNReal.ofReal (P.kN_56d K xd n ω)) hkm.ennreal_ofReal
    (fun ω => gramDens_le_christDens (hx n) hfi P.f0_pos_55g hfe ω) (by
      rw [show (fun ω => ENNReal.ofReal (P.kN_56d K xd n ω)) = fun ω => ENNReal.ofReal (gramDens volume (xd n) P.f0 ω)
        from rfl, lintegral_gramDens (xd n) (fun ω => (P.f0_pos_55g ω).le) P.f0_meas hfi hdet, hKn]
      exact (ENNReal.ofReal_natCast n).ge)
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- split the integral
  have hint : Integrable fun ω => P.sJ_55g J ω ^ 2 * P.kN_56d K xd n ω :=
    integrable_mul_gramDens (g := fun ω => P.sJ_55g J ω ^ 2) (xd n) P.f0_meas
      ((hfi.const_mul (max Ce 0 ^ 2)).mono' ((hsm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (P.f0_pos_55g ω).le)]
          exact mul_le_mul_of_nonneg_right (hbd ω) (P.f0_pos_55g ω).le))
  have hhigh : ∫ ω in S, P.sJ_55g J ω ^ 2 * P.kN_56d K xd n ω ≤ (2 * kapN_56d d D A + ε) * Real.log n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
      hint.aestronglyMeasurable.restrict]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h2)
    rw [lintegral_withDensity_eq_lintegral_mul volume hkm.ennreal_ofReal hGm, ← lintegral_indicator hSm]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply, G]
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, indicator_of_mem hω, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  have hSc : Sᶜ = ball (0 : E) R' := by ext ω; simp [S]
  have hlow : ∫ ω in Sᶜ, P.sJ_55g J ω ^ 2 * P.kN_56d K xd n ω ≤ Lw := by
    rw [hSc]
    calc _ ≤ ∫ ω in ball (0 : E) R', max Ce 0 ^ 2 * C₀ :=
          setIntegral_mono_on hint.integrableOn (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
            fun ω _ => mul_le_mul (hbd ω) (hkC ω) (hk0 ω) (by positivity)
      _ = Lw := by rw [setIntegral_const, smul_eq_mul]; simp only [Lw]; ring
  rw [← integral_add_compl hSm hint]
  have h5 : Lw ≤ ε * Real.log n := by rwa [div_le_iff₀ hε, mul_comm] at hnL
  linarith

/-- `wt_b(n^{1/d}) ≤ C∫_{|ω|<n^{1/d}}m_b²`. -/
theorem wt_le_menv_56d (hd : 1 ≤ d) (hγ0 : ∀ b, 0 ≤ γ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ K n → ∀ b, wtK_53d d P.powS_55a γ (Nq_56d d K n) b ≤ C * P.menvβ K γ n b := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := GaussianLean.Christoffel.ball_real_pos
  refine ⟨max 1 V1⁻¹, by positivity, fun n hn b => ?_⟩
  have hn1 : (1 : ℝ) ≤ K n := by exact_mod_cast hn
  have eN : Nq_56d d K n = (K n : ℝ) ^ ((d : ℝ)⁻¹) := by unfold Nq_56d; rw [one_div]
  by_cases hb : b ∈ P.powS_55a
  · obtain ⟨h1, h2⟩ := P.mem_powS_55a.1 hb
    simp only [wtK_53d, if_pos hb]
    have e : powW_53d d (γ b) (Nq_56d d K n) = P.menvβ K γ n b := by
      unfold powW_53d menvβ mfun
      simp only [if_neg h1, if_neg h2]
      have hae : (closedBall (0 : E) (Nq_56d d K n) : Set E) =ᵐ[volume] ball 0 (Nq_56d d K n) := by
        rw [← ball_union_sphere]
        exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (Measure.addHaar_sphere volume _ _))
      rw [← eN, setIntegral_congr_set hae]
      refine setIntegral_congr_fun measurableSet_ball fun ω _ => ?_
      show _ = ((1 + ‖ω‖) ^ (-γ b)) ^ 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [e]
    exact le_mul_of_one_le_left (P.menvβ_pos hd K γ n hn b).le (le_max_left _ _)
  · simp only [wtK_53d, if_neg hb]
    rw [Nq_pow_56d hd]
    have hball := integral_ball_one (d := d) hd (n := K n)
    have hle : (K n : ℝ) * V1 ≤ P.menvβ K γ n b := by
      rw [← hball]
      have hb' : b = P.iτ ∨ b = P.iβ := by
        by_contra hne; push Not at hne; exact hb (P.mem_powS_55a.2 hne)
      rcases hb' with rfl | rfl
      · unfold menvβ mfun; simp
      · unfold menvβ mfun
        simp only [if_neg P.τβ.symm, if_true]
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) ?_ measurableSet_ball fun ω _ => ?_
        · exact ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (K n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹))) |>.mono_set ball_subset_closedBall
        · have := one_le_mBeta (d := d) (K n : ℝ) d ω; nlinarith
    calc (K n : ℝ) = V1⁻¹ * (K n * V1) := by field_simp
      _ ≤ max 1 V1⁻¹ * P.menvβ K γ n b := mul_le_mul (le_max_right _ _) hle (by positivity) (by positivity)

end NlBetaFamily

end MLEJets.NlBeta
end
