import MLEJets.RadialCompletion
import MLEJets.RatesPaper

/-!
# `cor:verify`(a) with several boundary coordinates: the sharp upper bound along each direction

Paper: main text, Corollary `cor:verify`(a) (`ass:L`(iii), `𝒜 = ∫_S σσᵀ`), proof via `thm:gdlan`(a), `gd-thm:bound`,
`gd-cor:rates`(c) and `gd-thm:lower` (`supp/part1.tex`).

Route (radial completion, `MLEJets/RadialCompletion.lean`): for the directional score `s_w = ∑w_js_j` put
`G = M(1+|ω|²)^{-d/2}` and `r = √(G − s_w²)`. Then
* `wᵀIₙw ≤ ½∫s_w² dμ_T` (`gd_thm_bound_a`) `= ½∫G dμ_T − ½∫r² dμ_T`;
* `½∫G dμ_T ≤ (κ_D M|S| + ε)log n` (`design_rate_eq`, `G ≤ M|ω|^{-d}`);
* `½∫r² dμ_T ≥ I_T(r) ≥ (1 − ε)κ_D(M|S| − wᵀ𝒜w)log n` (`gd_thm_bound_a` and `gd_thm_lower_paperI` for the
  one-parameter model with score symbol `r`, `radC_boundaryI`).

General: `sum_single_comb`, `quad_submatrix` (principal submatrix quadratic forms).

Paper-specific (`P1ScoreFamily`):
* `designInfo_sw`: `wᵀIₙw = designInfo(x_n, f₀, s_w)`; `projDrE`, `info_projDrE`: the one-parameter model with any
  score `g` hosted on the family's design data has information `designInfo(x_n, f₀, g)`;
* **`designInfo_dir_upper`**, **`designInfo_dir_lower`**: for any even directional boundary score `g` (`σ`),
  `(1 − ε)κ_D∫_Sσ² log n ≤ I_T(g) ≤ (κ_D∫_Sσ² + ε)log n` eventually;
* **`Iθ_dir_upper`**: for every direction `w` and `ε > 0`, eventually `wᵀIₙw ≤ (κ_D wᵀ𝒜w + ε)log n`, on `ass:design`
  designs of `n` distinct points of `D` (the named input `hupw` of `Iθ_dir_unif_of_upper`, discharged);
* **`Iθ_dir_unif`**: uniformly in `w`, `|wᵀIₙw − κ_D(wᵀ𝒜w)log n| ≤ ε|w|² log n` eventually, with no named inputs;
* **`Iθ_sub_dir_unif`**: the same for the principal block `(Iₙ)_{ιι}` of a sub-collection `ι : Fin p → Fin q` of
  boundary coordinates (hypotheses only on those coordinates; e.g. next to a scale coordinate `τ`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Real Matrix GaussianLean Metric Set

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `wᵀIₙw = designInfo(x_n, f₀, s_w)`, `s_w = ∑w_js_j`. -/
lemma designInfo_sw {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) (w : Fin q → ℝ) (n : ℕ) :
    w ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ w) =
      Partials19c.designInfo (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) (fun ω => ∑ j, w j * P.sc j ω) := by
  set C := P.cov (fun n => n) x one
  have hdri0 : ∀ n η a, Integrable fun ω => P.DrE one n 0 η ω (Pi.single a 1) * C.f0 ω :=
    P1CovData.integrable_dSig_of_dom (C := C) (P.DrE one) (fun n η a => P.hdr one n a 0 η)
      (P.hdom (fun n => n) x one)
  have h := C.quad_info_eq_trace hx (fun _ _ _ _ => Real.exp_pos _) hdri0 n w
  have hsv : (fun ω => P1CovData.sv (P.DrE one) n C.η0 w ω * C.f0 ω) =
      fun ω => (∑ j, w j * P.sc j ω) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    funext ω
    rw [P1CovData.sv_eq_sum]
    change (∑ a, w a * P.DrE one n 0 P.η0 ω (Pi.single a 1)) * Real.exp (P.ℓ P.θ0 P.η0 ω) = _
    simp only [P.DrE_one_truth]
  rw [hsv] at h
  have e0 : C.η0 = P.η0 := rfl
  rw [e0] at h
  change w ⬝ᵥ ((C.toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).info n P.η0 *ᵥ w) = _
  rw [h, Partials19c.designInfo, div_eq_inv_mul, ← one_div]
  rfl

/-- A bounded measurable multiple of `f₀` is integrable. -/
lemma integrable_bdd_mul_f0 {h : E → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ ω, |h ω| ≤ C) :
    Integrable fun ω => h ω * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
  (P.integrable_exp P.θ0 P.η0).bdd_mul (c := C) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

set_option maxHeartbeats 2000000 in
/-- **The sharp upper bound for one directional boundary score.** On designs of `n` distinct points of a bounded
`D` (`|∂D| = 0`, `|D̄| > 0`, `ass:design`), `f₀` satisfying the density part of `gd-ass:boundary`, and an even score
`g` (differentiable, bounded, `‖∇g‖ ≤ C_gw_{d/2+1}`, `|ω|^{d/2}g − σ(ω̂) → 0`): for every `ε > 0`, eventually
`I_T(g) ≤ (κ_D∫_Sσ² + ε)log n`, `κ_D = |D̄|/{2d(2π)^d}` (radial completion `r = √(M(1+|ω|²)^{-d/2} − g²)`,
`gd_thm_bound_a`, `design_rate_eq`, and `gd_thm_lower_paperI` for `r`). -/
theorem designInfo_dir_upper (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    {g σg : E → ℝ} (hgd : Differentiable ℝ g) {Cb Cg B : ℝ} (hgb : ∀ ω, |g ω| ≤ Cb)
    (hgg : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    (hσm : Measurable σg) (hσb : ∀ ω, |σg ω| ≤ B)
    (hglim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * g ω - Part1Lower.dirN σg ω| ≤ η)
    (hgeven : ∀ ω, g (-ω) = g ω) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Partials19c.designInfo (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) g ≤
        ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d) *
          (∫ y : sphere (0 : E) 1, σg y ^ 2 ∂(volume : Measure E).toSphere) + ε) * Real.log n := by
  intro ε hε
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hV := Part1Lower.Vd_pos hd
  have hfin : (Module.finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  set f : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) with hfdef
  have hfm : Measurable f := Real.measurable_exp.comp (P.meas _ _)
  have hfi : Integrable f := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (Real.exp_pos _).le
  set sw : E → ℝ := g with hswdef
  set Q : ℝ := ∫ y : sphere (0 : E) 1, σg y ^ 2 ∂(volume : Measure E).toSphere with hQdef
  set κ : ℝ := (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  -- the directional score
  have hB := Part1Lower.boundaryScoreAssI_single hd hgd hgb hgg hσm hσb hglim
  obtain ⟨Ce, hCe0, hCe⟩ := hB.envJ
  obtain ⟨Cg', hCg'⟩ := hB.grad
  set Bσ : ℝ := B with hBσ
  have hσwb : ∀ ω, |σg ω| ≤ Bσ := hσb
  have hσwm : Measurable σg := hσm
  set Mr : ℝ := Ce ^ 2 + 1 + Bσ ^ 2 with hMr
  have hMr1 : Ce ^ 2 + 1 ≤ Mr := by nlinarith [sq_nonneg Bσ]
  have hMrB : Bσ ^ 2 ≤ Mr := by nlinarith [sq_nonneg Ce]
  have hMr0 : 0 ≤ Mr := by positivity
  have henv : ∀ ω, |sw ω| ≤ Ce * GaussianLean.R1.wP ((d : ℝ) / 2) ω := fun ω => hCe ω
  have hBR := Part1Lower.radC_boundaryI hd (g := sw) hCe0 (hB.diff 0) henv (fun ω => hCg' 0 ω) hσwm hσwb
    hglim hMr1 hMrB
  have hQle : Q ≤ Mr * Part1Lower.Vd d := by
    refine (Part1Lower.integral_sphere_sq_le hσwm hσwb).trans ?_
    exact mul_le_mul_of_nonneg_right hMrB hV.le
  set r : E → ℝ := Part1Lower.radC d Mr sw with hrdef
  have hrsq : ∀ ω, r ω ^ 2 = Mr * Part1Lower.radW d ω - sw ω ^ 2 := Part1Lower.radC_sq hCe0 henv hMr1
  have hrb : ∀ ω, |r ω| ≤ √Mr := fun ω => Part1Lower.radC_bdd hMr0 ω
  have hrm : Measurable r := (hBR.diff 0).continuous.measurable
  have hswb : ∀ ω, |sw ω| ≤ Cb := hgb
  have hswm : Measurable sw := (hB.diff 0).continuous.measurable
  have hsw_even : ∀ ω, sw (-ω) = sw ω := hgeven
  have hr_even : ∀ ω, r (-ω) = r ω := fun ω => by
    simp only [hrdef, Part1Lower.radC, Part1Lower.radW_even, hsw_even]
  -- the lower bound for the information of `r`
  set C := P.cov (fun n => n) x one
  set A : ℝ := (Mr * Part1Lower.Vd d - Q) / Part1Lower.Vd d with hAdef
  have hA0 : 0 ≤ A := div_nonneg (by linarith) hV.le
  set DrEr : ℕ → (Fin 1 → ℝ) → N → E → ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
    fun _ _ _ ω => r ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 with hDrEr
  have hDr1 : ∀ n u η ω (a : Fin 1), DrEr n u η ω (Pi.single a 1) = r ω := by
    intro n u η ω a; rw [Subsingleton.elim a 0]; simp [hDrEr]
  have hrf : Integrable fun ω => r ω * f ω := P.integrable_bdd_mul_f0 hrm hrb
  set ε₁ : ℝ := ε / (2 * (κ * (Mr * Part1Lower.Vd d - Q) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by
    have : 0 ≤ κ * (Mr * Part1Lower.Vd d - Q) := mul_nonneg hκ0 (by linarith)
    positivity
  have HL := Part1Lower.gd_thm_lower_paperI hd 0 hBR hA0 (fun _ ω => hr_even ω) (C.restrW (0 : Fin q → ℝ)) hDen
    (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) hx (fun n u η ω => exp_pos _)
    (DrE := DrEr) (fun n η a => by simp only [hDr1]; exact hrm) (fun n η a => by simp only [hDr1]; exact hrf)
    (fun n b ω => hDr1 n 0 (C.restrW (0 : Fin q → ℝ)).η0 ω b) hD hfr hvol hdes (eventually_gt_atTop 0) ε₁ hε₁0
  -- the radial upper bound
  have hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ) := by
    intro R η hη
    obtain ⟨ρ, hρ⟩ := hDen.slow (max R 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) η hη
    refine ⟨ρ, fun ω hω ζ hζ => ?_⟩
    have h := hρ ω (-ζ) hω (by rw [norm_neg]; exact hζ.trans (le_max_left _ _))
    rw [← sub_eq_add_neg, div_le_iff₀ (Real.exp_pos _)] at h
    exact h
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_pos.le P.c0_pos.le
  have HR : Partials19c.RatesHyp D f (fun _ => 0) (P.C0 / P.c0) P.s :=
    Partials19c.RatesPaper.toRatesHyp
      { bdd := hD, vol := hvol, hCF := hCF, pos := fun _ => Real.exp_pos _
        even := fun ω => by simp only [hfdef]; rw [P.even]
        fm := hfm, sm := measurable_const, ratio := fun ω ζ => P.f0_ratio ω ζ, slow := hslow, fi := hfi
        sfi := by simp only [zero_mul]; exact integrable_zero _ _ _
        ssfi := by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
                   exact integrable_zero _ _ _ }
  set G : E → ENNReal := fun ω => ENNReal.ofReal (Mr * Part1Lower.radW d ω) with hGdef
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (Part1Lower.radW_meas.const_mul Mr)
  have hG : ∀ y : E, 1 ≤ ‖y‖ → G y ≤ ENNReal.ofReal (Mr * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ))) := by
    intro y hy
    rw [hfin]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Part1Lower.radW_le_norm_rpow y (lt_of_lt_of_le one_pos hy)) hMr0)
  have h1 : ∫⁻ y in {y : E | ‖y‖ < 1}, G y ≠ ⊤ := by
    have hs : {y : E | ‖y‖ < 1} = ball 0 1 := by ext y; simp
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in {y : E | ‖y‖ < 1}, ENNReal.ofReal Mr) ?_ ?_
    · rw [setLIntegral_const, hs]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    · refine setLIntegral_mono measurable_const fun y _ => ENNReal.ofReal_le_ofReal ?_
      have := Part1Lower.radW_le_one (d := d) y
      nlinarith
  set K' : ℝ := (volume (closure D)).toReal / (2 * π) ^ Module.finrank ℝ E * Mr *
    volume.real (ball (0 : E) 1) + ε with hK'
  obtain ⟨N0, hN0⟩ := GaussianLean.Christoffel.design_rate_eq hD hvol (P.C0 / P.c0) P.s hCF f (fun _ => Real.exp_pos _) hfm
    (fun ω ζ => P.f0_ratio ω ζ) hslow hMr0 hGm hG h1 K' (by rw [hK']; linarith)
  filter_upwards [HL, eventually_ge_atTop ⌈max N0 1⌉₊] with n hn hnN
  have hnr : max N0 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnr
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  -- information of `r` as `designInfo`
  have hIr : GaussianLean.Skeleton.P2effInfo
      (((C.restrW (0 : Fin q → ℝ)).toCovData hx (fun n u η ω => exp_pos _) DrEr).info n (C.restrW (0 : Fin q → ℝ)).η0) 0 =
      Partials19c.designInfo (x n) f r := by
    rw [Part1Lower.P2effInfo_fin_one]
    have hq := (C.restrW (0 : Fin q → ℝ)).quad_info_eq_trace hx (fun n u η ω => exp_pos _) (DrE := DrEr)
      (fun n η a => by simp only [hDr1]; exact hrf) n (fun _ => 1)
    have hl : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ
        (((C.restrW (0 : Fin q → ℝ)).toCovData hx (fun n u η ω => exp_pos _) DrEr).info n (C.restrW (0 : Fin q → ℝ)).η0 *ᵥ fun _ => 1) =
        ((C.restrW (0 : Fin q → ℝ)).toCovData hx (fun n u η ω => exp_pos _) DrEr).info n (C.restrW (0 : Fin q → ℝ)).η0 0 0 := by
      simp [dotProduct, mulVec]
    have hsv : (fun ω => P1CovData.sv DrEr n (C.restrW (0 : Fin q → ℝ)).η0 (fun _ => 1) ω * (C.restrW (0 : Fin q → ℝ)).f0 ω) =
        fun ω => r ω * f ω := by
      have h1 : ∀ η ω, DrEr n 0 η ω (fun _ => 1) = r ω := fun η ω => by simp [hDrEr]
      funext ω; simp only [P1CovData.sv, h1]; rfl
    rw [← hl, hq, hsv, Partials19c.designInfo, div_eq_inv_mul, ← one_div]
    rfl
  rw [hIr] at hn
  -- `gd-thm:bound`(a) for `s_w` and for `r`
  have hdet := P.specCov_det_unit (fun n => n) x hx n
  set gT : E → ℝ := gramDens volume (x n) f with hgT
  have hgT0 : ∀ ω, 0 ≤ gT ω := gramDens_nonneg (x n) hf0 hfi
  have hsqf : ∀ {h : E → ℝ}, Measurable h → ∀ {B : ℝ}, (∀ ω, |h ω| ≤ B) →
      Integrable (fun ω => h ω ^ 2 * f ω) := fun {h} hm {B} hb =>
    P.integrable_bdd_mul_f0 (hm.pow_const 2) (C := B ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact Part1Lower.sq_le_of_abs_le (hb ω)
  have hbw := (Partials19c.gd_thm_bound_a (x n) hf0 hfi (P.integrable_bdd_mul_f0 hswm hswb)
    (hsqf hswm hswb) hdet).1
  have hbr := (Partials19c.gd_thm_bound_a (x n) hf0 hfi hrf (hsqf hrm hrb) hdet).1
  have hWf : Integrable fun ω => (Mr * Part1Lower.radW d ω) * f ω :=
    P.integrable_bdd_mul_f0 (Part1Lower.radW_meas.const_mul Mr) (C := Mr) fun ω => by
      rw [abs_of_nonneg (mul_nonneg hMr0 (Part1Lower.radW_pos ω).le)]
      have := Part1Lower.radW_le_one (d := d) ω
      nlinarith
  have hWg : Integrable fun ω => (Mr * Part1Lower.radW d ω) * gT ω := integrable_mul_gramDens (x n) hfm hWf
  have hrg : Integrable fun ω => r ω ^ 2 * gT ω := integrable_mul_gramDens (x n) hfm (hsqf hrm hrb)
  have hsplit : ∫ ω, sw ω ^ 2 * gT ω = (∫ ω, (Mr * Part1Lower.radW d ω) * gT ω) - ∫ ω, r ω ^ 2 * gT ω := by
    have e : (fun ω => sw ω ^ 2 * gT ω) = fun ω => (Mr * Part1Lower.radW d ω) * gT ω - r ω ^ 2 * gT ω := by
      funext ω; rw [hrsq ω]; ring
    rw [e]; exact integral_sub hWg hrg
  -- the radial term
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design (x n) (hx n) (hxD n)
  have hW := hN0 n ((le_max_left _ _).trans hnr) _ hT _ hkm (HR.christ (x n) (hx n) (hxD n)) hmass
  rw [lintegral_withDensity_eq_lintegral_mul _ hkm hGm] at hW
  have hW' : ENNReal.ofReal (∫ ω, (Mr * Part1Lower.radW d ω) * gT ω) ≤ ENNReal.ofReal (K' * Real.log n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hWg (Eventually.of_forall fun ω =>
      mul_nonneg (mul_nonneg hMr0 (Part1Lower.radW_pos ω).le) (hgT0 ω))]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hW
    simp only [Pi.mul_apply, hGdef]
    rw [← ENNReal.ofReal_mul (hgT0 ω), mul_comm]
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK'0 hlog)] at hW'
  -- assembly
  have hVb : Part1Lower.Vd d = d * volume.real (ball (0 : E) 1) := Part1Lower.Vd_eq_sphere d
  have hK'e : K' = 2 * (κ * Mr * Part1Lower.Vd d) + ε := by
    rw [hK', hκdef, hVb, finrank_euclideanSpace_fin]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  have hAe : (volume (closure D)).toReal * A * Part1Lower.Vd d / (2 * d * (2 * π) ^ d) =
      κ * (Mr * Part1Lower.Vd d - Q) := by
    rw [hAdef, hκdef, mul_assoc, div_mul_cancel₀ _ hV.ne']; ring
  rw [hAe] at hn
  have hε₁b : ε₁ * (κ * (Mr * Part1Lower.Vd d - Q)) ≤ ε / 2 := by
    have h0 : 0 ≤ κ * (Mr * Part1Lower.Vd d - Q) := mul_nonneg hκ0 (by linarith)
    rw [hε₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε₁l : ε₁ * (κ * (Mr * Part1Lower.Vd d - Q)) * Real.log n ≤ ε / 2 * Real.log n :=
    mul_le_mul_of_nonneg_right hε₁b hlog
  rw [hK'e] at hW'
  change Partials19c.designInfo (x n) f sw ≤ (κ * Q + ε) * Real.log n
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **`cor:verify`(a), several boundary coordinates: the sharp upper bound along each direction.** Under the
hypotheses of `Iθ_dir_lower`, with the design points in `D`: for every direction `w` and `ε > 0`, eventually
`wᵀIₙw ≤ (κ_D wᵀ𝒜w + ε)log n`, `κ_D = |D̄|/{2d(2π)^d}` (`designInfo_dir_upper` for `s_w`). -/
theorem Iθ_dir_upper (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ j, Differentiable ℝ (P.sc j)) {Cg : ℝ}
    (hgrad : ∀ j ω, ‖fderiv ℝ (P.sc j) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (w : Fin q → ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      w ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ w) ≤
        ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d) * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) + ε) *
          Real.log n := by
  intro ε hε
  have hsb : ∀ j ω, |P.sc j ω| ≤ P.Cℓ := fun j ω =>
    (P.sc_abs_le j ω).trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg j) _))
  have hB := Part1Lower.boundaryScoreAssI_dir hd hdiff hsb hgrad hσm hσb hlim w
  obtain ⟨Cg', hCg'⟩ := hB.grad
  have hσwb : ∀ ω, |∑ j, w j * σ j ω| ≤ ∑ j, |w j| * M := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσb j ω) (abs_nonneg _))
  have hσwm : Measurable fun ω => ∑ j, w j * σ j ω := Finset.measurable_sum _ fun j _ => (hσm j).const_mul _
  have hswb : ∀ ω, |∑ j, w j * P.sc j ω| ≤ ∑ j, |w j| * P.Cℓ := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsb j ω) (abs_nonneg _))
  have H := P.designInfo_dir_upper hd hx hD hfr hvol hxD hdes hDen (g := fun ω => ∑ j, w j * P.sc j ω)
    (hB.diff 0) hswb (fun ω => hCg' 0 ω) hσwm hσwb (Part1Lower.dir_lim_comb' hlim w)
    (fun ω => by simp only [P.sc_even]) ε hε
  rw [Part1Lower.integral_sphere_sq_eq_gram hσm hσb w] at H
  filter_upwards [H] with n hn
  rw [designInfo_sw]; exact hn

set_option maxHeartbeats 1000000 in
/-- **`cor:verify`(a), several boundary coordinates: the uniform two-sided bound, unconditional.** On `ass:design`
designs of `n` distinct points of a bounded `D` (`|∂D| = 0`, `|D̄| > 0`), with `f₀` satisfying the density part of
`gd-ass:boundary` and boundary scores `s_j` (differentiable, `‖∇s_j‖ ≤ C_g w_{d/2+1}`) with the directional expansion
`|ω|^{d/2}s_j(ω) − σ_j(ω̂) → 0` (`ass:L`(iii)): uniformly in `w`, `|wᵀIₙw − κ_D(wᵀ𝒜w)log n| ≤ ε|w|² log n`
eventually, `κ_D = |D̄|/{2d(2π)^d}` (`Iθ_dir_unif_of_upper` with `hupw := Iθ_dir_upper`). These are the inputs
`hup`, `hlo` of `gdlan_a_assembly` with `t_n(w) = 2wᵀIₙw`, `c_D = 2κ_D`. -/
theorem Iθ_dir_unif (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ j, Differentiable ℝ (P.sc j)) {Cg : ℝ}
    (hgrad : ∀ j ω, ‖fderiv ℝ (P.sc j) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j ω - Part1Lower.dirN (σ j) ω| ≤ η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      |w ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ w) -
        (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) * Real.log n| ≤
        ε * (∑ j, w j ^ 2) * Real.log n :=
  P.Iθ_dir_unif_of_upper hd hx hD hfr hvol hdes hDen hdiff hgrad hσm hσb hlim
    (fun w => P.Iθ_dir_upper hd hx hD hfr hvol hxD hdes hDen hdiff hgrad hσm hσb hlim w)

/-- The derivative symbol `u ↦ u₀g(ω)` of the one-parameter model with score `g`. -/
noncomputable def projDrE (g : E → ℝ) : ℕ → (Fin 1 → ℝ) → N → E → ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
  fun _ _ _ ω => g ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0

lemma projDrE_single (g : E → ℝ) (n : ℕ) (u : Fin 1 → ℝ) (η : N) (ω : E) (a : Fin 1) :
    projDrE (N := N) g n u η ω (Pi.single a 1) = g ω := by
  rw [Subsingleton.elim a 0]; simp [projDrE]

/-- **The information of the one-parameter model with score `g`** (hosted on the family's design data) is
`designInfo(x_n, f₀, g)`. -/
lemma info_projDrE {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {g : E → ℝ} (hgm : Measurable g)
    {Cb : ℝ} (hgb : ∀ ω, |g ω| ≤ Cb) (n : ℕ) :
    GaussianLean.Skeleton.P2effInfo ((((P.cov (fun n => n) x one).restrW (0 : Fin q → ℝ)).toCovData hx
      (fun n u η ω => exp_pos _) (projDrE g)).info n ((P.cov (fun n => n) x one).restrW 0).η0) 0 =
      Partials19c.designInfo (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) g := by
  set C := (P.cov (fun n => n) x one).restrW (0 : Fin q → ℝ)
  have hgf : Integrable fun ω => g ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := P.integrable_bdd_mul_f0 hgm hgb
  rw [Part1Lower.P2effInfo_fin_one]
  have hq := C.quad_info_eq_trace hx (fun n u η ω => exp_pos _) (DrE := projDrE g)
    (fun n η a => by simp only [projDrE_single]; exact hgf) n (fun _ => 1)
  have hl : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ
      ((C.toCovData hx (fun n u η ω => exp_pos _) (projDrE g)).info n C.η0 *ᵥ fun _ => 1) =
      (C.toCovData hx (fun n u η ω => exp_pos _) (projDrE g)).info n C.η0 0 0 := by
    simp [dotProduct, mulVec]
  have hsv : (fun ω => P1CovData.sv (projDrE g) n C.η0 (fun _ => 1) ω * C.f0 ω) =
      fun ω => g ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    have h1 : ∀ η ω, projDrE (N := N) g n 0 η ω (fun _ => 1) = g ω := fun η ω => by simp [projDrE]
    funext ω; simp only [P1CovData.sv, h1]; rfl
  rw [← hl, hq, hsv, Partials19c.designInfo, div_eq_inv_mul, ← one_div]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The lower bound for one directional boundary score**: under the hypotheses of `designInfo_dir_upper` (design
points in `D` not needed), for every `ε > 0`, eventually `(1 − ε)κ_D(∫_Sσ²)log n ≤ I_T(g)`
(`gd_thm_lower_paperI` for the one-parameter model with score `g`). -/
theorem designInfo_dir_lower (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    {g σg : E → ℝ} (hgd : Differentiable ℝ g) {Cb Cg B : ℝ} (hgb : ∀ ω, |g ω| ≤ Cb)
    (hgg : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    (hσm : Measurable σg) (hσb : ∀ ω, |σg ω| ≤ B)
    (hglim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * g ω - Part1Lower.dirN σg ω| ≤ η)
    (hgeven : ∀ ω, g (-ω) = g ω) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d) *
          (∫ y : sphere (0 : E) 1, σg y ^ 2 ∂(volume : Measure E).toSphere) * Real.log n) ≤
        Partials19c.designInfo (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) g := by
  intro ε hε
  have hV := Part1Lower.Vd_pos hd
  have hB := Part1Lower.boundaryScoreAssI_single hd hgd hgb hgg hσm hσb hglim
  set Q : ℝ := ∫ y : sphere (0 : E) 1, σg y ^ 2 ∂(volume : Measure E).toSphere with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun y => sq_nonneg _
  have hgm : Measurable g := hgd.continuous.measurable
  have hgf : Integrable fun ω => g ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := P.integrable_bdd_mul_f0 hgm hgb
  set C := (P.cov (fun n => n) x one).restrW (0 : Fin q → ℝ)
  have HL := Part1Lower.gd_thm_lower_paperI hd 0 hB (div_nonneg hQ0 hV.le) (fun _ ω => hgeven ω) C hDen
    (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) hx (fun n u η ω => exp_pos _)
    (DrE := projDrE g) (fun n η a => by simp only [projDrE_single]; exact hgm)
    (fun n η a => by simp only [projDrE_single]; exact hgf)
    (fun n b ω => projDrE_single g n 0 C.η0 ω b) hD hfr hvol hdes (eventually_gt_atTop 0) ε hε
  filter_upwards [HL] with n hn
  rw [P.info_projDrE hx hgm hgb n] at hn
  have e : (volume (closure D)).toReal * (Q / Part1Lower.Vd d) * Part1Lower.Vd d / (2 * d * (2 * π) ^ d) =
      (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) * Q := by
    rw [mul_assoc, div_mul_cancel₀ _ hV.ne']; ring
  rw [e] at hn; exact hn

lemma sum_single_comb {p : ℕ} (ι : Fin p → Fin q) (v : Fin p → ℝ) (s : Fin q → ℝ) :
    ∑ k, (∑ i, v i • (Pi.single (ι i) 1 : Fin q → ℝ)) k * s k = ∑ i, v i * s (ι i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_assoc]

/-- The quadratic form of a principal submatrix along `ι` is the quadratic form at `∑v_ie_{ι(i)}`. -/
lemma quad_submatrix {p : ℕ} (I : Matrix (Fin q) (Fin q) ℝ) (ι : Fin p → Fin q) (v : Fin p → ℝ) :
    v ⬝ᵥ (I.submatrix ι ι *ᵥ v) =
      (∑ i, v i • (Pi.single (ι i) 1 : Fin q → ℝ)) ⬝ᵥ (I *ᵥ ∑ i, v i • (Pi.single (ι i) 1 : Fin q → ℝ)) := by
  set w : Fin q → ℝ := ∑ i, v i • (Pi.single (ι i) 1 : Fin q → ℝ) with hw
  have h1 : ∀ k, (I *ᵥ w) k = ∑ j, v j * I k (ι j) := fun k => by
    simp only [mulVec, dotProduct]
    rw [← sum_single_comb ι v (I k)]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have h2 : w ⬝ᵥ (I *ᵥ w) = ∑ i, v i * (I *ᵥ w) (ι i) := by
    simp only [dotProduct]; exact sum_single_comb ι v (I *ᵥ w)
  rw [h2]
  simp only [h1]
  simp only [dotProduct, mulVec, Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- **`cor:verify`(a), several boundary coordinates, for a sub-collection of coordinates.** For coordinates
`ι : Fin p → Fin q` (e.g. the boundary coordinates next to a scale coordinate `τ`) whose scores satisfy the
hypotheses of `Iθ_dir_unif` with angular limits `σ_i`: uniformly in `v`,
`|vᵀ(Iₙ)_{ιι}v − κ_D(vᵀ𝒜v)log n| ≤ ε|v|² log n` eventually, `𝒜 = ∫_Sσσᵀ`. No named inputs. -/
theorem Iθ_sub_dir_unif {p : ℕ} (ι : Fin p → Fin q) (hd : 0 < d) {x : ∀ n, Fin n → E}
    (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ i, Differentiable ℝ (P.sc (ι i))) {Cg : ℝ}
    (hgrad : ∀ i ω, ‖fderiv ℝ (P.sc (ι i)) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin p → E → ℝ} {M : ℝ} (hσm : ∀ i, Measurable (σ i)) (hσb : ∀ i ω, |σ i ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ i ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc (ι i) ω - Part1Lower.dirN (σ i) ω| ≤ η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v : Fin p → ℝ,
      |v ⬝ᵥ ((P.Iθ (fun n => n) x hx n).submatrix ι ι *ᵥ v) -
        (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) * (v ⬝ᵥ (Part1Lower.gramDir σ *ᵥ v)) * Real.log n| ≤
        ε * (∑ i, v i ^ 2) * Real.log n := by
  set κD : ℝ := (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) with hκD
  have hκ0 : 0 ≤ κD := by positivity
  have hB : (κD • Part1Lower.gramDir σ).IsSymm := (Part1Lower.gramDir_symm σ).smul κD
  have hquad : ∀ v : Fin p → ℝ, v ⬝ᵥ ((κD • Part1Lower.gramDir σ) *ᵥ v) =
      κD * (v ⬝ᵥ (Part1Lower.gramDir σ *ᵥ v)) := fun v => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hlogn : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n :=
    (eventually_ge_atTop 1).mono fun n hn => Real.log_nonneg (by exact_mod_cast hn)
  have hsb : ∀ i ω, |P.sc (ι i) ω| ≤ P.Cℓ := fun i ω =>
    (P.sc_abs_le _ ω).trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg _) _))
  have H := Part1Lower.quad_unif_of_pointwise (fun n => (P.Iθ (fun n => n) x hx n).submatrix ι ι)
    (fun n => (P.Iθ_isSymm _ x hx n).submatrix ι) _ hB (fun n => Real.log n) hlogn (fun v ε hε => by
      set g : E → ℝ := fun ω => ∑ i, v i * P.sc (ι i) ω
      have hB1 := Part1Lower.boundaryScoreAssI_dir hd hdiff hsb hgrad hσm hσb hlim v
      obtain ⟨Cg', hCg'⟩ := hB1.grad
      have hσwb : ∀ ω, |∑ i, v i * σ i ω| ≤ ∑ i, |v i| * M := fun ω =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσb i ω) (abs_nonneg _))
      have hσwm : Measurable fun ω => ∑ i, v i * σ i ω :=
        Finset.measurable_sum _ fun i _ => (hσm i).const_mul _
      have hgb : ∀ ω, |g ω| ≤ ∑ i, |v i| * P.Cℓ := fun ω =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsb i ω) (abs_nonneg _))
      have hgl := Part1Lower.dir_lim_comb' hlim v
      have hge : ∀ ω, g (-ω) = g ω := fun ω => by simp only [g, P.sc_even]
      have hQ := Part1Lower.integral_sphere_sq_eq_gram hσm hσb v
      have hA0 : 0 ≤ v ⬝ᵥ (Part1Lower.gramDir σ *ᵥ v) := by
        rw [← hQ]; exact integral_nonneg fun y => sq_nonneg _
      set a := κD * (v ⬝ᵥ (Part1Lower.gramDir σ *ᵥ v))
      have ha0 : 0 ≤ a := mul_nonneg hκ0 hA0
      have HU := P.designInfo_dir_upper hd hx hD hfr hvol hxD hdes hDen (g := g) (hB1.diff 0) hgb
        (fun ω => hCg' 0 ω) hσwm hσwb hgl hge ε hε
      have HLo := P.designInfo_dir_lower hd hx hD hfr hvol hdes hDen (g := g) (hB1.diff 0) hgb
        (fun ω => hCg' 0 ω) hσwm hσwb hgl hge (ε / (a + 1)) (by positivity)
      rw [hQ] at HU HLo
      filter_upwards [HU, HLo, hlogn] with n hu hl hL
      have eI : v ⬝ᵥ ((P.Iθ (fun n => n) x hx n).submatrix ι ι *ᵥ v) =
          Partials19c.designInfo (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) g := by
        rw [quad_submatrix, designInfo_sw]
        congr 1; funext ω
        rw [show (∑ k, (∑ i, v i • (Pi.single (ι i) 1 : Fin q → ℝ)) k * P.sc k ω) =
          ∑ i, v i * P.sc (ι i) ω from sum_single_comb ι v (fun k => P.sc k ω)]
      rw [eI, hquad, abs_le]
      have h1 : ε / (a + 1) * a ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have h2 : ε / (a + 1) * a * Real.log n ≤ ε * Real.log n := mul_le_mul_of_nonneg_right h1 hL
      constructor <;> nlinarith)
  intro ε hε
  filter_upwards [H ε hε] with n hn v
  have := hn v
  rwa [hquad] at this

end MLEJets.Bridge.P1ScoreFamily
