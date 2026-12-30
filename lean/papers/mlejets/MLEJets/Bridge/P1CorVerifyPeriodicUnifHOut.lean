import MLEJets.Bridge.P1CorVerifyPeriodicUnifOut

/-!
# `cor:verify`(b), periodic designs: `hOut` from the paper's hypotheses

Paper: `supp/part1.tex` l.494-497. The hypothesis `hOut` of `cor_verify_b_periodic_full_paper_out` (the lower bound on
the frequencies outside a fixed ball, uniformly on `Uθₙ`) from `out_core` (the taper chain for `r_ϑf₀`, uniform in `ϑ`),
`trG_eq_trace_rTh`, Assumption C (`sum_sq_mul_le_norm`) and, for `ϑ = ϑ₀`, `excluded_freq_rTh`.

Hypotheses beyond those of `cor_verify_b_periodic_full_paper_out`: `ϑ₀ ∈ Θ` and ass:B (B2) on `Θ`
(`Lω`, `hLd`, `hLdiff`: the `ω`-gradient of `ℓ_ϑ` and `‖∇ℓ_ϑ − ∇ℓ_{ϑ₀}‖ ≤ AΣ|ϑ_a−ϑ₀_a|w_{γ_a}w_1`, `supp/part3.tex`
l.36-44), and (for `hOut_of_paper`) the slow variation `hslow` of `f₀`, which `cor_verify_b_periodic_full_paper_B2`
derives from (B2) at `ϑ₀` (`hslow_of_exp_fderiv`); all in the paper.

* **`hOut_of_paper`**, `hslow_of_exp_fderiv`, **`cor_verify_b_periodic_full_paper_B2`** (`cor:verify`(b) without
  `hOut`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Taper GaussianLean.Poisson
  MLEJets.Periodic MLEJets.Periodic.PerPattern
open GaussianLean.Skeleton GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **`hOut` from the paper's hypotheses** (`supp/part1.tex` l.494-497). -/
theorem hOut_of_paper (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N) :
    ∀ η : ℝ, 0 < η → ∃ c' C' ρ : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * ((∫ ω in Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) ρ,
              Pat.trI (h n) P.f0R (fun v => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) v * P.f0R v)
                (fun v => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) v * P.f0R v) ω) / 2 -
            η * ‖fun a => P.Δn K x hx n a /
              Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u := by
  intro η hη
  obtain ⟨cA, hcA, hCev⟩ := hC
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  set η' : ℝ := η * cA / (q + 1) with hη'def
  have hη' : 0 < η' := by positivity
  have hinj0 : ∀ n, Function.Injective fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E) :=
    fun n => (funext (hxe n)) ▸ hx n
  obtain ⟨c', C', hc', hev⟩ := P.out_core Pat hD hDb hfr hD0 hΘU hθ0 Lω hLd hLdiff hslow h hh hh0 K r lam hinj0
    hfull η' hη'
  refine ⟨c', max C' 0, 0, hc', ?_⟩
  filter_upwards [hev, hCev] with n hn hCn
  intro u hu
  set θ := p3Loc P.θ0 (P.Δn K x hx n) u with hθdef
  have hθΘ : θ ∈ Θ := hu
  have hθU := hΘU hθΘ
  rw [P.trG_eq_trace_rTh hx n u]
  have hxf : x n = fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E) := funext (hxe n)
  rw [hxf]
  have hT0 := GaussianLean.trace_inv_mul_self_nonneg
    (specCov_posDef (hinj0 n) P.f0R_ofLp_integrable (fun ω => P.f0R_pos _))
    (GaussianLean.specCov_symm (μ := (volume : Measure E))
      (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
      (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)))
  set T := ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
          specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
          (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
          specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace with hTdef
  set F := fun ω => Pat.trI (h n) P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω
    with hFdef
  have hb := fun ω => P.trI_rTh_bounds Pat hD (hh n) hθU P.CeR_nonneg (P.rTh_env θ hθU) ω
  have hcellfin : volume (Pat.cell (h n)) ≠ ⊤ := (Pat.cell_bounded (hh n)).measure_lt_top.ne
  have hFm : Measurable F := Pat.measurable_trI (h n) P.measurable_f0R (P.measurable_rThR_f0R θ)
    (P.measurable_rThR_f0R θ)
  have hint : IntegrableOn F (Pat.cell (h n)) :=
    Measure.integrableOn_of_bounded hcellfin hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  have hout : ∫ ω in Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) 0, F ω ≤ ∫ ω in Pat.cell (h n), F ω :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem (Pat.cell_measurable _) fun ω _ => (hb ω).1)
      (Filter.Eventually.of_forall fun ω (hω : ω ∈ Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) 0) => hω.1)
  have hxn : 0 ≤ ‖fun a => P.Δn K x hx n a /
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 := sq_nonneg _
  have hmax : C' ≤ max C' 0 := le_max_left _ _
  have hmax0 : 0 ≤ max C' 0 := le_max_right _ _
  by_cases hne : θ = P.θ0
  · -- `ϑ = ϑ₀`: the integrand vanishes
    have hS : Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) 0 ⊆ Pat.cell (h n) := Set.sdiff_subset
    have hSm : MeasurableSet (Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) 0) :=
      (Pat.cell_measurable _).diff Metric.isOpen_ball.measurableSet
    have hz := P.excluded_freq_rTh Pat hD (hh n) hθU P.CeR_nonneg (P.rTh_env θ hθU) hS hSm
    have hm0 : ∀ ω, P.mbar (θ - P.θ0) ω = 0 := fun ω => by
      rw [hne, sub_self]; simp [mbar]
    simp only [hm0, mul_zero, zero_pow two_ne_zero, integral_zero, mul_zero] at hz
    have hin : (∫ ω in Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) 0, F ω) / 2 - η * ‖fun a => P.Δn K x hx n a /
        Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - max C' 0 ≤ 0 := by
      have := mul_nonneg hη.le hxn
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hc'.le hin).trans hT0
  · have H := hn θ hθΘ hne
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc'.le) H
    -- the envelope mass against the normalised parameter
    have hIpos : ∀ a, 0 < Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a := fun a =>
      lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hCn a)
    have hWa : ∀ a, 0 ≤ ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := fun a =>
      setIntegral_nonneg (Pat.cell_measurable _) fun _ _ => sq_nonneg _
    have hW := sum_sq_mul_le_norm (Δ := P.Δn K x hx n) (u := u) hcA hCn hIpos hWa
    have hsub : θ - P.θ0 = fun a => P.Δn K x hx n a * u a := P.p3Loc_sub_θ0 _ _
    have hW' : ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
        q / cA * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 := by
      rw [hsub]; exact hW
    set Xn := ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 with hXn
    have hηq : η' * (q / cA * Xn) ≤ η * Xn := by
      have e : η' * (q / cA * Xn) = η * (q / (q + 1)) * Xn := by
        rw [hη'def]; field_simp
      rw [e]
      have : (q : ℝ) / (q + 1) ≤ 1 := by rw [div_le_one hq1]; linarith
      have := mul_le_mul_of_nonneg_left this hη.le
      nlinarith
    have hW0 : 0 ≤ ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hWa a)
    have k1 := mul_le_mul_of_nonneg_left hW' hη'.le
    linarith

/-- The slow variation `hslow` of `f₀` from (B2) at `ϑ₀` in the form of `cor_verify_b_periodic_full_paper_out`
(`|∇f₀| ≤ C_B(1+|ω|)⁻¹f₀`), via `∇ℓ = ∇f₀/f₀` and `hslow_of_fderiv_le`. -/
theorem hslow_of_exp_fderiv {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x)) :
    ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)) := by
  have hd : ∀ x : E, HasFDerivAt (P.ℓ P.θ0 P.η0)
      ((Real.exp (P.ℓ P.θ0 P.η0 x))⁻¹ • fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x) x := by
    intro x
    have h1 := (hdf x).hasFDerivAt.log (Real.exp_pos _).ne'
    simpa only [Real.log_exp] using h1
  refine P.hslow_of_fderiv_le hCB (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.exp_pos _)]
  have he := Real.exp_pos (P.ℓ P.θ0 P.η0 x)
  calc (Real.exp (P.ℓ P.θ0 P.η0 x))⁻¹ * ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖
      ≤ (Real.exp (P.ℓ P.θ0 P.η0 x))⁻¹ * (CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x)) :=
        mul_le_mul_of_nonneg_left (hbf x) (inv_nonneg.2 he.le)
    _ = CB / (1 + ‖x‖) := by field_simp

/-- **`cor:verify`(b) for periodic designs, without `hOut`** (`supp/part1.tex` l.430-500): the conclusions of
`cor_verify_b_periodic_full_paper_out` from the paper's hypotheses only — the full periodic design, Assumption C,
the paper's identifiability hypothesis, `ϑ₀ ∈ Θ` and ass:B (B2) on `Θ` (`Lω`, `hLd`, `hLdiff`); the slow variation
of `f₀` is derived from (B2) at `ϑ₀` (`hslow_of_exp_fderiv`). -/
theorem cor_verify_b_periodic_full_paper_B2 [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p)
    (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0)
    (hDi : (interior Dd).Nonempty) {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerθ Pat (h n) θ)
    (hθ0 : P.θ0 ∈ Θ) (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω)) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  have hD0 : 0 < (volume (closure Dd)).toReal := by
    have h1 : 0 < volume (interior Dd) := isOpen_interior.measure_pos volume hDi
    have h2 : volume (interior Dd) ≤ volume (closure Dd) :=
      measure_mono (interior_subset.trans subset_closure)
    exact ENNReal.toReal_pos (lt_of_lt_of_le h1 h2).ne' hDb.closure.measure_lt_top.ne
  exact P.cor_verify_b_periodic_full_paper_out hd Pat hD hDb hfr hDi hCB hdf hbf hdg hbg hγd K x hx h hh hh1 hh0 r
    lam hxe hxD hfull hC hΓ hW hΘU Dset O hIDp
    (P.hOut_of_paper Pat hD hDb hfr hD0 hΘU hθ0 Lω hLd hLdiff (P.hslow_of_exp_fderiv hCB hdf hbf) K x hx h hh hh0 r lam hxe hfull hC Dset O)

end MLEJets.Bridge.P1ScoreFamily
