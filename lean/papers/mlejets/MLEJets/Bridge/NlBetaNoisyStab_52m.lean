import MLEJets.Bridge.NlBetaAss_52m
import MLEJets.Bridge.P2CNuisStabGenC0_51w

/-!
# `prop:nlbeta`(b), general family: stability in the nuisance (`thm:lk-main`(c1)–(c3)) under `ass:nlbeta`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (l.594–613): "Theorem `thm:lk-main`(a)–(c) give (b)"; (c1)–(c3)
are `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` and mutual contiguity, at every `η ∈ H`.

`noisy_stab_eta(_rates)` (51p/51w) proves (c1)–(c3) for any `NlBetaFamily` from the local conditions `LocalM`, `RegL4`,
`Dr0` of SOME representation of the noisy model, and the nuisance bound `NuisDecayScore`. Here these inputs are
discharged for the concrete representation `noisyRepB_52m` of `NlBetaNoisySymb_52m`:

* **`NlBetaAss_52m.nuisDecayScore_52m`**: `NuisDecayScore η` at every `η ∈ H`, from the package (the nuisance score
  bound and the mixed bound of `ass:scorebounds`, integrated over the convex `H'`);
* **`noisyRepB_regL4_52m`**: `RegL4` (measurability; `M²Π`, `M⁴Π ∈ L¹` from the (V3) integrability);
* **`nlbeta_stab_eta_52m`**: (c1), (c2), (c3) and the `P_{ϑ₀,η}` score difference at every `η ∈ H`, for a GENERAL
  `NlBetaFamily` satisfying `NlBetaAss_52m`, given the norming rates (`Δₙ → 0`, `Δₙ_βLₙ → 0`; `prop:nlbeta`(a)),
  a band `bₙ → 0` with `T|Δₙ_β| ≤ bₙ`, and the (V3) envelope integrals (`L²` bound, `L⁴ → 0`) of the
  representation. Before this round (c1), (c2) were proved for the affine Matérn link only (`affModelK_stab_eta_51p`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

/-- **`NuisDecayScore` at every `η ∈ H`** from the package: `|ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η₀}| ≤ C_ηR_Hw_{γ'}` and
`|∂ₐℓ_{ϑ₀,η} − ∂ₐℓ_{ϑ₀,η₀}| ≤ CR_Hw_{γ'}` (mean value inequality on the convex `H'`). -/
theorem NlBetaAss_52m.nuisDecayScore_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∃ Cη : ℝ, ∀ η ∈ H, P.NuisDecayScore η γ' Cη := by
  classical
  obtain ⟨Cη, RH, hn⟩ := h.nuis
  have hdec := hn.nuisDecay
  have hRH : 0 ≤ RH := (norm_nonneg _).trans (hn.bd _ hn.mem)
  have hC := h.C_nonneg_52m
  have hw0 : ∀ ω : EuclideanSpace ℝ (Fin d), 0 < GaussianLean.R1.wP γ' ω := fun ω => by
    unfold GaussianLean.R1.wP; positivity
  have hCR : 0 ≤ Cη * RH := by
    have := hdec.dec P.η0 h.η0mem 0
    simp only [sub_self, abs_zero] at this
    exact nonneg_of_mul_nonneg_left this (hw0 0)
  refine ⟨Cη * RH + C * RH, fun η hη => ⟨hdec.gt, fun ω => ?_, fun ω j => ?_⟩⟩
  · refine (hdec.dec η hη ω).trans (mul_le_mul_of_nonneg_right ?_ (hw0 ω).le)
    nlinarith
  · choose G hG hGb using fun e (he : e ∈ H') => h.nuisMixed e he ω j
    have hmv := hn.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun e => P.Dℓ P.ϑ0 e ω (Pi.single j 1))
      (f' := fun e => if he : e ∈ H' then G e he else 0) (C := C * GaussianLean.R1.wP γ' ω)
      (fun e he => by simpa [he] using hG e he) (fun e he => by simpa [he] using hGb e he) hn.mem (hn.sub hη)
    rw [Real.norm_eq_abs] at hmv
    calc |P.Dℓ P.ϑ0 η ω (Pi.single j 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single j 1)|
        ≤ C * GaussianLean.R1.wP γ' ω * ‖η - P.η0‖ := hmv
      _ ≤ C * GaussianLean.R1.wP γ' ω * RH :=
          mul_le_mul_of_nonneg_left (hn.bd η (hn.sub hη)) (mul_nonneg hC (hw0 ω).le)
      _ ≤ (Cη * RH + C * RH) * GaussianLean.R1.wP γ' ω := by nlinarith [hw0 ω]

variable (P) (D2ℓ) (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ : ℝ)

/-- **`RegL4` of `noisyRepB_52m`**: measurable symbols and envelopes; `M²Π`, `M⁴Π ∈ L¹` from the integrability of
`(Δm)²Π`, `(Δm)⁴Π`. -/
theorem noisyRepB_regL4_52m (Cs : ℝ) (hwm : ∀ j, Measurable (w j))
    (hint2 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x)
      ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n))
    (hint4 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x)
      ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n)) :
    (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).RegL4 := by
  set Rp := P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs
  have hmeasEnv : ∀ n a, Measurable (P.noisyEnvB_52m w L b σ0sq κ n a) := by
    intro n a
    refine measurable_fun_sum ?_ measurable_const
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => if h : a = Fin.last q then (0 : ℝ) else
      P.menvC w L n (a.castPred h) p.1 * (1 + ‖p.1‖) ^ (2 * b n)
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact ((P.measurable_menvC w hwm L n _).comp measurable_fst).mul
        (((measurable_const.add measurable_norm).pow_const _).comp measurable_fst)
  refine ⟨fun n u => ?_, fun n a => ?_, fun n a => ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable (measurable_fun_sum ?_ measurable_const)
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
      Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) P.η0 p.1) / P.f0 p.1 - 1
    exact (((Real.measurable_exp.comp (P.meas _ _)).div P.f0_meas).sub_const 1).comp measurable_fst
  · refine Measurable.aestronglyMeasurable (measurable_fun_sum ?_ measurable_const)
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
      P.noisyDrB_52m L Δ σ0sq n 0 P.η0 (Sum.inl p) (Pi.single a 1)
    simp_rw [P.noisyDrB_inl_52m]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact (P.DrC_meas_at L (jetΔ Δ) n _ _ P.η0).comp measurable_fst
  · exact (((hmeasEnv n a).const_mul _).const_mul Cs).aestronglyMeasurable
  · filter_upwards [hint2, hint4] with n h2 h4 a
    refine ⟨((h2 a).const_mul (Cs ^ 2)).congr (ae_of_all _ fun x => ?_),
      ((h4 a).const_mul (Cs ^ 4)).congr (ae_of_all _ fun x => ?_)⟩
    · show Cs ^ 2 * ((Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 2 * chrW (Rp.φ n) x) =
        (Cs * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x)) ^ 2 * chrW (Rp.φ n) x
      ring
    · show Cs ^ 4 * ((Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 * chrW (Rp.φ n) x) =
        (Cs * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x)) ^ 4 * chrW (Rp.φ n) x
      ring

/-- **`thm:lk-main`(c1)–(c3) at every `η ∈ H` for a general family under `ass:nlbeta`** (`prop:nlbeta`(b), stability
part): for the noisy model `(noisyCov …).toModel A` of ANY `NlBetaFamily` satisfying `NlBetaAss_52m`, on a design in
a bounded set, `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` under `P₀` and under `P_{ϑ₀,η}`, and the laws at `(ϑ₀,η)` and
`(ϑ₀,η₀)` are mutually contiguous. Inputs beyond the package: the norming rates `Δₙ → 0`, `Δₙ_βLₙ → 0`
(`prop:nlbeta`(a)), a band `bₙ → 0` with `T|Δₙ_β| ≤ bₙ` eventually, `κ > 0`, and the (V3) envelope integrals of the
representation (integrability, `Δ²∫m²Π ≤ C`, `Δ⁴∫m⁴Π → 0`). -/
theorem nlbeta_stab_eta_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hbΔ : ∀ T : ℝ, ∀ᶠ n in atTop, T * |Δ n (Fin.castSucc P.iβ)| ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hint2 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x =>
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x)
      ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n))
    (hint4 : ∀ n a, Integrable (fun x =>
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x)
      ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x,
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x
        ∂(P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∫ x,
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x
        ∂(P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n)
      atTop (𝓝 0))
    {η : P2Vec r} (hη : η ∈ H) :
    let M := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  obtain ⟨Cη, hND⟩ := h.nuisDecayScore_52m
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ Cs hN hN2
    hwm hb0 hκ le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ Cs hwm
    hint2 (Eventually.of_forall hint4)
  exact P.noisy_stab_eta_rates L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a z))
    A hd hD hxD (P.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ) hloc hreg hΔ0 hβL (hND η hη)

end NlBetaFamily

end MLEJets.NlBeta
