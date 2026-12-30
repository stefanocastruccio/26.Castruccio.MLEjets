import MLEJets.Bridge.P3CentNuisModel
import MLEJets.Bridge.P3NuisCondEigenRep

/-!
# `thm:lk-main`(b) at a nuisance value `η* ∈ H` for the centred model with nuisance

Paper: `supp/part3.tex`, proof of `prop:uniform` / `thm:onestep` (`thm:lk-main`(b) at `η*`), unknown smoothness with
Assumption H. The model is `centNuisCov` (`P3CentNuisModel.lean`), norming any `Δ` with the envelope system of
`(M^h_a, Δ_aa)` (`GridEnvSys`; in the paper `Δ = Δ_h(η₀)` from Assumption G at `η₀`).

* `centNuis_rep_at`: the `L²(C_h)` representation at `(ϑ₀^c,η*)` (that of the slice `centSlice η*`, whose base
  nuisance is `η*`) whitens `Σ(·,η*)` of the nuisance model and satisfies `LocalM`, `Reg` and the `C²` of (E)
  (from Assumptions E, F at `η*` and the envelope system: `centModel_localM`, `centModel_D2r_contOn`);
* `centNuis_unif_at`: given `NuisCondEigen` at `η*` and (c1) at `η*` (the (c)-conditions of `sec:lk-hyp` at `η*`),
  the uniform score expansion `sup_{|u|≤T}|Δ∇ℓ(u,η*) - Z(η₀) + Γₙ(η₀)u| → 0` under `P₀` and the uniform information
  approximation `sup_{|u|≤T}|ΔI(u,η*)Δ - Γₙ(η₀)| → 0` (`L2Rep.scoreUnifHS`, `L2Rep.infoField_unif`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section centNuisAt

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The representation at `(ϑ₀^c,η*)`**: whitening of `Σ(·,η*)` of the nuisance model, `LocalM`, `Reg`, `C²`. -/
theorem centNuis_rep_at {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) (es : P3Vec r) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      let Ms := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm es
      let R := Ms.l2Rep Ms.DrN (Ms.D2rN (centD2N (L (cnH H η0 es)) x₀ h))
        (fun n a x => max Cb 1 * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
        (fun _ _ => 0)
      R.η₀ = es ∧
      R.WhitensAt (fun n u η => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n
        (WithLp.toLp 2 u) η) Ms.sqrtW ∧
      R.LocalM ∧ R.Reg ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T) := by
  have he := cnH_mem hH.η0_mem es
  have hE := hH.E _ he
  have hF := hH.F _ he
  have hLS := hH.logScale _ he
  obtain ⟨Cb, hCb, hLoc⟩ := centModel_localM hE hF hU hUc hx₀ hLS N es Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, hCb, ?_⟩
  intro Ms R
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔ n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  have hWc := P3FoldCov.l2Rep_whitens (C := Ms.toFoldCov) (hpos := Ms.F_zero_pos) (hmeas := Ms.F_zero_meas)
    (hW := Ms.sqrtW_unit) (hWW := Ms.sqrtW_mul) (Dr := Ms.DrN) (D2r := Ms.D2rN (centD2N (L (cnH H η0 es)) x₀ h))
    (Me := fun n a x => max Cb 1 * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
    (ρ := fun _ _ => 0)
  refine ⟨rfl, fun n => ⟨(hWc n).1, (hWc n).2.1, fun u => (hWc n).2.2 u es⟩, hLoc _, ?_, fun T => ?_⟩
  · exact Ms.l2Rep_reg_env (max Cb 1) (fun n a => (continuous_centEnv (hh n) a).measurable)
      (fun n a ω => centEnv_nonneg _ a ω)
      (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  · exact centModel_D2r_contOn hE hF hU hUc hx₀ hLS N es Δ noise h m hΔ hh hh1 hm hΔ0 hΔlog _ _ T

/-- **`thm:lk-main`(b) at `η*`, centred model with nuisance**: with the (c)-conditions at `η*` (`NuisCondEigen`, (c1)),
the uniform score expansion at `η*` under `P₀` (with `Z(η₀)`, `Γₙ(η₀)`) and `InfoUnif η*`. -/
theorem centNuis_unif_at {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) (es : P3Vec r)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    (hη : NuisCondEigen ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov es)
    (hc1 : ∀ i j, Tendsto (fun n =>
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov.info n es i j -
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov.info n
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov.η₀ i j)
      atTop (𝓝 0)) :
    let P := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A
    AsymptoticStats.UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) es ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif es := by
  intro P
  set C := centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  obtain ⟨Cb, -, hR0, hW, hLM, hR, hC2⟩ := centNuis_rep_at hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid
    hES es
  have hc := C.toCovData.isCovModel_toModel A
  have hGa := hc.toP3IsCovAt.isGaussian.toModel
  have hdv : hc.cov.IsDeriv := C.toCovData.toCovData_isDeriv
  have hD := P3CovData.p3CovD_eq_Dw_toModel C.toCovData A
  have hscore := p3ScoreCubeWithin_of_exper hc hD (ηs := es)
    (L2Rep.scoreUnifHS hc.cov.isCovExper_toExper hdv hW hLM hR hC2 hη hc1).toWithin
  refine ⟨hscore.unifScoreApprox hGa, ?_⟩
  intro T' ε hε
  filter_upwards [L2Rep.infoField_unif hdv hW hLM hR hc1 T' ε hε] with n hn u hu i j
  change |(P3norm ((C.toCovData.toModel A).Δ n) ((C.toCovData.toModel A).Info n u es) -
    (C.toCovData.toModel A).Γn n P.η0) i j| ≤ ε
  rw [hc.infoMatches n u es, hc.Γn_eq_info n P.η0]
  exact hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j

end centNuisAt

end MLEJets.Bridge
