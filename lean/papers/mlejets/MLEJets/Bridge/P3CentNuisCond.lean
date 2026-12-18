import MLEJets.Bridge.P3CentNuisEnd
import MLEJets.Bridge.P3OneStepNuisL2

/-!
# The (c)-conditions and `NuisCondEigen` at `η ∈ H` for the centred model with nuisance

Paper: `supp/part3.tex`, `sec:lk-hyp` (conditions (c)), `thm:lk-main`(c), applied to the centred model with nuisance
(`centNuisCov`, unknown smoothness, Assumption H), as in the proofs of `thm:nuislan` and `thm:onestep`.

* `centNuis_hyp0`: `P3PaperHyp0L2` for the nuisance model with `RepMatConcl` on `H`: the representation `cnRep C_s`
  at `η₀` (`C_s ≥ max(C_b,1)` and the constant of (N)), `HypCMe` at every `η ∈ H` (`LocalM`, `Reg`, `RegC`, (F5), the
  tail of `w'`, the spectrum `cnRep_hSpec`, (N) `cnRep_hN1end`), `L2Rep.repMatConclE`;
* `centNuis_hypNuis`: `P3PaperHypNuisL2` at every `η ∈ H`: the whitening and `B_a(η)` in the coordinates of `η₀`
  (`cnRep_whitens`, `cnRep_repB`) and the (a)-part at `η` (the representation of the slice at `η`, `centNuis_rep_at`);
* `centNuis_conds`: for every `η ∈ H`: `NuisCondEigen` at `η` (`nuisCondEigen_of_repMat`), (c1)
  `Γₙ(η) - Γₙ(η₀) → 0`, contiguity `P_{ϑ₀,η} ◁▷ P₀` of the laws of the grid data, `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`.

Inputs: `ass:H` (`AssHS`), `U` open convex `∋ ϑ₀`, the grid design in a bounded `D` with `|D̄| > 0`, `0 < h ≤ 1`, and the
envelope system of `(M^h_a, Δ_aa)` (`GridEnvSys`; from the first part of Assumption G at `η₀`, `centEnv_gridEnvSys_of_assF`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnCond

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The representation constant**: `C_s ≥ max(C_b,1)` (`LocalM`) and `≥` the constant of (N) (`cnRep_hN1end`). -/
theorem centNuis_Cs {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).LocalM ∧
      ∀ η ∈ H, (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HN1end (wN γ') η := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, -, hLoc⟩ := centModel_localM_Cs (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  obtain ⟨Kn, -, hN⟩ := cnRep_hN1end hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  refine ⟨max (max Cb 1) Kn, (le_max_right _ _).trans (le_max_left _ _), cnRep_localM hH hU hUc hx₀ N Δ noise h m hΔ
    hh hh1 hm ?_, hN _ (le_max_right _ _)⟩
  have := hLoc (max (max Cb 1) Kn) (le_max_left _ _) (l2RhoD h)
  unfold cnRepS centSlice cnMe
  exact this

theorem cnRep_reg' (Cs : ℝ) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Reg := by
  refine cnRep_reg hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm ?_
  have hF := hH.F _ (cnH_mem hH.η0_mem η0)
  have := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).l2Rep_reg_env
    (D2r := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).D2rN (centD2N (L (cnH H η0 η0)) x₀ h))
    (ρ := l2RhoD h) (Δ := Δ) (Me := fun n a ω => centEnv γ (h n) a ω) Cs
    (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  exact this

/-- **`P3PaperHyp0L2` with `RepMatConcl` on `H`** for the centred model with nuisance. -/
theorem centNuis_hyp0 {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Cs : ℝ}
    (hL : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).LocalM)
    (hN : ∀ η ∈ H, (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HN1end (wN γ') η)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    P3PaperHyp0L2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (fun n u => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η0)
      (fun n a => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n η0 a)
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).E (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).D
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Eeta
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Beta H (cnV hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) := by
  set R := cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  set D := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  have hW := cnRep_whitens hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  have hR := cnRep_reg' hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  obtain ⟨C₀, h5⟩ := cnRep_hF5 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid Cs
  have hC : ∀ η ∈ H, R.HypCMe (wN γ') C₀ d η := fun η hη =>
    ⟨hL, hR, cnRep_regC hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs η, h5,
      cnRep_hW hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs,
      cnRep_hSpec hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs hη, hN η hη⟩
  refine ⟨fun n => ⟨(hW n).1, ?_⟩, fun n u => (hW n).2.2 u η0, Eventually.of_forall fun n a =>
    cnRep_repB hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n a η0,
    fun n a => D.toCovData_isDeriv n η0 a, L2Rep.repMatConclE R hL hR hC⟩
  have h2 : cnV hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n * (cnV hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n)ᵀ =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 (0 : Fin (p + 2) → ℝ)) η0 :=
    (hW n).2.1
  rw [WithLp.toLp_zero] at h2
  exact h2

/-- **`P3PaperHypNuisL2` at `η ∈ H`** for the centred model with nuisance. -/
theorem centNuis_hypNuis {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) (Cs : ℝ)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    {η : P3Vec r} (hη : η ∈ H) :
    P3PaperHypNuisL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig
      (fun n η a => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Δ n a •
        (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n η a)
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Eeta
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Beta H (cnV hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) η := by
  set D := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  have hW := cnRep_whitens hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  obtain ⟨Cb, -, hR0, hW', hL', hR', -⟩ := centNuis_rep_at hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid
    hES η
  set Ms := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  set R' := Ms.l2Rep Ms.DrN (Ms.D2rN (centD2N (L (cnH H η0 η)) x₀ h))
    (fun n a x => max Cb 1 * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ _ => 0)
  have hMm' : ∀ n a, AEStronglyMeasurable (R'.M n a) (R'.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      (((continuous_centEnv (hh n) a).measurable).comp ((WithLp.measurable_ofLp _ _).comp
        measurable_fst)))).aestronglyMeasurable
  have hrepD' := R'.repD_of_whiten hL' hR' hMm' (Sg := fun n u => D.Sig n (WithLp.toLp 2 u) η)
    (fun n u => (hW' n).2.2 u) (fun n a => D.toCovData_isDeriv n η a)
  refine ⟨hη, fun n => ?_, Eventually.of_forall fun n a => cnRep_repB hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n a η,
    fun n a => D.toCovData_isDeriv n η a, fun n => (D.isCovModel_toModel A).SigN_pd n 0 η,
    R'.E, R'.D, Ms.sqrtW, R'.Eeta, R'.Beta, fun n => ⟨(hW' n).1, ?_⟩, fun n u => (hW' n).2.2 u, hrepD',
    R'.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := d) hL' hR' fun e he => absurd he (Set.notMem_empty e)⟩
  · have h2 := (hW n).2.2 0 η
    beta_reduce at h2
    rw [WithLp.toLp_zero] at h2
    exact h2
  · exact (hW' n).2.1

/-- **The (c)-conditions at every `η ∈ H`** for the centred model with nuisance: `NuisCondEigen` at `η`, (c1)
`Γₙ(η) - Γₙ(η₀) → 0`, mutual contiguity of the laws of the grid data at `(ϑ₀,η)` and `(ϑ₀,η₀)`, and
`Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`; also the LAN conditions at `η₀` (`P3GaussCond0`). -/
theorem centNuis_conds {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
    let P := D.toModel A
    P3GaussCond0 P (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) ∧
    ∀ e ∈ H, NuisCondEigen (D.isCovModel_toModel A).cov e ∧
      Tendsto (fun n => P.Γn n e - P.Γn n P.η0) atTop (𝓝 0) ∧
      P3MutContig (fun n => P.Pn n 0 e) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM e) (fun n ω => P.Z n e ω - P.Z n P.η0 ω) atTop 0 ∧
      TendstoInMeasure (P.QM P.η0) (fun n ω => P.Z n e ω - P.Z n P.η0 ω) atTop 0 ∧ P.LAN e := by
  intro D P
  obtain ⟨Cs, -, hL, hN⟩ := centNuis_Cs hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  have h0 := centNuis_hyp0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hL hN A
  have hcm := D.isCovModel_toModel A
  have hc := hcm.toP3IsCovAt
  have hG := hc.isGaussian.toModel
  have hD := P3CovData.p3CovD_eq_Dw_toModel D A
  have hg0 := p3GaussCond0_of_repMat hc h0
  refine ⟨hg0, fun e he => ?_⟩
  have hnu := centNuis_hypNuis hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES Cs A he
  have hnear := p3GaussianNearEigen_of_repMat hc h0 hnu (hcm.identAt e)
  obtain ⟨gg, W, E', D', hcc⟩ := hnear
  obtain ⟨S, Bm, hS, hBm, hΔi⟩ := hcc.hΔinv
  obtain ⟨CF, hCF⟩ := hcc.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hcc.hspec
  have hY := hcc.toIsGaussianAt
  exact ⟨nuisCondEigen_of_repMat hcm h0 hD hnu, hY.info_sub_tendsto_inv hG S Bm hS hBm hΔi hg0.lan.h3,
    hY.mutContig_of_eigen hG hc₁ hspec hCF, (p3GaussianNearEigen_of_repMat hc h0 hnu (hcm.identAt e)).score_sub hG,
    hY.score_sub_tendstoInMeasure_base hG hcc.htrM hcc.hshift, hY.lan hcc.h1 hcc.h2 hcc.hC hcc.hnormD⟩

end cnCond

end MLEJets.Bridge
