import MLEJets.Bridge.GridCentNuisEndU_51j
import MLEJets.Bridge.P3CentNuisAt
import MLEJets.Bridge.P3CentC2Cont
import MLEJets.Bridge.P3CentModelULocal

/-!
# G1' groundwork: `P3CentNuisAt` (representation and uniform expansions at `η`) on the UNCLIPPED model

Re-run on `centNuisCovU` of `P3CentNuisAt.lean`, names suffixed `U`.

No `sorry`, no `axiom`.
-/


namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)


section centC2U

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The `C²` of (E) for the `L²(C_h)` representation of `centModelU`** (as `centModel_D2r_contOn`; the bound of
`∂²f^c` from `abs_centD2_le_U`, uniform K(i)). -/
theorem centModelU_D2r_contOn (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0))
    (Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) (T : ℝ) :
    let M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
    let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) Me ρ
    ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T) := by
  intro M R
  obtain ⟨s', K, hs', hK0, hKb⟩ := abs_centD2_le_U hK hF hU hx₀ hLS
  filter_upwards [centModelU_ball_sub hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm hΔ0 hΔlog T]
    with n hn a x
  set S : Set (Fin (p + 2) → ℝ) := {u | M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n}
  have hsub : Metric.closedBall (0 : Fin (p + 2) → ℝ) T ⊆ S := fun u hu => (hn hu).1
  set ℓ : (Fin (p + 2) → ℝ) → P3Vec (p + 2) := fun u => WithLp.toLp 2 (p3Loc (WithLp.ofLp M.ϑ0) (M.Δ n) u)
  have hℓ : Continuous ℓ := (PiLp.continuous_toLp 2 _).comp (continuous_p3Loc _ _)
  have hS : ∀ u ∈ S, ℓ u ∈ M.Θ' n := fun u hu => by
    rw [show ℓ u = M.pt n (WithLp.toLp 2 u) from (M.pt_toLp_eq n u).symm]; exact hu
  have hfold : ∀ b, ContinuousOn (fun u => foldSum (M.h n)
      (fun ξ => centD2N L x₀ h n (ℓ u) a b ξ) (WithLp.ofLp x.1)) S := fun b =>
    continuousOn_foldSumV_param (G := fun u ξ => centD2N L x₀ h n (ℓ u) a b ξ)
      (B := K * (1 + 2 * |Real.log (1 / h n)|) ^ 2) hs' (M.hh n)
      (fun ξ => (continuousOn_centD2 hF.smooth hU x₀.2.2 (h n) a b ξ).comp hℓ.continuousOn
        fun u hu => hS u hu)
      (fun t ht ξ => by rw [Real.norm_eq_abs]; exact hKb (h n) _ (hS t ht) a b ξ) _
  have hg : ContinuousOn (fun u => ∑ b, (M.Δ n a * M.Δ n b * foldSum (M.h n)
      (fun ξ => centD2N L x₀ h n (ℓ u) a b ξ) (WithLp.ofLp x.1) / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) b) S :=
    continuousOn_finsetSum _ fun b _ =>
      (((continuousOn_const.mul (hfold b)).div_const _).smul continuousOn_const)
  refine (hg.mono hsub).congr fun u hu => ?_
  show M.D2rN (centD2N L x₀ h) n a u M.η0 x = _
  unfold P3FoldModelN.D2rN
  rw [M.ptS_of_mem (hsub hu)]
  rfl

end centC2U

section centNuisAt

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The representation at `(ϑ₀^c,η*)`**: whitening of `Σ(·,η*)` of the nuisance model, `LocalM`, `Reg`, `C²`. -/
theorem centNuis_rep_atU {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) (es : P3Vec r) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      let Ms := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm es
      let R := Ms.l2Rep Ms.DrN (Ms.D2rN (centD2N (L (cnH H η0 es)) x₀ h))
        (fun n a x => max Cb 1 * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
        (fun _ _ => 0)
      R.η₀ = es ∧
      R.WhitensAt (fun n u η => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n
        (WithLp.toLp 2 u) η) Ms.sqrtW ∧
      R.LocalM ∧ R.Reg ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T) := by
  have he := cnH_mem hH.η0_mem es
  have hE := hH.E _ he
  have hF := hH.F _ he
  have hLS := hH.logScale _ he
  obtain ⟨Cb, hCb, hLoc0⟩ := centModelU_localM_Cs hE hF hU hx₀ hLS (hKη _ he) N es Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  have hLoc := hLoc0 (max Cb 1) le_rfl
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
  · exact centModelU_D2r_contOn hE hF hU hx₀ hLS (hKη _ he) N es Δ noise h m hΔ hh hh1 hm hΔ0 hΔlog _ _ T

/-- **`thm:lk-main`(b) at `η*`, centred model with nuisance**: with the (c)-conditions at `η*` (`NuisCondEigen`, (c1)),
the uniform score expansion at `η*` under `P₀` (with `Z(η₀)`, `Γₙ(η₀)`) and `InfoUnif η*`. -/
theorem centNuis_unif_atU {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) (es : P3Vec r)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    (hη : NuisCondEigen ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov es)
    (hc1 : ∀ i j, Tendsto (fun n =>
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov.info n es i j -
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov.info n
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).cov.η₀ i j)
      atTop (𝓝 0)) :
    let P := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A
    AsymptoticStats.UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) es ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif es := by
  intro P
  set C := centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
  obtain ⟨Cb, -, hR0, hW, hLM, hR, hC2⟩ := centNuis_rep_atU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid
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
