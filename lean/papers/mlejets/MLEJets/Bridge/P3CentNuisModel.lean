import MLEJets.Bridge.P3CentOneStepPaper

/-!
# `sec:unknown` with a nuisance: the centred model `F^c(·;ϑ^c,η) = f_{A_hϑ^c,η}` (Assumption H, unknown smoothness)

Paper: `supp/part3.tex`, Section `sec:unknown` (*Model*, *Centred coordinates*, Assumptions E–G) and `ass:H`
(unknown smoothness: `U` of Assumption F in place of `Θ'`, `w_a = w_{γ_j}` for `a = θ_j`, `w_a = 1` for `a ∈ {τ,β}`).
The model is given by its log-density `L η ϑ ω = log f_{ϑ,η}(ω)`.

* `AssHS`: Assumption H for the unknown-smoothness model: `H'` open convex, `H ⊆ H'` compact, `η₀ ∈ H`,
  `γ' > d/2`; (i) on `U × H'`: `(ϑ,η) ↦ L η ϑ ω` is `C²`, with `η`-derivatives `∂_ηL`, `∂_η∂_vL` (`v` a raw jet
  direction) and `‖∂_ηL‖ ≤ C_Nw_{γ'}`, `‖∂_η∂_aL‖ ≤ C_Nw_{γ'}w_a` for `a = τ, θ_j, β`; (ii) for every `η ∈ H`,
  Assumptions E and F for `ϑ ↦ L η ϑ` on the common `U` with the common orders `γ_j`, and the model's log-scale
  structure `f_{ϑ,η} = e^τg_{θ,β,η}`. (Assumption G at `η₀` is stated separately, as in `thm:lanS`.)
* `cnH`: the nuisance read inside `H` (`η` for `η ∈ H`, `η₀` otherwise); `centSlice e`: the centred model of
  `ϑ ↦ L (cnH e) ϑ` (`centModel`, with base nuisance `e`): for `e ∈ H` the paper's centred model at `e`;
* `centNuisCov`: the folded covariance data of the grid model with nuisance, `F n u η = (F^c_{ϑ₀^c+Δₙu,cnH η})_h`:
  at every `η` its fields are those of `centSlice η` (definitionally), so the slice results of `thm:lanS` /
  `thm:onestep` (no nuisance) apply at each `η ∈ H`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

/-- **Assumption `ass:H` for the unknown-smoothness model** (`supp/part3.tex`), with the log-density
`L η ϑ ω = log f_{ϑ,η}(ω)`; `dηL`, `dηpd` are the `η`-derivatives of `L` and of its raw `ϑ`-directional derivatives. -/
structure AssHS (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (γ : Fin p → ℝ)
    (H H' : Set (P3Vec r)) (η0 : P3Vec r) (γ' CN : ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen H'
  convex : Convex ℝ H'
  H_compact : IsCompact H
  H_sub : H ⊆ H'
  η0_mem : η0 ∈ H
  γ'_gt : (d : ℝ) / 2 < γ'
  CN_nonneg : 0 ≤ CN
  /-- (i): `C²` in `(ϑ,η)` on `U × H'` -/
  C2 : ∀ ω, ContDiffOn ℝ 2 (fun z : Jet p × P3Vec r => L z.2 z.1 ω) (U ×ˢ H')
  hasDeriv_L : ∀ x ∈ U, ∀ e ∈ H', ∀ ω, HasFDerivAt (fun e' => L e' x ω) (dηL e x ω) e
  hasDeriv_pd : ∀ x ∈ U, ∀ e ∈ H', ∀ v ω, HasFDerivAt (fun e' => pd (L e') x v ω) (dηpd e x v ω) e
  /-- (i): `|∂_η log f| ≤ C w_{γ'}` -/
  bd_L : ∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖dηL e x ω‖ ≤ CN * Partials19b.wEnv γ' ω
  /-- (i): `|∂_η∂_a log f| ≤ C w_{γ'}w_a`, `a = τ` (`w_τ = 1`) -/
  bd_tau : ∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖dηpd e x eTau ω‖ ≤ CN * Partials19b.wEnv γ' ω
  /-- (i): `a = θ_j` (`w_a = w_{γ_j}`) -/
  bd_th : ∀ x ∈ U, ∀ e ∈ H', ∀ j ω, ‖dηpd e x (eTh j) ω‖ ≤ CN * (Partials19b.wEnv γ' ω * Partials19b.wEnv (γ j) ω)
  /-- (i): `a = β` (`w_β = 1`) -/
  bd_be : ∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖dηpd e x eBe ω‖ ≤ CN * Partials19b.wEnv γ' ω
  /-- (ii): Assumption E at every `η ∈ H` -/
  E : ∀ e ∈ H, AssE (L e) x₀ U
  /-- (ii): Assumption F at every `η ∈ H` (common `U`, common orders `γ_j`) -/
  F : ∀ e ∈ H, AssF (L e) x₀ U γ
  /-- the model's log-scale structure `f_{ϑ,η} = e^τg_{θ,β,η}` -/
  logScale : ∀ e ∈ H, ∀ x ω, L e x ω = x.1 + L e (0, x.2) ω

section centNuis

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The nuisance read inside `H`: `η` for `η ∈ H`, `η₀` otherwise. -/
noncomputable def cnH (H : Set (P3Vec r)) (η0 : P3Vec r) (e : P3Vec r) : P3Vec r := if e ∈ H then e else η0

lemma cnH_mem (hη0 : η0 ∈ H) (e : P3Vec r) : cnH H η0 e ∈ H := by
  unfold cnH; split_ifs with h
  · exact h
  · exact hη0

lemma cnH_of_mem {e : P3Vec r} (he : e ∈ H) : cnH H η0 e = e := by unfold cnH; simp [he]

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The centred model at the nuisance value `cnH e`** (`centModel` of `ϑ ↦ L (cnH e) ϑ`, base nuisance `e`). -/
noncomputable def centSlice (e : P3Vec r) : P3FoldModelN (p + 2) r d :=
  centModel (hH.E _ (cnH_mem hH.η0_mem e)) (hH.F _ (cnH_mem hH.η0_mem e)) hU hUc hx₀
    (hH.logScale _ (cnH_mem hH.η0_mem e)) N e Δ noise h m hΔ hh hh1 hm

/-- **The folded covariance data of the centred grid model with nuisance**: `F n u η = (F^c_{ϑ₀^c+Δₙu,η})_h` for
`η ∈ H` (read at `cnH η`), `dF n η a = (∂_aF^c_{ϑ₀^c,η})_h`; each field at `η` is that of `centSlice η`. -/
noncomputable def centNuisCov : P3FoldCov (p + 2) r d where
  N := N
  η0 := η0
  Δ := Δ
  noise := noise
  h := h
  x n j := h n • GaussianLean.Poisson.zE (m n j)
  F n u η := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η
  dF n η a := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.dF n η a
  Δ_pos := hΔ
  F_int n u η := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F_int n u η
  dF_meas n η a := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.dF_meas n η a
  lip n η a := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.lip n η a
  deriv n η a := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.deriv n η a
  pd n u η := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.pd n u η

/-- At `η`, `Σₙ(u,η)` of the nuisance model is that of the slice `centSlice η`. -/
lemma centNuisCov_Sig (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u η =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.Sig n u η := rfl

lemma centNuisCov_dSig (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dSig n η a =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.dSig n η a := rfl

/-- The slice's base nuisance is `e`. -/
lemma centSlice_η0 (e : P3Vec r) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.η0 = e := rfl

end centNuis

end MLEJets.Bridge
