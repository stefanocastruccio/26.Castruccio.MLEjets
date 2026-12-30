import MLEJets.Bridge.GridCentNuisN2_50m
import MLEJets.Bridge.GridCentNuisE50j

/-!
# The mixed partial `∂_v∂_η log f = ∂_η∂_v log f` from the `C²` clause of Assumption H(i)

Paper: `supp/part3.tex`, ass:H(i) ("`log f_{ϑ,η}` is `C²` in `(ϑ,η)` on `U × H'`"), used for the mixed bound of (N)
(`lem:pc-nuis`(i)). Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`) for `z ↦ L_{z.2}(z.1,ω)` at points of the
open `U × H'`:

* **`cnRepJ_HN2on_near`**, **`cnRepJ_cnLη_hasFDerivWithinAt`**: the results of `GridCentNuisN2_50m` for the
  joint representation `cnRepJ Cs` (second-order (N) with thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`, and `cnLη` is
  the `η`-derivative field of `r`).
* **`AssHS.hasDerivAt_dηL_dir`**: `t ↦ ∂_ηL_η(x + tv, ω)` has derivative `∂_η∂_vL_η(x,ω)` (`dηpd`) at `0`, i.e.
  the `ϑ`-directional derivative of the `η`-score field is the field `dηpd` whose bounds are `bd_tau/bd_th/bd_be`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Mixed partial**: `∂_t ∂_ηL_η(x + tv, ω)|_{t=0} = ∂_η∂_vL_η(x, ω)`, from the `C²` clause of Assumption H(i). -/
theorem AssHS.hasDerivAt_dηL_dir (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H') (v : Jet p) (ω : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => dηL e (x + t • v) ω) (dηpd e x v ω) 0 := by
  set g : Jet p × P3Vec r → ℝ := fun z => L z.2 z.1 ω with hgdef
  have hO : IsOpen (U ×ˢ H') := hU.prod hH.isOpen
  have hcd : ∀ z ∈ U ×ˢ H', ContDiffAt ℝ 2 g z := fun z hz => (hH.C2 ω).contDiffAt (hO.mem_nhds hz)
  have hdiff : ∀ z ∈ U ×ˢ H', HasFDerivAt g (fderiv ℝ g z) z := fun z hz =>
    ((hcd z hz).differentiableAt (by norm_num)).hasFDerivAt
  set G := fderiv ℝ g
  have hz0 : (x, e) ∈ U ×ˢ H' := ⟨hx, he⟩
  have hG : HasFDerivAt G (fderiv ℝ G (x, e)) (x, e) :=
    (((hcd _ hz0).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym : IsSymmSndFDerivAt ℝ g (x, e) := (hcd _ hz0).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  -- partial identity 1: `dηL e' x' ω = G (x',e') ∘ inr`
  have hp1 : ∀ z ∈ U ×ˢ H', dηL z.2 z.1 ω = (G z).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r)) := by
    rintro ⟨x', e'⟩ hz
    have h1 : HasFDerivAt (fun e'' => g (x', e'')) ((G (x', e')).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r)))
        e' := (hdiff (x', e') hz).comp e' (hasFDerivAt_prodMk_right x' e')
    exact (hH.hasDeriv_L x' hz.1 e' hz.2 ω).unique h1
  -- the path `t ↦ (x + tv, e)`
  have hpath : HasDerivAt (fun t : ℝ => (x + t • v, e)) ((v, 0) : Jet p × P3Vec r) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact h1.prodMk (hasDerivAt_const _ _)
  have hGt : HasDerivAt (fun t : ℝ => G (x + t • v, e)) (fderiv ℝ G (x, e) (v, 0)) 0 := by
    exact hG.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hpath (by simp)
  have hGt' : HasDerivAt (fun t : ℝ => (G (x + t • v, e)).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r)))
      ((fderiv ℝ G (x, e) (v, 0)).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r))) 0 :=
    hGt.clm_comp (hasDerivAt_const _ _) |>.congr_deriv (by simp)
  -- eventually `x + tv ∈ U`
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (x + t • v, e) ∈ U ×ˢ H' := by
    have hc : Continuous (fun t : ℝ => (x + t • v, e)) := by fun_prop
    have := hc.continuousAt (x := 0) |>.preimage_mem_nhds (hO.mem_nhds (by simpa using hz0))
    exact this
  have hmain : HasDerivAt (fun t : ℝ => dηL e (x + t • v) ω)
      ((fderiv ℝ G (x, e) (v, 0)).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r))) 0 :=
    hGt'.congr_of_eventuallyEq (hev.mono fun t ht => hp1 _ ht)
  -- partial identity 2: `dηpd e x v ω = k ↦ D G (0,k) (v,0)`
  have hpd : ∀ e' ∈ H', pd (L e') x v ω = G (x, e') (v, 0) := by
    intro e' he'
    have hz : (x, e') ∈ U ×ˢ H' := ⟨hx, he'⟩
    have hpath' : HasDerivAt (fun t : ℝ => (x + t • v, e')) ((v, 0) : Jet p × P3Vec r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h1.prodMk (hasDerivAt_const _ _)
    have := (hdiff _ hz).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hpath' (by simp)
    unfold pd
    exact this.deriv
  have h1 := hG.comp e (hasFDerivAt_prodMk_right x e)
  have h2 := h1.clm_apply (hasFDerivAt_const ((v, 0) : Jet p × P3Vec r) e)
  have hev2 : (fun e' => pd (L e') x v ω) =ᶠ[𝓝 e] fun e' => (G ∘ fun f => (x, f)) e' (v, 0) :=
    Filter.eventually_of_mem (hH.isOpen.mem_nhds he) fun e' he' => hpd e' he'
  have hpdD := (hH.hasDeriv_pd x hx e he v ω).unique (h2.congr_of_eventuallyEq hev2)
  rw [hpdD]
  convert hmain using 1
  ext k
  simp
  exact (hsym (0, k) (v, 0))

section cnRepJ

open MeasureTheory GaussianLean.L2Compression

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {C2 : ℝ} {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **Second-order (N) for `cnRepJ`** on the near set × `H` (`lem:pc-nuis`(iii) with thm:jointbeta's hypothesis
`|∂²_η log f| ≤ C w_{γ'}`, `AssH2S`). -/
theorem cnRepJ_HN2on_near (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (Cs : ℝ) :
    (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HN2on (wN γ')
      (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) H
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) :=
  centNuisRep_HN2on_near hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm h2

/-- **`cnLη` is the `η`-derivative field of `r` for `cnRepJ`** on the near set × `H`. -/
theorem cnRepJ_cnLη_hasFDerivWithinAt (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    HasFDerivWithinAt (fun e => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).r n u e x)
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) H η :=
  centNuisRep_cnLη_hasFDerivWithinAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u hu hη x

end cnRepJ

end MLEJets.Bridge
