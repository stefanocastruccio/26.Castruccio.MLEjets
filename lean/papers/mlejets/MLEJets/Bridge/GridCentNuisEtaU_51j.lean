import MLEJets.Bridge.GridCentNuisEU_51j
import MLEJets.Bridge.GridCentNuisDom_K51d

/-!
# G1' groundwork: the `η`-derivative field `cnLη` of the UNCLIPPED centred nuisance model

Re-run on `centNuisCovU` of `cnLη`, `centNuisRep_cnLη_hasFDerivWithinAt` (`GridCentNuisN2_50m`),
`cnRepJ_cnLη_hasFDerivWithinAt` (`GridCentNuisMixSym50m`), `cnLη_hasFDerivWithinAt_u`, `cnLη_deriv_tau`
(`GridCentNuisDom50n`), names suffixed `U`. The membership `A_h(ϑ₀+Δₙu) ∈ U` replaces `cmTheta`; the bound
`β > d/2` at the point comes from K(i) at `η₀` (`centAssKi`: `β ≥ β₋ > d/2` on `U`) instead of the `β`-clip.
The convexity of `U` (`hUc`, used by the domination `AssHS.foldDom`) is an explicit hypothesis where needed.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section etaU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The `η`-derivative field of `r`** for the centred nuisance representations:
`Lη n u η x = (f_{0,h}(ω))⁻¹ ∑_q e^{L_η(y_u,ω_q)}∂_ηL_η(y_u,ω_q)`, `y_u` the centred jet of `ϑ₀ + Δₙu` (read in
`Θ'ₙ`). On the near set × `H` it is the derivative of `η ↦ r_{u,η}(x)` (`centNuisRep_HN1on_near`). -/
noncomputable def cnLηU : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → P3Vec r →L[ℝ] ℝ := fun n u η x =>
  (foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
    ∑' q : Fin d → ℤ,
      Real.exp (L η (cent x₀.2.2 (h n)
          ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n (WithLp.toLp 2 u)))
          (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)) •
        dηL η (cent x₀.2.2 (h n)
          ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n (WithLp.toLp 2 u)))
          (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)


/-- **`cnLηU` is the `η`-derivative of `r`** on the near set × `H` (the first clause of `HNmixOn`), for
`centNuisRepU` with any derivative fields (hence `cnRepU`, `cnRepJU`). Assumption H(i) and E–F at `η₀` only. -/
theorem centNuisRep_cnLη_hasFDerivWithinAtU
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    HasFDerivWithinAt
      (fun e => (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).r n u e x)
      (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) H η := by
  have hη0 := hH.η0_mem
  have hE := hH.E η0 hη0
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.ptS n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ S0.Θ' n := S0.ptS_mem n _
  have hy : y ∈ U := hv
  have hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / h n) • intVec q)) := by
    refine summable_fold_of_le (C := S0.B n) (hh n) (S0.s_gt n) (fun ξ => (Real.exp_pos _).le) (fun ξ => ?_) ω
    have := S0.hi n v hv ξ
    have e : S0.fθ n v ξ = Real.exp (L η0 y ξ) := by
      show Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) v) ξ) = _
      rw [cnH_of_mem hη0]
    rwa [e] at this
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  have hg := ((hH.hasFDerivAt_foldSum_eta hy (hH.H_sub hη) (h n) ω hs).mul_const Z⁻¹).sub_const 1
  refine hg.hasFDerivWithinAt.congr (fun e he => ?_) ?_
  · show (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n (WithLp.toLp 2 u) e x.1 /
      S0.toFoldCov.F n 0 η0 x.1 - 1 = _
    rw [centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm he,
      show S0.toFoldCov.F n 0 η0 x.1 = cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eqU,
      div_eq_mul_inv]
    rfl
  · show (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
      S0.toFoldCov.F n 0 η0 x.1 - 1 = _
    rw [centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη,
      show S0.toFoldCov.F n 0 η0 x.1 = cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eqU,
      div_eq_mul_inv]
    rfl


/-- **`cnLηU` is the `η`-derivative field of `r` for `cnRepJU`** on the near set × `H`. -/
theorem cnRepJ_cnLη_hasFDerivWithinAtU (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    HasFDerivWithinAt (fun e => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).r n u e x)
      (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) H η :=
  centNuisRep_cnLη_hasFDerivWithinAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u hu hη x


/-- **Step (2)**: on any `𝒰` inside the near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ}`, `v ↦ cnLηU n v η x` has Fréchet derivative
within `𝒰` at `u` equal to `Z⁻¹ (∑_q D_y(e^{L_η}∂_ηL_η)(y_u, ω_q)) ∘ A_h ∘ diag(Δₙ)` (`Z = (f_{ϑ₀,η₀})_h(ω)`,
`y_u = A_h(ϑ₀ + Δₙu)`), for `η ∈ H` (`H` convex with nonempty interior, thm:jointbeta). -/
theorem cnLη_hasFDerivWithinAt_uU (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (n : ℕ)
    (𝒰 : Set (Fin (p + 2) → ℝ))
    (h𝒰 : ∀ v ∈ 𝒰, (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 v) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {u : Fin (p + 2) → ℝ} (hu : u ∈ 𝒰) {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    HasFDerivWithinAt (fun v => cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n v η x)
      ((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
        (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) 𝒰 u := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set ω := WithLp.ofLp x.1
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  set T : (Fin (p + 2) → ℝ) → (Fin (p + 2) → ℝ) := fun v => WithLp.ofLp S0.ϑ0 + fun b => Δ n b * v b
  have hT : HasFDerivAt T (diagCLM (Δ n)) u := by
    refine ((diagCLM (Δ n)).hasFDerivAt.const_add (WithLp.ofLp S0.ϑ0)).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    simp only [T, diagCLM_apply_50n]
  have hpt : ∀ v, S0.pt n (WithLp.toLp 2 v) = WithLp.toLp 2 (T v) := by
    intro v
    simp only [P3FoldModelN.pt, T]
    rfl
  have hmem := h𝒰 u hu
  set y := cent x₀.2.2 (h n) (S0.pt n (WithLp.toLp 2 u))
  have hyU : y ∈ U := hmem
  have hyβ : (d : ℝ) / 2 < y.2.2 := by
    obtain ⟨⟨βm, hβm, hβU⟩, -⟩ := hKη η0 hH.η0_mem
    exact lt_of_lt_of_le hβm (hβU y hyU)
  have main := (hH.hasFDerivAt_foldSum_score_y' hU hUc hx₀ hHc hHi hη hyU hyβ (hh n) ω).comp u
    ((hasFDerivAt_cent x₀.2.2 (h n) (T u)).comp u hT)
  refine (main.const_smul Z⁻¹).hasFDerivWithinAt.congr (fun v hv => ?_) ?_
  · unfold cnLηU
    rw [P3FoldModelN.ptS, ite_eq_left (h𝒰 v hv), hpt v]
    rfl
  · unfold cnLηU
    rw [P3FoldModelN.ptS, ite_eq_left hmem, hpt u]
    rfl


/-- **The `τ` direction of the `u`-derivative of `cnLηU`** (from `cnLη_hasFDerivWithinAt_uU`):
`Lm(e_τ) = Δₙ_τ · cnLηU n u η x` on the near set, `η ∈ H` (`∂_η∂_τL = 0`, `∂_τL = 1`). -/
theorem cnLη_deriv_tauU (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hmem : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    ((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
        (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single 0 1) =
      Δ n 0 • cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set ω := WithLp.ofLp x.1
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  set y := cent x₀.2.2 (h n) (S0.pt n (WithLp.toLp 2 u))
  have hyU : y ∈ U := hmem
  have hyβ : (d : ℝ) / 2 < y.2.2 := by
    obtain ⟨⟨βm, hβm, hβU⟩, -⟩ := hKη η0 hH.η0_mem
    exact lt_of_lt_of_le hβm (hβU y hyU)
  have hsm := hH.summable_scoreTermY hU hUc hx₀ hHc hHi hη hyU hyβ (hh n) ω
  have e1 : (Z⁻¹ • (∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single 0 1) =
      Z⁻¹ • ((∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n))) (Pi.single 0 1)) := rfl
  rw [e1, tsum_scoreTermY_comp_single ω hsm, centLinCLM_single_tau,
    tsum_congr fun q => hH.scoreTermY_tau hU hHc hHi hyU hη _]
  unfold cnLηU
  rw [P3FoldModelN.ptS, ite_eq_left hmem, smul_comm]


end etaU

end MLEJets.Bridge
