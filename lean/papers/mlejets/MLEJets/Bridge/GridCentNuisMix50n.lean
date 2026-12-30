import MLEJets.Bridge.GridCentNuisMixSym50m
import MLEJets.Bridge.P3CentModelC2

/-!
# Ingredients of the mixed (N) bound (`HNmixOn`) for the centred nuisance model

Paper: `supp/part3.tex`, thm:jointbeta (l.774-776: "`H` is convex with nonempty interior and contained in the
interior of `H'`") and Assumption H(i) (`C²` in `(ϑ,η)` on `U × H'`), with the model's log-scale structure
`f_{ϑ,η} = e^τ g_{θ,β,η}` (`AssHS.logScale`).

* **`AssHS.pd_tau_eq_one`**: `∂_τ log f_{ϑ,η} = 1` for `η ∈ H`.
* **`AssHS.dηpd_tau_eq_zero`**: the `τ` cancellation `∂_η∂_τ log f_{ϑ,η} = 0` for `η ∈ H`, using that `H` is convex
  with nonempty interior (thm:jointbeta's hypothesis; it gives unique derivatives within `H`, also at boundary
  points of `H`).
* **`AssHS.dηL_tau_indep`**: `∂_η log f_{ϑ,η}` does not depend on `τ` (`η ∈ H`, same hypothesis).
* **`AssHS.hasFDerivAt_dηL_y`**: Fréchet derivative in `y` of the `η`-score `y ↦ ∂_ηL_η(y,ω)` on `U × H'`, whose
  value on `v` is the field `dηpd` (`∂_v∂_ηL = ∂_η∂_vL`, Schwarz from the `C²` clause).
* **`AssHS.hasFDerivAt_L_y`**: Fréchet derivative in `y` of `y ↦ L_η(y,ω)`, value on `v` is `pd`.
* **`AssHS.hasFDerivAt_scoreTerm_y`**: the termwise `y`-derivative of `e^{L_η(y,ω)}∂_ηL_η(y,ω)` (step (1) of the
  handoff, single term).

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

/-- `∂_τ log f_{ϑ,η} = 1` for `η ∈ H` (log-scale structure). -/
theorem AssHS.pd_tau_eq_one (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {e : P3Vec r} (he : e ∈ H)
    (x : Jet p) (ω : Fin d → ℝ) : pd (L e) x eTau ω = 1 := by
  have hf : (fun t : ℝ => L e (x + t • eTau) ω) = fun t => (x.1 + t) + L e (0, x.2) ω := by
    funext t
    rw [hH.logScale e he]
    simp [eTau]
    rw [Prod.mk_zero_zero, add_zero]
  unfold pd
  rw [hf]
  have : HasDerivAt (fun t : ℝ => (x.1 + t) + L e (0, x.2) ω) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add x.1).add_const _
  exact this.deriv

/-- **The `τ` cancellation** `∂_η∂_τ log f_{ϑ,η} = 0` at every `η ∈ H`, `ϑ ∈ U`, for `H` convex with nonempty
interior (thm:jointbeta, `supp/part3.tex` l.775). -/
theorem AssHS.dηpd_tau_eq_zero (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H) (ω : Fin d → ℝ) :
    dηpd e x eTau ω = 0 := by
  have h1 := (hH.hasDeriv_pd x hx e (hH.H_sub he) eTau ω).hasFDerivWithinAt (s := H)
  have h2 : HasFDerivWithinAt (fun e' => pd (L e') x eTau ω) (0 : P3Vec r →L[ℝ] ℝ) H e :=
    (hasFDerivWithinAt_const (1 : ℝ) e H).congr (fun y hy => hH.pd_tau_eq_one hy x ω)
      (hH.pd_tau_eq_one he x ω)
  exact (uniqueDiffOn_convex hHc hHi e he).eq h1 h2

/-- **`∂_η log f_{ϑ,η}` does not depend on `τ`** at `η ∈ H` (`H` convex with nonempty interior). -/
theorem AssHS.dηL_tau_indep (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) {x y : Jet p} (hx : x ∈ U) (hy : y ∈ U) (hxy : x.2 = y.2) {e : P3Vec r}
    (he : e ∈ H) (ω : Fin d → ℝ) : dηL e x ω = dηL e y ω := by
  have h1 := (hH.hasDeriv_L x hx e (hH.H_sub he) ω).hasFDerivWithinAt (s := H)
  have h2 : HasFDerivWithinAt (fun e' => L e' x ω) (dηL e y ω) H e := by
    have h3 := ((hH.hasDeriv_L y hy e (hH.H_sub he) ω).hasFDerivWithinAt (s := H)).const_add (x.1 - y.1)
    refine h3.congr (fun e' he' => ?_) ?_
    · show L e' x ω = x.1 - y.1 + L e' y ω
      rw [hH.logScale e' he' x, hH.logScale e' he' y, hxy]; ring
    · show L e x ω = x.1 - y.1 + L e y ω
      rw [hH.logScale e he x, hH.logScale e he y, hxy]; ring
  exact (uniqueDiffOn_convex hHc hHi e he).eq h1 h2

/-- **Fréchet `y`-derivative of the `η`-score** `y ↦ ∂_ηL_η(y,ω)` at `(x,e) ∈ U × H'` (from the `C²` clause of
Assumption H(i)); its value on `v` is `dηpd e x v ω = ∂_η∂_vL` (Schwarz). -/
theorem AssHS.hasFDerivAt_dηL_y (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => dηL e y ω) (fderiv ℝ (fun y => dηL e y ω) x) x ∧
      ∀ v, fderiv ℝ (fun y => dηL e y ω) x v = dηpd e x v ω := by
  set g : Jet p × P3Vec r → ℝ := fun z => L z.2 z.1 ω with hgdef
  have hO : IsOpen (U ×ˢ H') := hU.prod hH.isOpen
  have hcd : ∀ z ∈ U ×ˢ H', ContDiffAt ℝ 2 g z := fun z hz => (hH.C2 ω).contDiffAt (hO.mem_nhds hz)
  have hdiff : ∀ z ∈ U ×ˢ H', HasFDerivAt g (fderiv ℝ g z) z := fun z hz =>
    ((hcd z hz).differentiableAt (by norm_num)).hasFDerivAt
  set G := fderiv ℝ g
  have hz0 : (x, e) ∈ U ×ˢ H' := ⟨hx, he⟩
  have hG : HasFDerivAt G (fderiv ℝ G (x, e)) (x, e) :=
    (((hcd _ hz0).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hp1 : ∀ z ∈ U ×ˢ H', dηL z.2 z.1 ω = (G z).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r)) := by
    rintro ⟨x', e'⟩ hz
    have h1 : HasFDerivAt (fun e'' => g (x', e'')) ((G (x', e')).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r)))
        e' := (hdiff (x', e') hz).comp e' (hasFDerivAt_prodMk_right x' e')
    exact (hH.hasDeriv_L x' hz.1 e' hz.2 ω).unique h1
  have hd : DifferentiableAt ℝ (fun y => dηL e y ω) x := by
    have h1 : DifferentiableAt ℝ
        (fun y => (G (y, e)).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r))) x :=
      ((hG.comp x (hasFDerivAt_prodMk_left x e)).clm_comp (hasFDerivAt_const _ _)).differentiableAt
    exact h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hp1 (y, e) ⟨hy, he⟩)
  refine ⟨hd.hasFDerivAt, fun v => ?_⟩
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hpath (by simp)
  exact this.unique (hH.hasDerivAt_dηL_dir hU hx he v ω)

/-- **Fréchet `y`-derivative of `y ↦ L_η(y,ω)`** at `(x,e) ∈ U × H'`; its value on `v` is `pd (L e) x v ω`. -/
theorem AssHS.hasFDerivAt_L_y (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => L e y ω) (fderiv ℝ (fun y => L e y ω) x) x ∧
      ∀ v, fderiv ℝ (fun y => L e y ω) x v = pd (L e) x v ω := by
  set g : Jet p × P3Vec r → ℝ := fun z => L z.2 z.1 ω with hgdef
  have hO : IsOpen (U ×ˢ H') := hU.prod hH.isOpen
  have hz0 : (x, e) ∈ U ×ˢ H' := ⟨hx, he⟩
  have hcd : ContDiffAt ℝ 2 g (x, e) := (hH.C2 ω).contDiffAt (hO.mem_nhds hz0)
  have hd : DifferentiableAt ℝ (fun y => L e y ω) x :=
    ((hcd.differentiableAt (by norm_num)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x e)).differentiableAt
  refine ⟨hd.hasFDerivAt, fun v => ?_⟩
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hpath (by simp)
  unfold pd
  exact this.deriv.symm

/-- The termwise `y`-derivative of the folded `η`-score summand `e^{L_η(y,ω)} ∂_ηL_η(y,ω)`. -/
noncomputable def scoreTermY (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (e : P3Vec r) (x : Jet p) (ω : Fin d → ℝ) :
    Jet p →L[ℝ] P3Vec r →L[ℝ] ℝ :=
  Real.exp (L e x ω) • fderiv ℝ (fun y => dηL e y ω) x +
    (Real.exp (L e x ω) • fderiv ℝ (fun y => L e y ω) x).smulRight (dηL e x ω)

/-- **Step (1), one term**: `y ↦ e^{L_η(y,ω)}∂_ηL_η(y,ω)` has Fréchet derivative `scoreTermY` at `x ∈ U`. -/
theorem AssHS.hasFDerivAt_scoreTerm_y (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => Real.exp (L e y ω) • dηL e y ω) (scoreTermY L dηL e x ω) x :=
  ((hH.hasFDerivAt_L_y hU hx he ω).1.exp.smul (hH.hasFDerivAt_dηL_y hU hx he ω).1)

/-- **Value of the termwise `y`-derivative on a direction**:
`D_y(e^{L}∂_ηL)[v] = e^{L}(∂_η∂_vL + ∂_vL · ∂_ηL)`. -/
theorem AssHS.scoreTermY_apply (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) (v : Jet p) :
    scoreTermY L dηL e x ω v =
      Real.exp (L e x ω) • (dηpd e x v ω + pd (L e) x v ω • dηL e x ω) := by
  unfold scoreTermY
  have h1 := (hH.hasFDerivAt_dηL_y hU hx he ω).2 v
  have h2 := (hH.hasFDerivAt_L_y hU hx he ω).2 v
  change Real.exp (L e x ω) • fderiv ℝ (fun y => dηL e y ω) x v +
      (Real.exp (L e x ω) • fderiv ℝ (fun y => L e y ω) x v) • dηL e x ω = _
  rw [h1, h2, smul_add, smul_eq_mul, mul_smul]

/-- **`τ` direction of the termwise `y`-derivative** at `η ∈ H`: `D_y(e^L∂_ηL)[e_τ] = e^L∂_ηL`
(`∂_η∂_τL = 0`, `∂_τL = 1`; `H` convex with nonempty interior). -/
theorem AssHS.scoreTermY_tau (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H) (ω : Fin d → ℝ) :
    scoreTermY L dηL e x ω eTau = Real.exp (L e x ω) • dηL e x ω := by
  rw [hH.scoreTermY_apply hU hx (hH.H_sub he), hH.dηpd_tau_eq_zero hHc hHi hx he, hH.pd_tau_eq_one he,
    zero_add, one_smul]

/-- **The `τ` cancellation in a centred `β` direction** `c e_τ + e_β` (for the centring `A_h`, `c = 2log(1/h)`):
`D_y(e^L∂_ηL)[c e_τ + e_β] = e^L(∂_η∂_βL + (∂_βL + c)∂_ηL)`. -/
theorem AssHS.scoreTermY_centBeta (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H)
    (ω : Fin d → ℝ) (c : ℝ) :
    scoreTermY L dηL e x ω (c • eTau + eBe) =
      Real.exp (L e x ω) • (dηpd e x eBe ω + (pd (L e) x eBe ω + c) • dηL e x ω) := by
  rw [map_add, map_smul, hH.scoreTermY_tau hU hHc hHi hx he, hH.scoreTermY_apply hU hx (hH.H_sub he)]
  module

/-- **Bound in the centred `β` direction**: with `|∂_βL + log(1+|ω|²)| ≤ C` (Assumption F(i) at `η`),
`‖D_y(e^L∂_ηL)[c e_τ + e_β]‖ ≤ e^L C_N w_{γ'}(1 + C + |c - log(1+|ω|²)|)`. -/
theorem AssHS.norm_scoreTermY_centBeta_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H)
    (ω : Fin d → ℝ) (c : ℝ) {C : ℝ} (hC : |pd (L e) x eBe ω + Real.log (1 + nsq ω)| ≤ C) :
    ‖scoreTermY L dηL e x ω (c • eTau + eBe)‖ ≤
      Real.exp (L e x ω) * (CN * Partials19b.wEnv γ' ω) * (1 + C + |c - Real.log (1 + nsq ω)|) := by
  rw [hH.scoreTermY_centBeta hU hHc hHi hx he ω c, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have he' := hH.H_sub he
  have hA := hH.bd_be x hx e he' ω
  have hB := hH.bd_L x hx e he' ω
  have hw : 0 ≤ CN * Partials19b.wEnv γ' ω := (norm_nonneg _).trans hB
  have ha : |pd (L e) x eBe ω + c| ≤ C + |c - Real.log (1 + nsq ω)| := by
    have : pd (L e) x eBe ω + c =
        (pd (L e) x eBe ω + Real.log (1 + nsq ω)) + (c - Real.log (1 + nsq ω)) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  have h1 : ‖dηpd e x eBe ω + (pd (L e) x eBe ω + c) • dηL e x ω‖ ≤
      CN * Partials19b.wEnv γ' ω * (1 + C + |c - Real.log (1 + nsq ω)|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul ha hB (norm_nonneg _) ((abs_nonneg _).trans ha)
    nlinarith
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le |>.trans_eq (by ring)

/-- **Bound in a `θ_j` direction**: with `|∂_{θ_j}L| ≤ C w_{γ_j}` (Assumption F(i) at `η`),
`‖D_y(e^L∂_ηL)[e_{θ_j}]‖ ≤ e^L C_N(1 + C) w_{γ'}w_{γ_j}`. -/
theorem AssHS.norm_scoreTermY_th_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) (j : Fin p) {C : ℝ}
    (hC : |pd (L e) x (eTh j) ω| ≤ C * Partials19b.wEnv (γ j) ω) :
    ‖scoreTermY L dηL e x ω (eTh j)‖ ≤
      Real.exp (L e x ω) * (CN * (1 + C) * (Partials19b.wEnv γ' ω * Partials19b.wEnv (γ j) ω)) := by
  rw [hH.scoreTermY_apply hU hx he, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hA := hH.bd_th x hx e he j ω
  have hB := hH.bd_L x hx e he ω
  have hw : 0 ≤ CN * Partials19b.wEnv γ' ω := (norm_nonneg _).trans hB
  have h1 : ‖dηpd e x (eTh j) ω + pd (L e) x (eTh j) ω • dηL e x ω‖ ≤
      CN * (1 + C) * (Partials19b.wEnv γ' ω * Partials19b.wEnv (γ j) ω) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul hC hB (norm_nonneg _) ((abs_nonneg _).trans hC)
    nlinarith
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **Bound in the `τ` direction** at `η ∈ H`: `‖D_y(e^L∂_ηL)[e_τ]‖ ≤ e^L C_N w_{γ'}`. -/
theorem AssHS.norm_scoreTermY_tau_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H)
    (ω : Fin d → ℝ) :
    ‖scoreTermY L dηL e x ω eTau‖ ≤ Real.exp (L e x ω) * (CN * Partials19b.wEnv γ' ω) := by
  rw [hH.scoreTermY_tau hU hHc hHi hx he, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hH.bd_L x hx e (hH.H_sub he) ω) (Real.exp_pos _).le

/-! ## Step (2): the chain rule through the centring map `A_h` -/

/-- The centred `β` direction in raw coordinates: `A_h e_β = 2log(1/h) e_τ + e_β`. -/
lemma centLinCLM_single_beta (h : ℝ) :
    centLinCLM (p := p) h (Pi.single (Fin.succ (Fin.last p)) 1) = (2 * Real.log (1 / h)) • eTau + eBe := by
  rw [centLinCLM_apply]
  simp only [centLin, jetOf, eTau, eBe]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext j
    simp
  · simp

/-- `A_h e_τ = e_τ`. -/
lemma centLinCLM_single_tau (h : ℝ) : centLinCLM (p := p) h (Pi.single 0 1) = eTau := by
  rw [centLinCLM_apply]
  simp only [centLin, jetOf, eTau]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext j; simp
  · simp

/-- `A_h e_{θ_j} = e_{θ_j}`. -/
lemma centLinCLM_single_th (h : ℝ) (j : Fin p) :
    centLinCLM (p := p) h (Pi.single (Fin.succ (Fin.castSucc j)) 1) = eTh j := by
  rw [centLinCLM_apply]
  simp only [centLin, jetOf, eTh]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, Fin.castSucc_inj]
  · simp

/-- **Step (2), one term**: in the centred coordinates `t`, the summand
`t ↦ e^{L_η(A_h t,ω)}∂_ηL_η(A_h t,ω)` has Fréchet derivative `scoreTermY ∘ A_h` wherever `A_h t ∈ U`. -/
theorem AssHS.hasFDerivAt_scoreTerm_cent (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (β₀ h : ℝ) {t : Fin (p + 2) → ℝ} (ht : cent β₀ h (WithLp.toLp 2 t) ∈ U) {e : P3Vec r} (he : e ∈ H')
    (ω : Fin d → ℝ) :
    HasFDerivAt (fun s : Fin (p + 2) → ℝ => Real.exp (L e (cent β₀ h (WithLp.toLp 2 s)) ω) •
        dηL e (cent β₀ h (WithLp.toLp 2 s)) ω)
      ((scoreTermY L dηL e (cent β₀ h (WithLp.toLp 2 t)) ω).comp (centLinCLM h)) t :=
  (hH.hasFDerivAt_scoreTerm_y hU ht he ω).comp t (hasFDerivAt_cent β₀ h t)

/-- **Step (3), one term, centred `β` coordinate**: the `τ` cancellation,
`∂_{t_β}(e^{L}∂_ηL)(A_h t) = e^L(∂_η∂_βL + (∂_βL + 2log(1/h))∂_ηL)`, and with `|∂_βL + log(1+|ω|²)| ≤ C`
(Assumption F(i) at `η`) its norm is `≤ e^L C_N w_{γ'}(1 + C + |log(h²(1+|ω|²))|)` (for `h > 0`). -/
theorem AssHS.norm_scoreTerm_cent_beta_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H)
    (ω : Fin d → ℝ) {h : ℝ} (hh : 0 < h) {C : ℝ}
    (hC : |pd (L e) x eBe ω + Real.log (1 + nsq ω)| ≤ C) :
    ‖(scoreTermY L dηL e x ω).comp (centLinCLM h) (Pi.single (Fin.succ (Fin.last p)) 1)‖ ≤
      Real.exp (L e x ω) * (CN * Partials19b.wEnv γ' ω) *
        (1 + C + |Real.log (h ^ 2 * (1 + nsq ω))|) := by
  rw [ContinuousLinearMap.comp_apply, centLinCLM_single_beta]
  have hn : 0 < 1 + nsq ω := by
    have : 0 ≤ nsq ω := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hlog : 2 * Real.log (1 / h) - Real.log (1 + nsq ω) = -Real.log (h ^ 2 * (1 + nsq ω)) := by
    rw [Real.log_mul (by positivity) hn.ne', Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have := hH.norm_scoreTermY_centBeta_le hU hHc hHi hx he ω (2 * Real.log (1 / h)) hC
  rwa [hlog, abs_neg] at this

/-! ## Operator norm on jets from the coordinate directions -/

lemma jet_decomp_50n (v : Jet p) : v = v.1 • eTau + (∑ j, v.2.1 j • eTh j) + v.2.2 • eBe := by
  obtain ⟨a, b, c⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [eTau, eTh, eBe, Prod.fst_sum]
  · funext k; simp [eTau, eTh, eBe, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [eTau, eTh, eBe, Prod.snd_sum]

/-- `‖D‖ ≤ ‖De_τ‖ + ∑_j ‖De_{θ_j}‖ + ‖De_β‖` for a continuous linear map on jets (sup norm). -/
lemma opNorm_jet_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : Jet p →L[ℝ] F) :
    ‖D‖ ≤ ‖D eTau‖ + ∑ j, ‖D (eTh j)‖ + ‖D eBe‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : |v.1| ≤ ‖v‖ := by
    have := norm_fst_le v; rwa [Real.norm_eq_abs] at this
  have h3 : |v.2.2| ≤ ‖v‖ := by
    have := (norm_snd_le v.2).trans (norm_snd_le v); rwa [Real.norm_eq_abs] at this
  have h2 : ∀ j, |v.2.1 j| ≤ ‖v‖ := fun j => by
    have := (norm_le_pi_norm v.2.1 j).trans ((norm_fst_le v.2).trans (norm_snd_le v))
    rwa [Real.norm_eq_abs] at this
  conv_lhs => rw [jet_decomp_50n v]
  rw [map_add, map_add, map_smul, map_sum, map_smul]
  have a1 := norm_add_le (v.1 • D eTau + ∑ j, D (v.2.1 j • eTh j)) (v.2.2 • D eBe)
  have a2 := norm_add_le (v.1 • D eTau) (∑ j, D (v.2.1 j • eTh j))
  have a3 := norm_sum_le Finset.univ (fun j => D (v.2.1 j • eTh j))
  have b1 : ‖v.1 • D eTau‖ ≤ ‖v‖ * ‖D eTau‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have b3 : ‖v.2.2 • D eBe‖ ≤ ‖v‖ * ‖D eBe‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have b2 : ∑ j, ‖D (v.2.1 j • eTh j)‖ ≤ ∑ j, ‖v‖ * ‖D (eTh j)‖ := Finset.sum_le_sum fun j _ => by
    rw [map_smul, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (h2 j) (norm_nonneg _)
  rw [← Finset.mul_sum] at b2
  nlinarith

/-- **Operator-norm bound of the termwise `y`-derivative** at `η ∈ H`, `y ∈ U`, from Assumption F(i) at `η`
(`|∂_{θ_j}L| ≤ Cw_{γ_j}`, `|∂_βL + log(1+|ω|²)| ≤ C`, `γ_j ≥ 0`) and Assumption H(i):
`‖D_y(e^L∂_ηL)‖ ≤ e^L C_N w_{γ'}(2 + C + p(1+C) + log(1+|ω|²))`. -/
theorem AssHS.norm_scoreTermY_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) {x : Jet p} (hx : x ∈ U) {e : P3Vec r} (he : e ∈ H)
    (ω : Fin d → ℝ) {C : ℝ} (hγ : ∀ j, 0 ≤ γ j)
    (hth : ∀ j, |pd (L e) x (eTh j) ω| ≤ C * Partials19b.wEnv (γ j) ω)
    (hbe : |pd (L e) x eBe ω + Real.log (1 + nsq ω)| ≤ C) :
    ‖scoreTermY L dηL e x ω‖ ≤
      Real.exp (L e x ω) * (CN * Partials19b.wEnv γ' ω) * (2 + C + p * (1 + C) + Real.log (1 + nsq ω)) := by
  set X := Real.exp (L e x ω) * (CN * Partials19b.wEnv γ' ω)
  have he' := hH.H_sub he
  have hw : 0 ≤ CN * Partials19b.wEnv γ' ω := (norm_nonneg _).trans (hH.bd_L x hx e he' ω)
  have hX : 0 ≤ X := mul_nonneg (Real.exp_pos _).le hw
  have hC : 0 ≤ C := (abs_nonneg _).trans hbe
  have hlog : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
  have hT := hH.norm_scoreTermY_tau_le hU hHc hHi hx he ω
  have hB := hH.norm_scoreTermY_centBeta_le hU hHc hHi hx he ω 0 hbe
  rw [zero_smul, zero_add, zero_sub, abs_neg, abs_of_nonneg hlog] at hB
  have hTh : ∀ j, ‖scoreTermY L dηL e x ω (eTh j)‖ ≤ X * (1 + C) := fun j => by
    have h1 := hH.norm_scoreTermY_th_le hU hx he' ω j (hth j)
    have hwj := Partials19b.wEnv_le_one (hγ j) ω
    have hwj0 := Partials19b.wEnv_nonneg (γ j) ω
    refine h1.trans ?_
    have : CN * (1 + C) * (Partials19b.wEnv γ' ω * Partials19b.wEnv (γ j) ω) ≤
        CN * Partials19b.wEnv γ' ω * (1 + C) := by
      have := mul_le_mul_of_nonneg_left hwj (mul_nonneg hw (by linarith : (0 : ℝ) ≤ 1 + C))
      nlinarith
    calc Real.exp (L e x ω) * (CN * (1 + C) * (Partials19b.wEnv γ' ω * Partials19b.wEnv (γ j) ω))
        ≤ Real.exp (L e x ω) * (CN * Partials19b.wEnv γ' ω * (1 + C)) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = X * (1 + C) := by ring
  have hS : ∑ j, ‖scoreTermY L dηL e x ω (eTh j)‖ ≤ p * (X * (1 + C)) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hTh j
    simpa using this
  refine (opNorm_jet_le _).trans ?_
  have : X * (2 + C + p * (1 + C) + Real.log (1 + nsq ω)) =
      X + p * (X * (1 + C)) + X * (1 + C + Real.log (1 + nsq ω)) := by ring
  rw [this]
  linarith

/-- **Step (1), summed**: the folded `η`-score `y ↦ ∑_q e^{L_η(y,ω_q)}∂_ηL_η(y,ω_q)` (`ω_q = ω + (2π/h)q`) has
Fréchet derivative `∑_q scoreTermY` at `x`, for `η ∈ H` and a ball `B(x,δ) ⊆ U`, **given** a summable majorant
`g` of `e^{L_η(y,ω_q)}(1 + log(1+|ω_q|²))` uniform over `y ∈ B(x,δ)` (`hdom`; this is the folding domination,
an input not discharged here). Constants of Assumption F(i) at `η` are taken from `AssHS.F`. -/
theorem AssHS.hasFDerivAt_foldSum_score_y (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) {x : Jet p} {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball x δ ⊆ U) {e : P3Vec r} (he : e ∈ H) (hb : ℝ) (ω : Fin d → ℝ)
    {g : (Fin d → ℤ) → ℝ} (hg : Summable g)
    (hdom : ∀ y ∈ Metric.ball x δ, ∀ q : Fin d → ℤ,
      Real.exp (L e y (ω + (2 * π / hb) • intVec q)) *
        (1 + Real.log (1 + nsq (ω + (2 * π / hb) • intVec q))) ≤ g q) :
    HasFDerivAt (fun y => ∑' q : Fin d → ℤ, Real.exp (L e y (ω + (2 * π / hb) • intVec q)) •
        dηL e y (ω + (2 * π / hb) • intVec q))
      (∑' q : Fin d → ℤ, scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q)) x := by
  obtain ⟨C, hC⟩ := (hH.F e he).first
  have hγ : ∀ j, 0 ≤ γ j := fun j => ((hH.F e he).order j).1
  have hCN := hH.CN_nonneg
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have he' := hH.H_sub he
  set ξ : (Fin d → ℤ) → Fin d → ℝ := fun q => ω + (2 * π / hb) • intVec q
  have hx : x ∈ U := hball (Metric.mem_ball_self hδ)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx ω).2
  set K : ℝ := 2 + C + p * (1 + C)
  have hK : 1 ≤ K := by
    have : (0 : ℝ) ≤ p * (1 + C) := by positivity
    simp only [K]; linarith
  have hf : ∀ (q : Fin d → ℤ) (y : Jet p), y ∈ Metric.ball x δ →
      HasFDerivAt (fun y' => Real.exp (L e y' (ξ q)) • dηL e y' (ξ q)) (scoreTermY L dηL e y (ξ q)) y :=
    fun q y hy => hH.hasFDerivAt_scoreTerm_y hU (hball hy) he' _
  have hf' : ∀ (q : Fin d → ℤ) (y : Jet p), y ∈ Metric.ball x δ →
      ‖scoreTermY L dηL e y (ξ q)‖ ≤ CN * K * g q := by
    intro q y hy
    have hyU := hball hy
    have h1 := hH.norm_scoreTermY_le hU hHc hHi hyU he (ξ q) hγ (hC y hyU (ξ q)).1 (hC y hyU (ξ q)).2
    have hlog : 0 ≤ Real.log (1 + nsq (ξ q)) := Real.log_nonneg (by linarith [nsq_nonneg (ξ q)])
    have hw1 := Partials19b.wEnv_le_one hγ' (ξ q)
    have hw0 := Partials19b.wEnv_nonneg γ' (ξ q)
    have hE := (Real.exp_pos (L e y (ξ q))).le
    have hd := hdom y hy q
    refine h1.trans ?_
    have a1 : CN * Partials19b.wEnv γ' (ξ q) ≤ CN := mul_le_of_le_one_right hCN hw1
    have a2 : K + Real.log (1 + nsq (ξ q)) ≤ K * (1 + Real.log (1 + nsq (ξ q))) := by nlinarith
    have a3 : 0 ≤ K + Real.log (1 + nsq (ξ q)) := by linarith
    calc Real.exp (L e y (ξ q)) * (CN * Partials19b.wEnv γ' (ξ q)) * (K + Real.log (1 + nsq (ξ q)))
        ≤ Real.exp (L e y (ξ q)) * CN * (K * (1 + Real.log (1 + nsq (ξ q)))) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 a3 hCN) hE
          calc _ = Real.exp (L e y (ξ q)) * (CN * Partials19b.wEnv γ' (ξ q) * (K + Real.log (1 + nsq (ξ q)))) := by
                ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = CN * K * (Real.exp (L e y (ξ q)) * (1 + Real.log (1 + nsq (ξ q)))) := by ring
      _ ≤ CN * K * g q := mul_le_mul_of_nonneg_left hd (by positivity)
  have hf0 : Summable fun q : Fin d → ℤ => Real.exp (L e x (ξ q)) • dηL e x (ξ q) := by
    refine Summable.of_norm_bounded (hg.mul_left CN) (fun q => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hlog : 0 ≤ Real.log (1 + nsq (ξ q)) := Real.log_nonneg (by linarith [nsq_nonneg (ξ q)])
    have hd := hdom x (Metric.mem_ball_self hδ) q
    have h2' : ‖dηL e x (ξ q)‖ ≤ CN := (hH.bd_L x hx e he' _).trans
      (mul_le_of_le_one_right hCN (Partials19b.wEnv_le_one hγ' _))
    have hE := (Real.exp_pos (L e x (ξ q))).le
    have : Real.exp (L e x (ξ q)) ≤ g q := le_trans (by nlinarith) hd
    calc Real.exp (L e x (ξ q)) * ‖dηL e x (ξ q)‖ ≤ g q * CN :=
          mul_le_mul this h2' (norm_nonneg _) (hE.trans this)
      _ = CN * g q := by ring
  exact hasFDerivAt_tsum_of_isPreconnected
    (f := fun (q : Fin d → ℤ) (y : Jet p) => Real.exp (L e y (ξ q)) • dηL e y (ξ q))
    (f' := fun (q : Fin d → ℤ) (y : Jet p) => scoreTermY L dηL e y (ξ q))
    (u := fun q => CN * K * g q)
    (hg.mul_left _) Metric.isOpen_ball (convex_ball x δ).isPreconnected hf hf' (Metric.mem_ball_self hδ) hf0
    (Metric.mem_ball_self hδ)

end MLEJets.Bridge
