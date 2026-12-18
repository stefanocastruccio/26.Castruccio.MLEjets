import MLEJets.Bridge.P3CentModel
import GaussianLean.Elementary.LinearFormsPi

/-!
# `sec:unknown`: the `C²` layer of the centred model in coordinates

Paper: `supp/part3.tex`, Section `sec:unknown` (*Centred coordinates*: the second derivatives of `log F^c` in
`(θ,β)` are those of `log f`), Assumption `ass:F` (`ϑ ↦ log f_ϑ(ω)` is `C²` on `U`).

* `centLinCLM`: the linear part `A_h` of the centring map, as a continuous linear map on `ℝ^{p+2}`;
  `hasFDerivAt_cent`: `t ↦ cent β₀ h t` has derivative `A_h` everywhere;
* `pd2_eq_fderiv`: `∂_z∂_wL = D(∂_wL)(z)` at a point of `U` (`L(·,ω)` `C²` on the open `U`);
* `centD2`: the second derivative of `f^c = e^{L∘cent}`, `∂_b∂_af^c = e^L(∂_{A_he_a}L ∂_{A_he_b}L + ∂_{A_he_b}∂_{A_he_a}L)`;
* `hasFDerivAt_centF`, `hasFDerivAt_centD`: **Fréchet** derivatives in the coordinates `t ∈ ℝ^{p+2}` of
  `t ↦ e^{L(cent t)}` (partials `dθ` of `centModel`) and of `t ↦ e^{L(cent t)}∂_{A_he_a}L(cent t)` (partials `centD2`),
  at every `t` with `cent t ∈ U`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {p d : ℕ}

/-- The linear part `A_h` of the centring map on the coordinates `ℝ^{p+2}`. -/
noncomputable def centLinCLM (h : ℝ) : (Fin (p + 2) → ℝ) →L[ℝ] Jet p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => centLin h (WithLp.toLp 2 t)
      map_add' := fun s t => by
        simp only [centLin, jetOf]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext j) <;> simp <;> ring
      map_smul' := fun c t => by
        simp only [centLin, jetOf]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext j) <;> simp <;> ring }

lemma centLinCLM_apply (h : ℝ) (t : Fin (p + 2) → ℝ) : centLinCLM (p := p) h t = centLin h (WithLp.toLp 2 t) := rfl

lemma centLinCLM_single (h : ℝ) (a : Fin (p + 2)) :
    centLinCLM (p := p) h (Pi.single a 1) = centLin h (EuclideanSpace.single a 1) := by
  rw [centLinCLM_apply]; rfl

lemma cent_toLp_eq (β₀ h : ℝ) (t : Fin (p + 2) → ℝ) :
    cent β₀ h (WithLp.toLp 2 t) = cent β₀ h 0 + centLinCLM h t := by
  have := cent_add_smul (p := p) β₀ h 0 (WithLp.toLp 2 t) 1
  rw [zero_add, one_smul, one_smul] at this
  rw [this, centLinCLM_apply]

/-- `t ↦ cent β₀ h t` is affine with linear part `A_h`. -/
lemma hasFDerivAt_cent (β₀ h : ℝ) (t : Fin (p + 2) → ℝ) :
    HasFDerivAt (fun t : Fin (p + 2) → ℝ => cent β₀ h (WithLp.toLp 2 t)) (centLinCLM h) t := by
  have := ((centLinCLM (p := p) h).hasFDerivAt (x := t)).const_add (cent β₀ h 0)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact cent_toLp_eq β₀ h s

/-- `L(·,ω)` is differentiable at points of the open set `U` (Assumption F: `C²` on `U`). -/
lemma diffAt_L {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U)
    (hU : IsOpen U) {y : Jet p} (hy : y ∈ U) (ω : Fin d → ℝ) : DifferentiableAt ℝ (fun x => L x ω) y :=
  ((hS ω).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)

/-- `y ↦ ∂_wL(y,ω)` is differentiable at points of `U`. -/
lemma diffAt_pd {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U)
    (hU : IsOpen U) {y : Jet p} (hy : y ∈ U) (w : Jet p) (ω : Fin d → ℝ) :
    DifferentiableAt ℝ (fun x => pd L x w ω) y := by
  have hc : ContDiffAt ℝ 2 (fun x => L x ω) y := (hS ω).contDiffAt (hU.mem_nhds hy)
  have h1 : DifferentiableAt ℝ (fderiv ℝ (fun x => L x ω)) y :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun x => fderiv ℝ (fun x => L x ω) x w) y := h1.clm_apply (differentiableAt_const w)
  refine h2.congr_of_eventuallyEq (Filter.mem_of_superset (hU.mem_nhds hy) fun x hx => ?_)
  exact pd_eq_fderiv (diffAt_L hS hU hx ω) w

/-- `∂_z∂_wL(y,ω) = D(∂_wL)(y)(z)` at points of `U`. -/
lemma pd2_eq_fderiv {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U)
    (hU : IsOpen U) {y : Jet p} (hy : y ∈ U) (z w : Jet p) (ω : Fin d → ℝ) :
    pd2 L y z w ω = fderiv ℝ (fun x => pd L x w ω) y z :=
  pd_eq_fderiv (L := fun x ω => pd L x w ω) (diffAt_pd hS hU hy w ω) z

/-- The second `ϑ^c`-derivative of the centred density `e^{L∘cent}`:
`∂_b∂_af^c = e^L(∂_{A_he_a}L ∂_{A_he_b}L + ∂_{A_he_b}∂_{A_he_a}L)` at `cent β₀ h v`. -/
noncomputable def centD2 (L : Jet p → (Fin d → ℝ) → ℝ) (β₀ h : ℝ) (v : P3Vec (p + 2)) (a b : Fin (p + 2))
    (ω : Fin d → ℝ) : ℝ :=
  Real.exp (L (cent β₀ h v) ω) *
    (pd L (cent β₀ h v) (centLin h (EuclideanSpace.single a 1)) ω *
        pd L (cent β₀ h v) (centLin h (EuclideanSpace.single b 1)) ω +
      pd2 L (cent β₀ h v) (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω)

/-- **Fréchet derivative of `t ↦ e^{L(cent t)}`** in the coordinates `ℝ^{p+2}`, with the partials
`e^L∂_{A_he_a}L` (the `dθ` of `centModel`). -/
theorem hasFDerivAt_centF {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}
    (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U) (hU : IsOpen U) (β₀ h : ℝ) {v : P3Vec (p + 2)}
    (hv : cent β₀ h v ∈ U) (ω : Fin d → ℝ) :
    HasFDerivAt (fun t : Fin (p + 2) → ℝ => Real.exp (L (cent β₀ h (WithLp.toLp 2 t)) ω))
      (∑ a, (Real.exp (L (cent β₀ h v) ω) * pd L (cent β₀ h v) (centLin h (EuclideanSpace.single a 1)) ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) a) (WithLp.ofLp v) := by
  have hc := hasFDerivAt_cent (p := p) β₀ h (WithLp.ofLp v)
  have hG := (diffAt_L hS hU hv ω).hasFDerivAt
  have h1 := (hG.comp (WithLp.ofLp v) (by simpa using hc)).exp
  refine h1.congr_fderiv (clm_ext_single fun a => ?_)
  rw [FinRep.sum_smul_proj_single]
  simp [centLinCLM_single, pd_eq_fderiv (diffAt_L hS hU hv ω)]

/-- **Fréchet derivative of `t ↦ e^{L(cent t)}∂_{A_he_a}L(cent t)`** in the coordinates `ℝ^{p+2}`, with the
partials `centD2`. -/
theorem hasFDerivAt_centD {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}
    (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U) (hU : IsOpen U) (β₀ h : ℝ) {v : P3Vec (p + 2)}
    (hv : cent β₀ h v ∈ U) (a : Fin (p + 2)) (ω : Fin d → ℝ) :
    HasFDerivAt (fun t : Fin (p + 2) → ℝ => Real.exp (L (cent β₀ h (WithLp.toLp 2 t)) ω) *
        pd L (cent β₀ h (WithLp.toLp 2 t)) (centLin h (EuclideanSpace.single a 1)) ω)
      (∑ b, centD2 L β₀ h v a b ω •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) b) (WithLp.ofLp v) := by
  have hc := hasFDerivAt_cent (p := p) β₀ h (WithLp.ofLp v)
  set w := centLin h (EuclideanSpace.single a (1 : ℝ)) with hw
  have hG := (diffAt_L hS hU hv ω).hasFDerivAt
  have hg := (diffAt_pd hS hU hv w ω).hasFDerivAt
  have h1 := (hG.comp (WithLp.ofLp v) (by simpa using hc)).exp
  have h2 := hg.comp (WithLp.ofLp v) (by simpa using hc)
  have h3 := h1.mul h2
  refine h3.congr_fderiv (clm_ext_single fun b => ?_)
  rw [FinRep.sum_smul_proj_single]
  simp [centLinCLM_single, centD2, pd2_eq_fderiv hS hU hv, pd_eq_fderiv (diffAt_L hS hU hv ω)]
  ring

end MLEJets.Bridge
