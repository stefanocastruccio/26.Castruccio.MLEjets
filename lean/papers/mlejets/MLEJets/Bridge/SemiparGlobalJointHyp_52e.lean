import MLEJets.Bridge.SemiparGlobalOneStep_52e
import MLEJets.Bridge.GridCentNuisJointF_51l

/-!
# `thm:semipar`, branch (vi), joint maximisation: Assumptions H (uniform), H2 and `ass:globalbeta` for the augmented
family

`supp/semipar.tex`, `lem:semiaug` and *Unknown smoothness* ("(U2): the bounds at the beginning of Section
`far-brackets` hold for the augmented family (`|∂_t log f| ≤ C`)"; `ass:J`(ii): `|∂²_η log f| ≤ Cw_{γ'}`):

* `HStar.aug_AssHSU`: `AssHSU` (Assumption H with F(ii), F(iii) constants uniform in the nuisance);
* `HStar.aug_AssH2S`: `AssH2S` (second nuisance derivative, `∂²_t log(1+th_⋆) = -h_⋆²/(1+th_⋆)²`, mixed `(η,t)`
  derivatives vanish), `C₂' = C₂ + C_⋆²/c_l²`;
* `HStar.aug_globalBetaGradLog`: `ass:globalbeta`'s gradient clause on `U × (H × [0,1])`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch)
include hH

/-- **`AssHSU` transfers.** -/
theorem aug_AssHSU (hs1 : ContDiff ℝ 1 hs) {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hA : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    AssHSU (augLS L hs) x₀ U γ (augSet H (Icc 0 1)) (augSet H' (Ioo (-hH.δ) (1 + hH.δ))) (augJ η0 0) γ'
      (CN + Ch / hH.cl) (augDL hs dηL) (augDpd dηpd) where
  toAssHS := hH.aug_AssHS hs1 hA.toAssHS
  second_unif := by
    obtain ⟨C, hC⟩ := hA.second_unif
    exact ⟨C, fun e he x hx ω => by simp only [pd2_augLS]; exact hC (augP e) he.1 x hx ω⟩
  grad_unif := by
    obtain ⟨C, hC⟩ := hA.grad_unif
    have hm := hH.min_pos
    have hCh := hH.Ch_nonneg
    refine ⟨C + √d * (Ch / min 1 ch), fun e he ω => ?_⟩
    obtain ⟨g1, g2, g3⟩ := hC (augP e) he.1 ω
    have ep : ∀ v, pd (augLS L hs e) x₀ v = pd (L (augP e)) x₀ v := fun v =>
      funext fun ω => pd_augLS L hs e x₀ v ω
    have hw0 : 0 ≤ wEnv 1 ω := by
      unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
    have hX : 0 ≤ √(d : ℝ) * (Ch / min 1 ch) := by positivity
    refine ⟨?_, fun j => ?_, ?_⟩
    · calc gradNorm (augLS L hs e x₀) ω ≤ C * wEnv 1 ω + √d * (Ch / min 1 ch * wEnv 1 ω) :=
            (hH.gradNorm_augLS_le (hA.toAssHS.F (augP e) he.1).regular.1 he.2 ω).trans (add_le_add g1 le_rfl)
        _ = (C + √d * (Ch / min 1 ch)) * wEnv 1 ω := by ring
    · rw [ep]
      refine (g2 j).trans ?_
      have hj : 0 ≤ wEnv (γ j) ω * wEnv 1 ω := by
        have : 0 ≤ wEnv (γ j) ω := by
          unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
        positivity
      nlinarith
    · have e2 : (fun ω => pd (augLS L hs e) x₀ eBe ω + Real.log (1 + nsq ω)) =
          fun ω => pd (L (augP e)) x₀ eBe ω + Real.log (1 + nsq ω) := by rw [ep]
      rw [e2]
      refine g3.trans ?_
      nlinarith

/-- **`ass:globalbeta`'s gradient clause transfers** (from `ass:K`(i) regularity at every `(ϑ,η) ∈ U × H`). -/
theorem aug_globalBetaGradLog {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H : Set (P3Vec r)} (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hGB : AssGlobalBetaGradLog L U H) :
    AssGlobalBetaGradLog (augLS L hs) U (augSet H (Icc 0 1)) := by
  obtain ⟨C, hC⟩ := hGB
  have hm := hH.min_pos
  have hCh := hH.Ch_nonneg
  refine ⟨C + √d * (Ch / min 1 ch), fun e he x hx ω => ?_⟩
  have hreg := ((hKη (augP e) he.1).2.2.1 x hx).1
  calc gradNorm (augLS L hs e x) ω ≤ C * wEnv 1 ω + √d * (Ch / min 1 ch * wEnv 1 ω) :=
        (hH.gradNorm_augLS_le hreg he.2 ω).trans (add_le_add (hC (augP e) he.1 x hx ω) le_rfl)
    _ = (C + √d * (Ch / min 1 ch)) * wEnv 1 ω := by ring

omit hH in
/-- The precomposition with `augP`, as a continuous linear map. -/
noncomputable def precompP : (P3Vec r →L[ℝ] ℝ) →L[ℝ] (P3Vec (r + 1) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (P3Vec (r + 1)) (P3Vec r) ℝ).flip augP

omit hH in
lemma precompP_apply (D : P3Vec r →L[ℝ] ℝ) : precompP D = D.comp augP := rfl

omit hH in
lemma norm_precompP_le : ‖(precompP : (P3Vec r →L[ℝ] ℝ) →L[ℝ] (P3Vec (r + 1) →L[ℝ] ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D => by
    rw [precompP_apply, one_mul]; exact norm_comp_augP_le' D

omit hH in
/-- The second `(η,t)`-derivative of the augmented log-density. -/
noncomputable def augD2L (g : (Fin d → ℝ) → ℝ)
    (d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ)
    (e : P3Vec (r + 1)) (x : Jet p) (ω : Fin d → ℝ) : P3Vec (r + 1) →L[ℝ] P3Vec (r + 1) →L[ℝ] ℝ :=
  precompP.comp ((d2ηL (augP e) x ω).comp augP) +
    (-((1 + augL e * g ω) ^ 2)⁻¹ • (g ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))).smulRight (g ω • augL)

set_option maxHeartbeats 1600000 in
/-- **`AssH2S` transfers**, `C₂' = C₂ + C_⋆²/c_l²`. -/
theorem aug_AssH2S {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} {H' : Set (P3Vec r)} {C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) :
    AssH2S (augLS L hs) U (augSet H' (Ioo (-hH.δ) (1 + hH.δ))) γ' (C2 + Ch ^ 2 / hH.cl ^ 2) (augDL hs dηL)
      (augD2L hs d2ηL) where
  hasDeriv x hx e he ω := by
    have h1 : HasFDerivAt (fun e' : P3Vec (r + 1) => (dηL (augP e') x ω).comp augP)
        (precompP.comp ((d2ηL (augP e) x ω).comp augP)) e :=
      precompP.hasFDerivAt.comp e ((h2.hasDeriv x hx (augP e) he.1 ω).comp e augP.hasFDerivAt)
    have hc : HasFDerivAt (fun e' : P3Vec (r + 1) => 1 + augL e' * hs ω) (hs ω • augL) e :=
      (augL.hasFDerivAt.mul_const (hs ω)).const_add 1
    have hi := (hasDerivAt_inv (hH.fac_pos_Ioo he.2 ω).ne').comp_hasFDerivAt e hc
    have h3 := hi.smul_const (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))
    show HasFDerivAt (fun e' => (dηL (augP e') x ω).comp augP +
      (1 + augL e' * hs ω)⁻¹ • (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))) _ e
    exact h1.add h3
  C2_nonneg := by have := h2.C2_nonneg; have := hH.cl_pos; positivity
  bd x hx e he ω := by
    have hcl := hH.cl_pos
    have hCh := hH.Ch_nonneg
    have hφ := hH.fac_lo_Ioo he.2 ω
    have hφ0 : 0 < 1 + augL e * hs ω := lt_of_lt_of_le hcl hφ
    have hL : ‖(augL : P3Vec (r + 1) →L[ℝ] ℝ)‖ ≤ 1 := opNorm_augL_le
    have hw : 0 ≤ wEnv γ' ω := by
      unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
    have hb := hH.bd_wEnv ω
    have hab := hH.abs_hs_le ω
    have h1 : ‖precompP.comp ((d2ηL (augP e) x ω).comp augP)‖ ≤ C2 * wEnv γ' ω := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) norm_precompP_le).trans ?_
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) opNorm_augP_le).trans ?_
      exact h2.bd x hx (augP e) he.1 ω
    have hK : ‖hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ)‖ ≤ |hs ω| := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hL
    have hsq : hH.cl ^ 2 ≤ (1 + augL e * hs ω) ^ 2 := pow_le_pow_left₀ hcl.le hφ 2
    have h3 : ‖(-((1 + augL e * hs ω) ^ 2)⁻¹ • (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))).smulRight
        (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))‖ ≤ Ch ^ 2 / hH.cl ^ 2 * wEnv γ' ω := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (1 + augL e * hs ω) ^ 2)]
      calc ((1 + augL e * hs ω) ^ 2)⁻¹ * ‖hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ)‖ *
            ‖hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ)‖
          ≤ (hH.cl ^ 2)⁻¹ * (Ch * wEnv γ' ω) * Ch := by
            refine mul_le_mul (mul_le_mul (inv_anti₀ (by positivity) hsq) (hK.trans hb) (norm_nonneg _)
              (by positivity)) (hK.trans hab) (norm_nonneg _) (by positivity)
        _ = Ch ^ 2 / hH.cl ^ 2 * wEnv γ' ω := by ring
    calc ‖augD2L hs d2ηL e x ω‖ = ‖precompP.comp ((d2ηL (augP e) x ω).comp augP) +
          (-((1 + augL e * hs ω) ^ 2)⁻¹ • (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))).smulRight
            (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))‖ := rfl
      _ ≤ C2 * wEnv γ' ω + Ch ^ 2 / hH.cl ^ 2 * wEnv γ' ω :=
          (norm_add_le (E := P3Vec (r + 1) →L[ℝ] P3Vec (r + 1) →L[ℝ] ℝ) _ _).trans (add_le_add h1 h3)
      _ = (C2 + Ch ^ 2 / hH.cl ^ 2) * wEnv γ' ω := by ring

end HStar

end SemiparGrid52e

end MLEJets.Bridge
