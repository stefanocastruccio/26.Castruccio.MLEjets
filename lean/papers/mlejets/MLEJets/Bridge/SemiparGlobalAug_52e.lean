import MLEJets.Bridge.SemiparGridAug_52e
import MLEJets.Bridge.P3CentNuisModel

/-!
# `thm:semipar`, branch (vi) (`thm:globalmle`, unknown smoothness): the augmented log-density

`supp/semipar.tex`, `lem:semiaug` in the unknown-smoothness form: for the working log-density
`L η ϑ ω = log f_{ϑ,η}(ω)` (jet `ϑ = (τ,θ,β)`), the augmented log-density is
`L_aug (η,t) ϑ ω = L η ϑ ω + log(1 + t h_⋆(ω))`. Its jet derivatives are those of the working family (the `t`-term does
not depend on `ϑ`: `pd_add_right`, `pd2_add_right`), and on the slice `t = 0` it is the working log-density
(`augLS_slice`).

* `augLS`: the augmented log-density; `augLS_slice`;
* `eNorm_eq_norm`, `wEnv_eq`: the Euclidean weights of `HStar` are the weights `wEnv` of `ass:E`–`ass:F`;
* `HStar.augLS_assE`: Assumption E transfers at every `(η,t)`, `t ∈ [0,1]`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set Filter Topology MeasureTheory GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

/-- **The augmented log-density** `L_aug (η,t) ϑ ω = L η ϑ ω + log(1 + t h_⋆(ω))`. -/
noncomputable def augLS (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (hs : (Fin d → ℝ) → ℝ) (e : P3Vec (r + 1))
    (x : Jet p) (ω : Fin d → ℝ) : ℝ :=
  L (augP e) x ω + Real.log (1 + augL e * hs ω)

lemma augLS_slice (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (hs : (Fin d → ℝ) → ℝ) (η : P3Vec r) :
    augLS L hs (augJ η 0) = L η := by
  funext x ω; simp [augLS]

/-- Jet derivatives do not see a summand independent of `ϑ`. -/
lemma pd_add_right (F : Jet p → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ) (x v : Jet p) (ω : Fin d → ℝ) :
    pd (fun x ω => F x ω + g ω) x v ω = pd F x v ω := by
  unfold pd; exact deriv_add_const _

lemma pd2_add_right (F : Jet p → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ) (x u v : Jet p) (ω : Fin d → ℝ) :
    pd2 (fun x ω => F x ω + g ω) x u v ω = pd2 F x u v ω := by
  unfold pd2; simp only [pd_add_right]

lemma pd_augLS (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (hs : (Fin d → ℝ) → ℝ) (e : P3Vec (r + 1)) (x v : Jet p)
    (ω : Fin d → ℝ) : pd (augLS L hs e) x v ω = pd (L (augP e)) x v ω :=
  pd_add_right (L (augP e)) (fun ω => Real.log (1 + augL e * hs ω)) x v ω

lemma pd2_augLS (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (hs : (Fin d → ℝ) → ℝ) (e : P3Vec (r + 1))
    (x u v : Jet p) (ω : Fin d → ℝ) : pd2 (augLS L hs e) x u v ω = pd2 (L (augP e)) x u v ω :=
  pd2_add_right (L (augP e)) (fun ω => Real.log (1 + augL e * hs ω)) x u v ω

lemma eNorm_eq_norm (ω : Fin d → ℝ) : Partials19b.eNorm ω = ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold Partials19b.eNorm nsq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma wEnv_eq (γ : ℝ) (ω : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ) = wEnv γ ω := by
  rw [wEnv, eNorm_eq_norm]

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch)
include hH

lemma continuous_hs : Continuous hs := continuous_iff_continuousAt.2 fun ω => (hH.deriv ω).continuousAt

lemma bd_wEnv (ω : Fin d → ℝ) : |hs ω| ≤ Ch * wEnv γ' ω := by
  rw [← wEnv_eq]; exact hH.bd ω

/-- **Assumption E transfers** to `L_aug (η,t)`, `t ∈ [0,1]`: the decay order, evenness, continuity and the power-law
bounds at `ϑ₀` (constants `c·min(1,c_⋆)`, `C(1+C_⋆)`). -/
theorem augLS_assE {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {e : P3Vec (r + 1)}
    (hE : AssE (L (augP e)) x₀ U) (ht : augL e ∈ Icc (0 : ℝ) 1) : AssE (augLS L hs e) x₀ U where
  decay := hE.decay
  even x hx ω := by
    have h := hE.even x hx ω
    unfold augLS
    rw [Real.exp_add, Real.exp_add, h, hH.even ω]
  cont x hx := by
    have hφ : ∀ ω, 0 < 1 + augL e * hs ω := fun ω => hH.fac_pos_Icc ht ω
    have e1 : (fun ω => Real.exp (augLS L hs e x ω)) = fun ω => Real.exp (L (augP e) x ω) * (1 + augL e * hs ω) := by
      funext ω; unfold augLS; rw [Real.exp_add, Real.exp_log (hφ ω)]
    rw [e1]
    exact (hE.cont x hx).mul (continuous_const.add (continuous_const.mul hH.continuous_hs))
  bounds := by
    obtain ⟨c, C, hc, hC, hb⟩ := hE.bounds
    refine ⟨c * min 1 ch, C * (1 + Ch), mul_pos hc hH.min_pos, mul_pos hC (by linarith [hH.Ch_nonneg]), fun ω => ?_⟩
    have hφ := hH.fac_pos_Icc ht ω
    have hlo := hH.fac_lo_Icc ht ω
    have hhi := hH.fac_hi_Icc ht ω
    have e1 : Real.exp (augLS L hs e x₀ ω) = Real.exp (L (augP e) x₀ ω) * (1 + augL e * hs ω) := by
      unfold augLS; rw [Real.exp_add, Real.exp_log hφ]
    rw [e1]
    obtain ⟨h1, h2⟩ := hb ω
    have hw : 0 ≤ (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) := by
      have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _
      positivity
    constructor
    · calc c * min 1 ch * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) = c * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) * min 1 ch := by ring
        _ ≤ Real.exp (L (augP e) x₀ ω) * (1 + augL e * hs ω) :=
          mul_le_mul h1 hlo hH.min_pos.le (Real.exp_pos _).le
    · calc Real.exp (L (augP e) x₀ ω) * (1 + augL e * hs ω) ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) * (1 + Ch) :=
          mul_le_mul h2 hhi hφ.le (mul_nonneg hC.le hw)
        _ = C * (1 + Ch) * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) := by ring

end HStar

end SemiparGrid52e

end MLEJets.Bridge
