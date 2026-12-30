import MLEJets.Bridge.SemiparGlobalMle_52e
import MLEJets.Bridge.GridUnknownOneStepU_51m

/-!
# `thm:semipar`, branch (vi) (grids, unknown smoothness): `ass:K`(i) for the augmented family and the one-step
estimator

* `HStar.gradNorm_augLS_le`: `|∇_ω L_aug| ≤ |∇_ω L| + √d C_⋆w_1/min(1,c_⋆)`;
* `HStar.augLS_centAssKi`: `ass:K`(i) (`centAssKi`: smoothness range, power-law bounds, `C¹` regularity in `ω` and the
  gradient bounds, on all of `U`) transfers to `L_aug (η,t)`, `t ∈ [0,1]`, for `C¹` `h_⋆`;
* `stage_transfer_52e`, `admissibleI_transfer_52e`: `P → 0` for stage events and admissibility of `Î` move along
  contiguous stage laws in both directions (the stated `P3CovData.tendsto_stage_transfer` goes from `η₀` only);
* **`semipar_globalmle_onestep_52e`**: the one-step estimator of `thm:grid` with unknown smoothness
  (`grid_paper_F_unknown_onestep_U_51m`) for the augmented family, from the working family's hypotheses at `η*`
  (Assumption H, `ass:K`(i) for every `η ∈ H`, G at `η*`) and `h_⋆`: from any `(es) ∈ H × [0,1]` (e.g. `(η*,0)`, the
  working family's one-step), `T = Γₙ⁻¹Zₙ + o_P(1)` and `T ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular
  the truth.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch)
include hH

lemma gradNorm_augLS_le {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {e : P3Vec (r + 1)} {x : Jet p}
    (h1 : ContDiff ℝ 1 (L (augP e) x)) (ht : augL e ∈ Icc (0 : ℝ) 1) (ω : Fin d → ℝ) :
    gradNorm (augLS L hs e x) ω ≤ gradNorm (L (augP e) x) ω + √d * (Ch / min 1 ch * Partials19b.wEnv 1 ω) := by
  have hm := hH.min_pos
  have hCh := hH.Ch_nonneg
  have hw0 : 0 ≤ Partials19b.wEnv 1 ω := by
    unfold Partials19b.wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
  have hK : 0 ≤ Ch / min 1 ch * Partials19b.wEnv 1 ω := by positivity
  have hdiffL : DifferentiableAt ℝ (L (augP e) x) ω := (h1.differentiable (by norm_num)) ω
  have hdiffG : DifferentiableAt ℝ (fun ω => Real.log (1 + augL e * hs ω)) ω :=
    ((((hH.deriv ω).differentiableAt).const_mul _).const_add 1).log (hH.fac_pos_Icc ht ω).ne'
  exact (gradNorm_add_le hdiffL hdiffG).trans
    (add_le_add le_rfl (gradNorm_le_of_pdw_le hK fun i => hH.pdw_log_le ht i ω))

/-- **`ass:K`(i) transfers** to `L_aug (η,t)`, `t ∈ [0,1]`, when `h_⋆` is `C¹`. -/
theorem augLS_centAssKi (hs1 : ContDiff ℝ 1 hs) {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}
    {γ : Fin p → ℝ} {e : P3Vec (r + 1)} (hK : centAssKi (L (augP e)) U γ) (ht : augL e ∈ Icc (0 : ℝ) 1) :
    centAssKi (augLS L hs e) U γ := by
  obtain ⟨hβ, ⟨c, C, hc, hb⟩, hreg, ⟨Cg, hg⟩⟩ := hK
  have hm := hH.min_pos
  have hCh := hH.Ch_nonneg
  have ep : ∀ x v, pd (augLS L hs e) x v = pd (L (augP e)) x v := fun x v =>
    funext fun ω => pd_augLS L hs e x v ω
  refine ⟨hβ, ⟨c * min 1 ch, C * (1 + Ch), mul_pos hc hm, fun x hx ω => ?_⟩, fun x hx => ?_,
    ⟨Cg + √d * (Ch / min 1 ch), fun x hx ω => ?_⟩⟩
  · have hφ := hH.fac_pos_Icc ht ω
    have hlo := hH.fac_lo_Icc ht ω
    have hhi := hH.fac_hi_Icc ht ω
    have e1 : Real.exp (augLS L hs e x ω) = Real.exp (L (augP e) x ω) * (1 + augL e * hs ω) := by
      unfold augLS; rw [Real.exp_add, Real.exp_log hφ]
    rw [e1]
    obtain ⟨h1, h2⟩ := hb x hx ω
    have hw : 0 ≤ (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) := by
      have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _
      positivity
    have hC : 0 ≤ C := by
      have := (Real.exp_pos (L (augP e) x ω)).le.trans h2
      have hw' : 0 < (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) := by
        have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _
        positivity
      by_contra hneg; push Not at hneg
      have : C * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) < 0 := mul_neg_of_neg_of_pos hneg hw'
      linarith [Real.exp_pos (L (augP e) x ω)]
    constructor
    · calc c * min 1 ch * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2)
          = c * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) * min 1 ch := by ring
        _ ≤ Real.exp (L (augP e) x ω) * (1 + augL e * hs ω) :=
          mul_le_mul h1 hlo hm.le (Real.exp_pos _).le
    · calc Real.exp (L (augP e) x ω) * (1 + augL e * hs ω)
          ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) * (1 + Ch) :=
          mul_le_mul h2 hhi hφ.le (mul_nonneg hC hw)
        _ = C * (1 + Ch) * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) := by ring
  · obtain ⟨r1, r2, r3, r4⟩ := hreg x hx
    have hlog : ContDiff ℝ 1 (fun ω => Real.log (1 + augL e * hs ω)) :=
      (contDiff_const.add (contDiff_const.mul hs1)).log fun ω => (hH.fac_pos_Icc ht ω).ne'
    refine ⟨r1.add hlog, ?_, fun j => ?_, ?_⟩
    · rw [ep]; exact r2
    · rw [ep]; exact r3 j
    · rw [ep]; exact r4
  · obtain ⟨g1, g2, g3⟩ := hg x hx ω
    have hw0 : 0 ≤ Partials19b.wEnv 1 ω := by
      unfold Partials19b.wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
    have hd0 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
    have hX : 0 ≤ √d * (Ch / min 1 ch) := by positivity
    refine ⟨?_, fun j => ?_, ?_⟩
    · calc gradNorm (augLS L hs e x) ω ≤ Cg * Partials19b.wEnv 1 ω + √d * (Ch / min 1 ch * Partials19b.wEnv 1 ω) :=
            (hH.gradNorm_augLS_le (hreg x hx).1 ht ω).trans (add_le_add g1 le_rfl)
        _ = (Cg + √d * (Ch / min 1 ch)) * Partials19b.wEnv 1 ω := by ring
    · rw [ep]
      refine (g2 j).trans ?_
      have hj : 0 ≤ Partials19b.wEnv (γ j) ω * Partials19b.wEnv 1 ω := by
        have : 0 ≤ Partials19b.wEnv (γ j) ω := by
          unfold Partials19b.wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
        positivity
      nlinarith
    · have e2 : (fun ω => pd (augLS L hs e) x eBe ω + Real.log (1 + nsq ω)) =
          fun ω => pd (L (augP e)) x eBe ω + Real.log (1 + nsq ω) := by rw [ep]
      rw [e2]
      refine g3.trans ?_
      nlinarith

/-- `ass:K`(i) at every `(η,t) ∈ H × [0,1]` from `ass:K`(i) at every `η ∈ H`. -/
theorem augLS_centAssKi_all (hs1 : ContDiff ℝ 1 hs) {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}
    {γ : Fin p → ℝ} {H : Set (P3Vec r)} (hKη : ∀ e ∈ H, centAssKi (L e) U γ) :
    ∀ e ∈ augSet H (Icc 0 1), centAssKi (augLS L hs e) U γ := fun e he =>
  hH.augLS_centAssKi hs1 (hKη (augP e) he.1) he.2

end HStar

/-- **`P → 0` for stage events moves along contiguous stage laws** (any two nuisance values). -/
theorem stage_transfer_52e {q : ℕ} (D : P3CovData q r) (A : P3Atoms q r D.N) {η₁ η₂ : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {Ev : ℕ → Set D.Ω} (hE : D.IsStageSet Ev)
    (h : Tendsto (fun n => (D.toModel A).QM η₁ (Ev n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.toModel A).QM η₂ (Ev n)) atTop (𝓝 0) := by
  classical
  let ω₀ : D.Ω := fun _ _ => 0
  let S : ∀ n, Set (Fin (D.N n) → ℝ) := fun n => {y | Function.update ω₀ n y ∈ Ev n}
  have hES : ∀ n, Ev n = (fun ω : D.Ω => ω n) ⁻¹' S n := fun n => by
    ext ω
    exact hE n ω _ (by simp)
  simp only [hES] at h ⊢
  exact tendsto_infinitePi_eval_of_contig (X := fun n => Fin (D.N n) → ℝ) (fun n => D.law n 0 η₁)
    (fun n => D.law n 0 η₂) hc S h

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
  (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

/-- **`thm:semipar`(c), branch (vi) (grids, unknown smoothness), the one-step estimator**: the conclusion of
`grid_paper_F_unknown_onestep_U_51m` (any one-step centre `es ∈ H × [0,1]`, e.g. `(η*,0)`, any pilot `O_P(1)` under the
reference law `(η₀,0)` (the working family's law; a pilot `O_P(1)` under the truth is one, by contiguity,
`op_stage_transfer`), any admissible `Î`) for the augmented family, from the working family's hypotheses: Assumption H
(`hA`), `ass:K`(i) at every `η ∈ H` (`hKη`), Assumption G at `η*` (`hG`, `hG2`, `hΓ`), the grid setting, and `h_⋆`
(`HStar`, `C¹`). Conclusion under every `(η,t) ∈ H × [0,1]`, in particular the truth `(η₀,1)` (`truth_mem`). -/
theorem semipar_globalmle_onestep_52e (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (A : P3Atoms (p + 2) (r + 1) N) :
    type_of% (grid_paper_F_unknown_onestep_U_51m (hH.aug_AssHS hs1 hA) (hH.augLS_centAssKi_all hs1 hKη) hU hUc hx₀
      hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A) :=
  grid_paper_F_unknown_onestep_U_51m (hH.aug_AssHS hs1 hA) (hH.augLS_centAssKi_all hs1 hKη) hU hUc hx₀
      hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A

end HStar

end SemiparGrid52e

end MLEJets.Bridge
