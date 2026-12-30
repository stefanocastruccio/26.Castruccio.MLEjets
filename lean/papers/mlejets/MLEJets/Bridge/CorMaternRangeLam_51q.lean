import MLEJets.Bridge.P3MaternRangeD5
import MLEJets.Bridge.P3MaternRangeD4
import MLEJets.Bridge.P3GridLam

/-!
# `cor:matern`(b),(c), `ν` known: the minimax bound for the range model

Paper: `sections/part1.tex` l.74–75 ("If `d = 4`, the best possible variance of an estimator of `α²` is
`16π²/{|D|β²log(1/h)}`, with `ν` known or unknown"). For `ν` known the model is `RangeParams` (jet
`ϑ = (log(C_νφ), α²)`, no nuisance). The local asymptotic minimax theorem `grid_lamMinimax_nuis` needs the nuisance
condition `P3AssNJHg`; with no nuisance (`r = 0`, `H = {0}`) it holds trivially:

* **`RangeParams.assNJHg`**: `P3AssNJHg` for `RangeParams.model` (`U = {ϑ : (ϑ,0) ∈ Θ'}`, `H = {0}`,
  `H' = univ`, `C_N = 0`; positivity, `C²` in `ϑ`, the directional derivatives from the model);
* **`RangeParams.range_lam_d4`**: `LamMinimaxAt` (no estimator of the local parameter does better than
  `N(0, Γ⁻¹)`, `Γ = 1`, in the scale `Δ_h = diag(J_h)^{-1/2}`, so for `α²` the bound is `J_{h,22}⁻¹`, whose sharp
  form is `J11_sharp_paper`) and `Γₙ → 1`, `d = 4`;
* **`RangeParams.range_lam_d5`**: the same for `d ≥ 5`, `Γ = gram2 d β`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace RangeParams

variable (P : RangeParams d)

/-- The jet slice of `Θ'`. -/
def Uθ0 : Set (P3Vec 2) := {θ | (θ, (0 : P3Vec 0)) ∈ P.Θ'}

lemma mem_Θ'_of_Uθ0 {θ : P3Vec 2} (hθ : θ ∈ P.Uθ0) (e : P3Vec 0) : (θ, e) ∈ P.Θ' := by
  have he : e = 0 := Subsingleton.elim _ _
  subst he; exact hθ

lemma contDiffOn_fθ (ω : Fin d → ℝ) :
    ContDiffOn ℝ 2 (fun p : P3Vec 2 × P3Vec 0 => P.fθ p ω) (P.Uθ0 ×ˢ univ) := by
  have h0 : ContDiff ℝ 2 (fun p : P3Vec 2 × P3Vec 0 => p.1.ofLp 0) := (prj 0).contDiff
  have h1 : ContDiff ℝ 2 (fun p : P3Vec 2 × P3Vec 0 => p.1.ofLp 1 + MaternKernel.sq ω) := (prj 1).contDiff.add contDiff_const
  have hne : ∀ p ∈ P.Uθ0 ×ˢ (univ : Set (P3Vec 0)), p.1.ofLp 1 + MaternKernel.sq ω ≠ 0 := fun p hp =>
    (baseT_pos (P.pos_of_mem (P.mem_Θ'_of_Uθ0 hp.1 p.2)) ω).ne'
  have h := h0.exp.contDiffOn.mul (h1.contDiffOn.rpow_const_of_ne hne (p := -P.pw))
  refine h.congr fun p _ => ?_
  rfl

/-- **The nuisance condition `P3AssNJHg` for the range model (no nuisance).** -/
theorem assNJHg (hd : 1 ≤ d) :
    P3AssNJHg P.model P.Uθ0 {0} univ (d : ℝ) 0 P.model.fθ P.model.dθ (fun _ _ => 0) (fun _ _ _ => 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  γ'_gt := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
  CN_nonneg := le_rfl
  U_open := P.Θ'_open.preimage (Continuous.prodMk_left (0 : P3Vec 0))
  U_convex := by
    intro x hx y hy a b ha hb hab
    have := P.Θ'_convex hx hy ha hb hab
    simpa [Uθ0, Prod.smul_mk, Prod.mk_add_mk] using this
  ϑ0_mem := P.mem0
  H_compact := isCompact_singleton
  H_sub := subset_univ _
  η0_memH := rfl
  pos θ hθ e _ ω := P.fθ_pos (P.mem_Θ'_of_Uθ0 hθ e) ω
  C2 ω := P.contDiffOn_fθ ω
  hasDeriv_a θ hθ e _ a ω := P.model.hdiff (θ, e) (P.mem_Θ'_of_Uθ0 hθ e) a ω
  hasDeriv_fJ θ _ e _ ω := by
    have : (fun e' : P3Vec 0 => P.model.fθ (θ, e') ω) = fun _ => P.model.fθ (θ, e) ω :=
      funext fun e' => by rw [Subsingleton.elim e' e]
    rw [this]; exact hasFDerivAt_const _ _
  hasDeriv_dJ θ _ e _ a ω := by
    have : (fun e' : P3Vec 0 => P.model.dθ (θ, e') a ω) = fun _ => P.model.dθ (θ, e) a ω :=
      funext fun e' => by rw [Subsingleton.elim e' e]
    rw [this]; exact hasFDerivAt_const _ _
  bd_fJ _ _ _ _ _ := by simp
  bd_dJ _ _ _ _ _ _ := by simp
  AB θ hθ e _ := P.mem_Θ'_of_Uθ0 hθ e
  agree_f _ _ _ _ := rfl
  agree_d _ _ _ _ := rfl

lemma η0_eq : P.model.η0 = 0 := rfl

end RangeParams

open RangeParams

set_option maxHeartbeats 3200000 in
/-- **`cor:matern`(b), `ν` known, `d = 4`: the local asymptotic minimax bound** for the range model. -/
theorem RangeParams.range_lam_d4 (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    type_of% (P3FoldModelAB.grid_lamMinimax_nuis P.model (by norm_num) hN A P.assBC2 (by norm_num)
      hDm hDd hDd0 hDf hgrid P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde P.hgω P.hgω' hh0 (P.hγd le_rfl)
      (P.hC1 (div_pos hDd0 (pow_pos (by positivity) _))) rfl nobs
      (P.hC2_d4 (div_pos hDd0 (pow_pos (by positivity) _)) hh0) Matrix.PosDef.one (P.assNJHg (by norm_num))
      (fH := fun _ => P.f') (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω ω)
      (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω' ω) (mem_singleton (0 : P3Vec 0))) :=
  P3FoldModelAB.grid_lamMinimax_nuis P.model (by norm_num) hN A P.assBC2 (by norm_num)
      hDm hDd hDd0 hDf hgrid P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde P.hgω P.hgω' hh0 (P.hγd le_rfl)
      (P.hC1 (div_pos hDd0 (pow_pos (by positivity) _))) rfl nobs
      (P.hC2_d4 (div_pos hDd0 (pow_pos (by positivity) _)) hh0) Matrix.PosDef.one (P.assNJHg (by norm_num))
      (fH := fun _ => P.f') (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω ω)
      (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω' ω) (mem_singleton (0 : P3Vec 0))

set_option maxHeartbeats 3200000 in
/-- **`cor:matern`(c), `ν` known, `d ≥ 5`: the local asymptotic minimax bound** for the range model
(`Γ = gram2 d β`, the `(τ, α²)` block of the Gram limit). -/
theorem RangeParams.range_lam_d5 (P : RangeParams d) (hd5 : 5 ≤ d) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    type_of% (P3FoldModelAB.grid_lamMinimax_nuis P.model (by norm_num) hN A P.assBC2 (by omega)
      hDm hDd hDd0 hDf hgrid P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde P.hgω P.hgω' hh0 (P.hγd (by omega))
      (P.hC1 (div_pos hDd0 (pow_pos (by positivity) _))) rfl nobs
      (P.hC2_d5 hd5 hDd0 hh0) (P.gram2_posDef hd5) (P.assNJHg (by omega))
      (fH := fun _ => P.f') (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω ω)
      (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω' ω) (mem_singleton (0 : P3Vec 0))) :=
  P3FoldModelAB.grid_lamMinimax_nuis P.model (by norm_num) hN A P.assBC2 (by omega)
      hDm hDd hDd0 hDf hgrid P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde P.hgω P.hgω' hh0 (P.hγd (by omega))
      (P.hC1 (div_pos hDd0 (pow_pos (by positivity) _))) rfl nobs
      (P.hC2_d5 hd5 hDd0 hh0) (P.gram2_posDef hd5) (P.assNJHg (by omega))
      (fH := fun _ => P.f') (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω ω)
      (fun e he ω => by rw [mem_singleton_iff.1 he]; exact P.hfω' ω) (mem_singleton (0 : P3Vec 0))

end MLEJets.Bridge.MaternRange
