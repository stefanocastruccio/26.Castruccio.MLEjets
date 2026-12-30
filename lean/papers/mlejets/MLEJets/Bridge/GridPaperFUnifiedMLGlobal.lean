import MLEJets.Bridge.GridPaperFUnifiedML
import MLEJets.Bridge.GridChiEventually

/-!
# Main-text `thm:grid`, ML clause for a general `AssHSU` family, from the paper's grid global condition

Main-text `thm:grid`: "Theorems `thm:efficiency` and `thm:main1` apply". On grids, maximum likelihood with known
smoothness is proved under `ass:global` (supp `sec:gridglobal`; supp `sec:outline-thm3`: "Maximum likelihood on grids
… needs a global condition: Assumption `ass:global` (the grid form of Assumption `ass:ident`)"), which reads:

> The smoothness is known, and the parameter set is `Θ × H`, with `Θ` a compact box containing `ϑ₀` in its interior
> and `H` a compact convex set with nonempty interior (or a single point). Assumptions `ass:ellip` and
> `ass:scorebounds` hold uniformly on a neighbourhood of `Θ × H`, including the bounds on gradients in `ω` and
> `|∇_ω log f| ≤ C w₁` at every point of it, and `∫_{C_h}(f_{ϑ,η₀,h}/f_{ϑ₀,η₀,h} - 1)² ≥ c|Δ_h⁻¹(ϑ - ϑ₀)|² - C`
> for `ϑ ∈ Θ`.

* `GridGradGlobal`: the `ω`-gradient clause of `ass:global` for the known-smoothness slice: at every `x ∈ U` with
  `β = β₀` and every `η ∈ H`, `ω ↦ log f` and `ω ↦ ∂_{θ_j} log f` are differentiable, with
  `|∇_ω log f| ≤ C w₁`, `|∇_ω ∂_{θ_j} log f| ≤ C w_{γ_j} w₁` (the gradient clause of `ass:scorebounds`, at every
  point instead of at `ϑ₀`; `AssHSU.grad_unif` is the case `x = x₀`).
* **`AssHSU.slice_B2OnH`**: (B2) of the slice on `U_s × H` (`P3AssB2OnH`) from `GridGradGlobal` (with the
  `τ`-derivative `≡ 1` (`logScale`) and the uniform first-derivative bound `slice_pd_bound`).
* **`grid_paper_F_unified_ML_global`**: `grid_paper_F_unified_ML` with (B2) derived. What is left of the ML clause
  is `ass:global` itself: the gradient clause (`GridGradGlobal`), the box `Θ = [lo, hi] ⊆ U_s` around `ϑ₀`, the
  identifiability inequality (`hAssD`, verbatim in the local coordinate `u = Δ_h⁻¹(ϑ - ϑ₀)`), and `H` convex with
  nonempty interior (the paper also asks `H` compact; not needed).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wE" => MLEJets.Partials19b.wEnv

/-- **The `ω`-gradient clause of `ass:global`** for the known-smoothness slice `β = β₀`: one constant `C` such that
at every `x ∈ U` with `β = β₀` and every `η ∈ H`, `log f = L_η(x, ·)` and the `θ`-scores `∂_{θ_j}L_η(x, ·)` are
differentiable in `ω`, with gradients smaller than their `ass:scorebounds` envelopes by the factor `w₁`. -/
def GridGradGlobal (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (γ : Fin p → ℝ)
    (H : Set (P3Vec r)) : Prop :=
  ∃ C : ℝ, ∀ e ∈ H, ∀ x ∈ U, x.2.2 = x₀.2.2 →
    Differentiable ℝ (L e x) ∧ (∀ j, Differentiable ℝ (pd (L e) x (eTh j))) ∧
    ∀ ω, gradNorm (L e x) ω ≤ C * wE 1 ω ∧ ∀ j, gradNorm (pd (L e) x (eTh j)) ω ≤ C * (wE (γ j) ω * wE 1 ω)

/-- `|∇_ω(c + F)| = |∇_ωF|`. -/
lemma gradNorm_const_add (c : ℝ) (F : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    gradNorm (fun ω => c + F ω) ω = gradNorm F ω := by
  unfold gradNorm pdw
  simp only [deriv_const_add]

/-- **With no higher-order jet coordinate (`p = 0`) the gradient clause of `ass:global` is part of `AssHSU`**:
on the slice `β = β₀` the only coordinate is `τ`, and `log f_{(τ,β₀),η} = (τ - τ₀) + log f_{(τ₀,β₀),η}` (log-scale
structure), so the gradient bound at `ϑ₀` (`AssHSU.grad_unif`) holds at every point. -/
theorem AssHSU.gridGradGlobal_p0 {L : P3Vec r → Jet 0 → (Fin d → ℝ) → ℝ} {x₀ : Jet 0} {U : Set (Jet 0)}
    {γ : Fin 0 → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet 0 → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet 0 → Jet 0 → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) : GridGradGlobal L x₀ U γ H := by
  obtain ⟨C, hC⟩ := hH.grad_unif
  refine ⟨C, fun e he x hx hβ => ?_⟩
  have h2 : x.2 = x₀.2 := Prod.ext (funext fun i => Fin.elim0 i) hβ
  have hLx : L e x = fun ω => (x.1 - x₀.1) + L e x₀ ω := by
    funext ω
    rw [hH.logScale e he x ω, hH.logScale e he x₀ ω, h2]; ring
  refine ⟨?_, fun j => Fin.elim0 j, fun ω => ⟨?_, fun j => Fin.elim0 j⟩⟩
  · rw [hLx]
    exact ((hH.F e he).regular.1.differentiable one_ne_zero).const_add _
  · rw [hLx, gradNorm_const_add]
    exact (hC e he ω).1

section global

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **(B2) of the slice on `U_s × H`** from the gradient clause of `ass:global`. -/
theorem AssHSU.slice_B2OnH (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) (hgr : GridGradGlobal L x₀ U γ H) :
    ∃ (f' : P3Vec (p + 1) × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
      (d' : P3Vec (p + 1) × P3Vec r → Fin (p + 1) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (Aω : ℝ),
      (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).P3AssB2OnH f' d' Aω := by
  obtain ⟨C, hC⟩ := hgr
  obtain ⟨K1, hK1, hpd⟩ := hH.slice_pd_bound
  set B := √d * |C|
  have hB : 0 ≤ B := by positivity
  set β₀ := x₀.2.2
  -- the jet point of a slice parameter
  have hxU : ∀ z ∈ sliceU U x₀ ×ˢ H, slJet β₀ z.1 ∈ U := fun z hz => hz.1.1
  have w1 : ∀ ω : Fin d → ℝ, wE 1 ω = (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ := fun ω => by
    rw [← wE_toLp, Real.rpow_neg_one]
  -- derivative bounds for `L` and for the slice scores at every slice point
  have hLb : ∀ z ∈ sliceU U x₀ ×ˢ H, ∀ ω, ‖fderiv ℝ (L z.2 (slJet β₀ z.1)) ω‖ ≤ B * wE 1 ω := fun z hz ω => by
    obtain ⟨hd1, -, hg⟩ := hC z.2 hz.2 _ (hxU z hz) rfl
    have hw := Partials19b.wEnv_nonneg 1 ω
    calc _ ≤ √d * gradNorm (L z.2 (slJet β₀ z.1)) ω := norm_fderiv_le_sqrt_mul_gradNorm (hd1 ω)
      _ ≤ √d * (|C| * wE 1 ω) := mul_le_mul_of_nonneg_left
          (((hg ω).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hpdD : ∀ z ∈ sliceU U x₀ ×ˢ H, ∀ a, Differentiable ℝ (pd (L z.2) (slJet β₀ z.1) (slDir a)) ∧
      ∀ ω, ‖fderiv ℝ (pd (L z.2) (slJet β₀ z.1) (slDir a)) ω‖ ≤ B * (wE (slγ γ a) ω * wE 1 ω) := by
    intro z hz a
    obtain ⟨-, hd2, hg⟩ := hC z.2 hz.2 _ (hxU z hz) rfl
    refine Fin.cases ?_ (fun j => ?_) a
    · have e1 : pd (L z.2) (slJet β₀ z.1) (slDir 0) = fun _ => (1 : ℝ) := by
        funext ω; exact pd_tau_of_logScale (hH.logScale z.2 hz.2) _ ω
      rw [e1]
      refine ⟨differentiable_const _, fun ω => ?_⟩
      simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg hB (mul_nonneg (Partials19b.wEnv_nonneg _ _) (Partials19b.wEnv_nonneg _ _))
    · rw [show slDir (Fin.succ j) = (eTh j : Jet p) from rfl, show slγ γ (Fin.succ j) = γ j from rfl]
      refine ⟨hd2 j, fun ω => ?_⟩
      have hw := mul_nonneg (Partials19b.wEnv_nonneg (γ j) ω) (Partials19b.wEnv_nonneg 1 ω)
      calc _ ≤ √d * gradNorm (pd (L z.2) (slJet β₀ z.1) (eTh j)) ω := norm_fderiv_le_sqrt_mul_gradNorm (hd2 j ω)
        _ ≤ √d * (|C| * (wE (γ j) ω * wE 1 ω)) := mul_le_mul_of_nonneg_left
            (((hg ω).2 j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw)) (Real.sqrt_nonneg _)
        _ = _ := by ring
  refine ⟨fun z ω => Real.exp (L z.2 (slJet β₀ z.1) ω) • fderiv ℝ (L z.2 (slJet β₀ z.1)) ω,
    fun z a ω => Real.exp (L z.2 (slJet β₀ z.1) ω) • (pd (L z.2) (slJet β₀ z.1) (slDir a) ω •
      fderiv ℝ (L z.2 (slJet β₀ z.1)) ω + fderiv ℝ (pd (L z.2) (slJet β₀ z.1) (slDir a)) ω),
    (K1 + 1) * B, ⟨by positivity, fun z hz ω => ?_, fun z hz ω => ?_, fun z hz a ω => ?_, fun z hz a ω => ?_⟩⟩
  · show HasFDerivAt (fun ω => Real.exp (L z.2 (slJet β₀ z.1) ω)) _ ω
    exact (((hC z.2 hz.2 _ (hxU z hz) rfl).1 ω).hasFDerivAt).exp
  · show _ ≤ (K1 + 1) * B * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * Real.exp (L z.2 (slJet β₀ z.1) ω)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← w1]
    have hw := Partials19b.wEnv_nonneg 1 ω
    have := hLb z hz ω
    have : B * wE 1 ω ≤ (K1 + 1) * B * wE 1 ω := mul_le_mul_of_nonneg_right (by nlinarith) hw
    nlinarith [Real.exp_pos (L z.2 (slJet β₀ z.1) ω), norm_nonneg (fderiv ℝ (L z.2 (slJet β₀ z.1)) ω)]
  · show HasFDerivAt (fun ω => Real.exp (L z.2 (slJet β₀ z.1) ω) * pd (L z.2) (slJet β₀ z.1) (slDir a) ω) _ ω
    have h1 := (((hC z.2 hz.2 _ (hxU z hz) rfl).1 ω).hasFDerivAt).exp
    have h2 := ((hpdD z hz a).1 ω).hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  · show _ ≤ (K1 + 1) * B * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-slγ γ a) * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ *
      Real.exp (L z.2 (slJet β₀ z.1) ω)
    rw [← w1, wE_toLp, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hwa := Partials19b.wEnv_nonneg (slγ γ a) ω
    have hw1 := Partials19b.wEnv_nonneg 1 ω
    have hp := hpd z.2 hz.2 _ (hxU z hz) a ω
    have hL := hLb z hz ω
    have hD := (hpdD z hz a).2 ω
    have hsum : ‖pd (L z.2) (slJet β₀ z.1) (slDir a) ω • fderiv ℝ (L z.2 (slJet β₀ z.1)) ω +
        fderiv ℝ (pd (L z.2) (slJet β₀ z.1) (slDir a)) ω‖ ≤ (K1 + 1) * B * wE (slγ γ a) ω * wE 1 ω := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have : |pd (L z.2) (slJet β₀ z.1) (slDir a) ω| * ‖fderiv ℝ (L z.2 (slJet β₀ z.1)) ω‖ ≤
          (K1 * wE (slγ γ a) ω) * (B * wE 1 ω) := mul_le_mul hp hL (norm_nonneg _) (by positivity)
      nlinarith
    calc Real.exp (L z.2 (slJet β₀ z.1) ω) * ‖_‖ ≤
        Real.exp (L z.2 (slJet β₀ z.1) ω) * ((K1 + 1) * B * wE (slγ γ a) ω * wE 1 ω) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by ring

/-- **Main-text `thm:grid` for one family with the ML clause under the paper's `ass:global`**: the conclusion of
`grid_paper_F_unified_ML` (known smoothness: (a), minimax, (b), ML with the nuisance fixed at any `η* ∈ H` and
jointly over `U_s × H`; unknown smoothness: (a), minimax, (b)), with (B2) on `U_s × H` derived from the gradient
clause of `ass:global` (`AssHSU.slice_B2OnH`). Kept: exactly `ass:global` (gradient clause `hgr`, the box `[lo, hi]`
around `ϑ₀` inside `U_s`, the identifiability inequality `hAssD`, `H` convex with nonempty interior), besides the
data of `grid_paper_F_unified''`. -/
theorem grid_paper_F_unified_ML_global (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N) (nobs : ℕ → ℝ)
    -- `ass:global`: the `ω`-gradient clause, the box `Θ`, the identifiability inequality, `H` convex with interior
    (hgr : GridGradGlobal L x₀ U γ H)
    {lo hi : Fin (p + 1) → ℝ} (hlo : ∀ b, lo b < (slOf x₀).ofLp b) (hhi : ∀ b, (slOf x₀).ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ sliceU U x₀)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec (p + 1),
      P3FoldModelAB.InBox lo hi (((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1
        hm).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E),
        (foldE (h n) (sliceF L x₀.2.2 (((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh
          hh1 hm).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u η0)) ω /
          foldE (h n) (sliceF L x₀.2.2 (slOf x₀, η0)) ω - 1) ^ 2)
    (hHv : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ (f' : P3Vec (p + 1) × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
      (d' : P3Vec (p + 1) × P3Vec r → Fin (p + 1) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (Aω : ℝ)
      (hB2 : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).P3AssB2OnH f' d' Aω),
      type_of% (grid_paper_F_unified_ML hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG
        hG2 hΓ A As nobs hB2 hlo hhi hΘ hAssD hHv hHi) := by
  obtain ⟨f', d', Aω, hB2⟩ := hH.slice_B2OnH hU hUc hx₀ N h m hh hh1 hm hgr
  exact ⟨f', d', Aω, hB2, grid_paper_F_unified_ML hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG hG2 hΓ A As nobs hB2 hlo hhi hΘ hAssD hHv hHi⟩

end global

end MLEJets.Bridge
