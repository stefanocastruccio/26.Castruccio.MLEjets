import MLEJets.Bridge.P3JointMleH
import MLEJets.Bridge.P3FoldModelABH

/-!
# `thm:jointmle` with the paper's assumptions: Assumptions A–B only for `η ∈ H`

`supp/part3.tex`, `ass:J`, `ass:H`: Assumptions A–B (and (B2), the `C²`-in-`ϑ` clause, evenness) are required for
`(ϑ,η) ∈ Θ' × H` only (`P3FoldModelABH`, `AssBC2H`, `P3AssB2OnH`, `EvenH`; `Θ'` open convex in the jet
coordinates), and on `Θ' × H'` only `ass:H`(i) (`P3AssHi`: `f > 0`, `C²` in `(ϑ,η)`, `∂_{ϑ_a}f = d_af`, the
`η`-derivative bounds `‖∂_ηf‖ ≤ C_Nw_{γ'}f`, `‖∂_η∂_af‖ ≤ C_Nw_{γ'}w_af`).

* `P3AssHi`, `P3AssHi.toG` (`P3AssNJHg` for `M.toAB` with `g = f`);
* **`P3FoldModelABH.P3_thm_jointmle_paper_H`**: all of `thm:jointmle` (a), (b), as `P3_thm_jointmle_paper`, for
  the model of `P3FoldModelABH` read through `toAB` (which coincides with `f` on `Θ' × H`; every object in the
  statement reads the model at `η ∈ H`: the likelihood at `(ϑ₀ + Δₙu, η)`, `η ∈ H₁ ⊆ H`, `Lₙ(0,η)`, `L(η)` for
  `η ∈ H`, and `J`, `Δ`, `Γ`, Assumption D at `η₀`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv)
open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Skeleton.LK
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator ENNReal InnerProductSpace
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

open P3FoldModelAB (InBox)

/-- **Assumption (H)(i) (`ass:H`(i), `ass:J`) on `U × H'`** for the paper's `f`: `H'` open convex, `H ⊆ H'`
compact, `U` (the paper's `Θ'`) convex, `γ' > d/2`; `f > 0`, `C²` in `(ϑ,η)`, `d_af = ∂_{ϑ_a}f`, `η`-derivatives
`dηfJ`, `dηdJ` of `f`, `d_af` with `‖∂_ηf‖ ≤ C_Nw_{γ'}f`, `‖∂_η∂_af‖ ≤ C_Nw_{γ'}w_af`. No Assumption A–B
condition outside `U × H`. -/
structure P3AssHi (M : P3FoldModelABH q r d) (H' : Set (P3Vec r)) (γ' CN : ℝ)
    (dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen H'
  convex : Convex ℝ H'
  γ'_gt : (d : ℝ) < 2 * γ'
  CN_nonneg : 0 ≤ CN
  U_convex : Convex ℝ M.U
  H_compact : IsCompact M.H
  H_sub : M.H ⊆ H'
  pos : ∀ θ ∈ M.U, ∀ e ∈ H', ∀ ω, 0 < M.fθ (θ, e) ω
  C2 : ∀ ω, ContDiffOn ℝ 2 (fun p : P3Vec q × P3Vec r => M.fθ p ω) (M.U ×ˢ H')
  hasDeriv_a : ∀ θ ∈ M.U, ∀ e ∈ H', ∀ a ω, HasDerivAt
    (fun τ : ℝ => M.fθ ((θ, e) + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ω) (M.dθ (θ, e) a ω) 0
  hasDeriv_fJ : ∀ θ ∈ M.U, ∀ e ∈ H', ∀ ω, HasFDerivAt (fun e' => M.fθ (θ, e') ω) (dηfJ (θ, e) ω) e
  hasDeriv_dJ : ∀ θ ∈ M.U, ∀ e ∈ H', ∀ a ω, HasFDerivAt (fun e' => M.dθ (θ, e') a ω) (dηdJ (θ, e) a ω) e
  bd_fJ : ∀ θ ∈ M.U, ∀ e ∈ H', ∀ ω, ‖dηfJ (θ, e) ω‖ ≤
    CN * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * M.fθ (θ, e) ω
  bd_dJ : ∀ θ ∈ M.U, ∀ e ∈ H', ∀ a ω, ‖dηdJ (θ, e) a ω‖ ≤
    CN * ((1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ (θ, e) ω

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `ass:H`(i) for `f` gives `P3AssNJHg` for the model `toAB` with `g = f`. -/
theorem P3AssHi.toG (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    P3AssNJHg M.toAB M.U M.H H' γ' CN M.fθ M.dθ dηfJ dηdJ where
  isOpen := hJ.isOpen
  convex := hJ.convex
  γ'_gt := hJ.γ'_gt
  CN_nonneg := hJ.CN_nonneg
  U_open := M.U_open
  U_convex := hJ.U_convex
  ϑ0_mem := M.ϑ0_mem
  H_compact := hJ.H_compact
  H_sub := hJ.H_sub
  η0_memH := M.η0_mem
  pos := hJ.pos
  C2 := hJ.C2
  hasDeriv_a := hJ.hasDeriv_a
  hasDeriv_fJ := hJ.hasDeriv_fJ
  hasDeriv_dJ := hJ.hasDeriv_dJ
  bd_fJ := hJ.bd_fJ
  bd_dJ := hJ.bd_dJ
  AB θ hθ _ _ := hθ
  agree_f θ _ e he := (M.toAB_fθ (p := (θ, e)) he).symm
  agree_d θ _ e he := (M.toAB_dθ (p := (θ, e)) he).symm

/-- **`thm:jointmle` (paper statement, paper's assumptions)**: Assumptions A–B (with (B2), the `C²`-in-`ϑ` clause
and evenness) on `Θ' × H` only, Assumption (H)(i) on `Θ' × H'` (`P3AssHi`), `Θ'` open convex in the jet coordinates,
`Θ` a box with `ϑ₀` interior, `Θ ⊆ Θ'`, Assumptions C, D at `η₀`, the grid design on `D` (`D` bounded,
`D ⊆ closure(int D)`, `|∂D| = 0`, `|D| > 0`), `H` convex with nonempty interior, `H₁ ⊆ H` closed nonempty. Conclusion
as `P3_thm_jointmle_paper`. -/
theorem P3_thm_jointmle_paper_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior M.H).Nonempty) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∃ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc ∧ FieldRegular Lc M.H ∧
    -- `M = {η ∈ H₁ : L(η) = sup_{H₁} L}` is nonempty and compact for every realization
    (∀ ω, {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}.Nonempty ∧
      IsCompact {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) ∧
    ∀ (uh : ℕ → PF.Ω → P3Vec q) (eh : ℕ → PF.Ω → P3Vec r), PF.IsMax PF.L (M'.boxU lo hi) H1 uh eh →
      -- (a): expansion and asymptotic normality
      PF.Expand uh PF.η0 ∧ ((∀ n, AEMeasurable (uh n) (PF.QM PF.η0)) →
        TendstoInDistribution uh atTop id (fun _ => PF.QM PF.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- (a): independence from the field on `D`, in the sense of `thm:lk-field`(ii)
      (∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : PF.Ω → ℝ),
        p3FieldMeas PF (fun ω => ω) Dd V → (∃ B, ∀ ω, |V ω| ≤ B) →
        Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (PF.Z n PF.η0 ω)) * V ω ∂(PF.QM PF.η0)) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (PF.Γn n PF.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(PF.QM PF.η0)) atTop (𝓝 0)) ∧
      -- (b): `sup_H |Lₙ - L| → 0` in probability
      (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ M.H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      -- (b): `L(η̂) ≥ sup_{H₁} L - o_P(1)`
      (∀ δ > 0, Tendsto (fun n => PF.QM PF.η0
        {ω | Lc (eh n ω) ω + δ ≤ sSup ((fun η => Lc η ω) '' H1)}) atTop (𝓝 0)) ∧
      -- (b): `dist(η̂, M) → 0` in probability
      TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 ∧
      -- (b): an almost surely unique maximiser `η̂_∞` gives `η̂ → η̂_∞` in probability
      (∀ einf : PF.Ω → P3Vec r, (∀ᵐ ω ∂(PF.QM PF.η0), {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω} = {einf ω}) →
        TendstoInMeasure (PF.QM PF.η0) eh atTop einf) := by
  have hAssD' : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2 := by
    obtain ⟨c, C, hc, hev⟩ := hAssD
    refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
    rw [M.toAB_fθ (p := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0) M.η0_mem,
      M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem]
    exact hn u hu
  exact P3FoldModelAB.P3_thm_jointmle_paper_G (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG hHv hH1 hH1c hH1n hDint hHi

end P3FoldModelABH

end MLEJets.Bridge
