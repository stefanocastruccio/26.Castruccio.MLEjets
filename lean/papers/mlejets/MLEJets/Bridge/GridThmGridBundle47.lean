import MLEJets.Bridge.GridChiEventually
import MLEJets.Bridge.GridPaperFML
import MLEJets.Bridge.GridCompanion5bMaternEv
import MLEJets.Bridge.GridMaternClause4Nuis
import MLEJets.GridTaper.Companion5bThm5bHB

/-!
# Main-text `thm:grid`: the known-`ν` companion pilot, the Matérn ML box, and a bundled general statement

* **`P3FoldModelABH.grid_paper_F_known_compPilot_ev`**: known `ν`, general `P3FoldModelABH` (no `AssHSU`): clause (b)
  of `grid_paper_F_known` with the pilot the companion spectral moment estimator (`compPilotJ`, companion model
  `GridModelPaperEv`, link `LinkOK`), its `O_P(1)` property from `compPilotJ_OP_ev`.
* **`MaternGrid.MaternParams.withBox`**, **`MaternGrid.MaternParams.matern_known_ML_anyBox`**: the known-`ν` Matérn
  grid model with any compact box `[lo, hi] ∋ ϑ₀` for the ML (the parameter set `U = (lo - 1, hi + 1)` is chosen
  from the box); all clauses of `grid_paper_F_known_ML` ((a), minimax, (b), ML at a fixed range, joint ML).
* **`grid_paper_F_unknown_companion5b_ev_HB`**: `grid_paper_F_unknown_companion5b_ev` with companion Theorem 5(b')
  obtained from the measurability hypothesis HB (`thm5b'_of_HB`).
* **`thm_grid_general_bundle`**: the general-family statement of `thm:grid` as one conjunction of the pieces.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats Microergodic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section knownPilot

variable {q r d J : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

/-- **`thm:grid`(b), known `ν`, general `P3FoldModelABH`, with the companion pilot**: the hypotheses of
`grid_paper_F_known`, plus the companion's conditions on the grid (`GridModelPaperEv`: the taper `χ` meets the grid
for all large `N`) and the link `g` from the companion coordinates to `ϑ` (`LinkOK`). Then for every `η* ∈ H`, the
one-step estimator at `η*` from the companion pilot `Δ⁻¹(g(μ̂) - ϑ₀)` with the exact or the Whittle information is
efficient under every `η ∈ H`. -/
theorem grid_paper_F_known_compPilot_ev (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    -- the companion's conditions on the same grid, and the link
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaperEv (M.compDesignJ Lc K₀ cc χ b) M.fC μ e β γc γR)
    {g : (Fin (J + 1) → ℝ) → P3Vec q}
    (hg : M.LinkOK ((volume (closure Dd)).toReal / (2 * π) ^ d) μ γc g) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ ηs ∈ M.H, ∀ (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      (Ihat = (fun n ω => P.Info n (M.compPilotJ Lc K₀ cc χ b cD g n ω) ηs) ∨
        Ihat = (fun n ω => M'.JwU cD n (M.compPilotJ Lc K₀ cc χ b cD g n ω) ηs)) →
      P.IsOneStep ηs M'.calUΘ (M.compPilotJ Lc K₀ cc χ b cD g) Ihat T →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD M' P ηs hηs Ihat T hI hT
  exact (grid_paper_F_known M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
    hnoise nobs hC2 hΓ hJ hfH hfH').2.2 ηs hηs (M.compPilotJ Lc K₀ cc χ b cD g) Ihat T
    (compPilotJ_OP_ev hfe Mc cD hg _) (P3FoldModelABH.compPilotJ_stage _ _ _) hI hT

end P3FoldModelABH

end knownPilot

/-! ## The known-`ν` Matérn grid model with any ML box -/

namespace MaternGrid

namespace MaternParams

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The Matérn parameters with the jet parameter set chosen from an ML box**: `U = (lo - 1, hi + 1)`, every other
field of `P` kept. Needs only `lo ≤ ϑ₀ ≤ hi`. -/
noncomputable def withBox (P : MaternParams d) (lo hi : Fin 1 → ℝ) (hlo : lo 0 ≤ P.ϑ0.ofLp 0)
    (hhi : P.ϑ0.ofLp 0 ≤ hi 0) : MaternParams d :=
  { P with L := lo 0 - 1, R := hi 0 + 1, L_lt := by linarith, lt_R := by linarith }

/-- **`thm:grid`, known `ν`, Matérn (`1 ≤ d ≤ 3`), any compact ML box** (`grid_paper_F_known_ML` on
`P.withBox lo hi`): for every box `[lo, hi]` with `ϑ₀` in its interior, (a) the information clause, the minimax
bound at every range in `H`, (b) the one-step estimator, ML with the range fixed at any `α* ∈ H` and ML jointly
over `[lo, hi] × H`: efficient expansion and `⇒ N(0,1)`. Kept: the design (`D`, the grid, `h → 0`) and the atoms;
no restriction on the size of the box. -/
theorem matern_known_ML_anyBox (P : MaternParams d) (hd : 1 ≤ d) (hd3 : d ≤ 3)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 1 1 (P.withBox lo hi (hlo 0).le (hhi 0).le).model.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    type_of% (P3FoldModelABH.grid_paper_F_known_ML (M := (P.withBox lo hi (hlo 0).le (hhi 0).le).model)
      one_pos hN A (P.withBox lo hi (hlo 0).le (hhi 0).le).assBC2H hd hDm hDd hDd0 hDf hgrid
      (P.withBox lo hi (hlo 0).le (hhi 0).le).assB2 (P.withBox lo hi (hlo 0).le (hhi 0).le).evenH hlo hhi
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).hΘ (show lo 0 - 1 < lo 0 by linarith)
        (show hi 0 < hi 0 + 1 by linarith)) hh0
      (fun _ => by simp [model]) ((P.withBox lo hi (hlo 0).le (hhi 0).le).hC1 (cD_pos hDd0)) rfl nobs
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).hC2 (cD_pos hDd0)) Matrix.PosDef.one
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).hAssD (cD_pos hDd0))
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).assHi hd3) (convex_closedBall _ _)
      (P.withBox lo hi (hlo 0).le (hhi 0).le).interior_H_nonempty) :=
  P3FoldModelABH.grid_paper_F_known_ML (M := (P.withBox lo hi (hlo 0).le (hhi 0).le).model)
      one_pos hN A (P.withBox lo hi (hlo 0).le (hhi 0).le).assBC2H hd hDm hDd hDd0 hDf hgrid
      (P.withBox lo hi (hlo 0).le (hhi 0).le).assB2 (P.withBox lo hi (hlo 0).le (hhi 0).le).evenH hlo hhi
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).hΘ (show lo 0 - 1 < lo 0 by linarith)
        (show hi 0 < hi 0 + 1 by linarith)) hh0
      (fun _ => by simp [model]) ((P.withBox lo hi (hlo 0).le (hhi 0).le).hC1 (cD_pos hDd0)) rfl nobs
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).hC2 (cD_pos hDd0)) Matrix.PosDef.one
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).hAssD (cD_pos hDd0))
      ((P.withBox lo hi (hlo 0).le (hhi 0).le).assHi hd3) (convex_closedBall _ _)
      (P.withBox lo hi (hlo 0).le (hhi 0).le).interior_H_nonempty

end MaternParams

end MaternGrid

end MLEJets.Bridge

/-! ## Unknown `ν`, companion pilot, Theorem 5(b') from HB -/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats Microergodic MLEJets.Partials19b ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unknownHB

variable {p r d : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:grid`(c)(b), unknown `ν`, general `AssHS`, companion pilot, with HB as the explicit hypothesis**:
`grid_paper_F_unknown_companion5b_ev` with companion Theorem 5(b') for every tail design obtained from the
measurability of `β' ↦ B^h_j(k; β')` (HB, `thm5b'_of_HB`). -/
theorem grid_paper_F_unknown_companion5b_ev_HB (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    -- HB: measurability of the taper-basis coefficients in `β'`, for every tail design
    (HB : ∀ N₀ n j (k : Fin d → ℤ),
      Measurable fun β' => C5b.Bh ((gridDes h N m Lc K₀ cc χ (bβ β)).shift N₀) bβ n β' j k)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (grid_paper_F_unknown_companion5b_ev hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid hηs hG hG2 hΓ A (fun N₀ => C5b.thm5b'_of_HB (HB N₀)) hreg Mc hD hη1 hη2 hg) :=
  grid_paper_F_unknown_companion5b_ev hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid hηs hG hG2 hΓ A (fun N₀ => C5b.thm5b'_of_HB (HB N₀)) hreg Mc hD hη1 hη2 hg

end unknownHB

/-- **Main-text `thm:grid`, general family, bundled.** The pieces, each with its own hypotheses:
1. known `ν`, general `P3FoldModelABH`: (a) information, the minimax bound, (b) one-step from any `O_P(1)` pilot,
   ML at a fixed nuisance `η* ∈ H` and joint ML over `U × H` (`grid_paper_F_known_ML`);
2. known `ν`, (b) with the companion pilot, no `AssHSU` (`grid_paper_F_known_compPilot_ev`);
3. unknown `ν`, general `AssHS` in centred coordinates: (c)(a) information, minimax, (c)(b) one-step from any
   `O_P(1)` pilot (`grid_paper_F_unknown`);
4. unknown `ν`, (c)(b) with the companion pilot, HB the explicit hypothesis (`grid_paper_F_unknown_companion5b_ev_HB`);
5. unknown `ν`, ML at a fixed nuisance `η* ∈ H` (`centNuis_globalmle_transfer`, `centNuis_globalmle_transfer_norm0`);
6. Matérn, known `ν`, any ML box (`MaternParams.matern_known_ML_anyBox`). -/
theorem thm_grid_general_bundle :
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_compPilot_ev) ∧
    (type_of% @grid_paper_F_unknown) ∧
    (type_of% @grid_paper_F_unknown_companion5b_ev_HB) ∧
    (type_of% @centNuis_globalmle_transfer) ∧ (type_of% @centNuis_globalmle_transfer_norm0) ∧
    (type_of% @MaternGrid.MaternParams.matern_known_ML_anyBox) :=
  ⟨@P3FoldModelABH.grid_paper_F_known_ML, @P3FoldModelABH.grid_paper_F_known_compPilot_ev, @grid_paper_F_unknown,
    @grid_paper_F_unknown_companion5b_ev_HB, @centNuis_globalmle_transfer, @centNuis_globalmle_transfer_norm0,
    @MaternGrid.MaternParams.matern_known_ML_anyBox⟩

end MLEJets.Bridge
