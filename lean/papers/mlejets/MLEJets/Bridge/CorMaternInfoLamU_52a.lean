import MLEJets.Bridge.GridUnknownInfoLamU_52a
import MLEJets.Bridge.CorMaternD3Inst_51q
import MLEJets.Bridge.CorMaternD4Unknown_51q

/-!
# `cor:matern`, `ν` unknown: information and minimax bound on the true (unclipped) model

The information/minimax clauses of `cor:matern` with `ν` unknown (`maternNuis_info`, `matern_d4_infoLam_51q`,
`matern_d5_infoLam_51q`) were stated on the clipped model `centNuisCov`; here they are restated on `centNuisCovU`
(the true model, as the one-step clauses `matern_d{3,4,5}_onestep_U_51q`), as instances of
`grid_paper_F_unknown_infoLam_U_52a`, with the same discharged hypotheses as the unclipped one-step instances:

* `MaternNuisD3.matern_d3_infoLam_U_52a` (`d ≤ 3`, range a nuisance in `H`, paper box `nBox`, `Γ = gram2 d β₀`);
* `MaternD4U.matern_d4_infoLam_U_52a` (`d = 4`, `Γ = gamma4 ρ₀`), `MaternD4U.matern_d5_infoLam_U_52a` (`d ≥ 5`,
  `Γ = gramLim d β₀`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, `d ≤ 3`: information and the minimax bound on the true (unclipped) model** (review M1; `grid_paper_F_unknown_infoLam_U_52a` for Matérn on the paper box `nBox`, range a nuisance in `H = closedBall c ρ`, norming `Δ_h(a*)` at any `a* ∈ H`): `Δ_hĨ_h(ϑ₀,a*)Δ_h → gram2`, `Δ_h{I_h(a) - Ĩ_h(ϑ₀,a*)}Δ_h → 0` and `LamMinimaxAt` at every `a ∈ H`. Restates `maternNuis_info` (clipped) on `centNuisCovU`. -/
theorem matern_d3_infoLam_U_52a (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    {ηs : P3Vec 1} (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F ηs hηs) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_infoLam_U_52a (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hηs (nhG_seq hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A) :=
  grid_paper_F_unknown_infoLam_U_52a (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hηs (nhG_seq hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: information (`Γ = gamma4 ρ₀`) and the minimax bound on the true (unclipped) model** (review M1; restates the first two conjuncts of `matern_d4_infoLam_51q` on `centNuisCovU`). -/
theorem matern_d4_infoLam_U_52a {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀) (hβl : ((4 : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_infoLam_U_52a (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A) :=
  grid_paper_F_unknown_infoLam_U_52a (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: information (`Γ = gramLim d β₀`) and the minimax bound on the true (unclipped) model** (review M1; restates the first two conjuncts of `matern_d5_infoLam_51q` on `centNuisCovU`). -/
theorem matern_d5_infoLam_U_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀) (hβl : ((d : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := d) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ).F 0 (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_infoLam_U_52a (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A) :=
  grid_paper_F_unknown_infoLam_U_52a (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A

end MLEJets.Bridge.MaternD4U
