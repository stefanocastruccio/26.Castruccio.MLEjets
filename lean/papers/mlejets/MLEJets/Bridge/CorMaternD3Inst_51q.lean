import MLEJets.Bridge.CorMaternD3Hyps_51q
import MLEJets.Bridge.GridThmGridPaperFinal_51m
import MLEJets.Bridge.GridCompanion5bMaternEv

/-!
# `cor:matern`(a), `d ≤ 3`, unknown `ν`: the paper-level thm:grid clauses for Matérn

Instances of the reviewed paper-level theorems of `thm_grid_paper_final_51m` for the Matérn jet
`log f = τ - β log(a + |ω|²)` (`nL`; `τ = log(C_νσ²α^{2ν})`, `β = ν + d/2`, `a = α²` the nuisance), `1 ≤ d ≤ 3`,
on the paper box `Θ' = nBox τl τu βl βu` (`d < 2βl`, `τl < τ₀ < τu`, `βl < β₀ < βu`), nuisance set
`H = B̄(c,ρ)` (`0 < ρ < ρ' < c₀`: any compact interval of squared ranges in `(0,∞)`), truth `(τ₀, β₀, a₀)`,
`a₀ ∈ H`, the grid `D ∩ hℤ^d`. Every hypothesis of the general theorem that is a property of `f` is discharged:

* Assumption H uniform (`nassHSU_box`), AssH2 (`nassH2S_box`), `ass:K`(i) at every `a ∈ H` (`ncentAssKi_H`),
  `ass:globalbeta`'s gradient clause (`nGlobalBetaGrad_box`), G at `a₀` (`nhG_seq`, `nhG2`, `Γ = gram2 d β₀`,
  `gram2_posDef`), `ass:K`(ii) (`ncentBandK_box`) and (iii) (`ncentKiii_box`) at `a₀` on the box `Θb`,
  `H` convex with nonempty interior (`nH_interior`), and the free constant `δ = cmEps/4`.

Results (each is the general theorem's conclusion, `type_of%`, for the Matérn data):

* **`matern_d3_onestep_U_51q`**: one step from any `O_P(1)` pilot, nuisance at any `a* ∈ H`, `Î` the exact or the
  Whittle information, norming `Δ_h(a₀)`: efficient expansion and `⇒ N(0, gram2⁻¹)` under every `a ∈ H`;
* **`matern_d3_coverage_U_51q`**: standard errors from the information at `(Tₙ, a*)`: nominal coverage;
* **`matern_d3_joint_ml_51q`**, **`_reml_51q`**, **`_prof_51q`**: ML / REML / profile ML maximised jointly over
  `Θb × H₁` (any closed nonempty `H₁ ⊆ H`, e.g. `H₁ = H` or `{a*}`): efficient;
* **`matern_d3_joint_ml_coverage_51q`**, `_reml_coverage_51q`, `_prof_coverage_51q`: coverage at the joint estimates;
* **`matern_d3_eta_field_51q`**: the fitted range tends to a random limit; **`matern_d3_companion5b_U_51q`**: one
  step from the spectral moment (Thm 5(b)) pilot.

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

lemma cmEps_nX0_pos {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) : 0 < cmEps d (nX0 τ₀ β₀) := by
  simp only [cmEps, nX0]; linarith

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, one-step** (`grid_paper_F_unknown_onestep_U_whittle_51m` for Matérn): from any `O_P(1)` stage-statistic pilot, nuisance held at any `a* ∈ H`, `Î` exact or Whittle, norming `Δ_h(a₀)`: `T = Γₙ⁻¹Zₙ(a) + o_P(1)` and `T ⇒ N(0, gram2⁻¹)` under every `a ∈ H`. -/
theorem matern_d3_onestep_U_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).η0_mem) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_onestep_U_whittle_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A) :=
  grid_paper_F_unknown_onestep_U_whittle_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, standard errors** (`grid_paper_F_unknown_coverage_U_51m` for Matérn, `a* = a₀`'s norming): nominal coverage from the information at `(Tₙ, a*)`, every `a* ∈ H`. -/
theorem matern_d3_coverage_U_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_coverage_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A) :=
  grid_paper_F_unknown_coverage_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, ML with the range maximised** (`centNuis_jointbeta_box_paper_F_51l` for Matérn): every maximiser over `Θb × H₁` is efficient. -/
theorem matern_d3_joint_ml_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    type_of% (centNuis_jointbeta_box_paper_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)) :=
  centNuis_jointbeta_box_paper_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, REML with the range maximised** (`centNuis_jointbeta_reml_box_paper_F_51l` for Matérn). -/
theorem matern_d3_joint_reml_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    type_of% (centNuis_jointbeta_reml_box_paper_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)) :=
  centNuis_jointbeta_reml_box_paper_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, profile ML with the range maximised** (`centNuis_jointbeta_prof_box_paper_F_51l` for Matérn). -/
theorem matern_d3_joint_prof_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    type_of% (centNuis_jointbeta_prof_box_paper_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)) :=
  centNuis_jointbeta_prof_box_paper_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, coverage at the joint ML estimates** (`centNuis_jointbeta_box_paper_coverage_F_51l` for Matérn). -/
theorem matern_d3_joint_ml_coverage_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    type_of% (centNuis_jointbeta_box_paper_coverage_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)) :=
  centNuis_jointbeta_box_paper_coverage_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, coverage at the joint REML estimates** (`centNuis_jointbeta_reml_box_paper_coverage_F_51l` for Matérn). -/
theorem matern_d3_joint_reml_coverage_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    type_of% (centNuis_jointbeta_reml_box_paper_coverage_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)) :=
  centNuis_jointbeta_reml_box_paper_coverage_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, coverage at the joint profile-ML estimates** (`centNuis_jointbeta_prof_box_paper_coverage_F_51l` for Matérn). -/
theorem matern_d3_joint_prof_coverage_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    type_of% (centNuis_jointbeta_prof_box_paper_coverage_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)) :=
  centNuis_jointbeta_prof_box_paper_coverage_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`, the fitted range** (`centNuis_jointbeta_eta_field_F_51l` for Matérn): with the range maximised jointly, the profile in the range converges uniformly on `H` to a continuous random field `L_c` of the realisation (a version of the field on `D`), the fitted range `â_n` converges in probability to the set of maximisers of `L_c` over `H₁` (to its maximiser when it is a.s. unique): a random limit, not the true range. -/
theorem matern_d3_eta_field_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) (hDint : Dd ⊆ closure (interior Dd)) :
    type_of% (centNuis_jointbeta_eta_field_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2) hDint) :=
  centNuis_jointbeta_eta_field_F_51l (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nassH2S_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) (ρ' := ρ') hc) (convex_closedBall c ρ) (nH_interior hρ0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi)
      hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nGlobalBetaGrad_box (τl := τl) (τu := τu) (βl := βl) (βu := βu) hρ hc) (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) hΘbc hΘbv hΘbU hΘbn
      (ncentBandK_box hd (pos_of_mem_H hρ hc hη0) hβl hβlo hβhi hh htend hΘbU) (ncentKiii_box hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘbU) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); positivity : (0 : ℝ) < cmEps d (nX0 τ₀ β₀) / 4) (by have := cmEps_nX0_pos (d := d) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀); linarith : cmEps d (nX0 τ₀ β₀) / 4 < cmEps d (nX0 τ₀ β₀) / 2) hDint

open MLEJets.Bridge.MaternC5b GaussianLean.MaternKernel

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), unknown `ν`: one scoring step from the spectral moment estimator** (companion Theorem 5(b) pilot
with fallback, `grid_paper_F_unknown_companion5b_U_51m` for Matérn, norming `Δ_h(a₀)`): with the paper's
conditions on `D` only, there is a taper `χ` (compact support in `int D`, the companion's taper condition) such that
the one-step estimator from the companion pilot, with any admissible `Î` (in particular the Whittle information) or
the exact information, is efficient under every `a ∈ H`. The companion's conditions on the Matérn basis
(`RegC2`, `GridModelPaperEv`, `AssD`) and the delta-method link `LinkOK5b` are discharged. -/
theorem matern_d3_companion5b_U_51q (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd)) (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {hi : ℝ} (hhi : β₀ < hi) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2))) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ) (hLc : 0 < Lc) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
      (hχD : tsupport χ ⊆ interior Dd) (x₀ : Freq d) (hx₀ : χ x₀ ≠ 0),
      type_of% (grid_paper_F_unknown_companion5b_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := β₀) ⟨by linarith, hhi⟩ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩)) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  exact ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀,
    grid_paper_F_unknown_companion5b_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := β₀) ⟨by linarith, hhi⟩ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩)⟩

end MLEJets.Bridge.MaternNuisD3
