import MLEJets.Bridge.CorMaternD3B0_52n
import MLEJets.Bridge.CorMaternC5bD4Inst_52k

/-!
# `cor:matern`, one step from the spectral moment estimator for **every** admissible taper

Review defect N1 of `cor_matern_paper_52n`: in `matern_d3_companion5b_U_52n`, `matern_d4_companion5b_U_52k` and
`grid_paper_F_unified_matern_companion_paperD` the taper `χ` was existentially quantified after the truth
(`τ₀`, `a₀`, `β₀`), so it could depend on the truth. Here the taper and the companion's design constants are
**universally quantified** estimator choices, under the companion's taper conditions only: `0 < Lc`, `χ` smooth
with compact support inside a cube of side `Lc`, `tsupport χ ⊆ D`, `χ(x₀) ≠ 0` for some `x₀`; `K₀ > 0`,
`0 < c < 1`. That such tapers exist under the paper's domain assumptions is `exists_taper_interior_paper`
(a separate conjunct of `cor_matern_paper_52p`). The proofs are the 52n/52k ones with the taper passed through;
for `paperD` the eventual grid hit is `Microergodic.eventually_chi_hit`.

* **`MaternNuisD3.matern_d3_companion5b_U_52p`** (`d ≤ 3`, `ν` unknown, any fallback `b₀`),
* **`MaternC5bD4R52p.matern_d4_companion5b_U_52p`** (`d = 4`, `ν` unknown, any reference range `a_r > 0`),
* **`MaternNuisD3.grid_paper_F_unified_matern_companion_paperD_52p`** (`d ≤ 3`, `ν` known).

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

open MLEJets.Bridge.MaternC5b GaussianLean.MaternKernel

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), `d ≤ 3`, `ν` unknown: one step from the spectral moment (companion Theorem 5(b)) pilot, for
every admissible taper** `χ` (smooth, compactly supported in a cube of side `Lc`, `tsupport χ ⊆ D`, `χ ≢ 0`), any
companion constants `K₀ > 0`, `0 < cc < 1`, and any fallback value `b₀ ∈ (d/2, hi)`. -/
theorem matern_d3_companion5b_U_52p (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo ((d : ℝ) / 2) hi) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2)))
    {χ : Freq d → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) :
      type_of% (grid_paper_F_unknown_companion5b_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := b₀) hb₀ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
          hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩)) :=
  grid_paper_F_unknown_companion5b_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := b₀) hb₀ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
          hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩)

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge.MaternC5bD4R52p

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option maxHeartbeats 12800000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: the one-step estimator from the spectral moment estimator (companion
Theorem 5(b) pilot, `J = 1` basis about any reference range `a_r > 0`) attains the bound, for every admissible
taper** `χ` (smooth, compactly supported in a cube of side `Lc`, `tsupport χ ⊆ D`, `χ ≢ 0`) and any companion
constants `K₀ > 0`, `0 < cc < 1`. -/
theorem matern_d4_companion5b_U_52p {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi) {η : ℝ}
    (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) :
      type_of% (grid_paper_F_unknown_companion5b_U_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi) hη1 hη2
      (linkOK5b_matern_d4_52k ha hβ hDd0 N m hh hh1 htend (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi))) :=
  grid_paper_F_unknown_companion5b_U_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi) hη1 hη2
      (linkOK5b_matern_d4_52k ha hβ hDd0 N m hh hh1 htend (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi))

end MLEJets.Bridge.MaternC5bD4R52p

namespace MLEJets.Bridge.MaternNuisD3

open Set GaussianLean.L2Compression MLEJets.Partials19b MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel
open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid MLEJets.Bridge
open Microergodic GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`cor:matern`(a), `d ≤ 3`, `ν` known: one step from the spectral moment (companion) pilot, for every admissible
taper** `χ` (smooth, compactly supported in a cube of side `Lc`, `tsupport χ ⊆ D`, `χ ≢ 0`) and any companion
constants `K₀ > 0`, `0 < cc < 1`: the one-step estimator, with observed or Whittle information at any working range
`a* ∈ H`, is efficient under every range `a ∈ H` (`grid_paper_F_unified_companion_ev` for `nassHSU`; the companion
model is `slM_companion_model_ev`, the grid hit `Microergodic.eventually_chi_hit`). -/
theorem grid_paper_F_unified_matern_companion_paperD_52p (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ)
    {χ : Freq d → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) :
    type_of% (grid_paper_F_unified_companion_ev (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀)
        (nU_convex β₀) (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
        (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend) (gram2_posDef hd hβ) A As nobs
        (slM_companion_model_ev (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀ hc0 hc1
          hχs hχc hcube hχD (Microergodic.eventually_chi_hit hχs.continuous hx₀ hh htend))
        (slM_linkOK hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hDd0)) :=
  grid_paper_F_unified_companion_ev (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀)
        (nU_convex β₀) (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
        (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend) (gram2_posDef hd hβ) A As nobs
        (slM_companion_model_ev (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀ hc0 hc1
          hχs hχc hcube hχD (Microergodic.eventually_chi_hit hχs.continuous hx₀ hh htend))
        (slM_linkOK hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hDd0)

end MLEJets.Bridge.MaternNuisD3
