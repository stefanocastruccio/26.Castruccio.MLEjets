import MLEJets.Bridge.CorOneStepMaternScalar_53z
import MLEJets.Bridge.CorMaternD4Box_51q

/-!
# `cor:onestepmatern`, `cor:onestepdle3`: the fallback guard of the `ν`-unknown one step is a set fixed before
# the truth

In `MaternC5bD4R52r.matern_d4_companion5b_U_52r` (and its scalar form
`OneStepMaternR53z.matern_d4_companion5b_alpha2_scalar_53z`) the guard `U` of `IsOneStep` (the one step falls back
to the pilot when the raw pilot leaves `U`) was `mU4 τl τu βl a₀ β₀ = matU a₀ β₀ ∩ {τl < τ < τu, βl < β}`, a window
centred at the true `(a₀, β₀)`. The paper's guard is the set `U` of Assumption F, which for Matérn may be any box
fixed before the truth. Here the guard is an **arbitrary box**
`mBox4 τl τu al au βl βu = (τl, τu) × (al, au) × (βl, βu)` with `0 < al`, `d < 2βl` (`d = 4`), chosen without the
truth; the truth `(τ₀, a₀, β₀)` is anywhere in its interior. Assumptions E, F, H and `ass:K`(i) are re-proved on the
box (`matAssHS_box_54a`, from `matern_assE_box`, `matern_assF_box`, `matCentAssKi_box`).

* **`matAssHS_box_54a`**: Assumption H (trivial nuisance) with E, F on the box.
* **`matern_d4_companion5b_box_54a`**: `cor:matern`(b) / `cor:onestepmatern`(a), `d = 4`, `ν` unknown, one step
  from the raw Theorem 5(b) pilot with guard the box.
* **`matern_d4_companion5b_alpha2_scalar_box_54a`**: the scalar limit
  `√log(1/h)(α̂² − α₀²) ⇒ N(0, 16π²/(|D̄|β₀²))` with guard the box.
* **`matern_d{4,5}_onestep_box_54a`**, **`matern_d{4,5}_coverage_box_54a`**: the one step from any `O_P(1)`
  stage-statistic pilot (`Î` exact or Whittle) and its standard errors (`matern_d{4,5}_{onestep,coverage}_U_51q`),
  with the same truth-free box guard.
* **`matern_d3_companion5b_box_54a`**: `cor:onestepdle3` (`d ≤ 3`). The 52r clause already has the truth-free guard
  `nBox τl τu βl βu = (τl, τu) × (βl, βu)` (the range is the nuisance, `H = B̄(c, ρ)` fixed); restated under this
  name, with the box made explicit in the docstring.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternBoxR54a

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k
open MLEJets.Bridge.RawPilotR52r MaternC5b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- **Assumption H (trivial nuisance) for the Matérn `(τ, a, β)` jet on any box `mBox4`** (`0 < al`), with E and F
on the box. The box is fixed before the truth; only `ϑ₀ ∈` box is used, through `x₀ = matX0 τ₀ a₀ β₀`. -/
theorem matAssHS_box_54a (hd : 4 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al)
    (hβ : (d : ℝ) < 2 * β₀) :
    AssHS (matLN (d := d)) (matX0 τ₀ a₀ β₀) (mBox4 τl τu al au βl βu) (fun _ => (2 : ℝ)) {0} univ 0 d 0
      (fun _ _ _ => 0) (fun _ _ _ _ => 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  H_compact := isCompact_singleton
  H_sub := subset_univ _
  η0_mem := rfl
  γ'_gt := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  CN_nonneg := le_rfl
  C2 ω := by
    have h := (matern_assF_box (d := d) (τ₀ := τ₀) (β₀ := β₀) (τl := τl) (τu := τu) (al := al) (au := au)
      (βl := βl) (βu := βu) hd ha hal).smooth ω
    exact h.comp contDiffOn_fst (fun z hz => hz.1)
  hasDeriv_L x _ e _ ω := hasFDerivAt_const _ _
  hasDeriv_pd x _ e _ v ω := by
    show HasFDerivAt (fun _ : P3Vec 0 => pd (matL (d := d)) x v ω) 0 e
    exact hasFDerivAt_const _ _
  bd_L _ _ _ _ _ := by simp
  bd_tau _ _ _ _ _ := by simp
  bd_th _ _ _ _ _ _ := by simp
  bd_be _ _ _ _ _ := by simp
  E _ _ := matern_assE_box ha hal hβ
  F _ _ := matern_assF_box hd ha hal
  logScale _ _ x ω := matL_logScale x ω

set_option maxHeartbeats 12800000 in
/-- **`cor:matern`(b), `cor:onestepmatern`(a), `d = 4`, `ν` unknown, guard fixed before the truth.** The one step
from the paper's raw spectral-moment pilot `uncent(log μ̃₀, a_r − μ̃₁/(β̃μ̃₀), β̃)` (companion Theorem 5(b), `J = 1`
basis about any reference range `a_r > 0`) with fallback guard an **arbitrary box**
`mBox4 τl τu al au βl βu = (τl, τu) × (al, au) × (βl, βu)`, `0 < al`, `4 < 2βl`, chosen without the truth, and the
truth `(τ₀, a₀, β₀)` anywhere in its interior. Same conclusion as `matern_d4_companion5b_U_52r` (pilot `O_P(1)` stage
statistic; for every admissible stage-statistic `Î`, and for the exact information, `Expand` and `⇒ N(0, Γ⁻¹)`),
for every admissible taper `χ` and any companion constants `K₀ > 0`, `0 < cc < 1`. -/
theorem matern_d4_companion5b_box_54a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al) (hal0 : al < a₀)
    (ha0u : a₀ < au) (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu) (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).F 0 (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi) {η : ℝ}
    (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) :
      type_of% (RawPilotR52r.grid_paper_F_unknown_companion5bRaw_U_52r (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) (hal.trans hal0) har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) (hal.trans hal0) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hhi) hη1 hη2
      (RawPilotR52r.linkOK5bR_matern_d4_52r (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 N m hh hh1 htend hc0 (regC2_matern_d4 (d := 4) (τ₀ := τ₀) (hal.trans hal0) har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) (hal.trans hal0) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hhi)) (mB1 (d := 4) ar b₀)) :=
  RawPilotR52r.grid_paper_F_unknown_companion5bRaw_U_52r (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) (hal.trans hal0) har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) (hal.trans hal0) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hhi) hη1 hη2
      (RawPilotR52r.linkOK5bR_matern_d4_52r (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 N m hh hh1 htend hc0 (regC2_matern_d4 (d := 4) (τ₀ := τ₀) (hal.trans hal0) har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) (hal.trans hal0) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hhi)) (mB1 (d := 4) ar b₀)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: one step on the true model from any `O_P(1)` stage-statistic pilot, `Î` exact or Whittle, efficient with `Γ = gamma4 ρ₀`, guard fixed before the truth**: as `matern_d4_onestep_U_51q`, with the fallback guard an arbitrary box `mBox4 τl τu al au βl βu` (`0 < al`, `d < 2βl`) chosen without the truth, truth in its interior. -/
theorem matern_d4_onestep_box_54a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al) (hal0 : al < a₀)
    (ha0u : a₀ < au) (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu) (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).F 0 (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.posDef A) :=
  grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: one step on the true model, `Γ = gramLim d β₀`, guard fixed before the truth**: as `matern_d5_onestep_U_51q`, with the fallback guard an arbitrary box `mBox4 τl τu al au βl βu` (`0 < al`, `d < 2βl`) chosen without the truth, truth in its interior. -/
theorem matern_d5_onestep_box_54a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al) (hal0 : al < a₀)
    (ha0u : a₀ < au) (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu) (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := d) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N (centDelta Dd (matLN (d := d) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)).F 0 (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := d) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.posDef A) :=
  grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := d) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: standard errors from the information at the estimate (nominal coverage), guard fixed before the truth**: as `matern_d4_coverage_U_51q`, with the fallback guard an arbitrary box `mBox4 τl τu al au βl βu` (`0 < al`, `d < 2βl`) chosen without the truth, truth in its interior. -/
theorem matern_d4_coverage_box_54a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al) (hal0 : al < a₀)
    (ha0u : a₀ < au) (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu) (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).F 0 (Set.mem_singleton 0)) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_coverage_U_51m (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.posDef A) :=
  grid_paper_F_unknown_coverage_U_51m (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (hal.trans hal0)).2.2.2.2.2.1.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: standard errors from the information at the estimate (nominal coverage), guard fixed before the truth**: as `matern_d5_coverage_U_51q`, with the fallback guard an arbitrary box `mBox4 τl τu al au βl βu` (`0 < al`, `d < 2βl`) chosen without the truth, truth in its interior. -/
theorem matern_d5_coverage_box_54a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al) (hal0 : al < a₀)
    (ha0u : a₀ < au) (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu) (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := d) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N (centDelta Dd (matLN (d := d) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)).F 0 (Set.mem_singleton 0)) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_coverage_U_51m (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := d) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.posDef A) :=
  grid_paper_F_unknown_coverage_U_51m (matAssHS_box_54a (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) (hal.trans hal0) hal (by linarith : ((d : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := d) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) (hal.trans hal0) (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 (by linarith : ((d : ℕ) : ℝ) < 2 * β₀) (hal.trans hal0)).2.2.2.2.2.posDef A

/-- **`cor:onestepdle3` (`d ≤ 3`, `ν` unknown, range held at a reference value), guard fixed before the truth.**
This is `MaternNuisD3.matern_d3_companion5b_U_52r`, re-checked against the rule "ingredients fixed before the truth"
(review suppA2, D2): its fallback guard is the box `nBox τl τu βl βu = (τl, τu) × (βl, βu)` of `(τᶜ, β)`, with
`τl, τu, βl, βu` arbitrary (`d < 2βl`) and the truth `(τ₀, β₀)` anywhere in its interior; the nuisance ball
`H = B̄(c, ρ)` (reference range and true range) is also fixed before the truth. No window centred at the truth occurs
(the `mU4`/`matU` window of the `d = 4` clause does not appear here). -/
theorem matern_d3_companion5b_box_54a : type_of% @MaternNuisD3.matern_d3_companion5b_U_52r :=
  @MaternNuisD3.matern_d3_companion5b_U_52r

open MLEJets.Bridge.OneStepMaternR53z

set_option maxHeartbeats 12800000 in
/-- **`cor:onestepmatern`(a), `ν` unknown, `d = 4`: the scalar limit of the range, guard fixed before the truth.**
On the model of `matern_d4_companion5b_box_54a` (unknown `(τ, α², β)`, raw Theorem 5(b) ratio pilot, any admissible
taper, fallback guard an arbitrary box `mBox4 τl τu al au βl βu` with `0 < al`, `4 < 2βl`, chosen without the truth,
truth in its interior; any admissible stage-statistic information `Î` or the exact information), with `α̂²` the raw
range coordinate `(A_h(ϑ₀^c + Δₙ T))_{α²}` of the one-step estimate, `√log(1/h)(α̂² − α₀²) ⇒ N(0, 16π²/(|D̄|β₀²))`. -/
theorem matern_d4_companion5b_alpha2_scalar_box_54a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al)
    (hal0 : al < a₀) (ha0u : a₀ < au) (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).F 0 (matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi) {η : ℝ}
    (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) :
    let hH := matAssHS_box_54a (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) (le_refl 4) (hal.trans hal0) hal (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀)
    let Δ := centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h
    let hΔ := centDelta_pos (hH.F 0 hH.η0_mem) (by omega) hh hh1 hDd0
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) (hal.trans hal0) (by linarith : ((4 : ℕ) : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
    let D := (centNuisCovU hH (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) =>
      matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl) (mBox4_isOpen τl τu al au βl βu)
      (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) N Δ noise h m hΔ hh hh1 hm).toCovData
    let P := D.toModel A
    let ut := centPilotRaw5bFB_52r (matX0 τ₀ a₀ β₀) N Δ h m Lc K₀ cc χ (mB1 (d := 4) ar b₀) (mB1 (d := 4) ar) η
      (((4 : ℕ) : ℝ) / 2) hi b₀ (rawLinkD4_52r ar β₀ h)
    let calU := centCalU (hH.E 0 hH.η0_mem) (hH.F 0 hH.η0_mem) (mBox4_isOpen τl τu al au βl βu)
      (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (hH.logScale 0 hH.η0_mem) N (0 : P3Vec 0) Δ noise h m hΔ hh hh1 hm
    ∀ (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (T : ℕ → P.Ω → P3Vec (1 + 2)),
      ((D.IsStageStat Ihat ∧ P.AdmissibleI 0 ut Ihat) ∨ Ihat = (fun n ω => P.Info n (ut n ω) 0)) →
      P.IsOneStep 0 calU ut Ihat T → (∀ n, AEMeasurable (T n) (P.QM 0)) →
        TendstoInDistribution
          (fun n ω => Real.sqrt (Real.log (1 / h n)) *
            ((cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun b => Δ n b * T n ω b))).2.1 0 - a₀))
          atTop id (fun _ => P.QM 0)
          (gaussianReal 0 (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2)).toNNReal) := by
  have ha : 0 < a₀ := hal.trans hal0
  have hβ : ((4 : ℕ) : ℝ) < 2 * β₀ := by linarith
  intro hH Δ hΔ D P ut calU Ihat T hI hT hmeas
  obtain ⟨-, -, hall⟩ := matern_d4_companion5b_box_54a hal hal0 ha0u hβl hβlo hβhi hτl hτu N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid A har hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  have hmain : TendstoInDistribution T atTop id (fun _ => P.QM 0)
      (multivariateGaussian 0 (gamma4 (rho0 4 β₀))⁻¹) := by
    rcases hI with ⟨hIs, hadm⟩ | hIe
    · exact (((hall 0 (Set.mem_singleton 0)).1 Ihat T hIs hadm hT 0 (Set.mem_singleton 0)).2 hmeas)
    · subst hIe
      exact (((hall 0 (Set.mem_singleton 0)).2 T hT 0 (Set.mem_singleton 0)).2 hmeas)
  have hβ' : (4 : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  have hΓ := (gammaS_b_d4_full (Dv := (volume (closure Dd)).toReal) (τ₀ := τ₀) hDd0 hβ' ha).2.2.2.2.2.1.posDef
  have hΓi := hΓ.inv
  have hS1 : 0 < (gamma4 (rho0 4 β₀))⁻¹ 1 1 := hΓi.diag_pos
  have hb0 : 0 < β₀ := by linarith
  have hK : 0 < 16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2) := by have := pi_pos; positivity
  have hlt1 : ∀ᶠ n in atTop, h n < 1 := htend.eventually (gt_mem_nhds one_pos)
  have hℓ : ∀ᶠ n in atTop, 0 < Real.log (1 / h n) := hlt1.mono fun n hn =>
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  have hlim : Tendsto (fun n => Δ n 1 ^ 2 * (gamma4 (rho0 4 β₀))⁻¹ 1 1 /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2) / Real.log (1 / h n))) atTop (𝓝 1) := by
    refine (matern_d4_alpha2_bound (τ₀ := τ₀) ha hβ' hDd0 hh htend).congr fun n => ?_
    rw [div_div]
    rfl
  have hS := scalar_clt_53z hΓi.posSemidef (1 : Fin (1 + 2)) hS1 hmain hK (fun n => hΔ n 1) hℓ hlim
  refine (show (fun n ω => Real.sqrt (Real.log (1 / h n)) *
      ((cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun b => Δ n b * T n ω b))).2.1 0 - a₀)) =
    (fun n ω => Real.sqrt (Real.log (1 / h n)) * (Δ n 1 * T n ω 1)) from ?_) ▸ hS
  funext n ω
  rw [cent_alpha2_sub_53z]

end MLEJets.Bridge.MaternBoxR54a
