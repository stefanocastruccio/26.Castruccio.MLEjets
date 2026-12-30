import MLEJets.Bridge.CorOneStepMaternBundle_54c
import MLEJets.Bridge.CorMaternBundle_54a

/-!
# `cor:onestepmatern`, `cor:onestepdle3` for either information, exact or Whittle

Fixes defect D-B of the review of the paper's one-step estimator allows `Î ∈ {I_h, Ĩ_h}` (supp/part3.tex
l.830), and the Whittle choice must not enter through an admissibility hypothesis.

* `matern_d4_alpha2_scalar_either_55d`: `cor:onestepmatern`(a), `ν` unknown, `Î` exact or Whittle at the pilot;
* `matern_d3_onestep_either_55d`: `cor:onestepdle3`, `Î` exact or Whittle at the pilot;
* bundles `cor_onestepmatern_paper_55d` (that and the first theorem), `cor_onestepdle3_paper_55d`.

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
open MLEJets.Bridge.OneStepMaternR53z

set_option maxHeartbeats 12800000 in
/-- **`cor:onestepmatern`(a), `ν` unknown, `d = 4`, `Î` exact or Whittle at the pilot**: `√log(1/h)(α̂² − α₀²) ⇒
N(0, 16π²/(|D̄|β₀²))`, fallback guard an arbitrary box fixed before the truth, no admissibility hypothesis on `Î`. -/
theorem matern_d4_alpha2_scalar_either_55d {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hal : 0 < al)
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
      (Ihat = (fun n ω => P.Info n (ut n ω) 0) ∨
        Ihat = (fun n ω => (centModelU (hH.E 0 hH.η0_mem) (hH.F 0 hH.η0_mem) (mBox4_isOpen τl τu al au βl βu)
          (mBox4_mem hτl hτu hal0 ha0u hβlo hβhi) (hH.logScale 0 hH.η0_mem)
          (matCentAssKi_box (d := 4) (τl := τl) (τu := τu) (al := al) (au := au) (βl := βl) (βu := βu) hal (hal0.trans ha0u).le hβl)
          N (0 : P3Vec 0) Δ noise h m hΔ hh hh1 hm).JwS ((volume (closure Dd)).toReal / (2 * π) ^ 4) n (ut n ω))) →
      P.IsOneStep 0 calU ut Ihat T → (∀ n, AEMeasurable (T n) (P.QM 0)) →
        TendstoInDistribution
          (fun n ω => Real.sqrt (Real.log (1 / h n)) *
            ((cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun b => Δ n b * T n ω b))).2.1 0 - a₀))
          atTop id (fun _ => P.QM 0)
          (gaussianReal 0 (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2)).toNNReal) := by
  have ha : 0 < a₀ := hal.trans hal0
  have hβ : ((4 : ℕ) : ℝ) < 2 * β₀ := by linarith
  intro hH Δ hΔ D P ut calU Ihat T hI hT hmeas
  obtain ⟨hst, hop, -⟩ := matern_d4_companion5b_box_54a hal hal0 ha0u hβl hβlo hβhi hτl hτu N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid A har hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  have hmain : TendstoInDistribution T atTop id (fun _ => P.QM 0)
      (multivariateGaussian 0 (gamma4 (rho0 4 β₀))⁻¹) :=
    ((matern_d4_onestep_box_54a hal hal0 ha0u hβl hβlo hβhi hτl hτu N noise h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid A 0 (Set.mem_singleton 0) ut Ihat T hop hst hI hT 0 (Set.mem_singleton 0)).2 hmeas)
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

namespace MLEJets.Bridge.MaternNuisD3

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Microergodic MLEJets.Bridge MLEJets.Bridge.MaternInfoS

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 12800000 in
/-- **`cor:onestepdle3`, `Î` exact or Whittle at the pilot**: the one step of `(τᶜ, β)` from the raw spectral moment
pilot, range held at any `es ∈ H`, efficient under every true range in `H`; no admissibility hypothesis on `Î`. -/
theorem matern_d3_onestep_either_55d (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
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
    type_of% (fun es hes Ihat T => matern_d3_onestep_U_51q hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid noise A es hes _ Ihat T (matern_d3_companion5b_U_52r hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid noise A hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀).2.1 (matern_d3_companion5b_U_52r hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid noise A hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀).1) :=
  fun es hes Ihat T => matern_d3_onestep_U_51q hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid noise A es hes _ Ihat T (matern_d3_companion5b_U_52r hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid noise A hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀).2.1 (matern_d3_companion5b_U_52r hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid noise A hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀).1

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge.OneStepMaternR54c
universe u v

/-- **`cor:onestepmatern`**: the bundle, with part (a) for `ν` unknown and either information. -/
theorem cor_onestepmatern_paper_55d :
    type_of% cor_onestepmatern_paper_54c.{u, v} ∧
    type_of% @MLEJets.Bridge.MaternBoxR54a.matern_d4_alpha2_scalar_either_55d :=
  ⟨cor_onestepmatern_paper_54c.{u, v}, @MLEJets.Bridge.MaternBoxR54a.matern_d4_alpha2_scalar_either_55d⟩

/-- **`cor:onestepdle3`**: the clause (exact or any admissible information) and either information. -/
theorem cor_onestepdle3_paper_55d :
    type_of% @MLEJets.Bridge.MaternBoxR54a.cor_onestepdle3_paper_54a ∧
    type_of% @MLEJets.Bridge.MaternNuisD3.matern_d3_onestep_either_55d :=
  ⟨@MLEJets.Bridge.MaternBoxR54a.cor_onestepdle3_paper_54a,
    @MLEJets.Bridge.MaternNuisD3.matern_d3_onestep_either_55d⟩

end MLEJets.Bridge.OneStepMaternR54c
