import MLEJets.Bridge.SemiparGridBundle_52e
import MLEJets.Bridge.GridPaperF

/-!
# `thm:semipar`, branch (vi) (grids, unknown smoothness): parts (a)–(b) at the truth, and `thm:grid`(c) for the
augmented family

* `gridS_lan_nuis_52e`: `gridS_lamMinimax_nuis` with LAN: for the centred nuisance grid model (Assumption H,
  E–G at `η*`), the Gaussian experiment of the grid data is LAN at `(ϑ₀,η)`, satisfies the minimax bound, and
  `Γₙ(η) → Γ`, for every `η ∈ H` (norming `Δ_h(η*)`).
* **`semipar_globalmle_lan_52e`**: (a)–(b) of `thm:semipar` in branch (vi) at the truth `(η₀,1)` of the augmented
  family (`L + log(1+th_⋆)`), with the working family's norming and limit at `η*`.
* **`semipar_globalmle_gridF_52e`**: `grid_paper_F_unknown` for the augmented family with `η* ↦ (η*,0)`: the
  information clause, the minimax bound at every `(η,t)`, and the one-step estimator under every `(η,t)`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats
open GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unknown52e

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **LAN and the minimax bound at every `η ∈ H`, unknown smoothness** (hypotheses of `gridS_lamMinimax_nuis`). -/
theorem gridS_lan_nuis_52e (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    {η : P3Vec r} (hη : η ∈ H) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    LANAt D.covData.toExper η ∧ LamMinimaxAt D.covData.toExper η ∧ Tendsto (fun n => D.covData.toExper.Γ n η) atTop (𝓝 Γ) := by
  intro D
  obtain ⟨-, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨-, hcond⟩ := centNuis_conds hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔpos hh hh1 hm hDd
    hDd0 hgrid' hES A
  have hcm := D.isCovModel_toModel A
  obtain ⟨hE, -⟩ := hcond η hη
  obtain ⟨-, -, hΓη, -⟩ := hcondH η hη
  refine ⟨lanAt_of_cov_52e hcm.cov.isCovExper_toExper hE.lan hE.hlind,
    lamMinimaxAt_of_nuisCondEigen hcm.cov.isCovExper_toExper hE, ?_⟩
  exact hΓη.congr fun n => (D.covData_info_eq_Γn A n η).symm

end unknown52e

namespace SemiparGrid52e

namespace HStar

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

/-- **`thm:semipar`(a)–(b), branch (vi), at the truth**: for the augmented family with `η* ↦ (η*,0)` (Assumption G
at `η*` of the working family), the Gaussian experiment of the grid data is LAN at the truth `(η₀,1)`, the minimax bound
holds there, and `Γₙ(η₀,1) → Γ` (the working family's limit, norming `Δ_h(η*)`). -/
theorem semipar_globalmle_lan_52e (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    type_of% (gridS_lan_nuis_52e (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A (truth_mem hA.η0_mem)) :=
  gridS_lan_nuis_52e (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A (truth_mem hA.η0_mem)

/-- **`thm:grid`(c) for the augmented family** (`grid_paper_F_unknown` with `η* ↦ (η*,0)`): the information clause, the
minimax bound at every `(η,t) ∈ H × [0,1]` and the one-step estimator from `(η*,0)` under every `(η,t)`, from the
working family's hypotheses at `η*` and `h_⋆`. -/
theorem semipar_globalmle_gridF_52e (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    type_of% (grid_paper_F_unknown (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A) :=
  grid_paper_F_unknown (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A

end HStar

end SemiparGrid52e

end MLEJets.Bridge
