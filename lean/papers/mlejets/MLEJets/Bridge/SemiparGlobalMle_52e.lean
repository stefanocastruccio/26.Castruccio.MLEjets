import MLEJets.Bridge.SemiparGlobalHS_52e
import MLEJets.Bridge.GridMaternClause4Nuis

/-!
# `thm:semipar`, branch (vi) (`thm:globalmle`, grids, unknown smoothness): ML with the nuisance fixed

`supp/semipar.tex`, *Unknown smoothness*: "On grids (Theorem `globalmle`) ... Theorem `far-U`(b) applies to the
augmented family with nuisance set `H × [0,1]` and `H₁ = {(η*,0)}`." The augmented log-density
`L_aug = L + log(1 + th_⋆)` satisfies Assumption H (`HStar.aug_AssHS`); at the slice point `(η*,0)` it is the working
log-density at `η*` (`augLS_slice`), so Assumptions G and K(i)–(iii) of the augmented family at `(η*,0)` are those of
the working family at `η*` (`slice_transfer`). The global-ML theorem with fixed nuisance
(`centNuis_globalmle_transfer`, `thm:globalmle` with `H₁ = {η*}`, transferred through `thm:nuislan`) then gives the
expansion and the normal limit under every `(η,t) ∈ H × [0,1]`, in particular under the truth `(η₀,1)`
(`augJ_mem_augSet`). (K)(iii) is needed only at `(η*,0)`, where it is the working family's: the transfer of the
centred near-region inequality of `ass:K`(iii) to the truth, part (c) of the paper's proof, is not used.

* `slice_transfer`: any property of the working log-density at `η*` holds for the augmented one at `(η*,0)`;
* **`semipar_globalmle_52e`**: the conclusion of `centNuis_globalmle_transfer` for the augmented family, from the
  working family's hypotheses (Assumption H, `ass:K`(i), G, K(ii)–(iii) at `η*`) and `h_⋆` (`HStar`, `C¹`): every
  maximiser over `Θ` of the likelihood of the model `ϑ ↦ L_aug((η*,0), ϑ) = L(η*, ϑ)` (the working model at `η*`)
  that is a statistic of the stage-`n` data satisfies `ûₙ = Γₙ⁻¹Zₙ(η,t) + o_P(1)` and `ûₙ ⇒ N(0,Γ⁻¹)` under every
  `P_{ϑ₀,(η,t)}`, `(η,t) ∈ H × [0,1]`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Any property of the working log-density at `η*` holds for the augmented one at `(η*,0)`. -/
theorem slice_transfer {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {hs : (Fin d → ℝ) → ℝ} {ηs : P3Vec r}
    {P : (Jet p → (Fin d → ℝ) → ℝ) → Prop} (h : P (L ηs)) : P (augLS L hs (augJ ηs 0)) := by
  rw [augLS_slice]; exact h

theorem slice_mem {H : Set (P3Vec r)} {ηs : P3Vec r} (hηs : ηs ∈ H) : augJ ηs 0 ∈ augSet H (Set.Icc 0 1) :=
  augJ_mem_augSet.2 ⟨hηs, le_rfl, zero_le_one⟩

/-- The truth `(η₀,1)` is in the augmented nuisance set. -/
theorem truth_mem {H : Set (P3Vec r)} {η0 : P3Vec r} (hη0 : η0 ∈ H) : augJ η0 1 ∈ augSet H (Set.Icc 0 1) :=
  augJ_mem_augSet.2 ⟨hη0, zero_le_one, le_rfl⟩

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

/-- **`thm:semipar`(c), branch (vi) (`thm:globalmle` on grids, unknown smoothness), ML with the nuisance fixed at
`η* ∈ H`**: the conclusion of `centNuis_globalmle_transfer` for the augmented family `L + log(1+th_⋆)` with
`H₁ = {(η*,0)}`, from the working family's hypotheses: Assumption H (`hA`), `ass:K`(i) (`hK`), Assumption G (`hG`,
`hG2`, `hΓ`) and `ass:K`(ii)–(iii) (`hband`, `hKiii`) at `η*`, `Θ ⊆ U` a compact convex neighbourhood of `ϑ₀`, the grid
setting, and `h_⋆` (`HStar`, `C¹`). The maximiser is that of the model `ϑ ↦ L_aug((η*,0),ϑ) = L(η*,ϑ)`; the
conclusion holds under every `(η,t) ∈ H × [0,1]`, in particular the truth (`truth_mem`). -/
theorem semipar_globalmle_52e (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H) (hK : centAssKi (L ηs) U γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (nobs : ℕ → ℝ) (A : P3Atoms (p + 2) (r + 1) N) :
    type_of% (centNuis_globalmle_transfer (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid (slice_mem hηs) (slice_transfer (P := fun F => centAssKi F U γ) hK)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2)
      hΓ hΘc hΘv hΘn hΘU (slice_transfer (P := fun F => centBandK F x₀ Θ h) hband)
      (slice_transfer (P := fun F => centKiii F x₀ Θ h (centDelta Dd F x₀ h)) hKiii) nobs A) :=
  centNuis_globalmle_transfer (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid (slice_mem hηs) (slice_transfer (P := fun F => centAssKi F U γ) hK)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2)
      hΓ hΘc hΘv hΘn hΘU (slice_transfer (P := fun F => centBandK F x₀ Θ h) hband)
      (slice_transfer (P := fun F => centKiii F x₀ Θ h (centDelta Dd F x₀ h)) hKiii) nobs A

end HStar

end SemiparGrid52e

end MLEJets.Bridge
