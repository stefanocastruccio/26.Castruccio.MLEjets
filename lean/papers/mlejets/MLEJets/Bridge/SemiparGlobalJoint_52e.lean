import MLEJets.Bridge.SemiparGlobalJointHyp_52e

/-!
# `thm:semipar`, branch (vi) (grids, unknown smoothness): ML with the nuisance maximised, under the truth

`supp/semipar.tex`, *Unknown smoothness*: "Theorem `far-U`(b) ... applies to the augmented family with nuisance set
`H × [0,1]` and `H₁ = {(η*,0)}` or `H × {0}`." The joint (nuisance-maximised) global ML theorem on grids with unknown
smoothness (`centNuis_jointbeta_box_paper_F_51l`, `thm:jointbeta` with every closed `H₁ ⊆ H`, `η₀ ∉ H₁` allowed) is
applied to the augmented family, with reference nuisance `(η₀,0)`: its Assumptions G and K(ii)–(iii) are needed at the
reference only, where they are the working family's (`slice_transfer`); Assumptions H (uniform), H2, `ass:K`(i) at every
`(η,t)` and `ass:globalbeta` transfer (`aug_AssHSU`, `aug_AssH2S`, `augLS_centAssKi_all`, `aug_globalBetaGradLog`). The
expansion under the reference law is then moved to every `(η,t) ∈ H × [0,1]`, in particular the truth `(η₀,1)`, by the
nuisance transfer of the grid model (`centNuisS_ingredientsU`: contiguity, `Zₙ(η,t) - Zₙ(η₀,0) → 0`, CLT; and
`expand_transfer_stat`) for maximisers computed from the grid data.

* **`semipar_globalmle_joint_52e`**: for every closed nonempty `H₁ ⊆ H × [0,1]` (`H × {0}`: the working family's ML
  with the nuisance maximised over `H`; `{(η*,0)}`: fixed at `η*`), every maximiser `(ûₙ, êₙ)` of the augmented
  likelihood over `Θ_b × H₁` that is a statistic of the stage-`n` data satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and
  `ûₙ ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`.

No `sorry`, no `axiom`.
-/

noncomputable section

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN C2 : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **`thm:semipar`(c), branch (vi) (`thm:globalmle` on grids, unknown smoothness), ML with the nuisance maximised
over `H` (or fixed), under the truth.** Hypotheses: those of `centNuis_jointbeta_box_paper_F_51l` for the working
family (Assumption H with uniform constants `hAU`, H2 `h2`, `H` convex with nonempty interior, `ass:K`(i) at every
`η ∈ H`, `ass:globalbeta` `hGB`, Assumption G at `η₀` (`hG0`, `hG2`, `hΓ`), K(ii)–(iii) at `η₀` on the box `Θ_b`, the
grid setting), and `h_⋆` (`HStar`, `C¹`). Conclusion for the augmented family with reference nuisance `(η₀,0)`: for
every closed nonempty `H₁ ⊆ H × [0,1]` and every maximiser of the likelihood over `Θ_b × H₁` computed from the grid
data, the expansion and the normal limit under every `(η,t) ∈ H × [0,1]` (`truth_mem`: the truth). -/
theorem semipar_globalmle_joint_52e (hAU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hGB : AssGlobalBetaGradLog L U H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    let hHa := hH.aug_AssHSU hs1 hAU
    let hKa := hH.augLS_centAssKi_all hs1 hKη
    let hG0a := slice_transfer (hs := hs) (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0,
        centEnv γ (h n) a ω ^ 2 ≤ C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG0
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) (r + 1) N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec (r + 1))),
    H1 ⊆ augSet H (Icc 0 1) → IsClosed H1 → H1.Nonempty →
    let D := centNuisDU hHa.toAssHS hKa hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHa.toAssHS.η0_mem hG0a
    let M := D.toModel
      (cnJAtoms_KU 2 hHa.toAssHS hKa hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHa.toAssHS.η0_mem hG0a Cr Cn A0)
    let Lik := centNuisLikU hHa.toAssHS hKa hU hx₀ N (centDelta Dd (augLS L hs (augJ η0 0)) x₀ h) none h m
      (centDelta_pos (hHa.toAssHS.F (augJ η0 0) hHa.toAssHS.η0_mem) hd hh hh1 hDd0 hG0a) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (augLS L hs (augJ η0 0)) x₀ h)) H1 uh eh →
      D.IsStageStat uh →
      ∀ e ∈ augSet H (Icc 0 1), M.Expand uh e ∧ ((∀ n, AEMeasurable (uh n) (M.QM e)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM e) (multivariateGaussian 0 Γ⁻¹)) := by
  intro hHa hKa hG0a
  have hG2a := slice_transfer (hs := hs) (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
    (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) hG2
  obtain ⟨C₀, Cn, hb⟩ := centNuis_jointbeta_box_paper_F_51l hHa (hH.aug_AssH2S h2)
    (augSet_convex hHc (convex_Icc 0 1))
    (augSet_interior_nonempty hHi (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩))
    hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2a hΓ hKa
    (hH.aug_globalBetaGradLog hKη hGB) hG0a hΘbc hΘbv hΘbU hΘbn
    (slice_transfer (hs := hs) (P := fun F => centBandK F x₀ Θb h) hbandb)
    (slice_transfer (hs := hs) (P := fun F => centKiii F x₀ Θb h (centDelta Dd F x₀ h)) hKiiib) hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hH1c hH1n => ?_⟩
  intro D M Lik uh eh hmax hs e he
  have h0 := hb Cr hCr A0 nobs H1 hH1 hH1c hH1n uh eh hmax
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hHa.toAssHS hKa hU hx₀ hd N none h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hHa.toAssHS.η0_mem hG0a hG2a hΓ
    (cnJAtoms_KU 2 hHa.toAssHS hKa hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHa.toAssHS.η0_mem hG0a Cr Cn A0)
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  obtain ⟨hMC, hZ, -, hclt⟩ := hcondH e he
  have hexp : M.Expand uh e := D.expand_transfer_stat _ hMC.2 hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hs h0.1
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓ0 hΓ hm⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
