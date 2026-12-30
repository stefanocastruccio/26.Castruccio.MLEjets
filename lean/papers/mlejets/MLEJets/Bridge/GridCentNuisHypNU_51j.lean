import MLEJets.Bridge.GridCentNuisBaseBU_51j
import MLEJets.Bridge.GridCentNuisNU_51j
import MLEJets.Bridge.GridCentNuisHypN_K51d

/-!
# Atom-level (N), `HypGlobalVerif`, the `L²` links on the unclipped centred nuisance model

Re-run of `GridCentNuisHypN_K51d` on `centNuisCovU` with the near set `cnNearU_K` of `A_h⁻¹U` (names suffixed `U`).

No `sorry`, no `axiom`.
-/


namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section kB

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The (N) atoms of `cnRepJU Cs` on the near set × `H`, field `cnLηU`, envelope `wN γ'`, constant `Cn`, on top of `A`. -/
noncomputable abbrev cnNuisAtoms_KU (Knear : ℝ) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) : P3Atoms (p + 2) r N :=
  A.withL2NuisOn (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) (wN γ')
    (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) Cn

/-- **Atom-level (N) for the centred nuisance model** (`lem:pc-nuis`(iii)): for `Cs ≥ C₀` there is `Cn` such that
for all atoms `A`, `dl`, `Sig` and `S` eventually in the near set, `HypN S H` holds for the model with the atoms
`((cnNuisAtoms_KU Cs Cn A).withL2Spec R).withL2Local R dl Sig` (`R = cnRepJU Cs`). Inputs (all in the paper): Assumption H
(`AssHS`), `|∂²_η log f_{ϑ,η}| ≤ C w_{γ'}` (`AssH2S`, supp/part3.tex l.774), `H` convex with nonempty interior
(l.775). -/
theorem cnRepJ_hypN_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ)
      (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n) →
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypN S H := by
  obtain ⟨Cmix, hmix⟩ := cnRepJ_HNmixOn_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hUc hHc hHi
  obtain ⟨C1, hb⟩ := cnLη_norm_le_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hUc hHc hHi
  obtain ⟨C2', hN2⟩ := cnRepJ_HN2on_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear h2 0
  refine ⟨Cmix, max C1 C2', fun Cs hCs A dl Sig S hS => ?_⟩
  have hw : ∀ t, 0 ≤ wN γ' t := fun t => by unfold wN; exact Real.rpow_nonneg (by positivity) _
  exact P3Atoms.hypN_withL2NuisOn A (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) (wN γ') hw
    (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (le_max_left C1 C2') (le_max_right C1 C2') hb (hmix Cs hCs) hN2 S hS

/-- **The conclusion of `HypGlobalVerif` for the centred nuisance model** (proof of thm:jointbeta, U1: `lem:pc-nuis`
gives (F1), (F2), (E), (N) on `𝒰ₙ × H` and (B) at every `η ∈ H`). For `Cs ≥ C₀` there is `Cn` such that for all atoms
`A`, `dl` and every `S` eventually in the near set, the model with the atoms
`((cnNuisAtoms_KU Cs Cn A).withL2Spec R).withL2Local R dl Sig_C` (`R = cnRepJU Cs`, `Sig_C` the covariance of
`centNuisCov`) satisfies (F1), (F2), (E), (N) on `S × H` and (B) at every `η ∈ H`. Inputs (all in the paper):
Assumption H with the uniformity clause of (ii) (`AssHSU`), `AssH2S` (l.774), `H` convex with nonempty interior
(l.775), the envelope system (Assumption G), `Nₙ ≥ 1` and the grid points `h·mₙ(j)` in `Dd`. -/
theorem cnRepJ_globConcl_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hN : ∀ n, 0 < N n)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNearU_K hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n) →
      let M := (centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_KU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl
          (fun n u e => (centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e))
      M.HypF1 S H ∧ M.HypF2 H ∧ M.HypE S H ∧ M.HypN S H ∧ ∀ η ∈ H, M.baseB η := by
  have hH := hHU.toAssHS
  obtain ⟨Cb, -, hE⟩ := cnRepJ_hypE_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHU
  obtain ⟨Cm, Cn, hNN⟩ := cnRepJ_hypN_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) h2 hUc hHc hHi
  refine ⟨max Cb Cm, Cn, fun Cs hCs A dl S hS => ⟨?_, ?_, ?_, ?_, fun η hη => ?_⟩⟩
  · exact cnRepJ_hypF1_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear Cs hN _ dl _ S
      (hS.mono fun n hn u hu => (hn u hu).2)
  · exact cnRepJ_hypF2U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs _ dl _ hES
  · exact hE Cs ((le_max_left _ _).trans hCs) _ dl _ S hS
  · exact hNN Cs ((le_max_right _ _).trans hCs) A dl _ S hS
  · exact centNuis_baseBU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)
      (cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A) dl hη

/-- **`HypGlobalVerif` for the centred nuisance model, branch `AssH ∧ AssH2`**: `cnRepJ_globConcl_KU` for every grid
structure `G` and `nobs` (the conclusion is proved outright; the premises `G.AssABunif`, `AssH ∧ AssH2` of
`HypGlobalVerif` are not used). -/
theorem cnRepJ_hypGlobalVerif_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hN : ∀ n, 0 < N n)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNearU_K hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n) →
      ∀ (G : P3Grid ((centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_KU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl
          (fun n u e => (centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e))))
        (nobs : ℕ → ℝ), G.HypGlobalVerif nobs S H := by
  obtain ⟨C₀, Cn, hc⟩ := cnRepJ_globConcl_KU hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHU h2 hUc hHc hHi hN hDd hDd0
    hgrid hES
  exact ⟨C₀, Cn, fun Cs hCs A dl S hS G nobs _ _ => hc Cs hCs A dl S hS⟩

/-- **The (N) field of `P3AllMatchesL2`** for any atoms whose `nuis1` are those of `cnNuisAtoms_KU Cs Cn A`. -/
theorem cnRepJ_nuisField_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N)
    (calU : ℕ → Set (P3Vec (p + 2))) (H'' : Set (P3Vec r))
    (hN : ∀ᶠ n in atTop, ∀ u ∈ calU n, ∀ η ∈ H'',
      (cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).nuis1 n u η) :
    ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF5 C₀ d' ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HW w ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegEnv w ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).BddOn
        (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HN1on w
        (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' := by
  obtain ⟨C₀, h5, hW, hreg, hbdd, -⟩ := cnRepJ_nuisPack_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
    hDd hDd0 hgrid Cs
  refine ⟨wN γ', C₀, d, h5, hW, hreg, ?_, P3Atoms.HN1on_of_withL2NuisOn A _ (wN γ') _ H _ Cn calU H'' hN⟩
  filter_upwards [hbdd, hN] with n hb hn u hu η hη
  exact hb u (hn _ hu η hη).1 η (hn _ hu η hη).2.1

/-- **`P3AllMatchesL2` for the centred nuisance model** with the atoms `((cnNuisAtoms_KU Cs Cn A).withL2Spec R).withL2Local
R dl Sig`, `R = cnRepJU Cs`, every `Cs`, `Cn`. -/
theorem cnRepJ_allMatchesL2_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) :
    P3AllMatchesL2 ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig))
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.kl_law n u)
    (fun calU H'' _ hN => cnRepJ_nuisField_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A
      calU H'' (hN.mono fun n hn u hu η hη => (hn u hu η hη).1))

/-- **`P3AllMatchesL2` for the REML atoms** (`withReml` changes only the criterion `Lreml`). -/
theorem cnRepJ_allMatchesL2_reml_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) {k : ℕ → ℕ}
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ) (hAc : ∀ n, Function.Injective (Ac n).mulVec) :
    P3AllMatchesL2 ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        ((((cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig).withReml
          (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc))
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.kl_law n u)
    (fun calU H'' _ hN => cnRepJ_nuisField_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A
      calU H'' (hN.mono fun n hn u hu η hη => (hn u hu η hη).1))

/-- **`P3LkKLMat` for the centred nuisance model** (input `hkl` of `centNuis_jointbeta_reduce`), atoms of `cnRepJU Cs`:
`p3LkKLMat_of_l2` with the whitening `centNuisRep_whitensU` and `cnRepJ_allMatchesL2_KU`. -/
theorem cnRepJ_lkKLMat_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (nobs : ℕ → ℝ) :
    P3LkKLMat ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)) nobs
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData :=
  p3LkKLMat_of_l2 nobs (centNuisRep_whitensU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) rfl rfl
    (cnRepJ_allMatchesL2_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A dl Sig)

/-- **`P3RegMatchesL2` for the centred nuisance model with `cnRepJU Cs`, given joint `C¹` (`HC1on`) and measurability
(`RegDer`) on the near set × `H`** (see the module docstring). -/
theorem cnRepJ_regMatchesL2_of_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ)
    (A0 A : P3Atoms (p + 2) r N)
    (hEA : ∀ n u η, A.envE n u η →
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u.ofLp η)
    (hNA : ∀ n u η, A.nuis1 n u η →
      (cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A0).nuis1 n u η)
    (hC1 : (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HC1on
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H)
    (hDer : (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegDer
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)) :
    P3RegMatchesL2 ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  refine ⟨fun calU H'' h5 hE hN => ?_⟩
  have hN1 : ∀ᶠ n in atTop, ∀ u ∈ calU n, ∀ η ∈ H'',
      (cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A0).nuis1 n u η :=
    hN.mono fun n hn u hu η hη => hNA n u η (hn u hu η hη).1
  obtain ⟨C₀, h5', hW, hreg, hbdd, -⟩ := cnRepJ_nuisPack_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
    hDd hDd0 hgrid Cs
  have hsub : ∀ᶠ n in atTop, (fun n => {u | WithLp.toLp 2 u ∈ calU n}) n ×ˢ H'' ⊆
      cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n ×ˢ H :=
    hN1.mono fun n hn w hw => ⟨(hn _ hw.1 _ hw.2).1, (hn _ hw.1 _ hw.2).2.1⟩
  refine ⟨wN γ', C₀, d, cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm, h5', hW, hreg, ?_,
    P3Atoms.HN1on_of_withL2NuisOn A0 _ (wN γ') _ H _ Cn calU H'' hN1, ?_,
    L2Rep.HC1on_mono hsub hC1, ?_, L2Rep.RegDer_mono hsub hDer⟩
  · filter_upwards [hbdd, hN1] with n hb hn u hu η hη
    exact hb u (hn _ hu η hη).1 η (hn _ hu η hη).2.1
  · exact hE.mono fun n hn u hu η hη => hEA n _ η (hn _ hu η hη)
  · filter_upwards [hN1] with n hn u hu η hη x
    obtain ⟨-, -, hx⟩ := hn _ hu η hη
    obtain ⟨hd, -, Lm, hLm, hb⟩ := hx x
    have Hsub : H'' ⊆ H := fun e he => (hn _ hu e he).2.1
    have Usub : {v : Fin (p + 2) → ℝ | WithLp.toLp 2 v ∈ calU n} ⊆
        cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n := fun v hv => (hn _ hv η hη).1
    exact ⟨hd.mono Hsub, Lm, hLm.mono Usub, hb⟩

end kB

end MLEJets.Bridge
