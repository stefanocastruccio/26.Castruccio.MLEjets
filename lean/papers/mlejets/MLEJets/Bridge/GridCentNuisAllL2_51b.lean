import MLEJets.Bridge.GridCentNuisHypN51b
import MLEJets.Bridge.GridCentNuisPack50j
import MLEJets.Bridge.P3AllMatchesL2N

/-!
# `P3AllMatchesL2` and `P3LkKLMat` for the centred nuisance model with the atoms of `cnRepJ`

For the centred nuisance model `centNuisCov` with the atoms `((cnNuisAtoms Cs Cn A).withL2Spec R).withL2Local R dl Sig`
(`R = cnRepJ Cs`, nuisance atoms of `GridCentNuisHypN51b`):

* **`cnRepJ_allMatchesL2`**: `P3AllMatchesL2` (spectral fields by `P3AllMatchesL2.of_l2Spec`, the Gaussian KL identity
  `P3CovData.kl_law`, the (N) field from the nuisance atoms with `cnRepJ_nuisPack`: (F5), `HW`, `RegEnv`, and `BddOn`,
  `HN1on` on `calU × H''` for every `calU`, `H''` on which the skeleton's (N) holds);
* **`cnRepJ_allMatchesL2_reml`**: the same for the REML atoms `(·).withReml` (only `Lreml` changes);
* **`cnRepJ_lkKLMat`**: `P3LkKLMat` (the input `hkl` of `centNuis_jointbeta_reduce`) via `p3LkKLMat_of_l2` and the
  whitening `centNuisRep_whitens`.

Inputs: Assumption H (`AssHS`), Assumptions E–F at `η₀` (inside `AssHS`), `Dd` bounded with `vol(closure Dd) > 0`, grid
points in `Dd`. No `Cs` lower bound is needed here.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnAll

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **The (N) field of `P3AllMatchesL2`** for any atoms whose `nuis1` are those of `cnNuisAtoms_K Cs Cn A`. -/
theorem cnRepJ_nuisField_K (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N)
    (calU : ℕ → Set (P3Vec (p + 2))) (H'' : Set (P3Vec r))
    (hN : ∀ᶠ n in atTop, ∀ u ∈ calU n, ∀ η ∈ H'',
      (cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).nuis1 n u η) :
    ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF5 C₀ d' ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HW w ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegEnv w ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).BddOn
        (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HN1on w
        (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' := by
  obtain ⟨C₀, h5, hW, hreg, hbdd, -⟩ := cnRepJ_nuisPack_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
    hDd hDd0 hgrid Cs
  refine ⟨wN γ', C₀, d, h5, hW, hreg, ?_, P3Atoms.HN1on_of_withL2NuisOn A _ (wN γ') _ H _ Cn calU H'' hN⟩
  filter_upwards [hbdd, hN] with n hb hn u hu η hη
  exact hb u (hn _ hu η hη).1 η (hn _ hu η hη).2.1

/-- **The (N) field of `P3AllMatchesL2`** for any atoms whose `nuis1` are those of `cnNuisAtoms Cs Cn A`. -/
theorem cnRepJ_nuisField {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N)
    (calU : ℕ → Set (P3Vec (p + 2))) (H'' : Set (P3Vec r))
    (hN : ∀ᶠ n in atTop, ∀ u ∈ calU n, ∀ η ∈ H'',
      (cnNuisAtoms hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).nuis1 n u η) :
    ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF5 C₀ d' ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HW w ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegEnv w ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).BddOn
        (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HN1on w
        (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' := by
  apply cnRepJ_nuisField_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`P3AllMatchesL2` for the centred nuisance model** with the atoms `((cnNuisAtoms_K Cs Cn A).withL2Spec R).withL2Local
R dl Sig`, `R = cnRepJ Cs`, every `Cs`, `Cn`. -/
theorem cnRepJ_allMatchesL2_K (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) :
    P3AllMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig))
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.kl_law n u)
    (fun calU H'' _ hN => cnRepJ_nuisField_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A
      calU H'' (hN.mono fun n hn u hu η hη => (hn u hu η hη).1))

/-- **`P3AllMatchesL2` for the centred nuisance model** with the atoms `((cnNuisAtoms Cs Cn A).withL2Spec R).withL2Local
R dl Sig`, `R = cnRepJ Cs`, every `Cs`, `Cn`. -/
theorem cnRepJ_allMatchesL2 {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) :
    P3AllMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig))
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  apply cnRepJ_allMatchesL2_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`P3AllMatchesL2` for the REML atoms** (`withReml` changes only the criterion `Lreml`). -/
theorem cnRepJ_allMatchesL2_reml_K (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) {k : ℕ → ℕ}
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ) (hAc : ∀ n, Function.Injective (Ac n).mulVec) :
    P3AllMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        ((((cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig).withReml
          (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc))
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.kl_law n u)
    (fun calU H'' _ hN => cnRepJ_nuisField_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A
      calU H'' (hN.mono fun n hn u hu η hη => (hn u hu η hη).1))

/-- **`P3AllMatchesL2` for the REML atoms** (`withReml` changes only the criterion `Lreml`). -/
theorem cnRepJ_allMatchesL2_reml {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) {k : ℕ → ℕ}
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ) (hAc : ∀ n, Function.Injective (Ac n).mulVec) :
    P3AllMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        ((((cnNuisAtoms hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig).withReml
          (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc))
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  apply cnRepJ_allMatchesL2_reml_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`P3LkKLMat` for the centred nuisance model** (input `hkl` of `centNuis_jointbeta_reduce`), atoms of `cnRepJ Cs`:
`p3LkKLMat_of_l2` with the whitening `centNuisRep_whitens` and `cnRepJ_allMatchesL2_K`. -/
theorem cnRepJ_lkKLMat_K (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (nobs : ℕ → ℝ) :
    P3LkKLMat ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)) nobs
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData :=
  p3LkKLMat_of_l2 nobs (centNuisRep_whitens hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) rfl rfl
    (cnRepJ_allMatchesL2_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A dl Sig)

/-- **`P3LkKLMat` for the centred nuisance model** (input `hkl` of `centNuis_jointbeta_reduce`), atoms of `cnRepJ Cs`:
`p3LkKLMat_of_l2` with the whitening `centNuisRep_whitens` and `cnRepJ_allMatchesL2`. -/
theorem cnRepJ_lkKLMat {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (nobs : ℕ → ℝ) :
    P3LkKLMat ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)) nobs
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData := by
  apply cnRepJ_lkKLMat_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

end cnAll

end MLEJets.Bridge
