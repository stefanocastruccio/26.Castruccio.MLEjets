import MLEJets.Bridge.GridCentNuisDom50n
import MLEJets.Bridge.GridCentNuisDom_K51d
import MLEJets.Bridge.GridCentNuisMixSym50m
import MLEJets.Bridge.GridCentNuisJF50j
import MLEJets.Bridge.GridCentNuisBaseB50j

/-!
# Atom-level (N) and `HypGlobalVerif` (branch `AssH ∧ AssH2`) for the centred nuisance model

* `P3Atoms.withL2NuisOn A R w 𝒰 H Lη Cn`: the (N) atoms read on an `L²` representation `R` with an `η`-derivative
  field `Lη` (paper: (N) of `sec:lk-hyp` on `𝒰ₙ × H`, pointwise in `x`):
  `nuis1 n u η`: `u ∈ 𝒰ₙ`, `η ∈ H`, `Lη` is `∂_η r_{u,·}(x)` within `H` at `η`, `|∂_η r| ≤ Cn w(ρ)`, and `v ↦ Lη n v η x` has a
  derivative within `𝒰ₙ` at `u` whose `a`-th column is bounded by `Mₐ w(ρ)` (`|∂_{u_a}∂_η r| ≤ Mₐ w'`);
  `nuis2 n u η`: `η ∈ H` and `|∂²_η r| ≤ Cn w(ρ)` (derivative of `Lη` within `H`).
* `P3Atoms.hypN_withL2NuisOn`: these atoms hold on `S × H` (`S` eventually in `𝒰`) from the `L²` statements
  `HNmixOn`, `HN2on` and a bound `‖Lη‖ ≤ C w`.
* `P3Atoms.HN1on_of_withL2NuisOn`: conversely, the atoms on `calU × H''` give `R.HN1on w calU H''` (the (N) part of
  the field `nuis` of `P3AllMatchesL2`).
* **`cnRepJ_hypN`**: atom-level `HypN S H` for the centred nuisance model with the atoms of `cnRepJ Cs`, `Cs ≥ C₀`,
  `S` eventually in the near set. Inputs: Assumption H (`AssHS`), thm:jointbeta's `|∂²_η log f| ≤ C w_{γ'}`
  (`AssH2S`), `H` convex with nonempty interior (thm:jointbeta, supp/part3.tex l.775).
* **`cnRepJ_globConcl`** / **`cnRepJ_hypGlobalVerif`**: `G.HypGlobalVerif nobs S H` for every grid structure `G` of that model, i.e. (F1),
  (F2), (E), (N) on `S × H` and (B) at every `η ∈ H`. Additional inputs: the uniformity clause of ass:H(ii)
  (`AssHSU`), the envelope system (Assumption G), `Nₙ ≥ 1`, the grid inside `Dd`.

The constant `Cs` of the envelopes `cnMe Cs` is taken `≥ C₀ = max(C_b, C_mix)` (`C_b` of `cnRepJ_hypE`, `C_mix` of
`cnRepJ_HNmixOn_near`), so all lower bounds on `Cs` used so far hold at once.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option autoImplicit false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section atoms

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **The (N) atoms read on an `L²` representation** `R` on `𝒰ₙ × H`, with `η`-derivative field `Lη`, nuisance
envelope `w` and constant `Cn` (pointwise in `x`; the other atoms are those of `A`). -/
noncomputable def P3Atoms.withL2NuisOn {N : ℕ → ℕ} (A : P3Atoms q r N) (R : L2Rep q (P3Vec r) N X) (w : ℝ → ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set (P3Vec r)) (Lη : ℕ → (Fin q → ℝ) → P3Vec r → X → P3Vec r →L[ℝ] ℝ)
    (Cn : ℝ) : P3Atoms q r N :=
  { A with
    nuis1 := fun n u η => u.ofLp ∈ 𝒰 n ∧ η ∈ H ∧ ∀ x,
      HasFDerivWithinAt (fun e => R.r n u.ofLp e x) (Lη n u.ofLp η x) H η ∧
      ‖Lη n u.ofLp η x‖ ≤ Cn * w (R.ρ n x) ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v η x) Lm (𝒰 n) u.ofLp ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * w (R.ρ n x)
    nuis2 := fun n u η => η ∈ H ∧ ∀ x, ∃ L2 : P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e => Lη n u.ofLp e x) L2 H η ∧ ‖L2‖ ≤ Cn * w (R.ρ n x) }

namespace P3Atoms

variable {N : ℕ → ℕ}

/-- **The (N) atoms on `S × H`** from `‖Lη‖ ≤ C₁ w`, `HNmixOn` and `HN2on` on `𝒰 × H` (`S ⊆ 𝒰` eventually), with
`Cn ≥ C₁, C₂`, `w ≥ 0`. -/
theorem hypN_withL2NuisOn (A : P3Atoms q r N) (R : L2Rep q (P3Vec r) N X) (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set (P3Vec r)) (Lη : ℕ → (Fin q → ℝ) → P3Vec r → X → P3Vec r →L[ℝ] ℝ)
    {C1 C2 Cn : ℝ} (h1 : C1 ≤ Cn) (h2 : C2 ≤ Cn)
    (hb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ‖Lη n u η x‖ ≤ C1 * w (R.ρ n x))
    (hmix : R.HNmixOn w 𝒰 H Lη)
    (hN2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ∃ L2 : P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e => Lη n u e x) L2 H η ∧ ‖L2‖ ≤ C2 * w (R.ρ n x))
    (S : ℕ → Set (P3Vec q)) (hS : ∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ 𝒰 n) :
    ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H,
      (A.withL2NuisOn R w 𝒰 H Lη Cn).nuis1 n u η ∧ (A.withL2NuisOn R w 𝒰 H Lη Cn).nuis2 n u η := by
  filter_upwards [hb, hmix, hN2, hS] with n hbn hmn hNn hSn u hu η hη
  have hu' := hSn u hu
  refine ⟨⟨hu', hη, fun x => ?_⟩, ⟨hη, fun x => ?_⟩⟩
  · obtain ⟨hd, Lm, hLm, hLb⟩ := hmn _ hu' η hη x
    exact ⟨hd, (hbn _ hu' η hη x).trans (mul_le_mul_of_nonneg_right h1 (hw _)), Lm, hLm, hLb⟩
  · obtain ⟨L2, hL2, hb2⟩ := hNn _ hu' η hη x
    exact ⟨L2, hL2, hb2.trans (mul_le_mul_of_nonneg_right h2 (hw _))⟩

/-- **(N) atoms give `HN1on`**: if the first-order atoms hold on `calU × H''`, then `R.HN1on w calU H''` (with the
same constant). Points `u` with some `η ∈ H''` force `H'' ⊆ H`, so derivatives within `H` restrict to `H''`. -/
theorem HN1on_of_withL2NuisOn (A : P3Atoms q r N) (R : L2Rep q (P3Vec r) N X) (w : ℝ → ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set (P3Vec r)) (Lη : ℕ → (Fin q → ℝ) → P3Vec r → X → P3Vec r →L[ℝ] ℝ)
    (Cn : ℝ) (calU : ℕ → Set (P3Vec q)) (H'' : Set (P3Vec r))
    (hN : ∀ᶠ n in atTop, ∀ u ∈ calU n, ∀ η ∈ H'', (A.withL2NuisOn R w 𝒰 H Lη Cn).nuis1 n u η) :
    R.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H'' := by
  refine ⟨Cn, hN.mono fun n hn u hu x => ⟨fun η => Lη n u η x, fun η hη => ?_⟩⟩
  have hsub : H'' ⊆ H := fun e he => (hn _ hu e he).2.1
  obtain ⟨-, -, hx⟩ := hn _ hu η hη
  obtain ⟨hd, hb, -⟩ := hx x
  exact ⟨hd.mono hsub, hb⟩

end P3Atoms

end atoms

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnHypN

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β| log(1/h) ≤ 1}` of the centred nuisance model. -/
abbrev cnNear : ℕ → Set (Fin (p + 2) → ℝ) := fun n =>
  {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
    |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}

/-- The (N) atoms of `cnRepJ Cs` on the near set × `H`, field `cnLη`, envelope `wN γ'`, constant `Cn`, on top of `A`. -/
noncomputable abbrev cnNuisAtoms (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) : P3Atoms (p + 2) r N :=
  A.withL2NuisOn (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) (wN γ')
    (cnNear hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) H (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Cn

/-- The near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β| log(1/h) ≤ K₀}` of the centred nuisance model. -/
abbrev cnNear_K (Knear : ℝ) : ℕ → Set (Fin (p + 2) → ℝ) := fun n =>
  {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
    |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}

/-- The (N) atoms of `cnRepJ Cs` on the near set × `H`, field `cnLη`, envelope `wN γ'`, constant `Cn`, on top of `A`. -/
noncomputable abbrev cnNuisAtoms_K (Knear : ℝ) (Cs Cn : ℝ) (A : P3Atoms (p + 2) r N) : P3Atoms (p + 2) r N :=
  A.withL2NuisOn (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) (wN γ')
    (cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Cn

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **Atom-level (N) for the centred nuisance model** (`lem:pc-nuis`(iii)): for `Cs ≥ C₀` there is `Cn` such that
for all atoms `A`, `dl`, `Sig` and `S` eventually in the near set, `HypN S H` holds for the model with the atoms
`((cnNuisAtoms_K Cs Cn A).withL2Spec R).withL2Local R dl Sig` (`R = cnRepJ Cs`). Inputs (all in the paper): Assumption H
(`AssHS`), `|∂²_η log f_{ϑ,η}| ≤ C w_{γ'}` (`AssH2S`, supp/part3.tex l.774), `H` convex with nonempty interior
(l.775). -/
theorem cnRepJ_hypN_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ)
      (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n) →
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypN S H := by
  obtain ⟨Cmix, hmix⟩ := cnRepJ_HNmixOn_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHc hHi
  obtain ⟨C1, hb⟩ := cnLη_norm_le_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHc hHi
  obtain ⟨C2', hN2⟩ := cnRepJ_HN2on_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear h2 0
  refine ⟨Cmix, max C1 C2', fun Cs hCs A dl Sig S hS => ?_⟩
  have hw : ∀ t, 0 ≤ wN γ' t := fun t => by unfold wN; exact Real.rpow_nonneg (by positivity) _
  exact P3Atoms.hypN_withL2NuisOn A (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) (wN γ') hw
    (cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
    (le_max_left C1 C2') (le_max_right C1 C2') hb (hmix Cs hCs) hN2 S hS

/-- **Atom-level (N) for the centred nuisance model** (`lem:pc-nuis`(iii)): for `Cs ≥ C₀` there is `Cn` such that
for all atoms `A`, `dl`, `Sig` and `S` eventually in the near set, `HypN S H` holds for the model with the atoms
`((cnNuisAtoms Cs Cn A).withL2Spec R).withL2Local R dl Sig` (`R = cnRepJ Cs`). Inputs (all in the paper): Assumption H
(`AssHS`), `|∂²_η log f_{ϑ,η}| ≤ C w_{γ'}` (`AssH2S`, supp/part3.tex l.774), `H` convex with nonempty interior
(l.775). -/
theorem cnRepJ_hypN (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ)
      (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNear hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n) →
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypN S H := by
  apply cnRepJ_hypN_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **The conclusion of `HypGlobalVerif` for the centred nuisance model** (proof of thm:jointbeta, U1: `lem:pc-nuis`
gives (F1), (F2), (E), (N) on `𝒰ₙ × H` and (B) at every `η ∈ H`). For `Cs ≥ C₀` there is `Cn` such that for all atoms
`A`, `dl` and every `S` eventually in the near set, the model with the atoms
`((cnNuisAtoms_K Cs Cn A).withL2Spec R).withL2Local R dl Sig_C` (`R = cnRepJ Cs`, `Sig_C` the covariance of
`centNuisCov`) satisfies (F1), (F2), (E), (N) on `S × H` and (B) at every `η ∈ H`. Inputs (all in the paper):
Assumption H with the uniformity clause of (ii) (`AssHSU`), `AssH2S` (l.774), `H` convex with nonempty interior
(l.775), the envelope system (Assumption G), `Nₙ ≥ 1` and the grid points `h·mₙ(j)` in `Dd`. -/
theorem cnRepJ_globConcl_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hN : ∀ n, 0 < N n)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNear_K hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n) →
      let M := (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_K hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl
          (fun n u e => (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e))
      M.HypF1 S H ∧ M.HypF2 H ∧ M.HypE S H ∧ M.HypN S H ∧ ∀ η ∈ H, M.baseB η := by
  have hH := hHU.toAssHS
  obtain ⟨Cb, -, hE⟩ := cnRepJ_hypE_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHU
  obtain ⟨Cm, Cn, hNN⟩ := cnRepJ_hypN_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) h2 hHc hHi
  refine ⟨max Cb Cm, Cn, fun Cs hCs A dl S hS => ⟨?_, ?_, ?_, ?_, fun η hη => ?_⟩⟩
  · exact cnRepJ_hypF1_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear Cs hN _ dl _ S
      (hS.mono fun n hn u hu => (hn u hu).2)
  · exact cnRepJ_hypF2 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs _ dl _ hES
  · exact hE Cs ((le_max_left _ _).trans hCs) _ dl _ S hS
  · exact hNN Cs ((le_max_right _ _).trans hCs) A dl _ S hS
  · exact centNuis_baseB hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)
      (cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A) dl hη

/-- **The conclusion of `HypGlobalVerif` for the centred nuisance model** (proof of thm:jointbeta, U1: `lem:pc-nuis`
gives (F1), (F2), (E), (N) on `𝒰ₙ × H` and (B) at every `η ∈ H`). For `Cs ≥ C₀` there is `Cn` such that for all atoms
`A`, `dl` and every `S` eventually in the near set, the model with the atoms
`((cnNuisAtoms Cs Cn A).withL2Spec R).withL2Local R dl Sig_C` (`R = cnRepJ Cs`, `Sig_C` the covariance of
`centNuisCov`) satisfies (F1), (F2), (E), (N) on `S × H` and (B) at every `η ∈ H`. Inputs (all in the paper):
Assumption H with the uniformity clause of (ii) (`AssHSU`), `AssH2S` (l.774), `H` convex with nonempty interior
(l.775), the envelope system (Assumption G), `Nₙ ≥ 1` and the grid points `h·mₙ(j)` in `Dd`. -/
theorem cnRepJ_globConcl (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hN : ∀ n, 0 < N n)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNear hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n) →
      let M := (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl
          (fun n u e => (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e))
      M.HypF1 S H ∧ M.HypF2 H ∧ M.HypE S H ∧ M.HypN S H ∧ ∀ η ∈ H, M.baseB η := by
  apply cnRepJ_globConcl_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`HypGlobalVerif` for the centred nuisance model, branch `AssH ∧ AssH2`**: `cnRepJ_globConcl_K` for every grid
structure `G` and `nobs` (the conclusion is proved outright; the premises `G.AssABunif`, `AssH ∧ AssH2` of
`HypGlobalVerif` are not used). -/
theorem cnRepJ_hypGlobalVerif_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hN : ∀ n, 0 < N n)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNear_K hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n) →
      ∀ (G : P3Grid ((centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms_K hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl
          (fun n u e => (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e))))
        (nobs : ℕ → ℝ), G.HypGlobalVerif nobs S H := by
  obtain ⟨C₀, Cn, hc⟩ := cnRepJ_globConcl_K hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHU h2 hHc hHi hN hDd hDd0
    hgrid hES
  exact ⟨C₀, Cn, fun Cs hCs A dl S hS G nobs _ _ => hc Cs hCs A dl S hS⟩

/-- **`HypGlobalVerif` for the centred nuisance model, branch `AssH ∧ AssH2`**: `cnRepJ_globConcl` for every grid
structure `G` and `nobs` (the conclusion is proved outright; the premises `G.AssABunif`, `AssH ∧ AssH2` of
`HypGlobalVerif` are not used). -/
theorem cnRepJ_hypGlobalVerif (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hN : ∀ n, 0 < N n)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ Cn : ℝ, ∀ Cs, C₀ ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n, u.ofLp ∈ cnNear hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n) →
      ∀ (G : P3Grid ((centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (((cnNuisAtoms hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A).withL2Spec
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl
          (fun n u e => (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e))))
        (nobs : ℕ → ℝ), G.HypGlobalVerif nobs S H := by
  apply cnRepJ_hypGlobalVerif_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

end cnHypN

end MLEJets.Bridge
