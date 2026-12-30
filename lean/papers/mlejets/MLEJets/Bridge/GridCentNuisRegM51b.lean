import MLEJets.Bridge.GridCentNuisRemlSide51b

/-!
# `P3RegMatchesL2` for the centred nuisance model with `cnRepJ`, from joint `C¹` and measurability on the near set

**`cnRepJ_regMatchesL2_of`**: `P3RegMatchesL2` for the centred nuisance model with any atoms whose (E) atom is
`R.Ept` and whose first (N) atom implies that of `cnNuisAtoms Cs Cn A` (both by `id` for
`((cnNuisAtoms Cs Cn A).withL2Spec R).withL2Local R dl Sig` and its REML version), `R = cnRepJ Cs`, **given** the
two `L²` side conditions on the near set × `H`:

* `R.HC1on cnNear H` (joint `C¹` of `r_{u,η}(x)` in `(u,η)` with a bounded, continuous, measurable derivative);
* `R.RegDer cnNear H cnLη` (measurability of `∂_u r` and `∂_η r` in `x`).

These two are NOT discharged here (they are regularity side conditions of the `L²` library, derivable from
Assumption H — `C²` of `L` in `(ϑ,η)` — but not written). Everything else is: (F5), `HW`, `RegEnv` (`cnRepJ_nuisPack`),
`BddOn`, `HN1on`, `HNmixOn` on `calU × H''` from the skeleton's (N) (the atoms of `GridCentNuisHypN51b` force
`calU ⊆ near set`, `H'' ⊆ H`), (E) from the skeleton's (E).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section mono

variable {q : ℕ} {Nn : Type*} [NormedAddCommGroup Nn] [NormedSpace ℝ Nn] {mm : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] {R : L2Rep q Nn mm X}

/-- `HC1on` passes to smaller sets. -/
theorem L2Rep.HC1on_mono {𝒰 𝒰' : ℕ → Set (Fin q → ℝ)} {H H'' : Set Nn}
    (hs : ∀ᶠ n in atTop, 𝒰' n ×ˢ H'' ⊆ 𝒰 n ×ˢ H) (h : R.HC1on 𝒰 H) : R.HC1on 𝒰' H'' := by
  filter_upwards [h, hs] with n hn hsn
  obtain ⟨Dj, B, h1, h2, h3, h4⟩ := hn
  exact ⟨Dj, B, fun x w hw => (h1 x w (hsn hw)).mono hsn, fun x => (h2 x).mono hsn,
    fun w hw => h3 w (hsn hw), fun x w hw => h4 x w (hsn hw)⟩

/-- `RegDer` passes to smaller sets. -/
theorem L2Rep.RegDer_mono {𝒰 𝒰' : ℕ → Set (Fin q → ℝ)} {H H'' : Set Nn}
    {Lη : ℕ → (Fin q → ℝ) → Nn → X → Nn →L[ℝ] ℝ}
    (hs : ∀ᶠ n in atTop, 𝒰' n ×ˢ H'' ⊆ 𝒰 n ×ˢ H) (h : R.RegDer 𝒰 H Lη) : R.RegDer 𝒰' H'' Lη := by
  filter_upwards [h, hs] with n hn hsn u hu η hη
  have := hsn (Set.mk_mem_prod hu hη)
  exact hn u this.1 η this.2

end mono

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnReg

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
/-- **`P3RegMatchesL2` for the centred nuisance model with `cnRepJ Cs`, given joint `C¹` (`HC1on`) and measurability
(`RegDer`) on the near set × `H`** (see the module docstring). -/
theorem cnRepJ_regMatchesL2_of_K (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ)
    (A0 A : P3Atoms (p + 2) r N)
    (hEA : ∀ n u η, A.envE n u η →
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u.ofLp η)
    (hNA : ∀ n u η, A.nuis1 n u η →
      (cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A0).nuis1 n u η)
    (hC1 : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HC1on
      (cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H)
    (hDer : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegDer
      (cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)) :
    P3RegMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  refine ⟨fun calU H'' h5 hE hN => ?_⟩
  have hN1 : ∀ᶠ n in atTop, ∀ u ∈ calU n, ∀ η ∈ H'',
      (cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A0).nuis1 n u η :=
    hN.mono fun n hn u hu η hη => hNA n u η (hn u hu η hη).1
  obtain ⟨C₀, h5', hW, hreg, hbdd, -⟩ := cnRepJ_nuisPack_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
    hDd hDd0 hgrid Cs
  have hsub : ∀ᶠ n in atTop, (fun n => {u | WithLp.toLp 2 u ∈ calU n}) n ×ˢ H'' ⊆
      cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n ×ˢ H :=
    hN1.mono fun n hn w hw => ⟨(hn _ hw.1 _ hw.2).1, (hn _ hw.1 _ hw.2).2.1⟩
  refine ⟨wN γ', C₀, d, cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm, h5', hW, hreg, ?_,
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
        cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n := fun v hv => (hn _ hv η hη).1
    exact ⟨hd.mono Hsub, Lm, hLm.mono Usub, hb⟩

/-- **`P3RegMatchesL2` for the centred nuisance model with `cnRepJ Cs`, given joint `C¹` (`HC1on`) and measurability
(`RegDer`) on the near set × `H`** (see the module docstring). -/
theorem cnRepJ_regMatchesL2_of {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ)
    (A0 A : P3Atoms (p + 2) r N)
    (hEA : ∀ n u η, A.envE n u η →
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u.ofLp η)
    (hNA : ∀ n u η, A.nuis1 n u η →
      (cnNuisAtoms hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs Cn A0).nuis1 n u η)
    (hC1 : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HC1on
      (cnNear hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) H)
    (hDer : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegDer
      (cnNear hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) H (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)) :
    P3RegMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  apply cnRepJ_regMatchesL2_of_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

end cnReg

end MLEJets.Bridge
