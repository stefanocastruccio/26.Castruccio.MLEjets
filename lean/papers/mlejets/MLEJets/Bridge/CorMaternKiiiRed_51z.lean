import MLEJets.Bridge.CorMaternD4Box_51q
import MLEJets.Bridge.GridMaternKiii

/-!
# `cor:matern`, `ν` unknown, `d ≥ 4`: reduction of `ass:K`(iii) for the `(τ, a, β)` jet

Partial progress on the remaining gap R1 of `cor_matern_paper_51q` (`ass:K`(iii) for the three-coordinate jet).

* **`centKiii_mono`**: `ass:K`(iii) is inherited by subsets of the parameter set. Hence the per-`Θ` hypothesis
  `hKiii` of the box ML/REML/profile clauses reduces to **one** property of the Matérn family on the paper box,
  `matKiiiBox` (`centKiii matL ϑ₀ (mBox4 τl τu al au βl βu) h Δ_h`), independent of `Θ`.
* **`matern_d{4,5}_globalmle{,_reml,_prof}_box_51z`**: the box clauses with `hKiii` replaced by
  `matKiiiBox` (same conclusions, verbatim via `type_of%`).
* **`foldSum_exp_matL`, `foldRatio_matL`**: the folded Matérn density of the `(τ, a, β)` jet,
  `f_{ϑ,h}(ω) = e^τ ∑_q (a + |ω + 2πq/h|²)^{-β}`, and the ratio
  `f_{ϑ,h}/f_{ϑ₀,h} = e^{τ-τ₀} S_{a,β}/S_{a₀,β₀}` (the starting point of `ex:globalmatern` (iii) in
  `(β, a)`; the `(τ, β)` case is `foldSum_exp_nL`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- `ass:K`(iii) passes to subsets of the parameter set. -/
theorem centKiii_mono {p : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {Θ Θ' : Set (Jet p)} {h : ℕ → ℝ}
    {Δ : ℕ → Fin (p + 2) → ℝ} (hsub : Θ' ⊆ Θ) (hK : centKiii L x₀ Θ h Δ) : centKiii L x₀ Θ' h Δ := by
  intro C0 hC0
  obtain ⟨c, C1, hc, hev⟩ := hK C0 hC0
  exact ⟨c, C1, hc, hev.mono fun n hn v hv hδ => hn v (hsub hv) hδ⟩

/-- **The single remaining input R1**: `ass:K`(iii) for the Matérn `(τ, a, β)` jet on the paper box
`mBox4 τl τu al au βl βu`, with the norming `Δ_h = diag(J_h)^{-1/2}`. -/
def matKiiiBox (Dd : Set EE) (h : ℕ → ℝ) (τ₀ a₀ β₀ τl τu al au βl βu : ℝ) : Prop :=
  centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) (mBox4 τl τu al au βl βu) h
    (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h)

/-! ### The folded density of the `(τ, a, β)` jet -/

/-- `f_{ϑ,h}(ω) = e^τ ∑_q (a + |ω + 2πq/h|²)^{-β}` for `a > 0`. -/
lemma foldSum_exp_matL {x : Jet 1} (ha : 0 < x.2.1 0) (h : ℝ) (ω : Fin d → ℝ) :
    foldSum h (fun ξ => Real.exp (matL (d := d) x ξ)) ω =
      Real.exp x.1 * ∑' q, (x.2.1 0 + rhoH h ω q) ^ (-x.2.2) := by
  have e := foldSum_exp_nL (d := d) (e := WithLp.toLp 2 fun _ => x.2.1 0) ha h (x.1, (0 : Fin 0 → ℝ), x.2.2) ω
  simp only [matL_eq_nL]
  exact e

/-- The spectral ratio of the `(τ, a, β)` jet: `f_{ϑ,h}/f_{ϑ₀,h} = e^{τ-τ₀} S_{a,β}/S_{a₀,β₀}`. -/
lemma foldRatio_matL {x x₀ : Jet 1} (ha : 0 < x.2.1 0) (ha₀ : 0 < x₀.2.1 0) (h : ℝ) (ω : Fin d → ℝ) :
    foldSum h (fun ξ => Real.exp (matL (d := d) x ξ)) ω / foldSum h (fun ξ => Real.exp (matL (d := d) x₀ ξ)) ω =
      Real.exp (x.1 - x₀.1) * ((∑' q, (x.2.1 0 + rhoH h ω q) ^ (-x.2.2)) /
        ∑' q, (x₀.2.1 0 + rhoH h ω q) ^ (-x₀.2.2)) := by
  rw [foldSum_exp_matL ha, foldSum_exp_matL ha₀, Real.exp_sub]
  have := Real.exp_pos x₀.1
  field_simp

/-! ### The box ML clauses with the single input `matKiiiBox` -/

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(b), `d = 4`, `ν` unknown: ML on any compact convex `Θ ⊆ mBox4`, given `matKiiiBox` only. -/
theorem matern_d4_globalmle_box_51z {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKbox : matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu)
    (nobs : ℕ → ℝ) :
    type_of% (matern_d4_globalmle_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs) :=
  matern_d4_globalmle_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(c), `d ≥ 5`, `ν` unknown: ML on the paper box, given `matKiiiBox` only. -/
theorem matern_d5_globalmle_box_51z (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKbox : matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu)
    (nobs : ℕ → ℝ) :
    type_of% (matern_d5_globalmle_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs) :=
  matern_d5_globalmle_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(b), `d = 4`, `ν` unknown: REML on any compact convex `Θ ⊆ mBox4`, given `matKiiiBox` only. -/
theorem matern_d4_globalmle_reml_box_51z {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKbox : matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d4_globalmle_reml_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk) :=
  matern_d4_globalmle_reml_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(c), `d ≥ 5`, `ν` unknown: REML on the paper box, given `matKiiiBox` only. -/
theorem matern_d5_globalmle_reml_box_51z (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKbox : matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d5_globalmle_reml_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk) :=
  matern_d5_globalmle_reml_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(b), `d = 4`, `ν` unknown: profile likelihood on any compact convex `Θ ⊆ mBox4`, given `matKiiiBox` only. -/
theorem matern_d4_globalmle_prof_box_51z {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKbox : matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d4_globalmle_prof_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk) :=
  matern_d4_globalmle_prof_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(c), `d ≥ 5`, `ν` unknown: profile likelihood on the paper box, given `matKiiiBox` only. -/
theorem matern_d5_globalmle_prof_box_51z (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKbox : matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d5_globalmle_prof_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk) :=
  matern_d5_globalmle_prof_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU hKbox) nobs X hX Ac hspan hk

end MLEJets.Bridge.MaternD4U
