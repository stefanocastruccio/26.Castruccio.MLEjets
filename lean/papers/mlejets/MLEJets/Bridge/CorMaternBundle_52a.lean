import MLEJets.Bridge.CorMaternKiii_52a
import MLEJets.Bridge.CorMaternPaper_51q
import MLEJets.Bridge.CorMaternInfoLamU_52a
import MLEJets.Bridge.CorMaternMLU4_52a

/-!
# `cor:matern`, `ν` unknown, `d ≥ 4`: ML/REML/profile on the paper box without `ass:K`(iii)

Gap R1 of `cor_matern_paper_51q` is closed by `matKiiiBox_d4` / `matKiiiBox_d5` (`CorMaternKiii_52a`). The box clauses
`matern_d{4,5}_globalmle{,_reml,_prof}_box_52a` have the conclusions of the 51q box clauses verbatim (`type_of%`),
with every hypothesis a paper assumption (box `0 < al < a₀ < au`, `d/2 < βl < β₀ < βu`, `τl < τ₀ < τu`; compact convex
`Θ ⊆` box, neighbourhood of `ϑ₀`; bounded measurable `D`, `|D̄| > 0`, `|∂D| = 0`; `0 < hₙ ≤ 1`, `hₙ → 0`).

**`cor_matern_paper_52a`**: the 51q bundle together with `matKiiiBox_d4`, `matKiiiBox_d5`, the six box clauses
without `hKiii`, the six `Θ ⊆ mU4` ML/REML/profile clauses without `hKiii` (`CorMaternMLU4_52a`), and the
unclipped information/minimax clauses `matern_d{3,4,5}_infoLam_U_52a` (review M1).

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

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(b), `d = 4`, `ν` unknown: ML on any compact convex `Θ ⊆ mBox4`, with no `ass:K`(iii) hypothesis (R1 closed by `matKiiiBox_d4`). -/
theorem matern_d4_globalmle_box_52a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (nobs : ℕ → ℝ) :
    type_of% (matern_d4_globalmle_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d4 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs) :=
  matern_d4_globalmle_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d4 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(c), `d ≥ 5`, `ν` unknown: ML on the paper box, with no `ass:K`(iii) hypothesis (R1 closed by `matKiiiBox_d5`). -/
theorem matern_d5_globalmle_box_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (nobs : ℕ → ℝ) :
    type_of% (matern_d5_globalmle_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d5 hd5 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs) :=
  matern_d5_globalmle_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d5 hd5 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(b), `d = 4`, `ν` unknown: REML on any compact convex `Θ ⊆ mBox4`, with no `ass:K`(iii) hypothesis (R1 closed by `matKiiiBox_d4`). -/
theorem matern_d4_globalmle_reml_box_52a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d4_globalmle_reml_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d4 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  matern_d4_globalmle_reml_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d4 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(c), `d ≥ 5`, `ν` unknown: REML on the paper box, with no `ass:K`(iii) hypothesis (R1 closed by `matKiiiBox_d5`). -/
theorem matern_d5_globalmle_reml_box_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d5_globalmle_reml_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d5 hd5 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  matern_d5_globalmle_reml_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d5 hd5 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(b), `d = 4`, `ν` unknown: profile likelihood on any compact convex `Θ ⊆ mBox4`, with no `ass:K`(iii) hypothesis (R1 closed by `matKiiiBox_d4`). -/
theorem matern_d4_globalmle_prof_box_52a {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d4_globalmle_prof_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d4 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  matern_d4_globalmle_prof_box_51q ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d4 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- `cor:matern`(c), `d ≥ 5`, `ν` unknown: profile likelihood on the paper box, with no `ass:K`(iii) hypothesis (R1 closed by `matKiiiBox_d5`). -/
theorem matern_d5_globalmle_prof_box_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (matern_d5_globalmle_prof_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d5 hd5 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  matern_d5_globalmle_prof_box_51q hd5 ha hal hβ hβl hτl hτu hal0 hau0 hβlo hβhi N hN h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU (centKiii_mono hΘU (matKiiiBox_d5 hd5 ha hal (hal0.trans hau0) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

end MLEJets.Bridge.MaternD4U

namespace MLEJets.Bridge

/-- **`cor:matern` bundle**: the 51q bundle (with its conjunct for
`MaternNuisD3.grid_paper_F_unified_matern_companion_paperD` instantiated: in `cor_matern_paper_51q` that name was
unqualified and became an auto-bound implicit hypothesis, so the 51q conjunct was vacuous), `ass:K`(iii) for the `(τ, a, β)` jet on every paper box
(`d = 4` and `d ≥ 5`), the box ML/REML/profile clauses for `d = 4`, `d ≥ 5`, `ν` unknown, with no
`ass:K`(iii) hypothesis (on any paper box and on `Θ ⊆ mU4`), and the information/minimax clauses with `ν` unknown on the true (unclipped) model. -/
theorem cor_matern_paper_52a :
    (type_of% (@cor_matern_paper_51q _ @MaternNuisD3.grid_paper_F_unified_matern_companion_paperD)) ∧
    (type_of% @MaternD4U.matKiiiBox_d4) ∧ (type_of% @MaternD4U.matKiiiBox_d5) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_box_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_box_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_reml_box_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_reml_box_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_prof_box_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_prof_box_52a) ∧
    (type_of% @MaternNuisD3.matern_d3_infoLam_U_52a) ∧ (type_of% @MaternD4U.matern_d4_infoLam_U_52a) ∧
    (type_of% @MaternD4U.matern_d5_infoLam_U_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_reml_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_prof_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_reml_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_prof_52a) :=
  ⟨@cor_matern_paper_51q _ @MaternNuisD3.grid_paper_F_unified_matern_companion_paperD, @MaternD4U.matKiiiBox_d4, @MaternD4U.matKiiiBox_d5,
    @MaternD4U.matern_d4_globalmle_box_52a, @MaternD4U.matern_d5_globalmle_box_52a, @MaternD4U.matern_d4_globalmle_reml_box_52a, @MaternD4U.matern_d5_globalmle_reml_box_52a, @MaternD4U.matern_d4_globalmle_prof_box_52a, @MaternD4U.matern_d5_globalmle_prof_box_52a,
    @MaternNuisD3.matern_d3_infoLam_U_52a, @MaternD4U.matern_d4_infoLam_U_52a, @MaternD4U.matern_d5_infoLam_U_52a,
    @MaternD4U.matern_d4_globalmle_52a, @MaternD4U.matern_d5_globalmle_52a, @MaternD4U.matern_d4_globalmle_reml_52a, @MaternD4U.matern_d4_globalmle_prof_52a, @MaternD4U.matern_d5_globalmle_reml_52a, @MaternD4U.matern_d5_globalmle_prof_52a⟩

end MLEJets.Bridge
