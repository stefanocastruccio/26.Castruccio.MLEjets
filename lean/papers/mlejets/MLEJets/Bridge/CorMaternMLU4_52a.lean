import MLEJets.Bridge.CorMaternKiii_52a
import MLEJets.Bridge.CorMaternD4ML_51q

/-!
# `cor:matern`, `ν` unknown, `d ≥ 4`: ML/REML/profile on `Θ ⊆ mU4` without `ass:K`(iii)

The ML clauses `matern_d{4,5}_globalmle{,_reml,_prof}_51q` (parameter set `Θ ⊆ mU4 = matU a₀ β₀ ∩ {τl < τ < τu,
βl < β}`) carried `ass:K`(iii) as the hypothesis `hKiii`. Since `mU4 ⊆ mBox4 τl τu (a₀/2) (2a₀) βl (β₀+1)`
(`mU4_sub_mBox4`), `hKiii` is discharged by `matKiiiBox_d4` / `matKiiiBox_d5` and `centKiii_mono`. Conclusions
verbatim (`type_of%` of the 51q clauses).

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

/-- `mU4 τl τu βl a₀ β₀ ⊆ mBox4 τl τu (a₀/2) (2a₀) βl (β₀+1)`. -/
lemma mU4_sub_mBox4 (τl τu βl a₀ β₀ : ℝ) : mU4 τl τu βl a₀ β₀ ⊆ mBox4 τl τu (a₀ / 2) (2 * a₀) βl (β₀ + 1) := by
  intro x ⟨hU, h1, h2, h3⟩
  obtain ⟨ha1, ha2⟩ := matU_a hU
  exact ⟨h1, h2, ha1, ha2, h3, (hU.2.2).2⟩

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: maximum likelihood** over a compact convex box `Θ ⊆ mU4` (true model, `Γ = gamma4 ρ₀`), with no `ass:K`(iii) hypothesis (`matKiiiBox_d4` on the box `mBox4 τl τu (a₀/2) (2a₀) βl (β₀+1) ⊇ mU4`). -/
theorem matern_d4_globalmle_52a {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d4 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs) :=
  grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d4 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: maximum likelihood** (`Γ = gramLim d β₀`), given `ass:K`(iii). -/
theorem matern_d5_globalmle_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d5 hd5 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs) :=
  grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d5 hd5 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: REML** (unknown linear mean), given `ass:K`(iii). -/
theorem matern_d4_globalmle_reml_52a {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_reml (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d4 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_reml (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d4 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: profile ML** (unknown linear mean), given `ass:K`(iii). -/
theorem matern_d4_globalmle_prof_52a {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_prof (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d4 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_prof (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d4 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: REML**, given `ass:K`(iii). -/
theorem matern_d5_globalmle_reml_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_reml (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d5 hd5 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_reml (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d5 hd5 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: profile ML**, given `ass:K`(iii). -/
theorem matern_d5_globalmle_prof_52a (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_prof (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d5 hd5 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_prof (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) (centKiii_mono (hΘU.trans (mU4_sub_mBox4 τl τu βl a₀ β₀)) (matKiiiBox_d5 hd5 (τl := τl) (τu := τu) (βu := β₀ + 1) ha (half_pos ha) (by linarith) hβl hβlo hDd0 hh hh1 htend)) nobs X hX Ac hspan hk

end MLEJets.Bridge.MaternD4U
