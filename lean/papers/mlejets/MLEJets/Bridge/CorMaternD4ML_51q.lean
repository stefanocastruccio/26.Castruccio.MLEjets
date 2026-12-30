import MLEJets.Bridge.CorMaternD4Unknown_51q
import MLEJets.Bridge.GridCentGlobalMLEU
import MLEJets.Bridge.GridCentRemlU50c
import MLEJets.Bridge.GridCentProfU50e

/-!
# `cor:matern`(b), `d ≥ 4`, `ν` unknown: maximum likelihood

Paper: `sections/part1.tex` l.76–77 ("with `ν` known or unknown, ... maximum likelihood attain[s] it"); the hypotheses
of thm:globalmle for the Matérn `(τ, a, β)` jet are `ex:globalmatern`, last paragraph (supp/part3.tex l.759–772:
"So Assumption K holds for the Matérn family in every dimension `d` with `ν` unknown ..., the range ... estimated
when `d ≥ 4`").

* **`matCentBandK`**: `ass:K`(ii) (band separation) for the `(τ, a, β)` jet on any `Θ ⊆ mU4`, from the
  range-uniform band separation `ncentBandK_box_nuis` (`lem:bandmatern`; the range enters only through `O(h²)`).
* **`matern_d4p_globalmle_51q`**: `grid_paper_globalmle_unknown_box` (global ML on the true unclipped model over a
  compact convex `Θ ⊆ mU4` around `ϑ₀`) for the Matérn `(τ, a, β)` jet, `d ≥ 4`, with E, F, `ass:K`(i), (ii), G
  discharged, for any Gram limit `Γ` (instances below). **Remaining input: `ass:K`(iii)** (`hKiii`, identifiability
  near the truth for the three-coordinate jet, `ex:globalmatern` l.761–770), not yet formalised for `p = 1`
  (it is formalised for the `(τ, β)` jet, `ncentKiii_box`).
* `matern_d4_globalmle_51q` (`Γ = gamma4 ρ₀`), `matern_d5_globalmle_51q` (`Γ = gramLim d β₀`), and the REML / profile
  versions `matern_d{4,5}_globalmle_{reml,prof}_51q` (unknown linear mean), same remaining input.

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

/-- **`ass:K`(ii) for the Matérn `(τ, a, β)` jet** on every `Θ ⊆ mU4`. -/
theorem matCentBandK (hd : 1 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβl : (d : ℝ) < 2 * βl)
    (hlo : βl < β₀) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    {Θ : Set (Jet 1)} (hΘ : Θ ⊆ mU4 τl τu βl a₀ β₀) :
    centBandK (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h := by
  set j : Jet 1 → Jet 0 := fun x => (x.1, (0 : Fin 0 → ℝ), x.2.2)
  have hjB : j '' Θ ⊆ nBox τl τu βl (β₀ + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hΘ hx
    exact ⟨⟨hx'.2.1, hx'.2.2.1⟩, mem_univ _, hx'.2.2.2, (hx'.1.2.2).2⟩
  have he₀ : 0 < (WithLp.toLp 2 (fun _ : Fin 1 => a₀) : P3Vec 1).ofLp 0 := by simpa using ha
  have hA : (WithLp.toLp 2 (fun _ : Fin 1 => a₀) : P3Vec 1).ofLp 0 ≤ 2 * a₀ := by simp; linarith
  obtain ⟨c, hc, hev⟩ := ncentBandK_box_nuis (d := d) hd he₀ hA (τ₀ := τ₀) hβl hlo (by linarith : β₀ < β₀ + 1)
    hh htend hjB
  refine ⟨c, hc, hev.mono fun n hn x hx hβ => ?_⟩
  have hxa := matU_a (hΘ hx).1
  have := hn (j x) ⟨x, hx, rfl⟩ (WithLp.toLp 2 (fun _ : Fin 1 => x.2.1 0)) (by simp; linarith)
    (by simp; linarith) hβ
  exact this

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: maximum likelihood** over a compact convex box `Θ ⊆ mU4` (true model, `Γ = gamma4 ρ₀`), given `ass:K`(iii) (`hKiii`). -/
theorem matern_d4_globalmle_51q {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (hKiii : centKiii (matL (d := 4)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs) :=
  grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: maximum likelihood** (`Γ = gramLim d β₀`), given `ass:K`(iii). -/
theorem matern_d5_globalmle_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (hKiii : centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs) :=
  grid_paper_globalmle_unknown_box (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: REML** (unknown linear mean), given `ass:K`(iii). -/
theorem matern_d4_globalmle_reml_51q {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (hKiii : centKiii (matL (d := 4)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h))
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
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_reml (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: profile ML** (unknown linear mean), given `ass:K`(iii). -/
theorem matern_d4_globalmle_prof_51q {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (hKiii : centKiii (matL (d := 4)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h))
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
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_prof (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (le_refl 4) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: REML**, given `ass:K`(iii). -/
theorem matern_d5_globalmle_reml_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (hKiii : centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h))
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
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_reml (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: profile ML**, given `ass:K`(iii). -/
theorem matern_d5_globalmle_prof_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mU4 τl τu βl a₀ β₀)
    (hKiii : centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h))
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
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_prof (AssE.mono (matern_assE (τ₀ := τ₀) ha hβ) (mU4_sub τl τu βl a₀ β₀))
      (AssF.mono (matern_assF (by omega : 4 ≤ d) ha) (mU4_sub τl τu βl a₀ β₀)) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) matL_logScale
      (matCentAssKi (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (by omega) N hN (0 : P3Vec 0) h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn (hΘU.trans (fun _ h => h))
      (matCentBandK (by omega) ha hβl hβlo hh htend hΘU) hKiii nobs X hX Ac hspan hk

end MLEJets.Bridge.MaternD4U
