import MLEJets.Bridge.CorMaternC5bD4Rates_52k

/-!
# `cor:matern`(b), `d = 4`, `ν` unknown: one step from the spectral moment (Thm 5(b)) pilot

Gap R3 closed. The paper-level unclipped clause `grid_paper_F_unknown_companion5b_U_51m` (one-step estimator from
the companion Theorem 5(b) pilot with fallback, on the true Gaussian likelihood) is instantiated for the Matérn
`(τ, a, β)` jet in `d = 4` (`matAssHS`, `matCentAssKi` on `mU4`, as `matern_d4_onestep_U_51q`; `Γ = gamma4 ρ₀`),
with the `J = 1` spectral-moment basis `b_j = (a_r + |ω|²)^{-(β'+j)}` about a reference range `a_r > 0`
(any `a_r > 0`), `e ≡ 1`, `ℓ ≡ 0`, `γ = (0, 2)`, `γR = 4`, `𝓑 = (2, hi)`, `hi > β₀`, and the link
`(μ₀ᶜ, μ₁, β) ↦ (log μ₀ᶜ, a_r - μ₁/(βμ₀ᶜ), β)`. Every hypothesis that is a property of `f` is discharged:
`RegC2` (`regC2_matern_d4`), `GridModelPaperEv` (`gridModelEv_mB1_52k`), `AssD` (`assD_mB1_52k`),
`LinkOK5b` (`linkOK5b_matern_d4_52k`); the taper is constructed from the paper's `D ⊆ cl(int D)`
(`exists_taper_interior_paper`, `K₀ = 1`, `c = 1/2`). Remaining hypotheses: the atoms `A` (data, no proof
content), the fallback value `b₀ ∈ 𝓑` of the ratio pilot (any; e.g. `b₀ = β₀` as in the `d ≤ 3` instance), the tuning range `d/(8β₀) < η < min(1/2, 1 - d/(4 min(γ₁, 2)))` (here `(1/(2β₀), 1/2)`, nonempty), and
the choice of `a_r`, `hi`.

* **`matern_d4_companion5b_U_52k`**: there is a taper `χ` in `int D` such that, with the 5(b) pilot, the one-step
  estimator (any admissible `Î`, or the true information at the pilot) is efficient: `Expand` and
  `⇒ N(0, (gamma4 ρ₀)⁻¹)` under the truth.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternC5bD4R52k

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternC5bD4

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option maxHeartbeats 12800000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: the one-step estimator from the spectral moment estimator (companion
Theorem 5(b) pilot, `J = 1` basis about `a_r`) attains the bound** (`grid_paper_F_unknown_companion5b_U_51m` for the
Matérn `(τ, a, β)` jet; `Γ = gamma4 ρ₀`, the `α²` coordinate with variance `16π²/{|D|β₀²log(1/h)}`,
`matern_d4_alpha2_bound`). Only the paper's conditions on `D` (`D ⊆ cl(int D)`): the taper is constructed. -/
theorem matern_d4_companion5b_U_52k {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi) {η : ℝ}
    (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2))) :
    ∃ (χ : Freq 4 → ℝ) (Lc : ℝ) (hLc : 0 < Lc) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
      (hχD : tsupport χ ⊆ interior Dd) (x₀ : Freq 4) (hx₀ : χ x₀ ≠ 0),
      type_of% (grid_paper_F_unknown_companion5b_U_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi) hη1 hη2
      (linkOK5b_matern_d4_52k ha hβ hDd0 N m hh hh1 htend (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi))) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  exact ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀,
    grid_paper_F_unknown_companion5b_U_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi) hη1 hη2
      (linkOK5b_matern_d4_52k ha hβ hDd0 N m hh hh1 htend (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi))⟩

/-- The tuning range of `η` in `matern_d4_companion5b_U_52k` is nonempty: `γ₁ = 2`, so it is `(1/(2β₀), 1/2)`. -/
theorem eta_range_nonempty_52k {β₀ : ℝ} (hβ : ((4 : ℕ) : ℝ) < 2 * β₀) :
    ∃ η : ℝ, ((4 : ℕ) : ℝ) / (8 * β₀) < η ∧
      η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)) := by
  have hg : C5b.gam1 mG1 4 = 2 := by simp [C5b.gam1, mG1]
  rw [hg]
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4] at hβ ⊢
  have hβ0 : 0 < β₀ := by linarith
  refine ⟨(4 / (8 * β₀) + 1 / 2) / 2, ?_, ?_⟩
  · have : 4 / (8 * β₀) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  · have : 4 / (8 * β₀) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    norm_num
    linarith

end MLEJets.Bridge.MaternC5bD4R52k
