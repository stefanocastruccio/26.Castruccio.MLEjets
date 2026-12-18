import MLEJets.Bridge.P3InfoFolded
import MLEJets.Bridge.P3FoldCovAB
import GaussianLean.Lattice.GridGeometry
import GaussianLean.Lattice.FoldQuotient
import MLEJets.GridTaper.FoldGridHyp

/-!
# `thm:info` / `thm:infoS` on the folded grid model from Assumptions A–B

`P3_thm_info_AB` composes `P3_thm_info_folded` (D7 proved, both halves) with the concrete covariance data
`P3FoldModelAB.toFoldCov` (fields `lip`, `deriv`, `pd` from Assumptions A–B). Discharged here: `F_h = (f_{ϑ₀,η₀})_h`
(`hF0`, `hdF`), `lem:pc-facts` for `F_h` (`p3PcFactsHyp_foldE_euclid`, from the `ω`-gradient bound of Assumption B at
the base point), evenness of `F_h` and `s_a` (from evenness of `f_{ϑ₀,η₀}` and `∂_af_{ϑ₀,η₀}`), periodicity of `F_h`
(`foldE_add_dual`), measurability of `f`, `∂_af`, `s_a`, integrability of `F_h` on `C_h`, injectivity of the design, and
the lattice form of the design (the design is the full grid `hℤ^d ∩ D`, one hypothesis `hgrid`).
Round 30: `GridHyp F_h` (`lem:fold`(1), `gridHyp_foldE`; `GridHyp` now asks (i), (iii), (iv) for `0 < h ≤ 1`),
`|s_a| ≤ Km_{γ_a}` and the gradient bound of `s_a` (`lem:fold`(3), `foldSym_bounds`, quotient rule) from (B1)–(B2) at
`θ₀`, and the atom `AssAB` (from Assumptions A–B, `h → 0`, `γ_a ≤ d/2`). Left: identifications of the grid data `G`
with the model (`G.h`, `G.f`, `G.g`, `G.γ`, `G.s`, `G.gω`), the norming `Δ`, `c_D`, `0 ≤ G.A`, and `AssC1`
(the first part of Assumption C).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:info` on the folded grid model from Assumptions A–B.** For `thm:infoS` take `M.fθ` the noisy density. -/
theorem P3_thm_info_AB (M : P3FoldModelAB q r d) (Aₜ : P3Atoms q r M.toFoldCov.toCovData.N)
    (G : P3GridData (M.toFoldCov.toCovData.toModel Aₜ) d)
    (hΔ : ∀ n a, M.toFoldCov.toCovData.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hhG : G.h = M.h) (hGf : G.f = M.fθ (M.ϑ0, M.η0)) (hGg : G.g = fun a => M.dθ (M.ϑ0, M.η0) a)
    -- Assumption B, `ω`-gradient at the base point
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    -- evenness of the spectral density and its derivatives at the base point
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    -- Assumption B (B2), `ω`-gradient of `∂_af` at the base point
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hGγ : G.γ = M.γ)
    -- the domain and the design `G_h = hℤ^d ∩ D`
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    (hcD : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d) (hA0 : 0 ≤ G.A)
    -- the grid regime `h → 0` and `γ_a ≤ d/2` (Assumption B)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hGs : G.s = M.s) (hGgω : G.gω M.η0 = g') (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((M.toFoldCov.toCovData.toModel Aₜ).Δ n)
      ((M.toFoldCov.toCovData.toModel Aₜ).Info n 0 (M.toFoldCov.toCovData.toModel Aₜ).η0 -
        G.toGrid.Jw n 0 (M.toFoldCov.toCovData.toModel Aₜ).η0)) atTop (𝓝 0) := by
  have hηs : M.ηs M.η0 = M.η0 := by unfold P3FoldModelAB.ηs; rw [ite_eq_left M.mem0]
  have hx : ∀ n, Function.Injective (M.toFoldCov.x n) := fun n i j hij =>
    M.hm n (smul_zE_injective (M.hh n).ne' hij)
  have hfm : Measurable G.f := hGf ▸ M.fθ_meas _ M.mem0
  have hgm : ∀ a, Measurable (G.g a) := fun a => hGg ▸ M.dθ_meas _ M.mem0 a
  -- lem:fold(1): `GridHyp` for `F_h`
  obtain ⟨hlo', hhi'⟩ := M.sup_bounds M.mem0
  have hc' : 0 < M.c * (max 1 √d) ^ (-M.s) :=
    mul_pos M.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hFG := gridHyp_foldE hc' hlo' hhi' M.hAB.s_gt (M.fθ_meas _ M.mem0)
  -- lem:fold(3): bounds on `s_a` and its gradient (quotient rule)
  have hw1 : ∀ η : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ ≤ wEnv 1 η := fun η => by
    unfold wEnv
    rw [rpow_neg_one]
    have : ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := by simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : E)
    exact inv_anti₀ (by positivity) (by linarith)
  have hf0 : ∀ η, 0 ≤ M.fθ (M.ϑ0, M.η0) η := M.f_nonneg M.mem0
  set A' := max M.A Aω with hA'
  have hA'0 : 0 ≤ A' := le_max_of_le_left M.hAB.A_nonneg
  have hgb : ∀ a η, |M.dθ (M.ϑ0, M.η0) a η| ≤ A' * wEnv (M.γ a) η * M.fθ (M.ϑ0, M.η0) η := fun a η =>
    (M.hAB.d1 _ M.mem0 a η).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (euclidW_le_wEnv (M.hAB.γ_nonneg a) η) (by positivity) hA'0) (hf0 η))
  have hg'b : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ A' * wEnv (M.γ a) η * wEnv 1 η * M.fθ (M.ϑ0, M.η0) η := fun a η hη =>
    (hgω' a η hη).trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul (le_max_right _ _) (euclidW_le_wEnv (M.hAB.γ_nonneg a) η) (by positivity) hA'0) (hw1 η)
      (by positivity) (mul_nonneg hA'0 (wEnv_nonneg _ _))) (hf0 η))
  have hsym : ∀ n a, _ := fun n a => foldSym_bounds (h := M.h n) (A := A') (Af := Aω) (γ := M.γ a)
    hc' hlo' hhi' M.hAB.s_gt (M.hAB.γ_nonneg a) (M.hh n) hA'0 hAω (fun η _ => hfω η)
    (fun η _ => (hfω' η).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw1 η) hAω) (hf0 η)))
    (hgω a) (hgb a) (hg'b a)
  -- Assumptions A–B as the grid atom `AssAB`
  have hA : G.toGrid.AssAB (M.toFoldCov.toCovData.toModel Aₜ).η0 := by
    refine ⟨⟨hhG ▸ hh0, hGγ ▸ hγd⟩, ?_⟩
    show P3DensB G.f G.g (G.gω M.η0) G.γ G.s
    rw [hGf, hGg, hGgω, hGγ, hGs]
    exact ⟨_, M.C, A', hc', hA'0, M.hAB.s_gt, hlo', hhi', fun a => ⟨hgω a, hgb a, hg'b a⟩⟩
  have hS : ∀ n a, p3Sym G.h G.f G.g n a =
      fun x => foldSum (M.h n) (M.dθ (M.ϑ0, M.η0) a) x / foldSum (M.h n) (M.fθ (M.ϑ0, M.η0)) x := by
    intro n a; funext x; unfold p3Sym; rw [hhG, hGf, hGg]
  set K := A' * (2 + Aω) with hKdef
  have hK : 0 ≤ K := by positivity
  have hsb : ∀ n a ω, |p3Sym G.h G.f G.g n a ω| ≤ K * mEnv (G.h n) (G.γ a) ω := fun n a ω => by
    rw [hS, hGγ, hhG]
    refine ((hsym n a).1 ω).trans (mul_le_mul_of_nonneg_right ?_ (mEnv_nonneg _ _ _))
    nlinarith
  set s' : ℕ → Fin q → E → E →L[ℝ] ℝ := fun n a y => fderiv ℝ (fun ω : E => p3Sym G.h G.f G.g n a (WithLp.ofLp ω)) y
  have hsd' : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (G.h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivAt (fun ω : E => p3Sym G.h G.f G.g n a (WithLp.ofLp ω)) (s' n a y) y ∧
        ‖s' n a y‖ ≤ K * mEnv (G.h n) (G.γ a) (WithLp.ofLp y) * mEnv (G.h n) 1 (WithLp.ofLp y) := by
    intro n a y hy
    rw [hhG] at hy
    have hyn := norm_ofLp_le_of_mem_Ch hy.1 (M.hh n)
    have hy0 : WithLp.ofLp y ≠ 0 := by
      intro h0
      have : y = 0 := by simpa using congrArg (WithLp.toLp 2) h0
      have h2 := hy.2; rw [this, norm_zero] at h2; linarith
    obtain ⟨D, hD, hDb⟩ := (hsym n a).2 _ hyn hy0
    have hD' : HasFDerivAt (fun ω : E => p3Sym G.h G.f G.g n a (WithLp.ofLp ω)) (D.comp ofLpCLM) y := by
      rw [hS]; exact hD.comp y ofLpCLM.hasFDerivAt
    have he : s' n a y = D.comp ofLpCLM := hD'.fderiv
    refine ⟨he ▸ hD', ?_⟩
    rw [he, hGγ, hhG, mEnv_eq_wEnv (M.hh n) hyn, mEnv_eq_wEnv (M.hh n) hyn]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans (hDb.trans ?_)
    have := wEnv_nonneg (M.γ a) (WithLp.ofLp y); have := wEnv_nonneg 1 (WithLp.ofLp y)
    rw [hKdef]
  have hsd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (G.h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (fun ω : E => p3Sym G.h G.f G.g n a (WithLp.ofLp ω)) (s' n a y)
        {ω : E | ω ∈ Ch (G.h n) ∧ 1 ≤ ‖ω‖} y := fun n a y hy => (hsd' n a y hy).1.hasFDerivWithinAt
  have hsdb := fun n a y hy => (hsd' n a y hy).2
  have hF := p3PcFactsHyp_foldE_euclid M.hAB.c_pos (M.hAB.lo _ M.mem0) (M.hAB.hi _ M.mem0) M.hAB.s_gt hAω
    (M.fθ_meas _ M.mem0) hfω hfω'
  refine P3_thm_info_folded M.toFoldCov Aₜ G hΔ hfm hgm _ hF hFG (fun h ω => foldE_neg_of_even hfe ω)
    (fun n k ω => foldE_add_dual _ _ k ω) hhG (fun n => ?_) (fun n a ω hω => ?_) hx hDm hDd hDd0 hDf
    (fun n j => ⟨(hgrid n _).2 ⟨j, rfl⟩, M.m n j, by rw [hhG, latticePt_eq_smul_zE]; rfl⟩)
    (fun n k hk => ?_) (fun n => ?_) (fun n a => ?_) (fun n a ω => ?_) hK hsb s' hsd hsdb hcD hA0 hA hC1
  · show foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) = _
    have : M.ptS n 0 M.η0 = (M.ϑ0, M.η0) := by
      unfold P3FoldModelAB.ptS; rw [M.pt_zero, hηs, ite_eq_left M.mem0]
    rw [this]; rfl
  · show foldE (M.h n) (M.dθ (M.ϑ0, M.ηs M.η0) a) ω = _
    rw [hηs]
    have hpos : foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω ≠ 0 := by
      have hb := M.sup_bounds M.mem0
      exact (foldSum_pos (mul_pos M.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _))
        hb.1 hb.2 M.hAB.s_gt (M.hh n) _).ne'
    have := dF_eq_p3Sym_mul_foldE (h := M.h) (f := M.fθ (M.ϑ0, M.η0)) (g := fun a => M.dθ (M.ϑ0, M.η0) a) n a ω hpos
    rw [hhG, hGf, hGg]; exact this
  · rw [hhG, latticePt_eq_smul_zE] at hk
    obtain ⟨j, hj⟩ := (hgrid n k).1 hk
    exact ⟨j, by rw [hhG, latticePt_eq_smul_zE, ← hj]; rfl⟩
  · rw [hhG]; exact M.integrableOn_foldE M.mem0 n
  · unfold p3Sym; exact (measurable_foldSum (hgm a) _).div (measurable_foldSum hfm _)
  · unfold p3Sym; rw [hGf, hGg]
    simp only [foldSum_neg_of_even hfe, foldSum_neg_of_even (hde a)]

end MLEJets.Bridge
