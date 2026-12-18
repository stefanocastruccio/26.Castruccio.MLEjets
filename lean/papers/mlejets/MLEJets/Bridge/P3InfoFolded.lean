import MLEJets.Bridge.P3PcInfoLower
import MLEJets.Bridge.P3CovFolded
import MLEJets.Bridge.P3ChristDesignGrid
import MLEJets.Bridge.Part3ElemInputs

/-!
# Part 3: `thm:info` on the folded concrete model with both halves of D7 proved

`P3_thm_info_folded`: `Δ_h(I_h - J_h)Δ_h → 0` for the covariance data built from folded densities
(`P3FoldCov.toCovData`), the full grid design `G_h = hℤ^d ∩ D`, with D7 (`P3PcInfoInput`) **proved**: upper half
`p3PcInfoUpper_of_grid_periodic`, lower half `p3PcInfoLower_of_grid`. No named input (`P3PcInfoInput`, `hSig`,
`hdSig`, `hL2`, `P3ChristDesignR`) is left; the hypotheses are the analytic conditions on `F_h = (f_{ϑ₀})_h`, the
symbols `s_a` and the domain `D` (see the docstring of the theorem).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)


/-- **`thm:info` on the folded concrete model, D7 proved.** Hypotheses (besides the atoms `AssAB`, `AssC1` and the
norming `hΔ`): `F_h` satisfies the hypotheses of `lem:pc-facts` (`P3PcFactsHyp`) and (i)–(iv) of `sec:taper`
(`GridHyp`), is even and `Λ_h^*`-periodic, `F n 0 η₀ = F_h`, `dF n η₀ a = s_aF_h` on `C_h`; the design is the full
grid `hℤ^d ∩ D` (distinct points, every grid point of `D` is a design point) with `D` measurable, bounded,
`|D̄| > 0`, `|∂D| = 0`, `c_D = |D̄|(2π)^{-d}`; the symbols `s_a` are measurable, even, `|s_a| ≤ Km_{γ_a}` and
`|∇s_a| ≤ Km_{γ_a}m₁` on `{ω ∈ C_h : |ω| ≥ 1}`; `A ≥ 0`. The fields `lip`, `deriv` of `P3FoldCov` are part of `Cv`. -/
theorem P3_thm_info_folded (Cv : P3FoldCov q r d) (Aₜ : P3Atoms q r Cv.toCovData.N)
    (G : P3GridData (Cv.toCovData.toModel Aₜ) d)
    (hΔ : ∀ n a, Cv.toCovData.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hfm : Measurable G.f) (hgm : ∀ a, Measurable (G.g a))
    (Fh : ℝ → E → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg) {β Cf c0 CI : ℝ}
    (hFG : GridHyp Fh β Cf c0 CI)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω) (hper : ∀ n q ω, Fh (G.h n) (ω + dualPt (G.h n) q) = Fh (G.h n) ω)
    (hhG : G.h = Cv.h) (hF0 : ∀ n, Cv.F n 0 Cv.η0 = Fh (Cv.h n))
    (hdF : ∀ n a, ∀ ω ∈ (Ch (Cv.h n) : Set E),
      Cv.dF n Cv.η0 a ω = p3Sym G.h G.f G.g n a (WithLp.ofLp ω) * Fh (Cv.h n) ω)
    (hx : ∀ n, Function.Injective (Cv.x n))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hxg : ∀ n j, Cv.x n j ∈ Dd ∧ ∃ k : Fin d → ℤ, Cv.x n j = latticePt d (G.h n) k)
    (hcov : ∀ n (k : Fin d → ℤ), latticePt d (G.h n) k ∈ Dd → ∃ j, Cv.x n j = latticePt d (G.h n) k)
    (hFint : ∀ n, IntegrableOn (Fh (G.h n)) (Ch (G.h n)))
    (hsm : ∀ n a, Measurable (p3Sym G.h G.f G.g n a))
    (hse : ∀ n a ω, p3Sym G.h G.f G.g n a (-ω) = p3Sym G.h G.f G.g n a ω)
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym G.h G.f G.g n a ω| ≤ K * mEnv (G.h n) (G.γ a) ω)
    (s' : ℕ → Fin q → E → E →L[ℝ] ℝ)
    (hsd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (G.h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (fun ω : E => p3Sym G.h G.f G.g n a (WithLp.ofLp ω)) (s' n a y)
        {ω : E | ω ∈ Ch (G.h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (G.h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n a y‖ ≤ K * mEnv (G.h n) (G.γ a) (WithLp.ofLp y) * mEnv (G.h n) 1 (WithLp.ofLp y))
    (hcD : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d) (hA0 : 0 ≤ G.A)
    (hA : G.toGrid.AssAB (Cv.toCovData.toModel Aₜ).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((Cv.toCovData.toModel Aₜ).Δ n)
      ((Cv.toCovData.toModel Aₜ).Info n 0 (Cv.toCovData.toModel Aₜ).η0 -
        G.toGrid.Jw n 0 (Cv.toCovData.toModel Aₜ).η0)) atTop (𝓝 0) := by
  have htend : Tendsto G.h atTop (𝓝 0) := hA.1.1
  -- the grid realization of `Σ`, `Σ'`
  have hSig : ∀ n, Cv.toCovData.Sig n 0 Cv.toCovData.η0 =
      specCov volume (Cv.x n) ((Ch (G.h n) : Set E).indicator (Fh (G.h n))) := fun n => by
    rw [hhG]; exact Cv.toCovData_hSig hF0 n
  have hdSig : ∀ n a, Cv.toCovData.dSig n Cv.toCovData.η0 a = specCov volume (Cv.x n)
      (fun ω => p3Sym G.h G.f G.g n a (WithLp.ofLp ω) * (Ch (G.h n) : Set E).indicator (Fh (G.h n)) ω) :=
    fun n a => by
      rw [hhG]; exact Cv.toCovData_hdSig (sym := p3Sym Cv.h G.f G.g)
        (fun n a ω hω => by simpa only [hhG] using hdF n a ω hω) n a
  -- the design as `j ↦ h m_j`
  choose m hm using fun n j => (hxg n j).2
  have hxm : ∀ n, Cv.x n = fun j => G.h n • zE (m n j) := fun n => funext fun j => by
    rw [hm n j, latticePt_eq_smul_zE]
  have hminj : ∀ n, Function.Injective (m n) := fun n j j' hjj => hx n (by rw [hxm n]; simp only [hjj])
  have hcov' : ∀ n (k : Fin d → ℤ), G.h n • zE k ∈ Dd → ∃ j, m n j = k := by
    intro n k hk
    rw [← latticePt_eq_smul_zE] at hk
    obtain ⟨j, hj⟩ := hcov n k hk
    refine ⟨j, smul_zE_injective (G.hh n).ne' ?_⟩
    simp only
    rw [← latticePt_eq_smul_zE, ← latticePt_eq_smul_zE, ← hm n j, hj]
  have hD0 : volume Dd ≠ 0 := by
    rw [← volume_closure_eq_of_frontier hDf]; intro h0; rw [h0] at hDd0; simp at hDd0
  have hcD' : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d := hcD
  refine P3_thm_info_concrete_norm_meas Cv.toCovData Aₜ G hΔ hfm hgm (fun henv _ => ?_) hA hC1
  rw [hcD']
  refine p3PcInfoInput_of_upper_lower ?_ ?_
  · exact p3PcInfoUpper_of_grid_periodic Fh hF hFe hper Cv.x hx hDd hDd0 hxg G.hh G.hh1 htend hFint hSig
      hdSig (fun n => Cv.pd n 0 Cv.η0) (fun n a => (Cv.Δ_pos n a).le) G.hγ hsm hK hsb
  · refine p3PcInfoLower_of_grid Fh hFG hF.grad hFe m hminj hDm hDd hD0 hDf hcov' G.hh htend
      (fun n => by rw [← hxm n]; exact hSig n) (fun n a => by rw [← hxm n]; exact hdSig n a)
      (fun n a => (Cv.Δ_pos n a).le) G.hγ hsm hse hK hsb s' hsd hsdb hA0 henv

end MLEJets.Bridge
