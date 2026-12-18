import MLEJets.Bridge.P3InfoEnv
import MLEJets.Bridge.P3InfoFolded

/-!
# Part 3: `thm:info` on the folded grid model with a general envelope

`P3_thm_info_folded_env`: the analogue of `P3_thm_info_folded` in which the symbol envelopes `m_{γ_a}` are replaced
by an arbitrary envelope family `Me n a` (nonnegative, continuous, bounded for each `n`) forming envelope systems
`(Me_a, Δ_{aa})` (`GridEnvSys`), with `|s_a| ≤ KMe_a`, `|∇s_a| ≤ KMe_am₁` on `{ω ∈ C_h : |ω| ≥ 1}`, and the norming
`Δ_h = diag(J_h)^{-1/2}`. Both halves of D7 are proved (`p3PcInfoUpperE_of_grid_periodic`,
`p3PcInfoLowerE_of_grid`) and assembled by `tendsto_info_of_inputE`. This is the route of `thm:infoS`
(`sec:unknown`), where `Me_β = Λ̄_h` is logarithmic and unbounded in `h`.
The symbols are an arbitrary stage-dependent family `S n a` (round 34c; `S = p3Sym h f g` recovers the folded
`(g_a)_h/f_h`), so the centred `s_β = (κ_hf)_h/f_h`, `κ_h = ∂_β log f + 2log(1/h)`, is covered; `J_h = p3JmatS h S c_D`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A measurable function bounded on the cube `C_h` lies in `L²(C_h)`. -/
lemma memLp_two_gridCube_of_bound {s : (Fin d → ℝ) → ℝ} (hs : Measurable s) {hh B : ℝ} (hB : ∀ ω, |s ω| ≤ B) :
    MemLp s 2 (volume.restrict (gridCube (d := d) hh 0)) := by
  haveI : IsFiniteMeasure (volume.restrict (gridCube (d := d) hh 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_gridCube_ne_top _ _).lt_top⟩
  exact MemLp.of_bound hs.aestronglyMeasurable B (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hB ω)

/-- **`thm:info` on the folded grid model, general envelope.** `Δ_h(I_h - J_h)Δ_h → 0` with
`J_h = (c_D/2)∫_{C_h}s sᵀ` (`p3Jmat`), `c_D = |D̄|(2π)^{-d}`, `Δ_h = diag(J_h)^{-1/2}`, for the covariance data of
folded densities (`P3FoldCov`) on the full grid `hℤ^d ∩ D`. -/
theorem P3_thm_info_folded_env (Cv : P3FoldCov q r d) (Aₜ : P3Atoms q r Cv.toCovData.N)
    {S : ℕ → Fin q → (Fin d → ℝ) → ℝ}
    (Fh : ℝ → E → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg) {β Cf c0 CI : ℝ}
    (hFG : GridHyp Fh β Cf c0 CI)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω) (hper : ∀ n q ω, Fh (Cv.h n) (ω + dualPt (Cv.h n) q) = Fh (Cv.h n) ω)
    (hh : ∀ n, 0 < Cv.h n) (hh1 : ∀ n, Cv.h n ≤ 1) (htend : Tendsto Cv.h atTop (𝓝 0))
    (hF0 : ∀ n, Cv.F n 0 Cv.η0 = Fh (Cv.h n))
    (hdF : ∀ n a, ∀ ω ∈ (Ch (Cv.h n) : Set E),
      Cv.dF n Cv.η0 a ω = S n a (WithLp.ofLp ω) * Fh (Cv.h n) ω)
    (hx : ∀ n, Function.Injective (Cv.x n))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hxg : ∀ n j, Cv.x n j ∈ Dd ∧ ∃ k : Fin d → ℤ, Cv.x n j = latticePt d (Cv.h n) k)
    (hcov : ∀ n (k : Fin d → ℤ), latticePt d (Cv.h n) k ∈ Dd → ∃ j, Cv.x n j = latticePt d (Cv.h n) k)
    (hFint : ∀ n, IntegrableOn (Fh (Cv.h n)) (Ch (Cv.h n)))
    (hsm : ∀ n a, Measurable (S n a))
    (hse : ∀ n a ω, S n a (-ω) = S n a ω)
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    (hMb : ∀ n, ∃ B, ∀ a ω, Me n a ω ≤ B)
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |S n a ω| ≤ K * Me n a ω)
    (s' : ℕ → Fin q → E → E →L[ℝ] ℝ)
    (hsd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (Cv.h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (fun ω : E => S n a (WithLp.ofLp ω)) (s' n a y)
        {ω : E | ω ∈ Ch (Cv.h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (Cv.h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n a y‖ ≤ K * Me n a (WithLp.ofLp y) * mEnv (Cv.h n) 1 (WithLp.ofLp y))
    {A : ℝ} (hA0 : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) Cv.h (fun n => Me n a) (fun n => Cv.Δ n a) A)
    (hΔ : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (Cv.h n) 0, S n a ω * S n a ω ∧
      Cv.Δ n a = ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (Cv.h n) 0, S n a ω * S n a ω) ^ (-(1 : ℝ) / 2)) :
    Tendsto (fun n => P3norm ((Cv.toCovData.toModel Aₜ).Δ n)
      ((Cv.toCovData.toModel Aₜ).Info n 0 (Cv.toCovData.toModel Aₜ).η0 -
        p3JmatS Cv.h S ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) := by
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hc := Cv.toCovData.isCovAt_toModel Aₜ
  have hSig : ∀ n, Cv.toCovData.Sig n 0 Cv.toCovData.η0 =
      specCov volume (Cv.x n) ((Ch (Cv.h n) : Set E).indicator (Fh (Cv.h n))) := fun n =>
    Cv.toCovData_hSig hF0 n
  have hdSig : ∀ n a, Cv.toCovData.dSig n Cv.toCovData.η0 a = specCov volume (Cv.x n)
      (fun ω => S n a (WithLp.ofLp ω) * (Ch (Cv.h n) : Set E).indicator (Fh (Cv.h n)) ω) :=
    fun n a => Cv.toCovData_hdSig (sym := S) hdF n a
  -- `s_a ∈ L²(C_h)`
  have hm : ∀ n a, MemLp (S n a) 2 (volume.restrict (gridCube (d := d) (Cv.h n) 0)) := by
    intro n a
    obtain ⟨B, hB⟩ := hMb n
    exact memLp_two_gridCube_of_bound (hsm n a) fun ω =>
      (hsb n a ω).trans (mul_le_mul_of_nonneg_left (hB a ω) hK)
  -- (e3)
  have he3 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ a, ∀ ω : Fin d → ℝ, Cv.Δ n a * Me n a ω ≤ δ := by
    intro δ hδ
    rw [Filter.eventually_all]; intro a; exact (henv a).e3b δ hδ
  -- the design as `j ↦ h m_j`
  choose m hmj using fun n j => (hxg n j).2
  have hxm : ∀ n, Cv.x n = fun j => Cv.h n • zE (m n j) := fun n => funext fun j => by
    rw [hmj n j, latticePt_eq_smul_zE]
  have hminj : ∀ n, Function.Injective (m n) := fun n j j' hjj => hx n (by rw [hxm n]; simp only [hjj])
  have hcov' : ∀ n (k : Fin d → ℤ), Cv.h n • zE k ∈ Dd → ∃ j, m n j = k := by
    intro n k hk
    rw [← latticePt_eq_smul_zE] at hk
    obtain ⟨j, hj⟩ := hcov n k hk
    refine ⟨j, smul_zE_injective (hh n).ne' ?_⟩
    simp only
    rw [← latticePt_eq_smul_zE, ← latticePt_eq_smul_zE, ← hmj n j, hj]
  have hD0 : volume Dd ≠ 0 := by
    rw [← volume_closure_eq_of_frontier hDf]; intro h0; rw [h0] at hDd0; simp at hDd0
  refine tendsto_info_of_inputE (M := Cv.toCovData.toModel Aₜ) hc hcD hm hΔ he3 ?_
  refine p3PcInfoInputE_of_upper_lower ?_ ?_
  · exact p3PcInfoUpperE_of_grid_periodic Fh hF hFe hper Cv.x hx hDd hDd0 hxg hh hh1 htend hFint hSig
      hdSig (fun n => Cv.pd n 0 Cv.η0) (fun n a => (Cv.Δ_pos n a).le) hMb hsm hK hsb
  · exact p3PcInfoLowerE_of_grid Fh hFG hF.grad hFe m hminj hDm hDd hD0 hDf hcov' hh htend
      (fun n => by rw [← hxm n]; exact hSig n) (fun n a => by rw [← hxm n]; exact hdSig n a)
      (fun n a => (Cv.Δ_pos n a).le) hMe0 hMec hMb hsm hse hK hsb s' hsd hsdb hA0 henv

end MLEJets.Bridge
