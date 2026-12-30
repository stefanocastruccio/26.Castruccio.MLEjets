import MLEJets.Bridge.L2ScoreUnifL4
import MLEJets.Bridge.UnifQuadOfScore
import MLEJets.Bridge.CovLogLikRay
import MLEJets.DeriveScoreWithinCore

/-!
# (d3) at `η₀` with unbounded (log) envelopes, `L²(C_h)` form

`thm:lk-main`(d3) on `H₁ = {η₀}`: the uniform quadratic approximation of the log-likelihood ratio on balls. The
route `lkSupMatWithin_l2` needs bounded symbols and envelopes (`BddOn`, `RegEnv`), which fail with unknown
smoothness. At a single nuisance value (d3) follows from the uniform score expansion along rays
(`AsymptoticStats.unifQuadApproxOn_of_unifScoreApprox`), and the uniform score expansion at `η₀` is available with
unbounded envelopes (`L2Rep.scoreUnifHS_L4`). The ray derivative of the log-likelihood comes from the Fréchet
differentiability of the whitened entries `E(v)ᵢₗ` (`hasFDerivAt_E_entry_L4`) through `Σ(v) = V(I+E(v))Vᵀ`
(`hasDerivAt_cj_ray`, `CovData.hasDerivAt_logLik_ray`).

* **`L2Rep.unifQuadApproxOn_base_L4`**: (d3) on `{η₀}` for the experiment of the covariance data, from the
  hypotheses of `scoreUnifHS_L4` (whitening, `LocalM`, `RegL4`, the `C²` of (E), `NuisCondEigen` at `η₀`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.DeriveScoreHS
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable {R : L2Rep q N m X} {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **(d3) on `{η₀}` with unbounded envelopes**: under the hypotheses of `scoreUnifHS_L4`, the log-likelihood
ratio of the experiment of `C` is uniformly quadratic on balls at `η₀`. -/
theorem unifQuadApproxOn_base_L4 {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hX : IsCovExper Xp C)
    (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hη0 : R.η₀ = C.η₀) (hL : R.LocalM) (hR : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    (hη : NuisCondEigen C R.η₀)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0)) :
    UnifQuadApproxOn (Pb Xp Xp.η₀) (fun n u η y => Xp.L n u η y - Xp.L n 0 η y) (fun n => Xp.Z n Xp.η₀)
      (fun n => Xp.Γ n Xp.η₀) {C.η₀} := by
  set W := whitened Xp C with hWdef
  set g := C.gEquiv with hg
  have hS : UnifScoreApprox (Pb W W.η₀) (fun n u ω => W.sc n u R.η₀ ω) (fun n => W.Z n W.η₀)
      (fun n => W.Γ n W.η₀) :=
    Exper.ScoreCubeWithin.unifScoreApprox (IsCovExper.isGaussianExper hX)
      (scoreUnifHS_L4 hX hd hW hL hR hC2 hη hc1).toWithin
  -- the ray derivative of the whitened log-likelihood
  have hray : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ z u, ‖u‖ ≤ T → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => W.L n (t • u) R.η₀ z) (W.sc n (t • u) R.η₀ z ⬝ᵥ u) t := by
    intro T
    filter_upwards [local_data_L4 hL hR T] with n hn z u hu t ht
    have htu : t • u ∈ GaussianLean.Skeleton.LK.qcube q T := by
      refine mem_cube_of_norm_le ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
    obtain ⟨hseg, hnb, hI⟩ := hn _ htu
    have hE : ∀ i l, HasFDerivAt (fun v => R.E n v i l) (l2MatDer (R.ν n) (R.φ n) (R.Dr n (t • u) R.η₀) i l)
        (t • u) := fun i l => hasFDerivAt_E_entry_L4 (hR.1 n) hseg hnb hI i l
    set G := fun i l => l2MatDer (R.ν n) (R.φ n) (R.Dr n (t • u) R.η₀) i l with hGdef
    have hrep : ∀ v, C.Sig n v R.η₀ = V n * (1 + R.E n v) * (V n)ᵀ := fun v => sig_eq_of_whitensAt hW n v
    have hpart : ∀ a, HasDerivAt (fun s : ℝ => C.Sig n (t • u + s • Pi.single a 1) R.η₀)
        (V n * dirMat G (Pi.single a 1) * (V n)ᵀ) 0 := fun a =>
      hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) G (t • u) a hrep hE
    have hray0 := hasDerivAt_cj_ray (V n) (fun v => C.Sig n v R.η₀) (R.E n) G u t hrep hE
    have hsum : V n * dirMat G u * (V n)ᵀ = ∑ a, u a • (V n * dirMat G (Pi.single a 1) * (V n)ᵀ) := by
      rw [dirMat_eq_sum_single, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum] at hray0
    have h := (C.hasDerivAt_logLik_ray n R.η₀ u t _ hpart hray0 ((g n).symm z)).sub_const
      (C.logLik n 0 R.η₀ ((g n).symm z))
    have eL : (fun s : ℝ => W.L n (s • u) R.η₀ z) =
        fun s => C.logLik n (s • u) R.η₀ ((g n).symm z) - C.logLik n 0 R.η₀ ((g n).symm z) := by
      funext s
      simp only [hWdef, whitened, rebase, experMap, hX.L_eq, hg]
    have esc : W.sc n (t • u) R.η₀ z = C.scoreField n (t • u) R.η₀ ((g n).symm z) := by
      simp only [hWdef, whitened, rebase, experMap, hX.sc_eq, hg]
    rw [eL, esc]
    exact h
  have hW0 : ∀ᶠ n in atTop, ∀ z, W.L n 0 R.η₀ z = 0 := Eventually.of_forall fun n z => by
    simp only [hWdef, whitened, rebase, experMap, sub_self]
  have hQ := unifQuadApproxOn_of_unifScoreApprox (G := fun n u z => W.L n u R.η₀ z) hW0 hray hS ({C.η₀} : Set N)
  -- transport back along `gₙ`
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hQ T ε hε) (fun _ => zero_le)
    fun n => ?_
  have hPb : Pb W W.η₀ n = (Pb Xp Xp.η₀ n).map (g n) := rfl
  rw [hPb, MeasurableEquiv.map_apply]
  refine measure_mono fun y hy => ?_
  obtain ⟨u, hu, η, hηs, hεu⟩ := hy
  rw [Set.mem_singleton_iff] at hηs
  subst hηs
  refine ⟨u, hu, C.η₀, rfl, ?_⟩
  have e1 : W.L n u R.η₀ (g n y) = Xp.L n u C.η₀ y - Xp.L n 0 C.η₀ y := by
    simp only [hWdef, whitened, rebase, experMap, hη0, hg, MeasurableEquiv.symm_apply_apply]
  have e2 : W.Z n W.η₀ (g n y) = Xp.Z n Xp.η₀ y := by
    simp only [hWdef, whitened, rebase, experMap, hg, MeasurableEquiv.symm_apply_apply]
  have e3 : W.Γ n W.η₀ = Xp.Γ n Xp.η₀ := rfl
  simp only at hεu ⊢
  rw [e1, e2, e3]
  exact hεu

end L2Rep

end MLEJets.Bridge
