import MLEJets.Bridge.ConcreteP3Atoms
import MLEJets.Bridge.P3PcInfoUpper

/-!
# `thm:info` on the concrete grid model with the upper half of D7 proved

`P3_thm_info_concrete_upper`: `P3_thm_info_concrete_norm` with the named input `P3PcInfoInput` (D7) replaced by its
lower half `P3PcInfoLower` (`lem:pc-lower`) and the grid realization of the covariance (`Σₙ = Σ[F_h1_{C_h}]`,
`Σ'_{n,a} = Σ[s_aF_h1_{C_h}]` at distinct points, the folded `lem:trace`), the hypotheses of `lem:pc-facts`, the
local-mass inputs at every radius `R < π/h`, and the symbol bound `|s_a| ≤ Km_{γ_a}`
(`p3PcInfoUpper_of_grid`, `p3PcInfoInput_of_upper_lower`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid

variable {q r d : ℕ}

namespace P3CovData

variable (D : P3CovData q r)

/-- **`thm:info` on the concrete model and grid, upper half of D7 proved**: `Δ(I - J)Δ → 0`; remaining: the lower
half `P3PcInfoLower` (`lem:pc-lower`), `s_a ∈ L²(C_h)`, the grid realization and the inputs of `lem:pc-facts`. -/
theorem P3_thm_info_concrete_upper (A : P3Atoms q r D.N) (G : P3GridData (D.toModel A) d)
    (hΔ : ∀ n a, D.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0)))
    (Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (x : ∀ n, Fin (D.N n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (x n))
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {rc Cd : ℝ}
    (hdes : P3ChristDesignR Fh G.h (fun n => Finset.univ.image (x n)) Dd rc Cd)
    (htend : Tendsto G.h atTop (𝓝 0)) (hFint : ∀ n, IntegrableOn (Fh (G.h n)) (Ch (G.h n)))
    (hSig : ∀ n, D.Sig n 0 D.η0 = specCov volume (x n) ((Ch (G.h n) : Set _).indicator (Fh (G.h n))))
    (hdSig : ∀ n a, D.dSig n D.η0 a = specCov volume (x n)
      (fun ω => p3Sym G.h G.f G.g n a (WithLp.ofLp ω) * (Ch (G.h n) : Set _).indicator (Fh (G.h n)) ω))
    (hγ : ∀ a, 0 ≤ G.γ a) (hsm : ∀ n a, Measurable (p3Sym G.h G.f G.g n a))
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym G.h G.f G.g n a ω| ≤ K * mEnv (G.h n) (G.γ a) ω)
    (hcD : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hlow : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a))
        (fun n => (D.toModel A).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (D.toModel A).η0) G.γ G.s →
      P3PcInfoLower G.h G.f G.g G.γ (D.toModel A).Δ (N := (D.toModel A).N) (fun n u => D.Sig n u D.η0)
        (fun n a => D.dSig n D.η0 a) G.cD)
    (hA : G.toGrid.AssAB (D.toModel A).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((D.toModel A).Δ n)
      ((D.toModel A).Info n 0 (D.toModel A).η0 - G.toGrid.Jw n 0 (D.toModel A).η0)) atTop (𝓝 0) := by
  refine D.P3_thm_info_concrete_norm A G hΔ hL2 (fun hE hS => ?_) hA hC1
  refine p3PcInfoInput_of_upper_lower ?_ (hlow hE hS)
  rw [hcD]
  exact p3PcInfoUpper_of_grid (N := (D.toModel A).N) Fh hF hFe x hx hdes G.hh G.hh1 htend hFint hSig hdSig
    (fun n => D.Sig_pd n 0 D.η0) (fun n a => (D.Δ_pos n a).le) hγ hsm hK hsb

end P3CovData

end MLEJets.Bridge
