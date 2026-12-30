import MLEJets.Bridge.ComposeCore
import MLEJets.Bridge.IdentifyP2
import MLEJets.GaussianP23Eigen
import MLEJets.GaussianB
import MLEJets.DeriveScoreWithinCore

/-!
# Composition of the two bridges for the Part 2 skeleton (`P2LkMain`, fields `a` and `c`)

**Generic transfer from a representation** (used for Part 2 and Part 3). For covariances `Σₙ(u)` at a base point,
represented by `F : FinRep` in the coordinates of a square root `Vₙ` (`Vₙ⁻¹Σₙ(u)Vₙ⁻ᵀ = I + Φᵀdiag(r_u)Φ`), with
`Σ'ₐ` the derivative of `t ↦ Σₙ(teₐ)` at `0`:
* `lanCond_of_rep_gen`: `F.LocalM` gives (H1)–(H3) and `‖D‖ → 0` for `E(u) = BΣ(u)Bᵀ - I`, `Dₐ = BΣ'ₐBᵀ`, for any
  whitening `B` (`BΣ(0)Bᵀ = I`);
* `nuisConds_of_rep_gen`: `F.HypCM … η` and (E) at `(0,η)` give the spectral, trace, score and `W`-invariant
  information conditions for `W = B₀Bη⁻¹`, `D' = BηΣ'(η)Bηᵀ`, `D = B₀Σ'(η₀)B₀ᵀ` (`B₀`, `Bη` whitenings at `η₀`, `η`).
The consistency identity `Vₙ⁻¹Σ'ₐVₙ⁻ᵀ = B_a` is proved (`FinRep.beta_eq_of_deriv`), not assumed.

**Part 2.** The model `M : P2Model q r` is the paper's Gaussian model at `η₀` (`P2IsCovAt M Sig dSig`,
`IdentifyP2`). The paper's hypotheses in finite whitened form:
* `P2PaperHyp0 M Sig dSig F V`: `F` represents `Σₙ(u) = Sig n u` in the coordinates of `Vₙ` (`VₙVₙᵀ = Σₙ(0)`),
  `F.η₀ = η₀`, `Δₙₐ Σ'ₐ` is the derivative of `t ↦ Σₙ(teₐ)` (local coordinates `u = Δ⁻¹(ϑ - ϑ₀)`, so
  `∂_{u_a} = Δₙₐ∂_{ϑ_a}`), and `F.LocalM`;
* `P2PaperHypNuis M SigN dSigN F V η`: for the covariances `SigN n u η = Σₙ(ϑ₀ + Δu, η)` and their `u`-derivatives
  `dSigN n η a`: `F.HypCM … η`, (E) at `(0,η)`, the representation identity at `η` in the same coordinates
  (`Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ`), the derivative property, positive definiteness, and (B) at `η`
  (a representation `F'` of `Σₙ(·,η)` with `F'.LocalM`).

**Identification at `η` (`P2IdentAt`, proved).** `P2IsCovAt` identifies the model only at `η₀`. At a general
`η`, the library's `P2Model.GaussianCAtEigen` needs, besides matrix conditions, that `M` is Gaussian at `η` in the
builder's sense (`P2Model.IsGaussianAt` with the `η₀`-whitened data `zₙ = Σ₀^{-1/2}y`, `Wₙ = Σ₀^{-1/2}Σ_η^{1/2}`,
`E'ₙ(u) = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I`, `D'ₙₐ = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}`), that the data are a measurable
function of `zₙ`, and the two cross-score identities (`P2IdentAt`). `P2IsCovModel M Sig dSig SigN dSigN` says that `M`
is the paper's Gaussian model at **every** nuisance value (laws `N(0,Σₙ(0,η))` of the data under `P_{ϑ₀,η}`, the
model's covariances `M.Sig = SigN` (so the skeleton's pathwise log-likelihood is the Gaussian one), score and
information at `(ϑ₀,η)` given by the Gaussian formulas, and the score/information links at every `(u,η)`; a modelling
assumption, not a consequence of `P2IsCovAt`), and
`P2IsCovModel.identAt` proves `P2IdentAt` from it at every `η` (the Part 2 analogue of
`IsCovExper.isGaussianExperAt`; generic lemmas `inv_apply_wdata`, `whiten_change_mul_transpose`, `map_wdata_gen`,
`score_whiten_gScore`).

**Link to the skeleton's atoms (`P2RepMatches`, `hcond_of_p2RepMatches`).** The skeleton's `HypC` is stated with opaque
atoms (`sigD`, `bessel`, `envE`, `specLo`/`specHi`, `lowFreq`, `nuis1`, `baseB`, …); `P2RepMatches` reads each as its finite
form for `F` (as `RepMatches` for Part 1) and `hcond_of_p2RepMatches` derives `∀ η, M.HypC nobs η → P2PaperHypNuis … η`,
which replaces the hypothesis `hcond` in `p2LkMain_of_paperHyps` and the `_paper` theorems.

Results: `p2GaussCond0_of_paperHyps` (field `a` conditions), `p2GaussianCAtEigen_of_paperHyps` (field `c` conditions),
`P2IsCovModel.identAt`, `hcond_of_p2RepMatches`, `p2LkMain_of_paperHyps`, and `P2_thm_nugget_paper`.

**Moved**: `P2_thm_part2_b_paper` and `P2_prop_nlbeta_ab_paper` (field `b`, and `d1` for the former) are in the leaf
module `MLEJets.DeriveP23Paper`, where the analysis inputs ((d3), Step 1, Step 2, `P2Model.InfoUnif`) are derived.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats (gLogLik gScore gInfo gInfo_apply gRem)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### Generic transfer from a representation -/

section Generic

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

/-- **Part (a) conditions from a representation** (generic): if `F` represents `Σₙ(u)` in the coordinates of `Vₙ`
(`VₙVₙᵀ = Σₙ(0)`, `Vₙ⁻¹Σₙ(u)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,F.η₀})Φ`), `Σ'ₐ` is the derivative of `t ↦ Σₙ(teₐ)` at `0`, and
`F.LocalM`, then for any whitening `Bₙ` (`BₙΣₙ(0)Bₙᵀ = I`), `E(u) = BΣ(u)Bᵀ - I`, `Dₐ = BΣ'ₐBᵀ` satisfy (H1)–(H3)
and `‖Dₐ‖ → 0`. -/
theorem lanCond_of_rep_gen (F : FinRep q N m) (Sig : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dS : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (V B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0)
    (hrep : ∀ n u, (V n)⁻¹ * Sig n u * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀))
    (hB : ∀ n, B n * Sig n 0 * (B n)ᵀ = 1)
    (hd : ∀ n a, HasDerivAt (fun t : ℝ => Sig n (t • Pi.single a 1)) (dS n a) 0) (hL : F.LocalM) :
    LANCond (fun n u => B n * Sig n u * (B n)ᵀ - 1) (fun n a => B n * dS n a * (B n)ᵀ) ∧
      ∀ a, Tendsto (fun n => ‖B n * dS n a * (B n)ᵀ‖) atTop (𝓝 0) := by
  have hQ : ∀ n, IsOrth (B n * V n) := fun n => isOrth_whiten (hB n) (hV n).2
  have hE0 : ∀ᶠ n in atTop, F.Ept n 0 F.η₀ := by
    filter_upwards [hL.2.2.2 0] with n hn
    exact hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl
  have hBe := F.beta_eq_of_deriv (η := F.η₀) (fun n u _ => Sig n u) (fun n _ a => dS n a) V hrep
    (fun n a => hd n a) hE0
  refine lanCond_of_conj F hL (fun n => B n * V n) hQ (fun n u => ?_) ?_
  · show B n * Sig n u * (B n)ᵀ - 1 = cj _ (symMat (F.Φ n) (F.r n u F.η₀))
    rw [show symMat (F.Φ n) (F.r n u F.η₀) = (V n)⁻¹ * Sig n u * ((V n)⁻¹)ᵀ - 1 by rw [hrep]; abel, cj_sub,
      cj_one (hQ n), cj, conj_cancel (hV n).1]
  · filter_upwards [hBe] with n hn a
    show B n * dS n a * (B n)ᵀ = cj _ (F.Beta n a F.η₀)
    rw [← hn a, cj, conj_cancel (hV n).1]

/-- **Part (c) conditions from a representation** (generic). Let `F` represent the covariances `Σₙ(u) = Sig0 n u`
at `η₀ = F.η₀` and `Σₙ(u,η) = SigE n u` at `η` in the coordinates of `Vₙ` (`VₙVₙᵀ = Σₙ(0)`), with derivatives
`dS0`, `dSE` (`t ↦ Σ(teₐ)` at `0`), whitenings `Bₙ` at `η₀` and `Bηₙ` at `η`, the hypotheses of (c) at `η`
(`F.HypCM`) and (E) at `(0,η)`. Then with `Wₙ = BₙBηₙ⁻¹`, `D'ₙₐ = BηΣ'ₐ(η)Bηᵀ`, `Dₙₐ = BΣ'ₐ(η₀)Bᵀ`: `W` is
invertible, and the spectral, trace, score and `W`-invariant information conditions hold (`nuisConds_of_conj`). -/
theorem nuisConds_of_rep_gen (F : FinRep q N m) {lam : ∀ n, Fin (F.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N}
    (h : F.HypCM lam w C₀ d η) (Sig0 SigE : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dS0 dSE : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (V B Bη : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig0 n 0)
    (hrep0 : ∀ n u, (V n)⁻¹ * Sig0 n u * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀))
    (hrepη : ∀ n u, (V n)⁻¹ * SigE n u * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u η))
    (hB : ∀ n, B n * Sig0 n 0 * (B n)ᵀ = 1) (hBη : ∀ n, Bη n * SigE n 0 * (Bη n)ᵀ = 1)
    (hd0 : ∀ n a, HasDerivAt (fun t : ℝ => Sig0 n (t • Pi.single a 1)) (dS0 n a) 0)
    (hdη : ∀ n a, HasDerivAt (fun t : ℝ => SigE n (t • Pi.single a 1)) (dSE n a) 0)
    (hEη : ∀ᶠ n in atTop, F.Ept n 0 η)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (D' D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hWdef : ∀ n, W n = B n * (Bη n)⁻¹) (hD'def : ∀ n a, D' n a = Bη n * dSE n a * (Bη n)ᵀ)
    (hDdef : ∀ n a, D n a = B n * dS0 n a * (B n)ᵀ) :
    (∀ n, IsUnit (W n).det) ∧
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) ∧
    (∃ C' : ℝ, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C') ∧
    (∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D n a)ᵀ *
      ((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D n a)).trace) atTop (𝓝 0)) := by
  have hQ : ∀ n, IsOrth (B n * V n) := fun n => isOrth_whiten (hB n) (hV n).2
  have hE0 : ∀ᶠ n in atTop, F.Ept n 0 F.η₀ := by
    filter_upwards [h.1.2.2.2 0] with n hn
    exact hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl
  have hB0e := F.beta_eq_of_deriv (η := F.η₀) (fun n u _ => Sig0 n u) (fun n _ a => dS0 n a) V hrep0
    (fun n a => hd0 n a) hE0
  have hBηe := F.beta_eq_of_deriv (η := η) (fun n u _ => SigE n u) (fun n _ a => dSE n a) V hrepη
    (fun n a => hdη n a) hEη
  have hηu : ∀ n, IsUnit (Bη n).det := fun n => isUnit_det_of_whiten (hBη n)
  have key : ∀ n (X : Matrix (Fin (m n)) (Fin (m n)) ℝ),
      W n * (Bη n * X * (Bη n)ᵀ) * (W n)ᵀ = B n * X * (B n)ᵀ := fun n X => by
    have hu' : IsUnit ((Bη n)⁻¹).det := by rw [det_nonsing_inv]; exact (hηu n).ringInverse
    have := conj_cancel (B := B n) hu' X
    rwa [nonsing_inv_nonsing_inv _ (hηu n), ← hWdef] at this
  have hWu : ∀ n, IsUnit (W n).det := fun n => by
    rw [hWdef, det_mul, det_nonsing_inv]
    exact (isUnit_det_of_whiten (hB n)).mul (hηu n).ringInverse
  have hS : ∀ n, W n * (W n)ᵀ = cj (B n * V n) (1 + F.Eeta n η) := fun n => by
    calc W n * (W n)ᵀ = W n * (Bη n * SigE n 0 * (Bη n)ᵀ) * (W n)ᵀ := by rw [hBη n, Matrix.mul_one]
      _ = B n * SigE n 0 * (B n)ᵀ := key n _
      _ = cj (B n * V n) ((V n)⁻¹ * SigE n 0 * ((V n)⁻¹)ᵀ) := by rw [cj, conj_cancel (hV n).1]
      _ = _ := by rw [hrepη]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := nuisConds_of_conj F h (fun n => B n * V n) hQ W D' D hWu hS
    (by
      filter_upwards [hBηe] with n hn a
      rw [hD'def, key, ← hn a, cj, conj_cancel (hV n).1])
    (by
      filter_upwards [hB0e] with n hn a
      rw [hDdef, show F.D n a = F.Beta n a F.η₀ from rfl, ← hn a, cj, conj_cancel (hV n).1])
  exact ⟨hWu, h1, h2, h3, h4, h5⟩

end Generic

/-! ### Part 2: definitions -/

section P2Defs

variable {q r : ℕ} (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
  (SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
  (dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)

/-- Change of base point in whitened coordinates: `Wₙ(η) = Σₙ(0,η₀)^{-1/2}Σₙ(0,η)^{1/2}`. -/
noncomputable def p2W (η : P2Vec r) (n : ℕ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (Sig n 0) * (invSqrt (SigN n 0 η))⁻¹

/-- Perturbations in the coordinates of `η`: `E'ₙ(u) = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I`. -/
noncomputable def p2E' (η : P2Vec r) (n : ℕ) (v : Fin q → ℝ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (SigN n 0 η) * SigN n (WithLp.toLp 2 v) η * (invSqrt (SigN n 0 η))ᵀ - 1

/-- Derivative matrices in the coordinates of `η`: `D'ₙₐ = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}` (`Σ'ₐ(η) = dSigN n η a`, the
derivative in the local coordinate `u_a`). -/
noncomputable def p2D' (η : P2Vec r) (n : ℕ) (a : Fin q) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (SigN n 0 η) * dSigN n η a * (invSqrt (SigN n 0 η))ᵀ

/-- The data map `x ↦ Σₙ(0)^{1/2}x` recovering the data from the whitened data. -/
noncomputable def p2G (n : ℕ) (x : EuclideanSpace ℝ (Fin (M.N n))) : Fin (M.N n) → ℝ :=
  WithLp.ofLp (toEuclideanCLM (𝕜 := ℝ) (invSqrt (Sig n 0))⁻¹ x)

variable {M Sig}

lemma measurable_p2G (n : ℕ) : Measurable (p2G M Sig n) :=
  (PiLp.continuous_ofLp 2 _).measurable.comp (toEuclideanCLM (𝕜 := ℝ) (invSqrt (Sig n 0))⁻¹).continuous.measurable

lemma p2G_p2CovZ {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (h : P2IsCovAt M Sig dSig) (n : ℕ)
    (ω : M.Ω) : p2G M Sig n (p2CovZ M Sig n ω) = M.data n ω := by
  simp only [p2G, p2CovZ, wdata]
  rw [AsymptoticStats.toEuclideanCLM_toEuclideanCLM, nonsing_inv_mul _ (isUnit_det_invSqrt (h.Sig_pd n 0)), map_one]
  rfl

end P2Defs

/-- **The paper's local hypotheses for Part 2, finite whitened form, tied to the covariances at `η₀`**:
`F.η₀ = η₀`; `Vₙ` is an invertible square root of `Σₙ(0)` and `Vₙ⁻¹Σₙ(u)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η₀})Φ`
(`Σₙ(u) = Sig n u = Σₙ(ϑ₀ + Δₙu, η₀)`); `Δₙₐ Σ'ₐ` is the derivative of `t ↦ Σₙ(teₐ)` at `0` (chain rule for the local
coordinates, `Σ'ₐ = dSig n a = ∂_{ϑ_a}Σ`); and `F.LocalM` ((F2)–(F4), (E) at `η₀`). -/
structure P2PaperHyp0 {q r : ℕ} (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (F : FinRep q (P2Vec r) M.N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  η₀_eq : F.η₀ = M.η0
  whitens : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0
  rep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * Sig n (WithLp.toLp 2 u) * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀)
  deriv : ∀ n a, HasDerivAt (fun t : ℝ => Sig n (WithLp.toLp 2 (t • Pi.single a 1))) (M.Δ n a • dSig n a) 0
  loc : F.LocalM

/-- **The paper's hypotheses of `thm:lk-main`(c) at `η` for Part 2, finite whitened form**, for the covariances
`SigN n u η = Σₙ(ϑ₀ + Δₙu, η)` with `u`-derivatives `dSigN n η a`: `F.HypCM` at `η`; (E) at `(0,η)`; the
representation identity at `η` in the coordinates `Vₙ` of `η₀` (`Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ`); the
derivative property; `Σₙ(0,η)` positive definite; and (B) at `η`: a representation `F'` of `Σₙ(·,η)` in the
coordinates of a square root `V'ₙ` of `Σₙ(0,η)` with `F'.LocalM`. -/
structure P2PaperHypNuis {q r : ℕ} (M : P2Model q r)
    (SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (F : FinRep q (P2Vec r) M.N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (η : P2Vec r) : Prop where
  hypC : ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ), F.HypCM lam w C₀ d η
  envE : ∀ᶠ n in atTop, F.Ept n 0 η
  rep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u η)
  deriv : ∀ n a, HasDerivAt (fun t : ℝ => SigN n (WithLp.toLp 2 (t • Pi.single a 1)) η) (dSigN n η a) 0
  pd : ∀ n, (SigN n 0 η).PosDef
  repB : ∃ (F' : FinRep q (P2Vec r) M.N) (V' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = SigN n 0 η) ∧
    (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ =
      1 + symMat (F'.Φ n) (F'.r n u F'.η₀)) ∧ F'.LocalM

/-- **Identification of the Part 2 model at `η`** (proved from `P2IsCovModel`, `P2IsCovModel.identAt`): `M` is Gaussian at
`η` in the builder's sense with the `η₀`-whitened data `p2CovZ`, `W = p2W`, `E' = p2E'`, `D' = p2D'`, and the two
cross-score identities (`Zₙ(η)` under `P₀`, `Zₙ(η₀)` under `P_{ϑ₀,η}`). -/
def P2IdentAt {q r : ℕ} (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (η : P2Vec r) : Prop :=
  M.IsGaussianAt (p2CovZ M Sig) η (p2W M Sig SigN η) (p2E' M SigN η) (p2D' M SigN dSigN η) ∧
  (∀ n, M.Z n η =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2
    (gScore (p2D' M SigN dSigN η) n (toEuclideanCLM (𝕜 := ℝ) (p2W M Sig SigN η n)⁻¹ (p2CovZ M Sig n ω)))) ∧
  (∀ n, M.Z n M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 (gScore (p2CovD M Sig dSig) n (p2CovZ M Sig n ω)))

/-! ### Part 2: the identification at a general `η`, proved from the Gaussian model at every nuisance value -/

section IdentAt

open GaussianLean.Density

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- **Change of whitening on the data**: with `W = BR⁻¹` (`B`, `R` invertible), `W⁻¹(By) = Ry`. -/
lemma inv_apply_wdata {B R : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B.det) (hR : IsUnit R.det)
    (y : Ω → Fin k → ℝ) (ω : Ω) :
    toEuclideanCLM (𝕜 := ℝ) (B * R⁻¹)⁻¹ (wdata B y ω) = wdata R y ω := by
  simp only [wdata]
  rw [AsymptoticStats.toEuclideanCLM_toEuclideanCLM, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hR,
    Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one]

open scoped MatrixOrder in
/-- `W = B(S^{-1/2})⁻¹` satisfies `WWᵀ = BSBᵀ` (`S` positive definite). -/
lemma whiten_change_mul_transpose {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (B : Matrix (Fin k) (Fin k) ℝ) :
    B * (invSqrt S)⁻¹ * (B * (invSqrt S)⁻¹)ᵀ = B * S * Bᵀ := by
  rw [invSqrt_inv hS, Matrix.transpose_mul, transpose_sqrt]
  calc B * CFC.sqrt S * (CFC.sqrt S * Bᵀ) = B * (CFC.sqrt S * CFC.sqrt S) * Bᵀ := by simp only [Matrix.mul_assoc]
    _ = B * S * Bᵀ := by rw [cfcSqrt_mul_cfcSqrt hS]

/-- **Law of a linearly transformed Gaussian data vector**: if `y ~ N(0,S)`, then `By ~ N(0, BSBᵀ)`. -/
lemma map_wdata_gen {μ : Measure Ω} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {y : Ω → Fin k → ℝ}
    (hy : AEMeasurable y μ) (hmap : μ.map y = (multivariateGaussian 0 S).map WithLp.ofLp)
    (B : Matrix (Fin k) (Fin k) ℝ) :
    μ.map (wdata B y) = multivariateGaussian 0 (B * S * Bᵀ) := by
  have hg : Measurable fun x : Fin k → ℝ => toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x) :=
    (toEuclideanCLM (𝕜 := ℝ) B).continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable
  have e1 : μ.map (wdata B y) = (μ.map y).map fun x => toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x) :=
    (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hy).symm
  rw [e1, hmap, Measure.map_map hg (PiLp.continuous_ofLp 2 _).measurable]
  have : ((fun x : Fin k → ℝ => toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x)) ∘ WithLp.ofLp) =
      toEuclideanCLM (𝕜 := ℝ) B := by funext v; rfl
  rw [this, map_multivariateGaussian _ _ hS.posSemidef]

/-- **Score in whitened coordinates at `η`**: if `R S Rᵀ = I`, then
`½(yᵀS⁻¹S'ₐS⁻¹y - tr(S⁻¹S'ₐ)) = gScore (RS'Rᵀ) (Ry)`. -/
lemma score_whiten_gScore {q : ℕ} {m : ℕ → ℕ} {n : ℕ} {S R : Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h : R * S * Rᵀ = 1) (dS : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (hD : ∀ a, D n a = R * dS a * Rᵀ)
    (y : EuclideanSpace ℝ (Fin (m n))) :
    (fun a => (quadForm (S⁻¹ * dS a * S⁻¹) y - (S⁻¹ * dS a).trace) / 2) =
      gScore D n (toEuclideanCLM (𝕜 := ℝ) R y) := by
  funext a
  rw [gScore, hD, quadForm_whiten h, trace_whiten h]

end IdentAt

/-- **The Part 2 model is the paper's Gaussian model at every nuisance value** (`sec:lk-setting`): `P2IsCovAt` at
`η₀` (covariances `Sig n u = Σₙ(ϑ₀+Δₙu, η₀)`, `ϑ`-derivatives `dSig`), and, for every `η`, with
`SigN n u η = Σₙ(ϑ₀+Δₙu, η)` (positive definite) and its `u`-derivatives `dSigN n η a` (symmetric): the data are
a.e.-measurable under `P_{ϑ₀,η}` with law `N(0,Σₙ(0,η))`; the model's covariances are these (`SigN_eq`), so the
skeleton's pathwise log-likelihood `M.L` is the Gaussian log-likelihood ratio for `SigN` (and `Lₙ(u,η) - Lₙ(0,η) =
log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η)})` of the data for every `ω`, `P2IsCovModel.L_eqN`, proved); the normalized score at
`(ϑ₀,η)` is `½(yᵀΣ_η⁻¹Σ'ₐΣ_η⁻¹y - tr(Σ_η⁻¹Σ'ₐ))` a.e. under both `P_{ϑ₀,η}` and `P_{ϑ₀,η₀}`; the score at `(ϑ₀,η₀)` has
its `η₀`-formula also a.e. under `P_{ϑ₀,η}`; the normalized information at `(ϑ₀,η)` is `½tr(Σ_η⁻¹Σ'ₐΣ_η⁻¹Σ'ᵦ)`; and two
**link fields** (modelling identities, the analogues of `IsCovExper.sc_eq`, `IsCovExper.I_eq`): the score at every
`(u,η)` is the `u`-gradient of the pathwise log-likelihood `M.L` (`score_eqN`, for every `ω`), and `ΔIₙ(u,η)Δ` is the
covariance under `N(0,Σₙ(u,η))` of the `u`-gradient of the Gaussian log-likelihood ratio `M.logLikY` of a data vector
(`Info_eqN`). -/
structure P2IsCovModel {q r : ℕ} (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop
    extends P2IsCovAt M Sig dSig where
  SigN_pd : ∀ n u η, (SigN n u η).PosDef
  dSigN_symm : ∀ n η a, (dSigN n η a)ᵀ = dSigN n η a
  data_measN : ∀ n η, AEMeasurable (M.data n) (M.QM η)
  Pn_eqN : ∀ n η, M.Pn n 0 η = (multivariateGaussian 0 (SigN n 0 η)).map WithLp.ofLp
  SigN_eq : ∀ n u η, M.Sig n u η = SigN n u η
  score_eqN : ∀ n (u : P2Vec q) η ω, M.score n u η ω =
    WithLp.toLp 2 fun a => deriv (fun t : ℝ => M.L n (u + t • EuclideanSpace.single a 1) η ω) 0
  Info_eqN : ∀ n (u : P2Vec q) η, P2norm (M.Δ n) (M.Info n u η) = Matrix.of fun a b =>
    ∫ y, deriv (fun t : ℝ => M.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 *
      deriv (fun t : ℝ => M.logLikY n (u + t • EuclideanSpace.single b 1) η y) 0 ∂(multivariateGaussian 0 (SigN n u η))
  scoreN : ∀ n η, M.score n 0 η =ᵐ[M.QM η] fun ω => WithLp.toLp 2 fun a =>
    (quadForm ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((SigN n 0 η)⁻¹ * dSigN n η a).trace) / 2
  scoreN0 : ∀ n η, M.score n 0 η =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2 fun a =>
    (quadForm ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((SigN n 0 η)⁻¹ * dSigN n η a).trace) / 2
  score0N : ∀ n η, M.score n 0 M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 fun a =>
    M.Δ n a * ((quadForm ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((Sig n 0)⁻¹ * dSig n a).trace) / 2)
  Γn_eqN : ∀ n η, M.Γn n η =
    Matrix.of fun a b => ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹ * dSigN n η b).trace / 2

/-- **The rebased log-likelihood is the Gaussian log-likelihood ratio at `η`, pathwise** (proved from the definition
`P2Model.L` and the link `SigN_eq`): `Lₙ(u,η) - Lₙ(0,η) = log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η)})` of the data, for every `ω`. -/
theorem P2IsCovModel.L_eqN {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (h : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : P2Vec q) (η : P2Vec r) (ω : M.Ω) :
    M.L n u η ω - M.L n 0 η ω =
      Real.log (GaussianLean.Density.mvGaussianPDFReal (SigN n u η) (WithLp.toLp 2 (M.data n ω)) /
        GaussianLean.Density.mvGaussianPDFReal (SigN n 0 η) (WithLp.toLp 2 (M.data n ω))) := by
  simp only [P2Model.L, P2Model.logLikY, h.SigN_eq]
  rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (h.SigN_pd n u η) _).ne' (GaussianLean.Density.mvGaussianPDFReal_pos (h.SigN_pd n 0 η) _).ne']
  ring

/-- **`P2IdentAt` is proved** (the Part 2 analogue of `IsCovExper.isGaussianExperAt`): if `M` is the paper's Gaussian
model at every nuisance value (`P2IsCovModel`), then it is Gaussian at every `η` in the builder's sense with
`W = p2W`, `E' = p2E'`, `D' = p2D'`, and the two cross-score identities hold. -/
theorem P2IsCovModel.identAt {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (h : P2IsCovModel M Sig dSig SigN dSigN) (η : P2Vec r) : P2IdentAt M Sig dSig SigN dSigN η := by
  have hB : ∀ n, IsUnit (invSqrt (Sig n 0)).det := fun n => isUnit_det_invSqrt (h.Sig_pd n 0)
  have hR : ∀ n, IsUnit (invSqrt (SigN n 0 η)).det := fun n => isUnit_det_invSqrt (h.SigN_pd n 0 η)
  have hw : ∀ n, invSqrt (Sig n 0) * Sig n 0 * (invSqrt (Sig n 0))ᵀ = 1 := fun n => invSqrt_whiten (h.Sig_pd n 0)
  have hwR : ∀ n, invSqrt (SigN n 0 η) * SigN n 0 η * (invSqrt (SigN n 0 η))ᵀ = 1 :=
    fun n => invSqrt_whiten (h.SigN_pd n 0 η)
  have hz : ∀ n ω, toEuclideanCLM (𝕜 := ℝ) (p2W M Sig SigN η n)⁻¹ (p2CovZ M Sig n ω) =
      wdata (invSqrt (SigN n 0 η)) (M.data n) ω := fun n ω => inv_apply_wdata (hB n) (hR n) _ ω
  have hsymS : ∀ n u, (SigN n u η)ᵀ = SigN n u η := fun n u => by
    have := (h.SigN_pd n u η).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hsc : ∀ n (μ : Measure M.Ω), (M.score n 0 η =ᵐ[μ] fun ω => WithLp.toLp 2 fun a =>
      (quadForm ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
        ((SigN n 0 η)⁻¹ * dSigN n η a).trace) / 2) →
      M.Z n η =ᵐ[μ] fun ω => WithLp.toLp 2
        (gScore (p2D' M SigN dSigN η) n (toEuclideanCLM (𝕜 := ℝ) (p2W M Sig SigN η n)⁻¹ (p2CovZ M Sig n ω))) :=
    fun n μ hs => by
      filter_upwards [hs] with ω hω
      show M.score n 0 η ω = _
      rw [hω, hz]
      exact congrArg (WithLp.toLp 2) (score_whiten_gScore (hwR n) _ _ (fun _ => rfl) _)
  refine ⟨⟨fun n => ?_, fun n => aemeasurable_wdata (h.data_measN n η) _, fun n => ?_, fun n u => ?_,
    fun n => hsc n _ (h.scoreN n η), fun n => ?_, fun n u => ?_, fun n a => ?_⟩,
    fun n => hsc n _ (h.scoreN0 n η), fun n => ?_⟩
  · rw [p2W, det_mul, det_nonsing_inv]
    exact (hB n).mul (hR n).ringInverse
  · have hmap : (M.QM η).map (M.data n) = (multivariateGaussian 0 (SigN n 0 η)).map WithLp.ofLp := by
      rw [M.Q_data, h.Pn_eqN]
    rw [p2CovZ, map_wdata_gen (h.SigN_pd n 0 η) (h.data_measN n η) hmap, p2W,
      whiten_change_mul_transpose (h.SigN_pd n 0 η)]
  · filter_upwards with ω
    rw [h.L_eqN, hz, log_ratio_whiten (h.SigN_pd n 0 η) (h.SigN_pd n u η) (hwR n), gLogLik, p2E']
    simp only [wdata]
    congr 3
    abel
  · rw [h.Γn_eqN]
    ext a b
    rw [gInfo_apply, p2D', p2D', ← trace_whiten₂ (hwR n)]
    rfl
  · rw [p2E', transpose_sub, transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hsymS, Matrix.mul_assoc]
  · rw [p2D', Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, h.dSigN_symm, Matrix.mul_assoc]
  · filter_upwards [h.score0N n η] with ω hω
    show M.score n 0 M.η0 ω = _
    rw [hω]
    congr 1
    funext a
    simp only [gScore, p2CovD, p2CovZ, wdata]
    rw [scaled_score_whiten (hw n)]

/-! ### Part 2: the fields `a` and `c` from the paper's hypotheses -/

section P2Main

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

lemma p2CovD_eq (n : ℕ) (a : Fin q) :
    p2CovD M Sig dSig n a = invSqrt (Sig n 0) * (M.Δ n a • dSig n a) * (invSqrt (Sig n 0))ᵀ := by
  rw [p2CovD, Matrix.mul_smul, Matrix.smul_mul]

/-- **`P2GaussCond0` from the paper's local hypotheses** (conditions of field `a`, end to end). -/
theorem p2GaussCond0_of_paperHyps (hc : P2IsCovAt M Sig dSig) (h : P2PaperHyp0 M Sig dSig F V) :
    P2GaussCond0 M Sig dSig := by
  obtain ⟨hlan, hn⟩ := lanCond_of_rep_gen F (fun n u => Sig n (WithLp.toLp 2 u)) (fun n a => M.Δ n a • dSig n a)
    V (fun n => invSqrt (Sig n 0)) h.whitens h.rep (fun n => invSqrt_whiten (hc.Sig_pd n 0)) h.deriv h.loc
  have e : (fun n a => invSqrt (Sig n 0) * (M.Δ n a • dSig n a) * (invSqrt (Sig n 0))ᵀ) = p2CovD M Sig dSig := by
    funext n a; rw [p2CovD_eq]
  rw [e] at hlan
  exact ⟨hlan, fun a => (hn a).congr fun n => by rw [p2CovD_eq]⟩

/-- **The conditions of `P2LkMain.c` at `η` from the paper's hypotheses** (spectral, `W`-invariant form
`P2Model.GaussianCAtEigen`), given the identification `P2IdentAt` at `η`. The data field is proved (`p2G`). -/
theorem p2GaussianCAtEigen_of_paperHyps (hc : P2IsCovAt M Sig dSig) (h0 : P2PaperHyp0 M Sig dSig F V)
    {η : P2Vec r} (hη : P2PaperHypNuis M SigN dSigN F V η) (hI : P2IdentAt M Sig dSig SigN dSigN η) :
    M.GaussianCAtEigen (p2CovZ M Sig) (p2CovD M Sig dSig) η (p2W M Sig SigN η) (p2E' M SigN η)
      (p2D' M SigN dSigN η) := by
  obtain ⟨lam, w, C₀, d, hC⟩ := hη.hypC
  obtain ⟨F', V', hV', hrep', hL'⟩ := hη.repB
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_gen F' (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => dSigN n η a) V'
    (fun n => invSqrt (SigN n 0 η)) hV' hrep' (fun n => invSqrt_whiten (hη.pd n)) hη.deriv hL'
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_gen F hC (fun n u => Sig n (WithLp.toLp 2 u))
    (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => M.Δ n a • dSig n a) (fun n a => dSigN n η a) V
    (fun n => invSqrt (Sig n 0)) (fun n => invSqrt (SigN n 0 η)) h0.whitens h0.rep hη.rep
    (fun n => invSqrt_whiten (hc.Sig_pd n 0)) (fun n => invSqrt_whiten (hη.pd n)) h0.deriv hη.deriv hη.envE
    (p2W M Sig SigN η) (p2D' M SigN dSigN η) (p2CovD M Sig dSig) (fun _ => rfl) (fun _ _ => rfl)
    (fun n a => p2CovD_eq n a)
  refine ⟨hI.1, ⟨p2G M Sig, measurable_p2G, fun n => Eventually.of_forall fun ω => (p2G_p2CovZ hc n ω).symm,
    fun n => Eventually.of_forall fun ω => (p2G_p2CovZ hc n ω).symm⟩, hI.2.1, hI.2.2, hlan.h1, hlan.h2, hlan.h3,
    hnD, ⟨_, _, fun _ => rfl, fun _ _ => rfl, hΔ⟩, hspec, htrF, htrM, hshift⟩

/-- **Field `c` of `P2LkMain` from the paper's hypotheses** (through `p2LkMain_c_of_gaussian_eigen`), for the
Gaussian model at every nuisance value (`P2IsCovModel`; the identification `P2IdentAt` is proved,
`P2IsCovModel.identAt`), given the contiguity of the sample-space laws (hypothesis `hcont` of the library theorem). -/
theorem p2LkMain_c_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V) {nobs : ℕ → ℝ}
    (hcond : ∀ η, M.HypC nobs η → P2PaperHypNuis M SigN dSigN F V η)
    (hcont : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs →
      AsymptoticStats.Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η)) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T ηs → M.Expand T η) :=
  p2LkMain_c_of_gaussian_eigen hc.toP2IsCovAt.isGaussian (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0).lan.h3 nobs
    (fun η => p2W M Sig SigN η) (fun η => p2E' M SigN η) (fun η => p2D' M SigN dSigN η)
    (fun η hH => p2GaussianCAtEigen_of_paperHyps hc.toP2IsCovAt h0 (hcond η hH) (hc.identAt η)) hcont

end P2Main

/-! ### Part 2: the link between the skeleton's atoms and the finite representation -/

/-- The Euclidean norm of `u : Fin q → ℝ` is at most a constant times its sup norm (`PiLp.lipschitzWith_toLp`). -/
lemma exists_norm_toLp_le (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Fin q → ℝ,
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ ≤ K * ‖u‖ := by
  refine ⟨((Fintype.card (Fin q) : NNReal) ^ (1 / (2 : ENNReal)).toReal : NNReal), NNReal.coe_nonneg _,
    fun u => ?_⟩
  have := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin q => ℝ)).dist_le_mul u 0
  rw [dist_zero_right, WithLp.toLp_zero, dist_zero_right] at this
  exact this

/-- **The Part 2 skeleton's atoms mean the finite matrix-form conditions** (Part 2 analogue of `RepMatches`). The
skeleton's `P2Model` carries opaque atoms (`sigD`, `bessel`, `envL2`/`envL4`/`envSup`, `lowFreq`, `specLo`/`specHi`,
`envE`, `nuis1`, `baseB`), so `M.HypC nobs η` cannot by itself give `P2PaperHypNuis`. Each field reads one atom, or one
skeleton hypothesis, as its finite form for the representation `F` (local coordinates `u ↦ WithLp.toLp 2 u`):
* `sigD_eq`: `σ(∂_{u_a}R_{u,η})` is the restricted norm `‖diag(∂_{u_a}r_{u,η})Φ‖` ((F2), pointwise);
* `bessel`: (F3) at `n` is the Bessel bound for `F` (pointwise in `n`);
* `hf4`: (F4) for `M` gives (F4), envelope part, for `F` (aggregated: the atoms `envL2`, `envL4`, `envSup` become
  sums against `F.μ`);
* `envE`: (E) at a point is `F.Ept` at that point (pointwise);
* `specLo_le`, `le_specHi`: `specLo`/`specHi` at `(0,η)` bound the spectrum of `I + E_{0,η}` (pointwise);
* `nuis`: (F5) and the first-order bounds of (N) on `{0} × [η₀,η]` give `F.HF5`, `F.HN1seg` with a nuisance envelope
  `w` satisfying `F.HW` (aggregated, as in `RepMatches`);
* `bpt`: (B) at `η` gives (E) at `(0,η)` for `F` and a representation `F'` of `Σₙ(·,η)` with `F'.LocalM` and, as in
  `RepMatches.bpt` ((E) makes the symbols `C²`), continuous second `u`-derivatives `D2r` of `F'` at its base point on
  every ball `‖u‖ ≤ T` (eventually in `n`; what `RepC2At` needs for the score analysis of (b));
* `repN`, `derivN`: `F` represents the covariances `SigN n u η = Σₙ(ϑ₀+Δₙu, η)` at every `η` in the coordinates `Vₙ`
  of `η₀`, and `dSigN n η a` is their `u_a`-derivative (modelling facts, the analogue of `F.WhitensCov C.Sig V` and
  `C.IsDeriv` in `PaperHyp0`; not hypotheses of `HypC`). -/
structure P2RepMatches {q r : ℕ} (M : P2Model q r) (nobs : ℕ → ℝ)
    (SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (F : FinRep q (P2Vec r) M.N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  sigD_eq : ∀ n (u : Fin q → ℝ) η a, M.sigD n (WithLp.toLp 2 u) η a = sig (F.Φ n) (F.dr n a u η)
  bessel : ∀ n, M.bessel n → ∀ g : Fin (F.K n) → ℝ,
    ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
    (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j
  hf4 : M.HypF4 nobs → F.HF4
  envE : ∀ n (u : Fin q → ℝ) η, M.envE n (WithLp.toLp 2 u) η → F.Ept n u η
  specLo_le : ∀ n η i, M.specLo n 0 η ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η)).eigenvalues i
  le_specHi : ∀ n η i, 1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η)).eigenvalues i ≤ M.specHi n 0 η
  nuis : ∀ η, M.HypF5 → (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ M.η0 η, M.nuis1 n 0 η') →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ), F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1seg w η
  bpt : ∀ η, M.baseB η → (∀ᶠ n in atTop, F.Ept n 0 η) ∧
    ∃ (F' : FinRep q (P2Vec r) M.N) (V' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = SigN n 0 η) ∧
      (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ =
        1 + symMat (F'.Φ n) (F'.r n u F'.η₀)) ∧ F'.LocalM ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)
  repN : ∀ η n (u : Fin q → ℝ),
    (V n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u η)
  derivN : ∀ η n a, HasDerivAt (fun t : ℝ => SigN n (WithLp.toLp 2 (t • Pi.single a 1)) η) (dSigN n η a) 0

/-- **`hcond` is proved for Part 2**: under the link `P2RepMatches` (with `F.η₀ = η₀` and `Σₙ(0,η)` positive
definite), the skeleton's hypotheses of `thm:lk-main`(c) at `η` give `P2PaperHypNuis` at `η`. -/
theorem hcond_of_p2RepMatches {q r : ℕ} {M : P2Model q r} {nobs : ℕ → ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hM : P2RepMatches M nobs SigN dSigN F V)
    (hη₀ : F.η₀ = M.η0) (hpd : ∀ n η, (SigN n 0 η).PosDef) :
    ∀ η, M.HypC nobs η → P2PaperHypNuis M SigN dSigN F V η := by
  rintro η ⟨⟨h2, h3, h4, hE⟩, h5, ⟨c, C', hc, hF1⟩, hN, hB⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_toLp_le q
  obtain ⟨lam, w, C₀, d', h5', hW, hN'⟩ := hM.nuis η h5 hN
  obtain ⟨hEη, F', V', hV', hrep', hL', -⟩ := hM.bpt η hB
  have hloc : F.LocalM := by
    refine ⟨fun T ε hε => ?_, h3.mono fun n hn => hM.bessel n hn, hM.hf4 h4, fun T => ?_⟩
    · filter_upwards [Filter.eventually_all.2 fun a => h2 (K * T) a ε hε] with n hn u hu η' hη' a
      rw [← hM.sigD_eq]
      exact hn a _ ((hK u).trans (mul_le_mul_of_nonneg_left hu hK0)) η' (by rwa [hη₀] at hη')
    · filter_upwards [hE (K * T)] with n hn u hu η' hη'
      refine hM.envE n u η' (hn _ ?_ η' (by rwa [hη₀] at hη'))
      show WithLp.toLp 2 u ∈ Metric.closedBall (0 : P2Vec q) (K * T)
      rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      exact (hK u).trans (mul_le_mul_of_nonneg_left hu hK0)
  exact ⟨⟨lam, w, C₀, d', hloc, h5', hW, ⟨c, C', hc, hF1.mono fun n hn i =>
    ⟨hn.1.trans (hM.specLo_le n η i), (hM.le_specHi n η i).trans hn.2⟩⟩, hN'⟩, hEη, hM.repN η, hM.derivN η,
    fun n => hpd n η, ⟨F', V', hV', hrep', hL'⟩⟩

/-- **The fields of `P2LkMain` not derived from the paper's hypotheses**: `b_unif`, `b_onestep`, `d1`, `e`. -/
structure P2LkMainRestBDE {q r : ℕ} (M : P2Model q r) (nobs : ℕ → ℝ) : Prop where
  b_unif : M.Local nobs → ∀ T : ℝ,
    (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P2Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u M.η0 ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u‖}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P2norm (M.Δ n) (M.Info n u M.η0) - M.Γn n M.η0) i j| ≤ ε)
  b_onestep : M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
    (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
    M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
      (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
      M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η
  d1 : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
      M.Expand uh M.η0
  e : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      M.Expand uh M.η0

section P2Thms

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P2LkMain` from the paper's hypotheses** (fields `a` and `c` derived) and the remaining fields
`b_unif`, `b_onestep`, `d1`, `e`; named hypotheses besides: `P2IsCovModel` (Gaussian model at every `η`) and `hcont`. -/
theorem p2LkMain_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V) {nobs : ℕ → ℝ}
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (hcont : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs →
      AsymptoticStats.Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η))
    (hR : P2LkMainRestBDE M nobs) : P2LkMain M nobs :=
  ⟨fun _ => hc.toP2IsCovAt.lan (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0), hR.b_unif, hR.b_onestep,
    p2LkMain_c_of_paperHyps hc h0
      (hcond_of_p2RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hcont, hR.d1, hR.e⟩

open P2Model P2Design in
/-- **`thm:nugget`** from the paper's local hypotheses, with **no** field of `P2LkMain` assumed (as
`P2_thm_nugget_gauss`, with `P2GaussCond0` derived from `P2PaperHyp0`). -/
theorem P2_thm_nugget_paper (hc : P2IsCovAt M Sig dSig) (h0 : P2PaperHyp0 M Sig dSig F V) (D : P2Design M)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hinfo : D.HypNuggetInfo) (hS : D.AssStd) (hC : D.AssCeps)
    (hJ : Tendsto (fun n => P2norm (M.Δ n) (D.Jeps n)) atTop (𝓝 Γ)) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.LAN M.η0 ∧
    (∀ u : P2Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P2qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ) :=
  P2_thm_nugget_gauss hc (p2GaussCond0_of_paperHyps hc h0) D Γ hinfo hS hC hJ

end P2Thms

end MLEJets.Bridge
