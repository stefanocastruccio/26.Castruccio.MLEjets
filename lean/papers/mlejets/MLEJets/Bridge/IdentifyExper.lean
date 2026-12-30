import MLEJets.Bridge.IdentifyTransport
import GaussianLean.Densities.Likelihood
import GaussianLean.Matrices.Whitening

/-!
# The concrete Gaussian experiment of `sec:lk-setting`, and its whitening

The paper's experiment (`sec:lk-setting`) is a sequence of centred Gaussian laws `P_{u,η} = N(0, Σₙ(u,η))` on
`ℝ^{Nₙ}`, in local coordinates `u = Δₙ⁻¹(ϑ - ϑ₀)`, with

* log-likelihood ratio `Lₙ(u,η) = log dP_{u,η}/dP₀ = log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η₀)})` (`φ_S` the `N(0,S)` density);
* normalized score `Zₙ(η)ₐ = ∂_{u_a}Lₙ(u,η)|_{u=0} = ½(yᵀΣ⁻¹Σ'ₐΣ⁻¹y - tr(Σ⁻¹Σ'ₐ))`, `Σ = Σₙ(0,η)`,
  `Σ'ₐ = ∂_{u_a}Σₙ(u,η)|_{u=0}` (eq. `lk-scorep` of `lem:lk-quad`);
* normalized information `Γₙ(η)ₐᵦ = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)`.

This file defines it from the covariance data (`CovData`, `CovData.toExper`), with the predicate `IsCovExper X C` for an
arbitrary skeleton experiment `X` whose fields are exactly these, and proves:

* faithfulness: `IsCovExper.L_ae_eq_log_rnDeriv` (`Lₙ(u,η)` is a version of `log dP_{u,η}/dP₀`, via
  `rnDeriv_multivariateGaussian`) and `IsCovExper.hasDerivAt_L` (`Zₙ(η)ₐ` is the derivative of `Lₙ(·,η)` in the
  direction `eₐ` at `u = 0`, when `Σ'ₐ` is that derivative; via Jacobi's formula `hasDerivAt_log_mvGaussianPDFReal`);
* whitening by `Bₙ = Σₙ(0,η₀)^{-1/2}` (`invSqrt`, through `CFC.sqrt`): the whitened, rebased experiment
  `whitened X C = rebase (experMap X (z = Bₙy))` is a whitened Gaussian experiment in the builder's sense,
  `IsGaussianExper (whitened X C) (Eₙ(u) = BΣₙ(u,η₀)Bᵀ - I) (Dₙₐ = BΣ'ₐ(η₀)Bᵀ)`
  (`IsCovExper.isGaussianExper`), and is Gaussian at every base point `(ϑ₀,η)` with
  `Wₙ = Σₙ(0,η₀)^{-1/2}Σₙ(0,η)^{1/2}`, `E'ₙ(u) = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I`, `D'ₙₐ = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}`
  (`IsCovExper.isGaussianExperAt`);
* whitening at a general nuisance `η` taken as the truth: `whitenedAt X C η` (true nuisance `η`, data
  `Σₙ(0,η)^{-1/2}y`) is a whitened Gaussian experiment with `E'`, `D'` (`IsCovExper.isGaussianExper_whitenedAt`;
  used for the efficiency conclusions at `(ϑ₀,η)`).

All results here are class 1.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean
open GaussianLean.Density
open AsymptoticStats (gLogLik gScore gInfo gInfo_apply euclideanMEquiv coe_euclideanMEquiv
  toEuclideanCLM_toEuclideanCLM quadForm_toEuclideanCLM)
open scoped MatrixOrder

/-! ### Whitening on `EuclideanSpace` (the matrix facts are in `GaussianLean.Matrices.Whitening`) -/

section Whitening

variable {k : ℕ}

/-- `B (B⁻¹ y) = y` on `EuclideanSpace`. -/
lemma toEuclideanCLM_mul_inv_apply {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B.det)
    (y : EuclideanSpace ℝ (Fin k)) :
    toEuclideanCLM (𝕜 := ℝ) B (toEuclideanCLM (𝕜 := ℝ) B⁻¹ y) = y := by
  rw [toEuclideanCLM_toEuclideanCLM, mul_nonsing_inv _ hB, map_one]; rfl

/-- **Score in whitened coordinates**: if `B S Bᵀ = I`, then
`yᵀS⁻¹S'S⁻¹y = (By)ᵀ(BS'Bᵀ)(By)`. -/
lemma quadForm_whiten {S S' B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) (y : EuclideanSpace ℝ (Fin k)) :
    quadForm (S⁻¹ * S' * S⁻¹) y = quadForm (B * S' * Bᵀ) (toEuclideanCLM (𝕜 := ℝ) B y) := by
  rw [quadForm_toEuclideanCLM, inv_eq_of_whiten h]
  simp only [Matrix.mul_assoc]

end Whitening

/-! ### The covariance data and the concrete experiment -/

/-- **Covariance data of the Gaussian experiment** (`sec:lk-setting`, in local coordinates): covariances
`Sig n u η = Σₙ(u,η)` on `ℝ^{m n}` (positive definite), the derivatives `dSig n η a = Σ'ₐ = ∂_{u_a}Σₙ(u,η)|_{u=0}`
(symmetric; that they are the derivatives is the separate predicate `CovData.IsDeriv`, used only for faithfulness), and
the true nuisance `η₀`. -/
structure CovData (m : ℕ → ℕ) (q : ℕ) (N : Type*) where
  Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ
  dSig : ∀ n, N → Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ
  η₀ : N
  Sig_pd : ∀ n u η, (Sig n u η).PosDef
  dSig_symm : ∀ n η a, (dSig n η a)ᵀ = dSig n η a

namespace CovData

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)

/-- `Σ'ₐ` is the derivative of `t ↦ Σₙ(t eₐ, η)` at `t = 0` (`L²` operator norm on matrices). -/
def IsDeriv : Prop :=
  open scoped Matrix.Norms.L2Operator in
  ∀ n η a, HasDerivAt (fun t : ℝ => C.Sig n (t • Pi.single a 1) η) (C.dSig n η a) 0

/-- Log-likelihood ratio `Lₙ(u,η)(y) = log(φ_{Σₙ(u,η)}(y)/φ_{Σₙ(0,η₀)}(y))`. -/
noncomputable def logLik (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : ℝ :=
  Real.log (mvGaussianPDFReal (C.Sig n u η) y / mvGaussianPDFReal (C.Sig n 0 C.η₀) y)

/-- Normalized score `Zₙ(η)(y)ₐ = ½(yᵀΣ⁻¹Σ'ₐΣ⁻¹y - tr(Σ⁻¹Σ'ₐ))`, `Σ = Σₙ(0,η)`. -/
noncomputable def score (n : ℕ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : Fin q → ℝ := fun a =>
  (quadForm ((C.Sig n 0 η)⁻¹ * C.dSig n η a * (C.Sig n 0 η)⁻¹) y - ((C.Sig n 0 η)⁻¹ * C.dSig n η a).trace) / 2

/-- Normalized information `Γₙ(η)ₐᵦ = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)`. -/
noncomputable def info (n : ℕ) (η : N) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ((C.Sig n 0 η)⁻¹ * C.dSig n η a * (C.Sig n 0 η)⁻¹ * C.dSig n η b).trace / 2

/-- Normalized score field `scₙ(u,η)(y)ₐ = ∂_{u_a}Lₙ(u,η)(y)` (the partial derivative of the log-likelihood in local
coordinates, `Δ∇_ϑℓₙ(ϑ₀ + Δu, η)`; Mathlib's `deriv`, `0` where it does not exist). -/
noncomputable def scoreField (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : Fin q → ℝ :=
  fun a => deriv (fun t : ℝ => C.logLik n (u + t • Pi.single a 1) η y) 0

/-- Normalized information field `Iₙ(u,η)ₐᵦ = E_{u,η}[scₙ(u,η)ₐ scₙ(u,η)ᵦ]` (Fisher information as the covariance of
the score under `P_{u,η} = N(0,Σₙ(u,η))`). -/
noncomputable def infoField (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ∫ y, C.scoreField n u η y a * C.scoreField n u η y b ∂(multivariateGaussian 0 (C.Sig n u η))

/-- **The concrete Gaussian experiment**: `P_{u,η} = N(0,Σₙ(u,η))`, `L = logLik`, `Z = score`, `Γ = info`,
`sc = scoreField`, `I = infoField`. -/
noncomputable def toExper : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N where
  P n u η := multivariateGaussian 0 (C.Sig n u η)
  η₀ := C.η₀
  L := C.logLik
  Z := C.score
  Γ := C.info
  sc := C.scoreField
  I := C.infoField

/-- Whitening matrix at `η`: `Σₙ(0,η)^{-1/2}`. -/
noncomputable def wh (n : ℕ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ := invSqrt (C.Sig n 0 η)

/-- Perturbations in the whitened coordinates of `η`: `Ew n η u = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I`. -/
noncomputable def Ew (n : ℕ) (η : N) (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.wh n η * C.Sig n u η * (C.wh n η)ᵀ - 1

/-- Derivative matrices in the whitened coordinates of `η`: `Dw n η a = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}`. -/
noncomputable def Dw (n : ℕ) (η : N) (a : Fin q) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.wh n η * C.dSig n η a * (C.wh n η)ᵀ

/-- Change of base point, in whitened coordinates: `W n η = Σₙ(0,η₀)^{-1/2}Σₙ(0,η)^{1/2}`. -/
noncomputable def W (n : ℕ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ := C.wh n C.η₀ * (C.wh n η)⁻¹

lemma wh_whiten (n : ℕ) (η : N) : C.wh n η * C.Sig n 0 η * (C.wh n η)ᵀ = 1 := invSqrt_whiten (C.Sig_pd n 0 η)

lemma isUnit_det_wh (n : ℕ) (η : N) : IsUnit (C.wh n η).det := isUnit_det_invSqrt (C.Sig_pd n 0 η)

lemma isUnit_det_W (n : ℕ) (η : N) : IsUnit (C.W n η).det := by
  rw [W, det_mul, det_nonsing_inv]
  exact (C.isUnit_det_wh n C.η₀).mul (C.isUnit_det_wh n η).ringInverse

lemma W_inv (n : ℕ) (η : N) : (C.W n η)⁻¹ = C.wh n η * (C.wh n C.η₀)⁻¹ := by
  rw [W, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (C.isUnit_det_wh n η)]

/-- `Wₙ Wₙᵀ = Σₙ(0,η₀)^{-1/2} Σₙ(0,η) Σₙ(0,η₀)^{-1/2}`: the covariance of the base law at `η` in the whitened
coordinates of `η₀` (so `WₙWₙᵀ - I` is the matrix `Fₙ` of the contiguity condition `c3`). -/
lemma W_mul_transpose (n : ℕ) (η : N) :
    C.W n η * (C.W n η)ᵀ = C.wh n C.η₀ * C.Sig n 0 η * (C.wh n C.η₀)ᵀ := by
  have h := C.wh_whiten n η
  have hu := C.isUnit_det_wh n η
  have hS : C.Sig n 0 η = (C.wh n η)⁻¹ * ((C.wh n η)ᵀ)⁻¹ := by
    have e : C.Sig n 0 η = (C.wh n η)⁻¹ * (C.wh n η * C.Sig n 0 η * (C.wh n η)ᵀ) * ((C.wh n η)ᵀ)⁻¹ := by
      have hut : IsUnit (C.wh n η)ᵀ.det := by rwa [det_transpose]
      simp only [Matrix.mul_assoc, mul_nonsing_inv _ hut, Matrix.mul_one]
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [e, h, Matrix.mul_one]
  rw [hS, W, Matrix.transpose_mul, ← transpose_nonsing_inv]
  simp only [Matrix.mul_assoc]

lemma Ew_zero (n : ℕ) (η : N) : C.Ew n η 0 = 0 := by rw [Ew, C.wh_whiten, sub_self]

lemma Sig_symm (n : ℕ) (u : Fin q → ℝ) (η : N) : (C.Sig n u η)ᵀ = C.Sig n u η := by
  have := (C.Sig_pd n u η).isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma Ew_symm (n : ℕ) (η : N) (u : Fin q → ℝ) : (C.Ew n η u)ᵀ = C.Ew n η u := by
  rw [Ew, transpose_sub, transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
    C.Sig_symm, Matrix.mul_assoc]

lemma Dw_symm (n : ℕ) (η : N) (a : Fin q) : (C.Dw n η a)ᵀ = C.Dw n η a := by
  rw [Dw, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, C.dSig_symm, Matrix.mul_assoc]

lemma one_add_Ew (n : ℕ) (η : N) (u : Fin q → ℝ) :
    1 + C.Ew n η u = C.wh n η * C.Sig n u η * (C.wh n η)ᵀ := by
  rw [Ew]; abel

/-- **Core identity for the likelihood**: `Lₙ(u,η) - Lₙ(0,η) = gLogLik E'ₙ(u)` at `Σ_η^{-1/2}y`. -/
lemma logLik_sub_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.logLik n u η y - C.logLik n 0 η y =
      gLogLik (fun n u => C.Ew n η u) n u (toEuclideanCLM (𝕜 := ℝ) (C.wh n η) y) := by
  have p1 := mvGaussianPDFReal_pos (C.Sig_pd n u η) y
  have p2 := mvGaussianPDFReal_pos (C.Sig_pd n 0 η) y
  have p0 := mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y
  have hl : C.logLik n u η y - C.logLik n 0 η y =
      Real.log (mvGaussianPDFReal (C.Sig n u η) y / mvGaussianPDFReal (C.Sig n 0 η) y) := by
    simp only [logLik]
    rw [Real.log_div p1.ne' p0.ne', Real.log_div p2.ne' p0.ne', Real.log_div p1.ne' p2.ne']
    ring
  rw [hl, log_ratio_whiten (C.Sig_pd n 0 η) (C.Sig_pd n u η) (C.wh_whiten n η), gLogLik, C.one_add_Ew]

lemma logLik_zero_η₀ (n : ℕ) (y : EuclideanSpace ℝ (Fin (m n))) : C.logLik n 0 C.η₀ y = 0 := by
  rw [logLik, div_self (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne', Real.log_one]

/-- **Core identity for the score**: `Zₙ(η)(y) = gScore D'ₙ(Σ_η^{-1/2}y)`. -/
lemma score_eq (n : ℕ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.score n η y = gScore (fun n a => C.Dw n η a) n (toEuclideanCLM (𝕜 := ℝ) (C.wh n η) y) := by
  funext a
  simp only [score, gScore, Dw]
  rw [quadForm_whiten (C.wh_whiten n η), trace_whiten (C.wh_whiten n η)]

/-- **Core identity for the information**: `Γₙ(η) = gInfo D'ₙ`. -/
lemma info_eq (n : ℕ) (η : N) : C.info n η = gInfo (fun n a => C.Dw n η a) n := by
  ext a b
  simp only [info, of_apply, gInfo_apply, Dw]
  rw [trace_whiten₂ (C.wh_whiten n η)]

/-- The whitening map `y ↦ Σₙ(0,η₀)^{-1/2} y` as a measurable equivalence. -/
noncomputable def gEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (m n)) ≃ᵐ EuclideanSpace ℝ (Fin (m n)) :=
  euclideanMEquiv (C.wh n C.η₀) (C.isUnit_det_wh n C.η₀)

lemma gEquiv_symm_apply (n : ℕ) (z : EuclideanSpace ℝ (Fin (m n))) :
    (C.gEquiv n).symm z = toEuclideanCLM (𝕜 := ℝ) (C.wh n C.η₀)⁻¹ z := rfl

/-- The whitening map `y ↦ Σₙ(0,η)^{-1/2} y` at a general nuisance `η`, as a measurable equivalence. -/
noncomputable def gEquivAt (n : ℕ) (η : N) : EuclideanSpace ℝ (Fin (m n)) ≃ᵐ EuclideanSpace ℝ (Fin (m n)) :=
  euclideanMEquiv (C.wh n η) (C.isUnit_det_wh n η)

lemma gEquivAt_symm_apply (n : ℕ) (η : N) (z : EuclideanSpace ℝ (Fin (m n))) :
    (C.gEquivAt n η).symm z = toEuclideanCLM (𝕜 := ℝ) (C.wh n η)⁻¹ z := rfl

/-- `I + E'ₙ(u)` is positive definite (`= Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2}`). -/
lemma posDef_one_add_Ew (n : ℕ) (η : N) (u : Fin q → ℝ) : (1 + C.Ew n η u).PosDef := by
  rw [C.one_add_Ew]
  exact posDef_congr (C.Sig_pd n u η) (C.isUnit_det_wh n η)

end CovData

/-! ### Experiments with these fields -/

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- `X` **is the Gaussian experiment of the covariance data `C`**: `P_{u,η} = N(0,Σₙ(u,η))`, `η₀ = C.η₀`,
`L = log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η₀)})`, `Z = ½(yᵀΣ⁻¹Σ'Σ⁻¹y - tr Σ⁻¹Σ')`, `Γ = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)`, and the score and
information fields are `scoreField` (`∂_u L`) and `infoField` (its covariance under `P_{u,η}`). -/
structure IsCovExper (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (C : CovData m q N) : Prop where
  P_eq : ∀ n u η, X.P n u η = multivariateGaussian 0 (C.Sig n u η)
  η₀_eq : X.η₀ = C.η₀
  L_eq : X.L = C.logLik
  Z_eq : X.Z = C.score
  Γ_eq : X.Γ = C.info
  sc_eq : X.sc = C.scoreField
  I_eq : X.I = C.infoField

lemma CovData.isCovExper_toExper (C : CovData m q N) : IsCovExper C.toExper C :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The **whitened, rebased** experiment: data `z = Σₙ(0,η₀)^{-1/2} y`, log-likelihood ratios relative to the base point
of each nuisance. -/
noncomputable def whitened (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (C : CovData m q N) :
    Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N :=
  rebase (experMap X C.gEquiv)

/-- The experiment **whitened and rebased at a general nuisance `η`**: true nuisance moved to `η`, data
`z = Σₙ(0,η)^{-1/2} y`, log-likelihood ratios relative to the base point of each nuisance. (For `η = η₀` this is
`whitened X C` up to the choice of the whitening.) -/
noncomputable def whitenedAt (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (C : CovData m q N) (η : N) :
    Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N :=
  rebase (experMap { X with η₀ := η } fun n => C.gEquivAt n η)

namespace IsCovExper

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **Faithfulness of `L`**: `Lₙ(u,η) = log dP_{u,η}/dP₀`, `P₀`-almost everywhere (`rnDeriv_multivariateGaussian`). -/
theorem L_ae_eq_log_rnDeriv (hX : IsCovExper X C) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    X.L n u η =ᵐ[X.P n 0 X.η₀] fun y => Real.log ((X.P n u η).rnDeriv (X.P n 0 X.η₀) y).toReal := by
  rw [hX.P_eq, hX.P_eq, hX.η₀_eq, hX.L_eq]
  filter_upwards [rnDeriv_multivariateGaussian (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u η)] with y hy
  rw [hy, ENNReal.toReal_ofReal (div_pos (mvGaussianPDFReal_pos (C.Sig_pd n u η) y)
    (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y)).le]
  rfl

/-- **Faithfulness of `Z`**: if `Σ'ₐ` is the derivative of `t ↦ Σₙ(teₐ,η)` at `0`, then `Zₙ(η)(y)ₐ` is the derivative
of `t ↦ Lₙ(teₐ,η)(y)` at `0` (the score in local coordinates; Jacobi's formula). -/
theorem hasDerivAt_L (hX : IsCovExper X C) (hd : C.IsDeriv) (n : ℕ) (η : N) (a : Fin q)
    (y : EuclideanSpace ℝ (Fin (m n))) :
    HasDerivAt (fun t : ℝ => X.L n (t • Pi.single a 1) η y) (X.Z n η y a) 0 := by
  rw [hX.L_eq, hX.Z_eq]
  have h := hasDerivAt_log_mvGaussianPDFReal (hd n η a) (by simpa using C.Sig_pd n 0 η) y
  have h2 := h.sub_const (Real.log (mvGaussianPDFReal (C.Sig n 0 C.η₀) y))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [CovData.logLik]
    rw [Real.log_div (mvGaussianPDFReal_pos (C.Sig_pd n _ η) y).ne'
      (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne']
  · simp only [zero_smul, CovData.score, quadForm]
    ring

/-- **Whitening at `η₀`**: the whitened experiment is a whitened Gaussian experiment in the builder's sense, with
`Eₙ(u) = Σₙ(0,η₀)^{-1/2}Σₙ(u,η₀)Σₙ(0,η₀)^{-1/2} - I` and `Dₙₐ = Σₙ(0,η₀)^{-1/2}Σ'ₐ(η₀)Σₙ(0,η₀)^{-1/2}`. -/
theorem isGaussianExper (hX : IsCovExper X C) :
    IsGaussianExper (whitened X C) (fun n u => C.Ew n C.η₀ u) (fun n a => C.Dw n C.η₀ a) where
  P_eq n u := by
    show (X.P n u X.η₀).map (C.gEquiv n) = _
    rw [hX.η₀_eq, hX.P_eq, CovData.gEquiv, coe_euclideanMEquiv,
      map_multivariateGaussian _ _ (C.Sig_pd n u C.η₀).posSemidef, C.one_add_Ew]
  L_eq n u := by
    funext z
    show X.L n u X.η₀ ((C.gEquiv n).symm z) - X.L n 0 X.η₀ ((C.gEquiv n).symm z) = _
    rw [hX.η₀_eq, hX.L_eq, C.logLik_sub_eq, C.gEquiv_symm_apply,
      toEuclideanCLM_mul_inv_apply (C.isUnit_det_wh n C.η₀)]
  Z_eq n := by
    funext z
    show X.Z n X.η₀ ((C.gEquiv n).symm z) = _
    rw [hX.η₀_eq, hX.Z_eq, C.score_eq, C.gEquiv_symm_apply, toEuclideanCLM_mul_inv_apply (C.isUnit_det_wh n C.η₀)]
  Γ_eq n := by
    show X.Γ n X.η₀ = _
    rw [hX.η₀_eq, hX.Γ_eq, C.info_eq]
  E_zero n := C.Ew_zero n C.η₀
  E_symm n u := C.Ew_symm n C.η₀ u
  D_symm n a := C.Dw_symm n C.η₀ a

/-- **Whitening at a general base point `(ϑ₀,η)`**: the whitened experiment is Gaussian at `η` in the builder's sense
(`IsGaussianExperAt`) with `Wₙ = Σₙ(0,η₀)^{-1/2}Σₙ(0,η)^{1/2}`, `E'ₙ(u) = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I`,
`D'ₙₐ = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}`. (The rebasing is what makes `Lₙ(0,η) = 0`, as `IsGaussianExperAt` requires.) -/
theorem isGaussianExperAt (hX : IsCovExper X C) (η : N) :
    IsGaussianExperAt (whitened X C) η (fun n => C.W n η) (fun n u => C.Ew n η u) (fun n a => C.Dw n η a) where
  W_det n := C.isUnit_det_W n η
  P_eq n u := by
    show (X.P n u η).map (C.gEquiv n) =
      (multivariateGaussian 0 (1 + C.Ew n η u)).map (toEuclideanCLM (𝕜 := ℝ) (C.W n η))
    have hu := C.isUnit_det_wh n η
    have hut : IsUnit (C.wh n η)ᵀ.det := by rwa [det_transpose]
    rw [hX.P_eq, CovData.gEquiv, coe_euclideanMEquiv,
      map_multivariateGaussian _ _ (C.Sig_pd n u η).posSemidef, C.one_add_Ew,
      map_multivariateGaussian _ _ (posDef_congr (C.Sig_pd n u η) hu).posSemidef]
    congr 1
    simp only [CovData.W, Matrix.transpose_mul, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C.wh n η)⁻¹ (C.wh n η), nonsing_inv_mul _ hu, Matrix.one_mul,
      ← Matrix.mul_assoc ((C.wh n η)ᵀ) ((C.wh n η)ᵀ)⁻¹, mul_nonsing_inv _ hut, Matrix.one_mul]
  L_eq n u := by
    funext z
    show X.L n u η ((C.gEquiv n).symm z) - X.L n 0 η ((C.gEquiv n).symm z) = _
    rw [hX.L_eq, C.logLik_sub_eq, C.gEquiv_symm_apply, C.W_inv, ← toEuclideanCLM_toEuclideanCLM]
  Z_eq n := by
    funext z
    show X.Z n η ((C.gEquiv n).symm z) = _
    rw [hX.Z_eq, C.score_eq, C.gEquiv_symm_apply, C.W_inv, ← toEuclideanCLM_toEuclideanCLM]
  Γ_eq n := by
    show X.Γ n η = _
    rw [hX.Γ_eq, C.info_eq]
  E_zero n := C.Ew_zero n η
  E_symm n u := C.Ew_symm n η u
  D_symm n a := C.Dw_symm n η a

/-- **Whitening at a general nuisance `η` as the truth**: the experiment whitened and rebased at `η` is a whitened
Gaussian experiment in the builder's sense, with `E'ₙ(u) = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I` and
`D'ₙₐ = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}`. -/
theorem isGaussianExper_whitenedAt (hX : IsCovExper X C) (η : N) :
    IsGaussianExper (whitenedAt X C η) (fun n u => C.Ew n η u) (fun n a => C.Dw n η a) where
  P_eq n u := by
    show (X.P n u η).map (C.gEquivAt n η) = _
    rw [hX.P_eq, CovData.gEquivAt, coe_euclideanMEquiv,
      map_multivariateGaussian _ _ (C.Sig_pd n u η).posSemidef, C.one_add_Ew]
  L_eq n u := by
    funext z
    show X.L n u η ((C.gEquivAt n η).symm z) - X.L n 0 η ((C.gEquivAt n η).symm z) = _
    rw [hX.L_eq, C.logLik_sub_eq, C.gEquivAt_symm_apply, toEuclideanCLM_mul_inv_apply (C.isUnit_det_wh n η)]
  Z_eq n := by
    funext z
    show X.Z n η ((C.gEquivAt n η).symm z) = _
    rw [hX.Z_eq, C.score_eq, C.gEquivAt_symm_apply, toEuclideanCLM_mul_inv_apply (C.isUnit_det_wh n η)]
  Γ_eq n := by
    show X.Γ n η = _
    rw [hX.Γ_eq, C.info_eq]
  E_zero n := C.Ew_zero n η
  E_symm n u := C.Ew_symm n η u
  D_symm n a := C.Dw_symm n η a

end IsCovExper

end MLEJets.Bridge
