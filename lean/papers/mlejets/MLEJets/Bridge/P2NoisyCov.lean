import MLEJets.Bridge.ConcreteP2
import MLEJets.NlNoiseBoundary
import GaussianLean.Traces.SpecCovDeriv
import GaussianLean.Traces.NoisyDesign
import GaussianLean.Matrices.L2NoisyBasis
import MLEJets.Bridge.L2Rep

/-!
# Part 2: the concrete model with measurement error on an arbitrary design (gap M4)

Paper: `sections/part2.tex` (data `Y(t) + ε_t`, `t ∈ Tₙ`, `ε_t` i.i.d. `N(0,σ_ε²)` independent of `Y`), Theorem
`thm:part2`, and `supp/part2.tex` (`Σ^ε = Σ_f + σ_ε²I`, `∂Σ/∂σ_ε² = I`, `r_n = σ_ε²/σ_{ε,0}² - 1`).

* `P2CovData q r d`: the Part 1 spectral covariance data on an arbitrary design (`P1CovData`: points `x_{n,s}`,
  spectral densities `f_{ϑ₀+Δₙu,η} ≥ 0`, integrable) with the noise variance `σ_ε²(u)` as a coordinate: `e : Fin q`
  is the noise coordinate, `σ_ε²(0) = σ_{ε,0}² > 0`, `∂_{u_a}σ_ε²(u)|_{u=0} = Δₙₑ 1_{a=e}` (so `∂Σ/∂σ_ε² = I`), the
  field's density does not move in the noise direction (`∂_{u_e}f = 0`) and the nuisance does not act on the noise;
  the `u`-derivatives of `f` with a Lipschitz domination (differentiation under the integral, `hasDerivAt_specCov`).
* `P2CovData.Sig`: `Σₙ(u,η) = Σ[f_{u,η}] + σ_ε²(u) I` (`specCov`), positive definite (`Sig_pd`);
  `P2CovData.dSig`: `Σ'ₐ(η) = Δₙₐ⁻¹(Σ[∂_{u_a}f] + Δₙₑ1_{a=e} I)`; `hasDeriv_Sig`.
* `P2CovData.toGauss`, `P2CovData.toModel`: the concrete skeleton model (`P2GaussCovData.toModel`, `Ω = ∏ₙℝ^{Nₙ}`,
  independent `N(0,Σₙ(0,η))`), and **`P2CovData.isCovModel`**: `P2IsCovModel` holds for it.
* `P2CovData.Sig_zero`, `P2CovData.dSig_noise`: `Σₙ(0,η₀) = Σ_f + σ_{ε,0}²I` with `Σ_f ⪰ 0`, and `Σ'ₑ = I`.
* **`P2CovData.nlnoise_finite`**: `thm:part2`(a)(i) for the noise variance and the finite-`n` part of (a)(ii) on
  the concrete model, every design: `I_{n,εε} = ½tr{(Σ^ε)^{-2}} ≤ n/(2σ_{ε,0}⁴)`, with gap at most
  `σ^{-4}tr{Σ_f(Σ^ε)^{-1}}`, and the cross bound `|I_{n,aε}| ≤ (2σ²)^{-1}(tr{(Σ^ε)⁻¹A⁺} + tr{(Σ^ε)⁻¹A⁻})`.
* `P2CovData.dSig_split`: the splitting `Σ'ₐ = Σ[Δ⁻¹(∂f)⁺] - Σ[Δ⁻¹(∂f)⁻]` into positive semidefinite parts for a
  jet coordinate `a ≠ e` (the algebraic part of the input `split` of `prop:nlnoise`).
* **`P2CovData.nlnoise`**: `prop:nlnoise` (`thm:part2`(a)(ii)) on the concrete model from `lem:nlmass` (the named
  input `P2NlNoiseInputs`); `hSig`, `hF`, `hde` and the link `P2IsCovAt` are derived.
* `P2CovData.ouNoisy`: a non-degenerate instance (`d = 1`, jet `τ = log` of the scale of `f₀(ω) = (1+|ω|)^{-2}`
  and the noise variance `σ_ε² = σ₀²e^{Δₙₑuₑ/σ₀²}`, `n` points).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric
open scoped InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-- **Part 2 covariance data on an arbitrary design** (the Part 1 data `P1CovData` with measurement error): design
points `x n s`, spectral densities `F n u η = f_{ϑ₀+Δₙu,η} ≥ 0` (integrable, measurable), their `u_a`-derivatives
`dF n η a` at `u = 0` (with a Lipschitz domination), the norming `Δₙ > 0`, the noise coordinate `e`, and the noise
variance `nv n u = σ_ε²(ϑ₀+Δₙu) > 0` with `nv n 0 = σ_{ε,0}²` and `∂_{u_a}nv = Δₙₑ1_{a=e}` at `0` (the coordinate
`ϑ_e = σ_ε²`). The field does not move in the noise direction (`dF n η e = 0`); the nuisance does not act on the
noise (`nv` does not depend on `η`). -/
structure P2CovData (q r d : ℕ) where
  K : ℕ → ℕ
  x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)
  η0 : P2Vec r
  Δ : ℕ → Fin q → ℝ
  Δ_pos : ∀ n a, 0 < Δ n a
  e : Fin q
  σ0sq : ℝ
  σ0sq_pos : 0 < σ0sq
  F : ℕ → P2Vec q → P2Vec r → EuclideanSpace ℝ (Fin d) → ℝ
  F_nonneg : ∀ n u η ω, 0 ≤ F n u η ω
  F_int : ∀ n u η, Integrable (F n u η)
  F_meas : ∀ n u η, AEStronglyMeasurable (F n u η)
  dF : ℕ → P2Vec r → Fin q → EuclideanSpace ℝ (Fin d) → ℝ
  dF_meas : ∀ n η a, AEStronglyMeasurable (dF n η a)
  dom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
    ∀ᵐ ω, ∀ t ∈ ball (0 : ℝ) ε, |F n (t • EuclideanSpace.single a 1) η ω - F n 0 η ω| ≤ b ω * |t|
  hasDerivF : ∀ n η a, ∀ᵐ ω, HasDerivAt (fun t : ℝ => F n (t • EuclideanSpace.single a 1) η ω) (dF n η a ω) 0
  dF_noise : ∀ n η, dF n η e = 0
  nv : ℕ → P2Vec q → ℝ
  nv_pos : ∀ n u, 0 < nv n u
  nv_zero : ∀ n, nv n 0 = σ0sq
  nv_deriv : ∀ n a, HasDerivAt (fun t : ℝ => nv n (t • EuclideanSpace.single a 1)) (if a = e then Δ n e else 0) 0

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d)

/-- `Σₙ(u,η) = Σ[f_{u,η}] + σ_ε²(u) I`. -/
noncomputable def Sig (n : ℕ) (u : P2Vec q) (η : P2Vec r) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  specCov volume (C.x n) (C.F n u η) + C.nv n u • 1

/-- `Σ'ₐ(η) = Δₙₐ⁻¹(Σ[∂_{u_a}f] + Δₙₑ1_{a=e} I)`, the `ϑ_a`-derivative of `Σₙ` at `ϑ₀`. -/
noncomputable def dSig (n : ℕ) (η : P2Vec r) (a : Fin q) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  (C.Δ n a)⁻¹ • (specCov volume (C.x n) (C.dF n η a) + (if a = C.e then C.Δ n C.e else 0) • 1)

theorem Sig_pd (n : ℕ) (u : P2Vec q) (η : P2Vec r) : (C.Sig n u η).PosDef :=
  posDef_add_noise (specCov_posSemidef (μ := volume) (C.x n) (C.F_nonneg n u η) (C.F_int n u η)) (C.nv_pos n u)

theorem dSig_symm (n : ℕ) (η : P2Vec r) (a : Fin q) : (C.dSig n η a)ᵀ = C.dSig n η a := by
  simp only [dSig, transpose_smul, transpose_add, specCov_symm, transpose_one]

theorem hasDeriv_Sig (n : ℕ) (η : P2Vec r) (a : Fin q) :
    HasDerivAt (fun t : ℝ => C.Sig n (t • EuclideanSpace.single a 1) η) (C.Δ n a • C.dSig n η a) 0 := by
  obtain ⟨ε, hε, b, hb, hlip⟩ := C.dom n η a
  have h1 := hasDerivAt_specCov (μ := volume) (C.x n) (w := fun t => C.F n (t • EuclideanSpace.single a 1) η)
    hε (fun t _ => C.F_meas n _ η) (by simpa using C.F_int n 0 η) (C.dF_meas n η a) hb
    (by simpa using hlip) (C.hasDerivF n η a)
  have h2 := (C.nv_deriv n a).smul_const (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)
  have h := h1.add h2
  have hΔ := (C.Δ_pos n a).ne'
  rw [dSig, smul_smul, mul_inv_cancel₀ hΔ, one_smul]
  exact h

/-- The covariance data of the Gaussian model (`P2GaussCovData`). -/
noncomputable def toGauss : P2GaussCovData q r where
  N := C.K
  η0 := C.η0
  Δ := C.Δ
  noise := some C.e
  Sig := C.Sig
  dSig := C.dSig
  Δ_pos := C.Δ_pos
  Sig_pd := C.Sig_pd
  dSig_symm := C.dSig_symm
  hasDeriv := C.hasDeriv_Sig

/-- **The concrete Part 2 model with measurement error** (`Ω = ∏ₙℝ^{Nₙ}`, independent `N(0,Σₙ(0,η))`). -/
noncomputable def toModel (A : P2Atoms q r C.K) : P2Model q r := C.toGauss.toModel A

/-- **`P2IsCovModel` holds for the concrete model with measurement error.** -/
theorem isCovModel (A : P2Atoms q r C.K) :
    P2IsCovModel (C.toModel A) (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a) C.Sig
      (fun n η a => C.Δ n a • C.dSig n η a) :=
  C.toGauss.isCovModel_toModel A

/-- The field part `Σ_f = Σ[f₀]` of the covariance at the truth. -/
noncomputable def Sf (n : ℕ) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := specCov volume (C.x n) (C.F n 0 C.η0)

theorem Sf_psd (n : ℕ) : (C.Sf n).PosSemidef :=
  specCov_posSemidef (μ := volume) (C.x n) (C.F_nonneg n 0 C.η0) (C.F_int n 0 C.η0)

/-- `Σₙ(0,η₀) = Σ_f + σ_{ε,0}² I`. -/
theorem Sig_zero (n : ℕ) : C.Sig n 0 C.η0 = C.Sf n + C.σ0sq • 1 := by
  rw [Sig, C.nv_zero]; rfl

lemma specCov_zero_fn (n : ℕ) : specCov volume (C.x n) (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  ext j k; simp [specCov]

/-- `∂Σ/∂σ_ε² = I`: `Σ'ₑ = I`. -/
theorem dSig_noise (n : ℕ) (η : P2Vec r) : C.dSig n η C.e = 1 := by
  rw [dSig, C.dF_noise, C.specCov_zero_fn, ite_eq_left rfl, zero_add, smul_smul, inv_mul_cancel₀ (C.Δ_pos n C.e).ne',
    one_smul]

/-- **`thm:part2`(a)(i) for the noise variance and the finite-`n` part of (a)(ii), on the concrete model, every
design and every `n`**: `I_{n,εε} = ½tr{(Σ^ε)^{-2}}`, `0 ≤ n/(2σ⁴) - I_{n,εε} ≤ σ^{-4}tr{Σ_f(Σ^ε)^{-1}}` (in particular
`I_{n,εε} ≤ n/(2σ⁴)`), and `|I_{n,aε}| ≤ (2σ²)^{-1}(tr{(Σ^ε)⁻¹A⁺} + tr{(Σ^ε)⁻¹A⁻})` for every splitting of `Σ'ₐ` into
positive semidefinite parts. All of `P2_nlnoise_finite`'s structural inputs are derived. -/
theorem nlnoise_finite (A : P2Atoms q r C.K) (n : ℕ) :
    let M := C.toModel A
    let Sg := fun n => C.Sig n 0 C.η0
    ((M.Info n 0 M.η0 C.e C.e = ((Sg n)⁻¹ * (Sg n)⁻¹).trace / 2 ∧
      0 ≤ (M.N n : ℝ) / (2 * C.σ0sq ^ 2) - M.Info n 0 M.η0 C.e C.e ∧
      (M.N n : ℝ) / (2 * C.σ0sq ^ 2) - M.Info n 0 M.η0 C.e C.e ≤ (C.Sf n * (Sg n)⁻¹).trace / C.σ0sq ^ 2) ∧
    ∀ a (Ap Am : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ), Ap.PosSemidef → Am.PosSemidef → C.dSig n C.η0 a = Ap - Am →
      |M.Info n 0 M.η0 a C.e| ≤ (2 * C.σ0sq)⁻¹ * (((Sg n)⁻¹ * Ap).trace + ((Sg n)⁻¹ * Am).trace)) :=
  P2_nlnoise_finite (C.isCovModel A).toP2IsCovAt C.e (M := C.toModel A) C.Sf C.σ0sq_pos
    (fun n => C.Sig_zero n) C.Sf_psd (fun n => C.dSig_noise n C.η0) n

/-- **The splitting of `Σ'ₐ`** (jet coordinate `a ≠ e`, `∂_{u_a}f` integrable): `Σ'ₐ = Σ[Δ⁻¹(∂f)⁺] - Σ[Δ⁻¹(∂f)⁻]`
with both parts positive semidefinite (covariance matrices of nonnegative densities). -/
theorem dSig_split (n : ℕ) (η : P2Vec r) {a : Fin q} (ha : a ≠ C.e) (hint : Integrable (C.dF n η a)) :
    C.dSig n η a = specCov volume (C.x n) (fun ω => (C.Δ n a)⁻¹ * max (C.dF n η a ω) 0) -
      specCov volume (C.x n) (fun ω => (C.Δ n a)⁻¹ * max (-C.dF n η a ω) 0) ∧
    (specCov volume (C.x n) (fun ω => (C.Δ n a)⁻¹ * max (C.dF n η a ω) 0)).PosSemidef ∧
    (specCov volume (C.x n) (fun ω => (C.Δ n a)⁻¹ * max (-C.dF n η a ω) 0)).PosSemidef := by
  have hΔ : 0 ≤ (C.Δ n a)⁻¹ := inv_nonneg.2 (C.Δ_pos n a).le
  have hp : Integrable (fun ω => (C.Δ n a)⁻¹ * max (C.dF n η a ω) 0) := (hint.pos_part).const_mul _
  have hm : Integrable (fun ω => (C.Δ n a)⁻¹ * max (-C.dF n η a ω) 0) := (hint.neg.pos_part).const_mul _
  refine ⟨?_, specCov_posSemidef (C.x n) (fun ω => mul_nonneg hΔ (le_max_right _ _)) hp,
    specCov_posSemidef (C.x n) (fun ω => mul_nonneg hΔ (le_max_right _ _)) hm⟩
  ext j k
  simp only [dSig, ite_eq_right ha, zero_smul, add_zero]
  simp only [specCov, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
  rw [← integral_sub]
  · rw [← integral_const_mul]
    congr 1; funext ω
    have : C.dF n η a ω = max (C.dF n η a ω) 0 - max (-C.dF n η a ω) 0 := by
      rcases le_total 0 (C.dF n η a ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    conv_lhs => rw [this]
    ring
  all_goals
    refine Integrable.bdd_mul (c := 1) ?_ (by fun_prop) (Eventually.of_forall fun ω => ?_)
    · first | exact hp | exact hm
    · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

/-- The positive and negative parts `Σ[Δ⁻¹(∂_{u_a}f)^±]` of `Σ'ₐ` (`dSig_split`). -/
noncomputable def dSigP (n : ℕ) (a : Fin q) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  specCov volume (C.x n) (fun ω => (C.Δ n a)⁻¹ * max (C.dF n C.η0 a ω) 0)

noncomputable def dSigM (n : ℕ) (a : Fin q) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  specCov volume (C.x n) (fun ω => (C.Δ n a)⁻¹ * max (-C.dF n C.η0 a ω) 0)

/-- **The analytic inputs of `prop:nlnoise` on the concrete model** (`lem:nlmass` with `lem:gdhs`(a)), with the
splitting of `Σ'ₐ` derived (`dSig_split`): `tr{Σ_f(Σ^ε)^{-1}} ≤ CN_n^d` (`mass`); for every jet coordinate `a ≠ e`,
`∂_{u_a}f` integrable and `tr{(Σ^ε)⁻¹Σ[(∂f)^+]} + tr{(Σ^ε)⁻¹Σ[(∂f)^-]} ≤ C∫_{|ω|≤N_n}w_{γ_a}` (`split`). -/
structure NlMass (Nd : ℕ → ℝ) (menv1 : ℕ → Fin q → ℝ) (Cc : ℝ) : Prop where
  mass : ∀ᶠ n in atTop, (C.Sf n * (C.Sig n 0 C.η0)⁻¹).trace ≤ Cc * Nd n
  dF_int : ∀ n a, a ≠ C.e → Integrable (C.dF n C.η0 a)
  split : ∀ a, a ≠ C.e → ∀ᶠ n in atTop,
    ((C.Sig n 0 C.η0)⁻¹ * C.dSigP n a).trace + ((C.Sig n 0 C.η0)⁻¹ * C.dSigM n a).trace ≤ Cc * menv1 n a

/-- `P2NlNoiseInputs` for the concrete model from `NlMass` (the splitting is derived). -/
theorem nlNoiseInputs (A : P2Atoms q r C.K) {Nd : ℕ → ℝ} {menv1 : ℕ → Fin q → ℝ} {Cc : ℝ}
    (h : C.NlMass Nd menv1 Cc) :
    P2NlNoiseInputs (C.toModel A) (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a) C.e C.Sf Nd menv1 Cc where
  mass := h.mass
  split a ha := (h.split a ha).mono fun n hn => by
    obtain ⟨h1, h2, h3⟩ := C.dSig_split n C.η0 ha (h.dF_int n a ha)
    exact ⟨C.dSigP n a, C.dSigM n a, h2, h3, h1, hn⟩

/-- **`prop:nlnoise` (`thm:part2`(a)(ii)) on the concrete model with measurement error, every design**: from
`lem:nlmass` (`NlMass`), (i) `|I_{n,εε}/(n/(2σ⁴)) - 1| ≤ 2CN_n^d/n`, so `I_{n,εε} = n/(2σ⁴){1+o(1)}` when
`N_n^d = o(n)`; (ii) `|I_{n,aε}| ≤ (C/(2σ²))∫_{|ω|≤N_n}w_{γ_a}`; (iii) the normalized cross entries tend to zero
under the stated orders (decoupling of the noise variance from the jet). -/
theorem nlnoise (A : P2Atoms q r C.K) {Nd : ℕ → ℝ} {menv1 : ℕ → Fin q → ℝ} {Cc : ℝ} (h : C.NlMass Nd menv1 Cc)
    (hNpos : ∀ᶠ n in atTop, 0 < C.K n) (hm1 : ∀ n a, 0 ≤ menv1 n a) :
    let M := C.toModel A
    let s := C.σ0sq
    let e := C.e
    (∀ᶠ n in atTop, |M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2)) - 1| ≤ 2 * Cc * (Nd n / M.N n)) ∧
    (Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0) →
      Tendsto (fun n => M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2))) atTop (𝓝 1)) ∧
    (∀ a, a ≠ e → ∀ᶠ n in atTop, |M.Info n 0 M.η0 a e| ≤ Cc / (2 * s) * menv1 n a) ∧
    (∀ a, a ≠ e → ∀ (menv2 : ℕ → ℝ) (c : ℝ), 0 < c → (∀ᶠ n in atTop, 0 < menv2 n) →
      (∀ᶠ n in atTop, c * menv2 n ≤ M.Info n 0 M.η0 a a) → Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e)| ≤
        |Cc| / Real.sqrt c * Real.sqrt (menv1 n a ^ 2 / (menv2 n * M.N n))) ∧
      (Tendsto (fun n => menv1 n a ^ 2 / (menv2 n * M.N n)) atTop (𝓝 0) →
        Tendsto (fun n => M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e))
          atTop (𝓝 0))) :=
  P2_prop_nlnoise (C.isCovModel A).toP2IsCovAt C.e (M := C.toModel A) C.Sf C.σ0sq_pos (fun n => C.Sig_zero n)
    C.Sf_psd (fun n => C.dSig_noise n C.η0) Nd menv1 (C.nlNoiseInputs A h) hNpos hm1

/-! ### The `L²` representation with the noisy symbol -/

section Rep

open GaussianLean.L2Noisy GaussianLean.L2Compression

/-- The field density at the truth, `f₀ = f_{ϑ₀,η₀} > 0` (the same for every `n`), with the whitening factors
`WₙWₙᵀ = Σₙ(0,η₀) = Σ[f₀] + σ_{ε,0}²I`. -/
structure RepBase where
  f0 : EuclideanSpace ℝ (Fin d) → ℝ
  F_zero : ∀ n, C.F n 0 C.η0 = f0
  f0_pos : ∀ ω, 0 < f0 ω
  f0_meas : Measurable f0
  W : ∀ n, Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ
  unit : ∀ n, IsUnit (W n).det
  eq : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0

variable {C}

lemma RepBase.eq' (B : C.RepBase) (n : ℕ) : B.W n * (B.W n)ᵀ = specCov volume (C.x n) B.f0 + C.σ0sq • 1 := by
  rw [B.eq n, Sig, C.nv_zero, B.F_zero n]

lemma RepBase.f0_int (B : C.RepBase) : Integrable B.f0 := B.F_zero 0 ▸ C.F_int 0 0 C.η0

lemma RepBase.inv_eq (B : C.RepBase) (n : ℕ) :
    (B.W n)⁻¹ * (specCov volume (C.x n) B.f0 + C.σ0sq • 1) * ((B.W n)⁻¹)ᵀ = 1 := by
  rw [← B.eq' n, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (B.unit n), Matrix.one_mul,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (B.unit n), Matrix.transpose_one]

variable (C)

/-- **The `L²` representation of the Part 2 covariance with measurement error** (`supp/part2.tex`,
`ℋ = L²(f) ⊕ ℓ²(T_n)`): `X = (ℝ^d × Fin 2) ⊕ ℕ`, `ν = (dω ⊗ count) ⊕ count_{T_n}`, `φᵢ = (f₀^{1/2}`-trigonometric
polynomial with coefficients `W⁻ᵀeᵢ`, `σ_{ε,0}W⁻¹eᵢ)`, and the noisy symbol
`R_{u,η} = (f_{u,η}/f₀ - 1) ⊕ (σ_ε²(u)/σ_{ε,0}² - 1)` (`r_p ⊕ r_n` of the paper). -/
noncomputable def l2Rep (B : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) :
    L2Rep q (P2Vec r) C.K ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) where
  ν n := noisyMeasN volume (C.K n)
  φ n := noisyBasisN B.f0 (C.x n) (B.W n)⁻¹ C.σ0sq
  ortho n := l2Ortho_noisyBasisN (fun ω => (B.f0_pos ω).le) B.f0_meas B.f0_int _ _ C.σ0sq_pos.le (B.inv_eq n)
  η₀ := C.η0
  r n u η := Sum.elim (fun p => C.F n (WithLp.toLp 2 u) η p.1 / B.f0 p.1 - 1)
    fun _ => C.nv n (WithLp.toLp 2 u) / C.σ0sq - 1
  r_zero n z := by
    have h0 : (WithLp.toLp 2 (0 : Fin q → ℝ) : P2Vec q) = 0 := rfl
    cases z with
    | inl p => simp only [Sum.elim_inl, h0, B.F_zero n, div_self (B.f0_pos p.1).ne', sub_self]
    | inr j => simp only [Sum.elim_inr, h0, C.nv_zero n, div_self C.σ0sq_pos.ne', sub_self]
  Dr := DrE
  D2r := D2rE
  M := Me
  ρ _ z := Sum.elim (fun p => ‖p.1‖) (fun _ => 0) z

/-- **Whitening with the noisy symbol**: `W⁻¹Σₙ(u,η)W⁻ᵀ = I + Eₙ(u,η)` for the `L²` representation, at every
`(u,η)`. -/
theorem l2Rep_whitens (B : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) :
    (C.l2Rep B DrE D2rE Me).WhitensCov (fun n u η => C.Sig n (WithLp.toLp 2 u) η) B.W := fun n =>
  ⟨B.unit n, B.eq n, fun u η => whiten_noisyBasisN (fun ω => B.f0_pos ω) B.f0_meas B.f0_int _ _ (B.unit n)
    C.σ0sq_pos (B.eq' n) (C.F_int n _ η) _⟩

end Rep

/-! ### A non-degenerate instance -/

section Instance

open Real

/-- `f₀(ω) = (1+|ω|)^{-2}` on `ℝ¹`. -/
noncomputable def ouF0 (ω : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 + ‖ω‖) ^ (-(2 : ℝ))

lemma ouF0_pos (ω : EuclideanSpace ℝ (Fin 1)) : 0 < ouF0 ω := Real.rpow_pos_of_pos (by positivity) _

lemma ouF0_int : Integrable ouF0 :=
  integrable_one_add_norm (E := EuclideanSpace ℝ (Fin 1)) (μ := volume) (r := 2) (by simp)

lemma ouF0_meas : Measurable ouF0 := by
  unfold ouF0; fun_prop

lemma single_apply_zero (t : ℝ) (a : Fin 2) :
    (t • EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = if a = 0 then t else 0 := by
  fin_cases a <;> simp

lemma single_apply_one (t : ℝ) (a : Fin 2) :
    (t • EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = if a = 1 then t else 0 := by
  fin_cases a <;> simp

/-- **A non-degenerate instance** (`d = 1`, `q = 2`, no nuisance): any design `x` with `Kₙ` points, the field density
`f_{ϑ₀+Δₙu} = c₀e^{Δₙ₀u₀}f₀` with `f₀(ω) = (1+|ω|)^{-2}` (jet coordinate `ϑ₀ = log` of the scale), and the noise
variance `σ_ε²(u) = σ₀²e^{Δₙ₁u₁/σ₀²}` (noise coordinate `e = 1`; `∂_{u₁}σ_ε² = Δₙ₁` at `u = 0`). -/
noncomputable def ouNoisy (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin 1)) (Δ : ℕ → Fin 2 → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (c0 σ0sq : ℝ) (hc0 : 0 < c0) (hσ : 0 < σ0sq) : P2CovData 2 0 1 where
  K := K
  x := x
  η0 := 0
  Δ := Δ
  Δ_pos := hΔ
  e := 1
  σ0sq := σ0sq
  σ0sq_pos := hσ
  F n u _ ω := c0 * exp (Δ n 0 * u 0) * ouF0 ω
  F_nonneg n u _ ω := by have := ouF0_pos ω; positivity
  F_int n u _ := ouF0_int.const_mul _
  F_meas n u _ := (ouF0_meas.const_mul _).aestronglyMeasurable
  dF n _ a ω := if a = 0 then Δ n 0 * (c0 * ouF0 ω) else 0
  dF_meas n _ a := by
    split_ifs
    · exact ((ouF0_meas.const_mul _).const_mul _).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  dom n _ a := by
    refine ⟨(Δ n 0)⁻¹, inv_pos.2 (hΔ n 0), fun ω => 2 * Δ n 0 * (c0 * ouF0 ω),
      (ouF0_int.const_mul _).const_mul _, Eventually.of_forall fun ω t ht => ?_⟩
    have hf := ouF0_pos ω
    rw [single_apply_zero]
    simp only [PiLp.zero_apply, mul_zero, exp_zero, mul_one]
    split_ifs with ha
    · have ht' : |t| < (Δ n 0)⁻¹ := by simpa using ht
      have h1 : |Δ n 0 * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos (hΔ n 0)]
        have := mul_lt_mul_of_pos_left ht' (hΔ n 0)
        rw [mul_inv_cancel₀ (hΔ n 0).ne'] at this; exact this.le
      have h2 := Real.abs_exp_sub_one_le h1
      rw [abs_mul, abs_of_pos (hΔ n 0)] at h2
      have : c0 * exp (Δ n 0 * t) * ouF0 ω - c0 * ouF0 ω = c0 * ouF0 ω * (exp (Δ n 0 * t) - 1) := by ring
      rw [this, abs_mul, abs_of_pos (mul_pos hc0 hf)]
      calc c0 * ouF0 ω * |exp (Δ n 0 * t) - 1| ≤ c0 * ouF0 ω * (2 * (Δ n 0 * |t|)) :=
            mul_le_mul_of_nonneg_left h2 (mul_pos hc0 hf).le
        _ = _ := by ring
    · simp only [mul_zero, exp_zero, mul_one, sub_self, abs_zero]
      have := hΔ n 0
      positivity
  hasDerivF n _ a := Eventually.of_forall fun ω => by
    simp only [single_apply_zero]
    split_ifs with ha
    · have h := ((hasDerivAt_id (0 : ℝ)).const_mul (Δ n 0)).exp.const_mul c0 |>.mul_const (ouF0 ω)
      refine h.congr_deriv ?_
      show c0 * (rexp (Δ n 0 * (0 : ℝ)) * (Δ n 0 * 1)) * ouF0 ω = Δ n 0 * (c0 * ouF0 ω)
      rw [mul_zero, exp_zero]; ring
    · simpa using hasDerivAt_const (0 : ℝ) (c0 * ouF0 ω)
  dF_noise n _ := by funext ω; simp
  nv n u := σ0sq * exp (Δ n 1 * u 1 / σ0sq)
  nv_pos n u := by positivity
  nv_zero n := by simp
  nv_deriv n a := by
    simp only [single_apply_one]
    split_ifs with ha
    · have h := (((hasDerivAt_id (0 : ℝ)).const_mul (Δ n 1)).div_const σ0sq).exp.const_mul σ0sq
      convert h using 1
      · subst ha; simp
      · field_simp; simp
    · have : a = 0 := by omega
      simpa [this] using hasDerivAt_const (0 : ℝ) σ0sq

end Instance

end P2CovData

end MLEJets.Bridge
