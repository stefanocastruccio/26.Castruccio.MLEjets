import AsymptoticStats.Optimality

/-!
# Regular and efficient estimators; concrete forms of the local asymptotic bound

On `E = EuclideanSpace ℝ (Fin q)`, with local experiments `Q h n ≪ P n` (`h ∈ E`), log-likelihood
ratios `Λ h n` (`(dQₙʰ/dPₙ).toReal = exp Λₙ(h)` `Pₙ`-a.e., `hΛ`) and the LAN expansion
`Λₙ(h) = ⟪h, Δₙ⟫ - hᵀΓh/2 + o_{Pₙ}(1)` (`hLAN`), as in `AsymptoticStats.ConvolutionMulti`.

## Main definitions

* `IsRegularEst Q T L`: `Tₙ` is **regular** with limit law `L`: `Tₙ - h ⇒ L` under `Qₙʰ` for
  every `h`;
* `IsEfficientExpansion P T Δ Γ`: `Tₙ = Γ⁻¹Δₙ + o_{Pₙ}(1)` (in norm);
* `AttainsBound Q T Γ`: `Tₙ` is regular with limit law `N(0, Γ⁻¹)` (so the limiting risk of every
  bounded continuous loss is the Gaussian risk, `AttainsBound.tendsto_risk`);
* `LocalMinimaxConv P Q Δ Γ`: the **convolution / lower bound** statement: every regular `Tₙ`
  with limit law `L` for which `(Tₙ, Δₙ)` converges jointly under `Pₙ` has
  `L = N(0, Γ⁻¹) ∗ M` for some probability measure `M`, and `∫⁻ ℓ dN(0, Γ⁻¹) ≤ ∫⁻ ℓ dL` for every
  bowl-shaped loss `ℓ`.

## Main results

* `tendsto_charFun_leCamThird_vec`: **general vector Le Cam third lemma** (characteristic
  functions): if `(Xₙ, Λₙ) ⇒ (V, Z)` under `Pₙ` in `E × ℝ` and `E e^Z = 1`, then
  `φ_{Xₙ under Qₙ}(t) → E[e^Z e^{i⟪t,V⟫}]`;
* `tendstoInDistribution_leCamThird_multivariateGaussian`: **vector Le Cam third lemma**: if
  `(Xₙ, Λₙ) ⇒ (V, Z)` under `Pₙ` and, for every `t`, `(⟪t,V⟫, Z)` is bivariate Gaussian with mean
  `(⟪t,μ⟫, -σ²/2)` and covariance `!![tᵀΣt, ⟪t,τ⟫; ⟪t,τ⟫, σ²]` (Cramér–Wold form of "`(V, Z)` is
  jointly Gaussian with `V`-mean `μ`, `V`-covariance `Σ`, `Z`-mean `-σ²/2`, `Z`-variance `σ²`,
  covariance vector `τ` between `V` and `Z`"), then `Xₙ ⇒ N(μ + τ, Σ)` under `Qₙ`;
* `attainsBound_of_isEfficientExpansion`: under LAN with `Γ ≻ 0` and `Δₙ ⇒ N(0, Γ)` under `Pₙ`, an
  estimator with an efficient expansion `Tₙ = Γ⁻¹Δₙ + o_P(1)` is regular with limit law
  `N(0, Γ⁻¹)` (`AttainsBound`);
* `localMinimaxConv`: under LAN with `Γ ≻ 0` and `Δₙ ⇒ N(0, Γ)`, `LocalMinimaxConv P Q Δ Γ` holds
  (Hájek's convolution theorem `hajek_convolution_multi` + Anderson's lemma
  `lintegral_le_of_regular`);
* `AttainsBound.tendsto_risk`, `LocalMinimaxConv.lintegral_le`: an estimator attaining the bound has
  limiting risk `∫ ℓ dN(0, Γ⁻¹)` for bounded continuous `ℓ`, which is `≤` the limiting risk of
  every other regular estimator with jointly converging `(Tₙ, Δₙ)` (bowl-shaped `ℓ`).

Auxiliary: `charFun_map_inner_one`, `charFun_map_sub_const`, `norm_toLp_prod_le`,
`integral_exp_inner_mul_cexp_inner_inv`.

## How the skeleton's opaque predicates should be replaced

In `MLEJets.Skeleton.Tools`, `Opq.lam φ Γ η` ("along the subsequence `φ` on which `Γₙ → Γ` the
local asymptotic minimax and convolution theorems hold with bound `N(0, Γ⁻¹)`") should become
`LocalMinimaxConv (fun k => P (φ k)) (fun h k => Q h (φ k)) (fun k => Δ (φ k)) Γ` for the local
experiments at `(ϑ₀, η)` reindexed along `φ`, and the field `a_lam` becomes an application of
`localMinimaxConv` to the reindexed sequences (LAN along `φ` with the limit `Γ`, and
`Δ_{φ k} ⇒ N(0, Γ)`). Likewise `Opq.attains T η` should become: for every strictly monotone `φ`
with `Γ_{φ k} → Γ`, `AttainsBound (fun h k => Q h (φ k)) (fun k ω => toLp 2 (T (φ k) ω)) Γ`
(the skeleton's estimators take values in `Fin q → ℝ`; `toLp 2` turns them into elements of
`EuclideanSpace ℝ (Fin q)`), and the `attains` part of `c5` follows from
`attainsBound_of_isEfficientExpansion` applied along `φ`. All definitions use a fixed `Γ`; the
subsequence versions are obtained simply by reindexing, as the definitions are stated for
arbitrary sequences of experiments.

The limit of a joint convergence in `LocalMinimaxConv` is a probability measure `J` on `E × E`
(`TendstoInDistribution (fun n ω => (Tₙ ω, Δₙ ω)) atTop id P J`), so the definition does not
quantify over auxiliary probability spaces (no universe parameters).
-/

open MeasureTheory ProbabilityTheory Complex Filter Matrix WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace AsymptoticStats

variable {q : ℕ}

/-! ### Characteristic-function identities -/

section CharFun

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → EuclideanSpace ℝ (Fin q)}

/-- The characteristic function of a projection at `1`: `φ_{⟪t,X⟫}(1) = φ_X(t)`. -/
lemma charFun_map_inner_one (hX : AEMeasurable X μ) (t : EuclideanSpace ℝ (Fin q)) :
    charFun (μ.map (fun ω => ⟪t, X ω⟫)) 1 = charFun (μ.map X) t := by
  have hXi : AEMeasurable (fun ω => ⟪t, X ω⟫) μ := by fun_prop
  rw [charFun_apply_real, charFun_apply, integral_map hXi (by fun_prop),
    integral_map hX (by fun_prop)]
  congr 1 with ω
  rw [real_inner_comm t (X ω)]
  push_cast
  ring_nf

/-- Characteristic function of a shifted vector: `φ_{X - h}(t) = e^{-i⟪t,h⟫} φ_X(t)`. -/
lemma charFun_map_sub_const (hX : AEMeasurable X μ) (h t : EuclideanSpace ℝ (Fin q)) :
    charFun (μ.map (fun ω => X ω - h)) t = cexp (-(⟪t, h⟫ * I)) * charFun (μ.map X) t := by
  have hXh : AEMeasurable (fun ω => X ω - h) μ := by fun_prop
  rw [charFun_apply, charFun_apply, integral_map hXh (by fun_prop),
    integral_map hX (by fun_prop), ← integral_const_mul]
  congr 1 with ω
  rw [← Complex.exp_add]
  congr 1
  rw [inner_sub_left, real_inner_comm h t]
  push_cast
  ring

end CharFun

/-! ### Le Cam's third lemma for vector statistics -/

section ThirdLemma

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Le Cam's third lemma for vector statistics, general form** (characteristic functions).
Let `Qₙ ≪ Pₙ`, `Lₙ = (dQₙ/dPₙ).toReal` and `Λₙ` real with `Pₙ(Lₙ ≠ exp Λₙ) → 0`. If under `Pₙ`
`(Xₙ, Λₙ) ⇒ (V, Z)` in `ℝ^q × ℝ` and `E e^Z = 1`, then under `Qₙ` the characteristic function of
`Xₙ` converges to `t ↦ E[e^Z e^{i⟪t,V⟫}]`. (Scalar lemma `tendsto_charFun_leCamThird` applied to
`⟪t, Xₙ⟫`.) -/
theorem tendsto_charFun_leCamThird_vec (hQP : ∀ n, Q n ≪ P n)
    {X : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : ∀ n, Ω n → ℝ}
    {V : Ω' → EuclideanSpace ℝ (Fin q)} {Z : Ω' → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (X n ω, Λ n ω)) atTop (fun ω => (V ω, Z ω)) P P')
    (hΛ : Tendsto (fun n => P n {ω | ((Q n).rnDeriv (P n) ω).toReal ≠ Real.exp (Λ n ω)}) atTop
      (𝓝 0))
    (hmean : ∫ ω, Real.exp (Z ω) ∂P' = 1) (t : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun n => charFun ((Q n).map (X n)) t) atTop
      (𝓝 (∫ ω, (Real.exp (Z ω) : ℂ) * cexp (⟪t, V ω⟫ * I) ∂P')) := by
  have hg : Continuous fun p : EuclideanSpace ℝ (Fin q) × ℝ => (⟪t, p.1⟫, p.2) := by fun_prop
  have hconv' : TendstoInDistribution (fun n ω => (⟪t, X n ω⟫, Λ n ω)) atTop
      (fun ω => (⟪t, V ω⟫, Z ω)) P P' := by
    simpa [Function.comp_def] using hconv.continuous_comp hg
  have h := tendsto_charFun_leCamThird hQP hconv' hΛ hmean 1
  simp only [Complex.ofReal_one, one_mul] at h
  refine h.congr fun n => ?_
  exact charFun_map_inner_one ((hconv.forall_aemeasurable n).fst.mono_ac (hQP n)) t

/-- **Le Cam's third lemma for vector statistics** (van der Vaart 1998, Example 6.7, vector form).
Let `Qₙ ≪ Pₙ`, `Lₙ = (dQₙ/dPₙ).toReal`, `Λₙ` real with `Pₙ(Lₙ ≠ exp Λₙ) → 0`, and
`(Xₙ, Λₙ) ⇒ (V, Z)` under `Pₙ` in `ℝ^q × ℝ`, where `(V, Z)` is jointly Gaussian with `V`-mean `μ`,
`V`-covariance `Σ`, `Z ~ N(-σ²/2, σ²)` and covariance vector `τ = Cov(V, Z)`; joint Gaussianity is
stated in Cramér–Wold form: for every `t`, `(⟪t,V⟫, Z)` has law
`N((⟪t,μ⟫, -σ²/2), !![tᵀΣt, ⟪t,τ⟫; ⟪t,τ⟫, σ²])` (`hW`, with these `2 × 2` matrices positive
semidefinite, `hS`). Then under `Qₙ`, `Xₙ ⇒ N(μ + τ, Σ)`. -/
theorem tendstoInDistribution_leCamThird_multivariateGaussian (hQP : ∀ n, Q n ≪ P n)
    {X : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : ∀ n, Ω n → ℝ}
    (hΛ : Tendsto (fun n => P n {ω | ((Q n).rnDeriv (P n) ω).toReal ≠ Real.exp (Λ n ω)}) atTop
      (𝓝 0))
    {μ τ : EuclideanSpace ℝ (Fin q)} {S : Matrix (Fin q) (Fin q) ℝ} (hSpos : S.PosSemidef)
    {s : ℝ≥0}
    (hS : ∀ t : EuclideanSpace ℝ (Fin q),
      (!![t.ofLp ⬝ᵥ S *ᵥ t.ofLp, ⟪t, τ⟫; ⟪t, τ⟫, (s : ℝ)]).PosSemidef)
    {V : Ω' → EuclideanSpace ℝ (Fin q)} {Z : Ω' → ℝ}
    (hW : ∀ t : EuclideanSpace ℝ (Fin q), HasLaw (fun ω => toLp 2 ![⟪t, V ω⟫, Z ω])
      (multivariateGaussian (toLp 2 ![⟪t, μ⟫, -(s : ℝ) / 2])
        !![t.ofLp ⬝ᵥ S *ᵥ t.ofLp, ⟪t, τ⟫; ⟪t, τ⟫, (s : ℝ)]) P')
    (hconv : TendstoInDistribution (fun n ω => (X n ω, Λ n ω)) atTop (fun ω => (V ω, Z ω)) P P') :
    TendstoInDistribution X atTop id Q (multivariateGaussian (μ + τ) S) := by
  -- the Gaussian identity, along each direction `t`
  have hid : ∀ (t : EuclideanSpace ℝ (Fin q)) (r : ℝ),
      ∫ ω, (Real.exp (Z ω) : ℂ) * cexp (r * ⟪t, V ω⟫ * I) ∂P'
        = cexp (r * (⟪t, μ⟫ + ⟪t, τ⟫) * I - (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) * r ^ 2 / 2) := by
    intro t r
    have h := integral_exp_mul_cexp_bivariateGaussian
      (v := ⟨t.ofLp ⬝ᵥ S *ᵥ t.ofLp, hSpos.dotProduct_mulVec_nonneg _⟩) (hS t) (hW t) r
    exact h
  have hmean : ∫ ω, Real.exp (Z ω) ∂P' = 1 := by
    have h := hid 0 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero] at h
    exact_mod_cast h
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (hconv.forall_aemeasurable n).fst.mono_ac (hQP n)) aemeasurable_id fun t => ?_
  have h := tendsto_charFun_leCamThird_vec hQP hconv hΛ hmean t
  have h1 := hid t 1
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h1
  rw [h1] at h
  rw [Measure.map_id, charFun_multivariateGaussian hSpos, inner_add_right]
  convert h using 3
  push_cast
  ring

end ThirdLemma

/-! ### Definitions -/

section Defs

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `Tₙ` is a **regular** estimator sequence (local parametrization, van der Vaart 1998, §8.5) with
limit law `L`: under every local alternative `Qₙʰ`, `Tₙ - h ⇒ L` (the same `L` for all `h`). -/
def IsRegularEst (Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n))
    [∀ h n, IsProbabilityMeasure (Q h n)] (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q))
    (L : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure L] : Prop :=
  ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L

/-- `Tₙ` has an **efficient expansion** under `Pₙ`: `Tₙ = Γ⁻¹Δₙ + o_{Pₙ}(1)`, i.e.
`‖Tₙ - Γ⁻¹Δₙ‖ = o_{Pₙ}(1)` (outer probability), with `Γ⁻¹Δₙ` written
`toLp 2 (Γ⁻¹ *ᵥ (Δₙ).ofLp)`. -/
def IsEfficientExpansion (P : ∀ n, Measure (Ω n)) (T Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q))
    (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ConvP P (fun n ω => ‖T n ω - toLp 2 (Γ⁻¹ *ᵥ (Δ n ω).ofLp)‖)

/-- `Tₙ` **attains the local asymptotic bound** `N(0, Γ⁻¹)`: it is regular with limit law
`N(0, Γ⁻¹)`. Consequently (`AttainsBound.tendsto_risk`) for every bounded continuous loss `ℓ` and
every `h`, `E_{Qₙʰ} ℓ(Tₙ - h) → ∫ ℓ dN(0, Γ⁻¹)`, which by `localMinimaxConv` is the smallest
possible limiting risk of a regular estimator for bowl-shaped `ℓ`. Concrete replacement for the
skeleton's opaque `Opq.attains`. -/
def AttainsBound (Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n))
    [∀ h n, IsProbabilityMeasure (Q h n)] (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q))
    (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  IsRegularEst Q T (multivariateGaussian 0 Γ⁻¹)

/-- **Convolution theorem and local lower bound for regular estimators** at the bound `N(0, Γ⁻¹)`,
for the local experiments `Qₙʰ` around `Pₙ` with central sequence `Δₙ`: for every estimator
sequence `Tₙ` that is regular with limit law `L` and such that `(Tₙ, Δₙ)` converges jointly in
distribution under `Pₙ` (to some probability measure `J` on `ℝ^q × ℝ^q`),
`L = N(0, Γ⁻¹) ∗ M` for some probability measure `M`, and `∫⁻ ℓ dN(0, Γ⁻¹) ≤ ∫⁻ ℓ dL` for every
bowl-shaped loss `ℓ`. Concrete replacement for the skeleton's opaque `Opq.lam` (applied to the
sequences reindexed along the subsequence `φ`). -/
def LocalMinimaxConv (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)) [∀ h n, IsProbabilityMeasure (Q h n)]
    (Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (L : Measure (EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure L], IsRegularEst Q T L →
    ∀ (J : Measure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure J],
      TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop id P J →
      (∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧
          L = multivariateGaussian 0 Γ⁻¹ ∗ M) ∧
        ∀ ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞, IsBowlShaped ℓ →
          ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤ ∫⁻ x, ℓ x ∂L

end Defs

/-! ### Efficient estimators attain the bound; the convolution / lower bound -/

section Main

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)}
  [∀ h n, IsProbabilityMeasure (Q h n)]
  {T Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ}
  {Γ : Matrix (Fin q) (Fin q) ℝ}

/-- The `L²` norm of a pair is at most the sum of the norms: `‖(a, b)‖ ≤ ‖a‖ + |b|`. -/
lemma norm_toLp_prod_le (a : EuclideanSpace ℝ (Fin q)) (b : ℝ) :
    ‖(toLp 2 (a, b) : WithLp 2 (EuclideanSpace ℝ (Fin q) × ℝ))‖ ≤ ‖a‖ + |b| := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  nlinarith [norm_nonneg a, abs_nonneg b]

/-- **The Gaussian identity for efficient estimators**: for `Γ ≻ 0` and `x ~ N(0, Γ)`,
`E[e^{⟪h,x⟫ - hᵀΓh/2} e^{i⟪t,Γ⁻¹x⟫}] = exp(i⟪t,h⟫ - tᵀΓ⁻¹t/2)`, the characteristic function of
`N(h, Γ⁻¹)`. -/
lemma integral_exp_inner_mul_cexp_inner_inv (hΓ : Γ.PosDef) (h t : EuclideanSpace ℝ (Fin q)) :
    ∫ x, (Real.exp (⟪h, x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) : ℂ)
        * cexp (⟪t, toLp 2 (Γ⁻¹ *ᵥ x.ofLp)⟫ * I) ∂(multivariateGaussian 0 Γ)
      = cexp (⟪t, h⟫ * I - (t.ofLp ⬝ᵥ Γ⁻¹ *ᵥ t.ofLp : ℝ) / 2) := by
  set u : EuclideanSpace ℝ (Fin q) := toLp 2 (Γ⁻¹ *ᵥ t.ofLp)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin q),
      (Real.exp (⟪h, x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) : ℂ)
        * cexp (⟪t, toLp 2 (Γ⁻¹ *ᵥ x.ofLp)⟫ * I)
      = cexp (⟪x, u⟫ * I + ⟪x, h⟫) * cexp (-((h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2 : ℝ) : ℂ)) := by
    intro x
    rw [real_inner_comm _ t, inner_toLp_inv_mulVec hΓ, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, real_inner_comm x h]
    congr 1
    push_cast
    ring
  simp only [hpt]
  rw [integral_mul_const, integral_cexp_inner_multivariateGaussian 0 hΓ.posSemidef u h,
    ← Complex.exp_add]
  have hu : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det _).1 hΓ.isUnit
  have hs : Γᵀ = Γ := by
    have := hΓ.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h1 : u.ofLp ⬝ᵥ Γ *ᵥ u.ofLp = t.ofLp ⬝ᵥ Γ⁻¹ *ᵥ t.ofLp :=
    inv_mulVec_dotProduct_mulVec_inv_mulVec hΓ t.ofLp
  have h2 : u.ofLp ⬝ᵥ Γ *ᵥ h.ofLp = ⟪t, h⟫ := by
    rw [inner_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose, hs]
    simp only [u, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  rw [h1, h2]
  congr 1
  simp only [inner_zero_left]
  push_cast
  ring

/-- **Efficient estimators attain the bound** (van der Vaart 1998, Lemma 8.14 / Thm 8.11
discussion): let `Q h n ≪ P n` be local experiments with log-likelihood ratios `Λ h n`
(`dQₙʰ/dPₙ = exp Λₙ(h)` `Pₙ`-a.e.) satisfying LAN with `Γ ≻ 0`, `Δₙ ⇒ N(0, Γ)` under `Pₙ`, and
`Tₙ` (`Pₙ`-a.e. measurable) with an efficient expansion `Tₙ = Γ⁻¹Δₙ + o_{Pₙ}(1)`. Then `Tₙ` is
regular with limit law `N(0, Γ⁻¹)`. (Proof: under `Pₙ`,
`(Tₙ, Λₙ(h)) ⇒ (Γ⁻¹Δ, ⟪h,Δ⟫ - hᵀΓh/2)` by Slutsky; the vector third lemma gives
`Tₙ ⇒ N(h, Γ⁻¹)` under `Qₙʰ`; no contiguity argument is needed.) -/
theorem attainsBound_of_isEfficientExpansion (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ))
    (hT : ∀ n, AEMeasurable (T n) (P n)) (heff : IsEfficientExpansion P T Δ Γ) :
    AttainsBound Q T Γ := by
  intro h
  set N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) Γ
  -- Step 1: joint convergence of `(Γ⁻¹Δₙ, ⟪h,Δₙ⟫ - hᵀΓh/2)` under `Pₙ`
  have hg : Continuous fun x : EuclideanSpace ℝ (Fin q) =>
      (toLp 2 (toLp 2 (Γ⁻¹ *ᵥ x.ofLp), ⟪h, x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) :
        WithLp 2 (EuclideanSpace ℝ (Fin q) × ℝ)) := by fun_prop
  have hY := hΔ.continuous_comp hg
  -- Step 2: Slutsky
  have hX : TendstoInDistribution
      (fun n ω => (toLp 2 (T n ω, Λ h n ω) : WithLp 2 (EuclideanSpace ℝ (Fin q) × ℝ))) atTop
      (fun x => toLp 2 (toLp 2 (Γ⁻¹ *ᵥ x.ofLp), ⟪h, x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)) P N := by
    refine tendstoInDistribution_of_convP_norm_sub hY (fun n => ?_) ?_
    · exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp_aemeasurable
        ((hT n).prodMk (aemeasurable_of_ae_rnDeriv_eq_exp (hΛ h n)))
    · refine (heff.add (hLAN h).abs).of_abs_le fun n ω => ?_
      simp only [Function.comp_apply, abs_norm]
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk]
      refine (norm_toLp_prod_le _ _).trans (le_abs_self _)
  have hc : Continuous fun x : WithLp 2 (EuclideanSpace ℝ (Fin q) × ℝ) => (x.ofLp.1, x.ofLp.2) := by
    fun_prop
  have hconv : TendstoInDistribution (fun n ω => (T n ω, Λ h n ω)) atTop
      (fun x => (toLp 2 (Γ⁻¹ *ᵥ x.ofLp), ⟪h, x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)) P N := by
    simpa [Function.comp_def] using hX.continuous_comp hc
  -- Step 3: the vector third lemma
  have hzero : Tendsto (fun n => P n {ω | ((Q h n).rnDeriv (P n) ω).toReal
      ≠ Real.exp (Λ h n ω)}) atTop (𝓝 0) := by
    simp [ae_iff.1 (hΛ h _)]
  have hmean : ∫ x, Real.exp (⟪h, x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) ∂N = 1 :=
    integral_exp_inner_sub_multivariateGaussian (Δ' := id) hΓ.posSemidef
      ⟨aemeasurable_id, Measure.map_id⟩ h
  have hTQ : ∀ n, AEMeasurable (T n) (Q h n) := fun n => (hT n).mono_ac (hQP h n)
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hTQ n).sub_const h) aemeasurable_id
    fun t => ?_
  have h3 := tendsto_charFun_leCamThird_vec (hQP h) hconv hzero hmean t
  rw [integral_exp_inner_mul_cexp_inner_inv hΓ h t] at h3
  have h4 := h3.const_mul (cexp (-(⟪t, h⟫ * I)))
  rw [Measure.map_id, charFun_multivariateGaussian hΓ.inv.posSemidef, inner_zero_right]
  simp only [charFun_map_sub_const (hTQ _)]
  convert h4 using 2
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Convolution theorem and local lower bound** (van der Vaart 1998, Thm 8.8 and §8.5): under
LAN (`Q h n ≪ P n`, `dQₙʰ/dPₙ = exp Λₙ(h)` a.e., `Λₙ(h) = ⟪h,Δₙ⟫ - hᵀΓh/2 + o_{Pₙ}(1)`) with
`Γ ≻ 0` and `Δₙ ⇒ N(0, Γ)` under `Pₙ`, `LocalMinimaxConv P Q Δ Γ` holds: every regular estimator
with limit law `L` and jointly converging `(Tₙ, Δₙ)` has `L = N(0, Γ⁻¹) ∗ M` and
`∫⁻ ℓ dN(0, Γ⁻¹) ≤ ∫⁻ ℓ dL` for bowl-shaped `ℓ`. -/
theorem localMinimaxConv (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ)) :
    LocalMinimaxConv P Q Δ Γ := by
  intro T L _ hreg J _ hJ
  have hJ' : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop
      (fun ω : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) => (ω.1, ω.2)) P J := hJ
  have hsnd : TendstoInDistribution Δ atTop Prod.snd P J := by
    simpa [Function.comp_def] using hJ.continuous_comp continuous_snd
  have hΔ' : HasLaw Prod.snd (multivariateGaussian 0 Γ) J :=
    ⟨measurable_snd.aemeasurable, by
      simpa using tendstoInDistribution_unique Δ hsnd hΔ⟩
  refine ⟨⟨_, ?_, hajek_convolution_multi hΓ hQP hΛ hLAN hJ' hΔ' hreg⟩,
    fun ℓ hℓ => lintegral_le_of_regular hΓ hQP hΛ hLAN hJ' hΔ' hreg hℓ⟩
  infer_instance

/-- **Limiting risk of an estimator attaining the bound**: if `Tₙ` attains the bound `N(0, Γ⁻¹)`
then for every bounded continuous loss `ℓ` and every `h`,
`E_{Qₙʰ} ℓ(Tₙ - h) → ∫ ℓ dN(0, Γ⁻¹)`. -/
theorem AttainsBound.tendsto_risk {T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)}
    (hT : AttainsBound Q T Γ) (ℓ : EuclideanSpace ℝ (Fin q) →ᵇ ℝ) (h : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun n => ∫ ω, ℓ (T n ω - h) ∂(Q h n)) atTop
      (𝓝 (∫ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹))) := by
  have hr := hT h
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hr.forall_aemeasurable
    hr.aemeasurable_limit).1 hr ℓ

/-- **Optimality of estimators attaining the bound**: under `LocalMinimaxConv P Q Δ Γ`, the limit law
`N(0, Γ⁻¹)` of an estimator attaining the bound has bowl-shaped risk `≤` that of the limit law `L`
of every regular estimator `T'` with `(T'ₙ, Δₙ)` jointly converging under `Pₙ`. -/
theorem LocalMinimaxConv.lintegral_le (hLMC : LocalMinimaxConv P Q Δ Γ)
    {T' : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {L : Measure (EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure L] (hreg : IsRegularEst Q T' L)
    {J : Measure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure J]
    (hJ : TendstoInDistribution (fun n ω => (T' n ω, Δ n ω)) atTop id P J)
    {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : IsBowlShaped ℓ) :
    ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤ ∫⁻ x, ℓ x ∂L :=
  (hLMC T' L hreg J hJ).2 ℓ hℓ

end Main

end AsymptoticStats
