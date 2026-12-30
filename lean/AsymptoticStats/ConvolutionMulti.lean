import AsymptoticStats.Convolution

/-!
# Hájek's convolution theorem (`q`-dimensional parameter)

van der Vaart (1998), Theorem 8.8, for a `q`-dimensional parameter and a `q`-dimensional
statistic, on `EuclideanSpace ℝ (Fin q)`, via the characteristic-function proof (mirroring the
one-dimensional file `AsymptoticStats.Convolution`).

## Setting (hypotheses of all main results)

* local experiments `Q h n ≪ P n` for `h ∈ ℝ^q` (probability measures), with log-likelihood ratios
  `Λ h n : Ω n → ℝ` such that `(dQₙʰ/dPₙ).toReal = exp Λₙ(h)` `Pₙ`-a.e. (`hΛ`);
* **LAN**: `Λₙ(h) - (⟪h, Δₙ⟫ - hᵀΓh/2) = o_{Pₙ}(1)` (`ConvP`) for every `h`, `Γ` positive
  semidefinite (positive definite for the convolution statements) (`hLAN`);
* **joint convergence**: `(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` in `ℝ^q × ℝ^q`, for random vectors `T, Δ`
  on a probability space `(Ω', P')` (`hJ`), with `Δ ~ N(0, Γ)` (`hΔ'`);
* **regularity**: `Tₙ - h ⇒ L` under `Qₙʰ` for every `h`, the same probability measure `L` on
  `ℝ^q` (`hreg`).

## Main results

* `convolution_identity_multi`: for all `h, t ∈ ℝ^q`,
  `E[e^{⟪h,Δ⟫ - hᵀΓh/2} e^{i⟪t,T⟫}] = e^{i⟪t,h⟫} φ_L(t)` (general Le Cam third lemma applied to
  the real statistic `⟪t, Tₙ⟫`, plus regularity);
* `integral_cexp_inner_mul_cexp_eq`: analytic continuation along a real direction `v`: for complex
  `z`, `E[e^{i⟪t,T⟫} e^{z⟪v,Δ⟫}] = exp(z² vᵀΓv/2 + iz⟪t,v⟫) φ_L(t)`;
* `integral_cexp_joint_multi`: the joint characteristic function of `(T, Δ)`:
  `E e^{i(⟪t,T⟫ + ⟪s,Δ⟫)} = exp(-sᵀΓs/2 - ⟪t,s⟫) φ_L(t)`, and `charFun_map_prod_multi`: the same
  as the characteristic function of the law of `toLp 2 (T, Δ)` on `WithLp 2 (ℝ^q × ℝ^q)`;
* `charFun_map_sub_inv_mulVec_eq` (`Γ ≻ 0`): `φ_{T - Γ⁻¹Δ}(t) = exp(tᵀΓ⁻¹t/2) φ_L(t)`;
* `hajek_convolution_multi` (`Γ ≻ 0`): **`L = N(0, Γ⁻¹) ∗ law(T - Γ⁻¹Δ)`**;
* `indepFun_sub_inv_mulVec` (`Γ ≻ 0`): `T - Γ⁻¹Δ` is independent of `Δ`.

Auxiliary: `charFun_map_inner_one_eq`, `integral_exp_inner_sub_multivariateGaussian`,
`integrable_exp_mul_inner_of_hasLaw_multivariateGaussian`, `inner_eq_dotProduct`,
`inner_toLp_inv_mulVec`, `inv_mulVec_dotProduct_mulVec_inv_mulVec`, `smul_dotProduct_mulVec_smul`,
`sub_inv_mulVec_dotProduct_mulVec`.

## Notes

The analytic continuation needs only one complex variable: along `h = x v` (`x` real) both sides
of the convolution identity are entire in `x`, and the joint characteristic function at `(t, s)`
is the value at `z = i` for the direction `v = s`. As in the one-dimensional file, tightness is
avoided by assuming the joint convergence `(Tₙ, Δₙ) ⇒ (T, Δ)`. `Γ⁻¹Δ` is written
`toLp 2 (Γ⁻¹ *ᵥ Δ.ofLp)`.
-/

open MeasureTheory ProbabilityTheory Complex Filter Matrix WithLp
open scoped Topology NNReal RealInnerProductSpace

namespace AsymptoticStats

section Algebra

variable {q : ℕ}

/-- The real inner product on `ℝ^q` as a dot product. -/
lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin q)) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- The quadratic form of a scalar multiple: `(xv)ᵀΓ(xv) = x² vᵀΓv`. -/
lemma smul_dotProduct_mulVec_smul (Γ : Matrix (Fin q) (Fin q) ℝ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    (x • v).ofLp ⬝ᵥ Γ *ᵥ (x • v).ofLp = x ^ 2 * (v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp) := by
  simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- For symmetric invertible `Γ`, `⟪Γ⁻¹x, t⟫ = ⟪x, Γ⁻¹t⟫`. -/
lemma inner_toLp_inv_mulVec {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (x t : EuclideanSpace ℝ (Fin q)) :
    ⟪toLp 2 (Γ⁻¹ *ᵥ x.ofLp), t⟫ = ⟪x, toLp 2 (Γ⁻¹ *ᵥ t.ofLp)⟫ := by
  have hs : Γ⁻¹ᵀ = Γ⁻¹ := by
    have := hΓ.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [inner_eq_dotProduct, inner_eq_dotProduct, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, hs, dotProduct_comm]

/-- For `Γ` positive definite, `(Γ⁻¹t)ᵀΓ(Γ⁻¹t) = tᵀΓ⁻¹t`. -/
lemma inv_mulVec_dotProduct_mulVec_inv_mulVec {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (t : Fin q → ℝ) : (Γ⁻¹ *ᵥ t) ⬝ᵥ Γ *ᵥ (Γ⁻¹ *ᵥ t) = t ⬝ᵥ Γ⁻¹ *ᵥ t := by
  have hu : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det _).1 hΓ.isUnit
  rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]

/-- Expansion of the quadratic form at `b - Γ⁻¹a` for `Γ` positive definite:
`(b - Γ⁻¹a)ᵀΓ(b - Γ⁻¹a) = bᵀΓb - 2 a·b + aᵀΓ⁻¹a`. -/
lemma sub_inv_mulVec_dotProduct_mulVec {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (a b : Fin q → ℝ) :
    (b - Γ⁻¹ *ᵥ a) ⬝ᵥ Γ *ᵥ (b - Γ⁻¹ *ᵥ a) = b ⬝ᵥ Γ *ᵥ b - 2 * (a ⬝ᵥ b) + a ⬝ᵥ Γ⁻¹ *ᵥ a := by
  have hu : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det _).1 hΓ.isUnit
  have hs : Γᵀ = Γ := by
    have := hΓ.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h1 : Γ *ᵥ (Γ⁻¹ *ᵥ a) = a := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 : (Γ⁻¹ *ᵥ a) ⬝ᵥ Γ *ᵥ b = a ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, h1]
  have h3 : (Γ⁻¹ *ᵥ a) ⬝ᵥ Γ *ᵥ (Γ⁻¹ *ᵥ a) = a ⬝ᵥ Γ⁻¹ *ᵥ a := by
    rw [h1, dotProduct_comm]
  have h4 : b ⬝ᵥ Γ *ᵥ (Γ⁻¹ *ᵥ a) = a ⬝ᵥ b := by rw [h1, dotProduct_comm]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3, h4]
  ring

end Algebra

section Gaussian

variable {q : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  {Γ : Matrix (Fin q) (Fin q) ℝ} {Δ' : Ω' → EuclideanSpace ℝ (Fin q)}

/-- A projection `⟪v, Δ⟫` of `Δ ~ N(0, Γ)` has all exponential moments. -/
lemma integrable_exp_mul_inner_of_hasLaw_multivariateGaussian [IsProbabilityMeasure P']
    (hΓ : Γ.PosSemidef) (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (v : EuclideanSpace ℝ (Fin q)) (x : ℝ) :
    Integrable (fun ω => Real.exp (x * ⟪v, Δ' ω⟫)) P' :=
  integrable_exp_mul_of_hasLaw_gaussianReal (hΔ'.inner_multivariateGaussian hΓ v) x

/-- `E exp(⟪h, Δ⟫ - hᵀΓh/2) = 1` for `Δ ~ N(0, Γ)`. -/
lemma integral_exp_inner_sub_multivariateGaussian (hΓ : Γ.PosSemidef)
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P') (h : EuclideanSpace ℝ (Fin q)) :
    ∫ ω, Real.exp (⟪h, Δ' ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) ∂P' = 1 := by
  have hl := hΔ'.inner_multivariateGaussian hΓ h
  rw [inner_zero_right] at hl
  have := integral_exp_mul_sub_gaussianReal hl 1
  have hnn : 0 ≤ h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp := by
    simpa using hΓ.dotProduct_mulVec_nonneg h.ofLp
  rw [Real.coe_toNNReal _ hnn] at this
  simpa using this

end Gaussian

/-- Characteristic function of a projection of a shifted vector:
`φ_{⟪t,X⟫}(1) = e^{i⟪t,h⟫} φ_{X - h}(t)`. -/
lemma charFun_map_inner_one_eq {q : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → EuclideanSpace ℝ (Fin q)} {h : EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable (fun ω => X ω - h) μ) (t : EuclideanSpace ℝ (Fin q)) :
    charFun (μ.map (fun ω => ⟪t, X ω⟫)) 1
      = cexp (⟪t, h⟫ * I) * charFun (μ.map (fun ω => X ω - h)) t := by
  have hX' : AEMeasurable X μ := by simpa using hX.add_const h
  have hXi : AEMeasurable (fun ω => ⟪t, X ω⟫) μ := by fun_prop
  rw [charFun_apply_real, charFun_apply, integral_map hXi (by fun_prop),
    integral_map hX (by fun_prop), ← integral_const_mul]
  congr 1 with ω
  rw [← Complex.exp_add]
  congr 1
  rw [inner_sub_left, real_inner_comm t (X ω), real_inner_comm t h]
  push_cast
  ring

section Convolution

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)}
  [∀ h n, IsProbabilityMeasure (Q h n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {T Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ}
  {Γ : Matrix (Fin q) (Fin q) ℝ} {T' Δ' : Ω' → EuclideanSpace ℝ (Fin q)}
  {L : Measure (EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure L]

/-- **The convolution identity, `q`-dimensional** (van der Vaart 1998, proof of Thm 8.8). Setting:
local experiments `Q h n ≪ P n` (`h ∈ ℝ^q`) with log-likelihood ratios `Λ h n`
(`dQₙʰ/dPₙ = exp Λₙ(h)` `Pₙ`-a.e.), LAN expansion `Λₙ(h) = ⟪h, Δₙ⟫ - hᵀΓh/2 + o_{Pₙ}(1)` with
`Γ` positive semidefinite, joint convergence `(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` with `Δ ~ N(0, Γ)`,
and regularity `Tₙ - h ⇒ L` under `Qₙʰ` for every `h`. Then for all `h, t ∈ ℝ^q`,
`E[e^{⟪h,Δ⟫ - hᵀΓh/2} e^{i⟪t,T⟫}] = e^{i⟪t,h⟫} φ_L(t)`. -/
theorem convolution_identity_multi (hΓ : Γ.PosSemidef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (h t : EuclideanSpace ℝ (Fin q)) :
    ∫ ω, (Real.exp (⟪h, Δ' ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) : ℂ) * cexp (⟪t, T' ω⟫ * I) ∂P'
      = cexp (⟪t, h⟫ * I) * charFun L t := by
  set c := h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2
  have hJ' : TendstoInDistribution (fun n ω => (⟪t, T n ω⟫, ⟪h, Δ n ω⟫)) atTop
      (fun ω => (⟪t, T' ω⟫, ⟪h, Δ' ω⟫)) P P' := by
    have hg : Continuous fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) =>
        (⟪t, p.1⟫, ⟪h, p.2⟫) := by fun_prop
    simpa [Function.comp_def] using hJ.continuous_comp hg
  have hconv := tendstoInDistribution_prod_of_convP hJ'
    (fun n => aemeasurable_of_ae_rnDeriv_eq_exp (hΛ h n)) (a := 1) (b := -c)
    (by simpa [sub_eq_add_neg] using hLAN h)
  have hzero : Tendsto (fun n => P n {ω | ((Q h n).rnDeriv (P n) ω).toReal
      ≠ Real.exp (Λ h n ω)}) atTop (𝓝 0) := by
    simp [ae_iff.1 (hΛ h _)]
  have hmean : ∫ ω, Real.exp ((⟪t, T' ω⟫, 1 * ⟪h, Δ' ω⟫ + -c).2) ∂P' = 1 := by
    simpa [sub_eq_add_neg] using integral_exp_inner_sub_multivariateGaussian hΓ hΔ' h
  have h1 := tendsto_charFun_leCamThird (hQP h) hconv hzero hmean 1
  have h2 : Tendsto (fun n => charFun ((Q h n).map (fun ω => ⟪t, T n ω⟫)) 1) atTop
      (𝓝 (cexp (⟪t, h⟫ * I) * charFun L t)) := by
    have := ((hreg h).tendsto_charFun t).const_mul (cexp (⟪t, h⟫ * I))
    rw [Measure.map_id] at this
    refine this.congr fun n => ?_
    rw [charFun_map_inner_one_eq ((hreg h).forall_aemeasurable n)]
  have := tendsto_nhds_unique h1 h2
  simpa [sub_eq_add_neg] using this

/-- **Analytic continuation of the convolution identity** along a real direction `v`: under the
hypotheses of `convolution_identity_multi`, for all `t, v ∈ ℝ^q` and every **complex** `z`,
`E[e^{i⟪t,T⟫} e^{z⟪v,Δ⟫}] = exp(z² vᵀΓv/2 + iz⟪t,v⟫) φ_L(t)`. (Both sides are entire in `z` and
agree on `ℝ` by `convolution_identity_multi` at `h = x v`.) -/
theorem integral_cexp_inner_mul_cexp_eq (hΓ : Γ.PosSemidef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (t v : EuclideanSpace ℝ (Fin q)) (z : ℂ) :
    ∫ ω, cexp (⟪t, T' ω⟫ * I) * cexp (z * ⟪v, Δ' ω⟫) ∂P'
      = cexp (z ^ 2 * (v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp) / 2 + z * ⟪t, v⟫ * I) * charFun L t := by
  have hT' : AEMeasurable T' P' := hJ.aemeasurable_limit.fst
  have hΔm : AEMeasurable Δ' P' := hΔ'.aemeasurable
  have hF : Differentiable ℂ
      (fun z : ℂ => ∫ ω, cexp (⟪t, T' ω⟫ * I) * cexp (z * ⟪v, Δ' ω⟫) ∂P') :=
    differentiable_integral_mul_cexp (X := fun ω => ⟪v, Δ' ω⟫) (by fun_prop)
      (integrable_exp_mul_inner_of_hasLaw_multivariateGaussian hΓ hΔ' v)
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin q) =>
        cexp (⟪t, x⟫ * I)).comp_aestronglyMeasurable hT'.aestronglyMeasurable)
      (fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have hG : Differentiable ℂ (fun z : ℂ =>
      cexp (z ^ 2 * (v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp) / 2 + z * ⟪t, v⟫ * I) * charFun L t) := by
    fun_prop
  refine congrFun (eq_of_forall_ofReal_eq hF hG fun x => ?_) z
  have hid := convolution_identity_multi hΓ hQP hΛ hLAN hJ hΔ' hreg (x • v) t
  simp only [real_inner_smul_left, real_inner_smul_right, smul_dotProduct_mulVec_smul] at hid
  have hpt : ∀ ω, cexp (⟪t, T' ω⟫ * I) * cexp (x * ⟪v, Δ' ω⟫)
      = (Real.exp (x * ⟪v, Δ' ω⟫ - x ^ 2 * (v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp) / 2) : ℂ)
        * cexp (⟪t, T' ω⟫ * I) * cexp ((x : ℂ) ^ 2 * (v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp) / 2) := fun ω => by
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hpt]
  rw [integral_mul_const, hid, mul_comm (cexp _) (charFun L t), mul_comm (cexp _) (charFun L t),
    mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Joint characteristic function of the limit `(T, Δ)`**: under the hypotheses of
`convolution_identity_multi`, `E e^{i(⟪t,T⟫ + ⟪s,Δ⟫)} = exp(-sᵀΓs/2 - ⟪t,s⟫) φ_L(t)`. -/
theorem integral_cexp_joint_multi (hΓ : Γ.PosSemidef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (t s : EuclideanSpace ℝ (Fin q)) :
    ∫ ω, cexp ((⟪t, T' ω⟫ + ⟪s, Δ' ω⟫) * I) ∂P'
      = cexp (-(s.ofLp ⬝ᵥ Γ *ᵥ s.ofLp / 2 : ℝ) - ⟪t, s⟫) * charFun L t := by
  have h := integral_cexp_inner_mul_cexp_eq hΓ hQP hΛ hLAN hJ hΔ' hreg t s I
  have hpt : ∀ ω, cexp ((⟪t, T' ω⟫ + ⟪s, Δ' ω⟫) * I)
      = cexp (⟪t, T' ω⟫ * I) * cexp (I * ⟪s, Δ' ω⟫) := fun ω => by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [hpt, h]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **Joint characteristic function of `(T, Δ)`, as a law on `ℝ^q × ℝ^q`** (`L²` product):
under the hypotheses of `convolution_identity_multi`, for `w = (t, s)`,
`φ_{(T,Δ)}(w) = exp(-sᵀΓs/2 - ⟪t,s⟫) φ_L(t)`. -/
theorem charFun_map_prod_multi (hΓ : Γ.PosSemidef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) :
    charFun (P'.map (fun ω => toLp 2 (T' ω, Δ' ω))) w
      = cexp (-(w.ofLp.2.ofLp ⬝ᵥ Γ *ᵥ w.ofLp.2.ofLp / 2 : ℝ) - ⟪w.ofLp.1, w.ofLp.2⟫)
        * charFun L w.ofLp.1 := by
  have hT' : AEMeasurable T' P' := hJ.aemeasurable_limit.fst
  have hΔm : AEMeasurable Δ' P' := hΔ'.aemeasurable
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ ω, cexp (⟪toLp 2 (T' ω, Δ' ω), w⟫ * I)
      = cexp ((⟪w.ofLp.1, T' ω⟫ + ⟪w.ofLp.2, Δ' ω⟫) * I) := fun ω => by
    rw [WithLp.prod_inner_apply, real_inner_comm w.ofLp.1, real_inner_comm w.ofLp.2]
    push_cast
    ring
  simp only [hpt]
  exact integral_cexp_joint_multi hΓ hQP hΛ hLAN hJ hΔ' hreg _ _

/-- **Characteristic function of `T - Γ⁻¹Δ`**: under the hypotheses of `convolution_identity_multi`
and `Γ` positive definite, `φ_{T - Γ⁻¹Δ}(t) = exp(tᵀΓ⁻¹t/2) φ_L(t)`. -/
theorem charFun_map_sub_inv_mulVec_eq (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (t : EuclideanSpace ℝ (Fin q)) :
    charFun (P'.map (fun ω => T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp))) t
      = cexp ((t.ofLp ⬝ᵥ Γ⁻¹ *ᵥ t.ofLp / 2 : ℝ)) * charFun L t := by
  have hT' : AEMeasurable T' P' := hJ.aemeasurable_limit.fst
  have hΔm : AEMeasurable Δ' P' := hΔ'.aemeasurable
  have hm : AEMeasurable (fun ω => T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp)) P' := by fun_prop
  rw [charFun_apply, integral_map hm (by fun_prop)]
  have hpt : ∀ ω, cexp (⟪T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp), t⟫ * I)
      = cexp ((⟪t, T' ω⟫ + ⟪toLp 2 (-(Γ⁻¹ *ᵥ t.ofLp)), Δ' ω⟫) * I) := fun ω => by
    rw [inner_sub_left, inner_toLp_inv_mulVec hΓ, real_inner_comm t, real_inner_comm (Δ' ω),
      toLp_neg, inner_neg_right]
    push_cast
    ring_nf
  simp only [hpt]
  rw [integral_cexp_joint_multi hΓ.posSemidef hQP hΛ hLAN hJ hΔ' hreg]
  congr 2
  simp only [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg,
    inv_mulVec_dotProduct_mulVec_inv_mulVec hΓ, inner_eq_dotProduct]
  push_cast
  ring

/-- **Hájek's convolution theorem, `q`-dimensional** (van der Vaart 1998, Thm 8.8).
Let `Q h n ≪ P n` (`h ∈ ℝ^q`) be local experiments with log-likelihood ratios `Λ h n`
(`dQₙʰ/dPₙ = exp Λₙ(h)` `Pₙ`-a.e.) satisfying the LAN expansion
`Λₙ(h) = ⟪h, Δₙ⟫ - hᵀΓh/2 + o_{Pₙ}(1)` with `Γ` positive definite. Let `Tₙ` be an estimator
sequence such that `(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` with `Δ ~ N(0, Γ)`, and which is regular:
`Tₙ - h ⇒ L` under `Qₙʰ` for every `h`. Then `L = N(0, Γ⁻¹) ∗ M` with `M` the law of
`T - Γ⁻¹Δ`. -/
theorem hajek_convolution_multi (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) :
    L = multivariateGaussian 0 Γ⁻¹ ∗ P'.map (fun ω => T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_multivariateGaussian hΓ.inv.posSemidef,
    charFun_map_sub_inv_mulVec_eq hΓ hQP hΛ hLAN hJ hΔ' hreg, ← mul_assoc, ← Complex.exp_add]
  rw [inner_zero_right]
  push_cast
  ring_nf
  simp

/-- **Independence in the convolution theorem**: under the hypotheses of `hajek_convolution_multi`,
`T - Γ⁻¹Δ` is independent of `Δ` (so `T = (T - Γ⁻¹Δ) + Γ⁻¹Δ` with `Γ⁻¹Δ ~ N(0, Γ⁻¹)`
independent of the first summand). -/
theorem indepFun_sub_inv_mulVec (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) :
    IndepFun (fun ω => T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp)) Δ' P' := by
  have hT' : AEMeasurable T' P' := hJ.aemeasurable_limit.fst
  have hΔm : AEMeasurable Δ' P' := hΔ'.aemeasurable
  have hm : AEMeasurable (fun ω => T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp)) P' := by fun_prop
  rw [indepFun_iff_charFun_prod hm hΔm]
  intro w
  rw [charFun_map_sub_inv_mulVec_eq hΓ hQP hΛ hLAN hJ hΔ' hreg, hΔ'.map_eq,
    charFun_multivariateGaussian hΓ.posSemidef, charFun_apply, integral_map (by fun_prop)
    (by fun_prop)]
  have hpt : ∀ ω, cexp (⟪toLp 2 (T' ω - toLp 2 (Γ⁻¹ *ᵥ (Δ' ω).ofLp), Δ' ω), w⟫ * I)
      = cexp ((⟪w.ofLp.1, T' ω⟫ + ⟪toLp 2 (w.ofLp.2.ofLp - Γ⁻¹ *ᵥ w.ofLp.1.ofLp), Δ' ω⟫) * I) :=
        fun ω => by
    congr 1
    rw [WithLp.prod_inner_apply, inner_sub_left, inner_toLp_inv_mulVec hΓ, toLp_sub,
      inner_sub_left, toLp_ofLp, real_inner_comm w.ofLp.1 (T' ω), real_inner_comm (Δ' ω) w.ofLp.2,
      real_inner_comm (Δ' ω) (toLp 2 (Γ⁻¹ *ᵥ w.ofLp.1.ofLp))]
    push_cast
    ring
  simp only [hpt]
  rw [integral_cexp_joint_multi hΓ.posSemidef hQP hΛ hLAN hJ hΔ' hreg,
    mul_comm (cexp _ * charFun L _), ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [sub_inv_mulVec_dotProduct_mulVec hΓ, inner_eq_dotProduct,
    inner_zero_right, dotProduct_sub]
  push_cast
  ring

end Convolution

end AsymptoticStats
