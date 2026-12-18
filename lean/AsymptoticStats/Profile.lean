import AsymptoticStats.UniformLAN

/-!
# Unknown mean: contrasts, REML and the profile likelihood (general part)

Tools for `thm:lk-main`(e) of `papers/mlejets/source/tool_lik.tex` (Section `sec:lk-proofe`): data `Mξ + Y` with a
known `n × r₀` design `M` and unknown `ξ`. The restricted (REML) likelihood is the likelihood of the contrasts `Aᵀy`,
`AᵀM = 0`; the profile likelihood is the REML one plus `½ log det(MᵀΣ⁻¹M)` up to a constant (Harville 1974).

## Main results

* **Transport along a map** (`ConvP.comp_of_map`, `BddP.comp_of_map`, `UnifQuadApproxOn.comp_of_map`): a statement
  `o_P(1)`, `O_P(1)` or the uniform quadratic approximation under the image laws `fₙ(Pₙ)` holds for the composed
  statistics under `Pₙ` (outer measures, `Measure.le_map_apply`; no measurability of the statistics).
* **Perturbation of the centering** (`convP_inv_mulVec_sub`): `Γ'ₙ - Γₙ → 0`, both uniformly coercive,
  `Z'ₙ - Zₙ = o_P(1)`, `Zₙ = O_P(1)` give `Γ'ₙ⁻¹Z'ₙ - Γₙ⁻¹Zₙ = o_P(1)`.
* **Linear images of Gaussian laws, rectangular** (`map_multivariateGaussian_rect`):
  `N(μ,S) ∘ B⁻¹ = N(Bμ, BSBᵀ)` for `B : ℝ^ι → ℝ^κ`; hence (`map_contrast_multivariateGaussian`) **the law of the
  contrasts does not depend on the mean**: if `AᵀM = 0`, the law of `Aᵀy` under `N(Mξ, Σ)` is `N(0, AᵀΣA)` for every
  `ξ`; pointwise, `Aᵀ(Mξ + y) = Aᵀy` (`contrast_add_mean`).
* **Generalized least squares** (`gls_inv_decomp`): for `Σ ≻ 0`, `AᵀM = 0`, `A`, `M` injective and
  `#cols A + #cols M = n`: `Σ⁻¹ = A(AᵀΣA)⁻¹Aᵀ + Σ⁻¹M(MᵀΣ⁻¹M)⁻¹MᵀΣ⁻¹`; consequently (`gls_min`)
  `min_ξ (x - Mξ)ᵀΣ⁻¹(x - Mξ) = xᵀA(AᵀΣA)⁻¹Aᵀx`, attained at `ξ̂ = (MᵀΣ⁻¹M)⁻¹MᵀΣ⁻¹x`.
* **Harville's identity** (`harville_det`): `det(AᵀΣA) · det(MᵀM) = det Σ · det(MᵀΣ⁻¹M) · det(AᵀA)`, i.e.
  `log det(AᵀΣA) = log det Σ + log det(MᵀΣ⁻¹M) + const` (`harville_logDet`).
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace AsymptoticStats

/-! ### Transport of `o_P`, `O_P` and uniform quadratic approximation along maps -/

section Transport

variable {Ω β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]
  {P : ∀ n, Measure (Ω n)} {f : ∀ n, Ω n → β n}

/-- `Xₙ = o_P(1)` under the image laws `fₙ(Pₙ)` implies `Xₙ ∘ fₙ = o_P(1)` under `Pₙ`. -/
theorem ConvP.comp_of_map (hf : ∀ n, AEMeasurable (f n) (P n)) {X : ∀ n, β n → ℝ}
    (h : ConvP (fun n => (P n).map (f n)) X) : ConvP P (fun n ω => X n (f n ω)) := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le)
    fun n => Measure.le_map_apply (hf n) {b | ε ≤ |X n b|}

/-- `Xₙ = O_P(1)` under the image laws `fₙ(Pₙ)` implies `Xₙ ∘ fₙ = O_P(1)` under `Pₙ`. -/
theorem BddP.comp_of_map (hf : ∀ n, AEMeasurable (f n) (P n)) {X : ∀ n, β n → ℝ}
    (h : BddP (fun n => (P n).map (f n)) X) : BddP P (fun n ω => X n (f n ω)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  exact ⟨M, hM.mono fun n hn => (Measure.le_map_apply (hf n) {b | M < |X n b|}).trans hn⟩

/-- The uniform quadratic approximation (uniformly in `η ∈ H₁`) under the image laws `fₙ(Pₙ)` transfers to the
composed criteria and scores under `Pₙ`. -/
theorem UnifQuadApproxOn.comp_of_map {q : ℕ} {N : Type*} (hf : ∀ n, AEMeasurable (f n) (P n))
    {G : ∀ n, (Fin q → ℝ) → N → β n → ℝ} {Z : ∀ n, β n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {H₁ : Set N} (h : UnifQuadApproxOn (fun n => (P n).map (f n)) G Z Γ H₁) :
    UnifQuadApproxOn P (fun n u η ω => G n u η (f n ω)) (fun n ω => Z n (f n ω)) Γ H₁ := fun T ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε) (fun _ => zero_le)
    fun n => Measure.le_map_apply (hf n)
      {b | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁, ε ≤ |G n u η b - quadCrit (Γ n) (Z n b) u|}

end Transport

/-! ### Perturbation of the centering `Γₙ⁻¹Zₙ` -/

section Centering

variable {q : ℕ}

/-- `‖B x‖ ≤ (∑ᵢⱼ |Bᵢⱼ|) ‖x‖` (sup norms). -/
lemma norm_mulVec_le_sum_abs (B : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    ‖B *ᵥ x‖ ≤ (∑ i, ∑ j, |B i j|) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  calc |(B *ᵥ x) i| = |∑ j, B i j * x j| := rfl
    _ ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j, |B i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |B i j|) * ‖x‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)

/-- `Γ'⁻¹ - Γ⁻¹ = Γ'⁻¹(Γ - Γ')Γ⁻¹` for invertible `Γ`, `Γ'`. -/
lemma inv_sub_inv_eq {Γ Γ' : Matrix (Fin q) (Fin q) ℝ} (h : IsUnit Γ.det) (h' : IsUnit Γ'.det) :
    Γ'⁻¹ - Γ⁻¹ = Γ'⁻¹ * (Γ - Γ') * Γ⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one,
    nonsing_inv_mul _ h', Matrix.one_mul]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- **Perturbation of the centering.** If `Γₙ`, `Γ'ₙ` are eventually uniformly coercive (`c xᵀx ≤ xᵀΓx`), `Γ'ₙ - Γₙ → 0`
entrywise, `Z'ₙ - Zₙ = o_P(1)` and `Zₙ = O_P(1)`, then `Γ'ₙ⁻¹Z'ₙ - Γₙ⁻¹Zₙ = o_P(1)`. -/
theorem convP_inv_mulVec_sub {Γ Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ} {Z Z' : ∀ n, Ω n → (Fin q → ℝ)} {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hcoer' : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ' n *ᵥ x)
    (hΓ : ∀ i j, Tendsto (fun n => Γ' n i j - Γ n i j) atTop (𝓝 0))
    (hZ : ConvP P (fun n ω => ‖Z' n ω - Z n ω‖)) (hZb : BddP P (fun n ω => ‖Z n ω‖)) :
    ConvP P (fun n ω => ‖(Γ' n)⁻¹ *ᵥ Z' n ω - (Γ n)⁻¹ *ᵥ Z n ω‖) := by
  set s : ℕ → ℝ := fun n => ∑ i, ∑ j, |Γ n i j - Γ' n i j| with hs
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have : Tendsto s atTop (𝓝 (∑ i : Fin q, ∑ j : Fin q, |(0 : ℝ)|)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have := ((hΓ i j).neg).abs
      simpa [neg_sub] using this
    simpa using this
  set K : ℝ := q / c * (q / c)
  have hY : ConvP P (fun n ω => q / c * ‖Z' n ω - Z n ω‖ + K * s n * ‖Z n ω‖) :=
    (hZ.const_mul _).add ((ConvP.of_tendsto (by simpa using hs0.const_mul K)).mul_bddP hZb)
  refine hY.of_abs_le_ae ?_
  filter_upwards [hcoer, hcoer'] with n hn hn'
  refine ae_of_all _ fun ω => ?_
  have hu := isUnit_det_of_coercive hc hn
  have hu' := isUnit_det_of_coercive hc hn'
  rw [abs_norm]
  have e : (Γ' n)⁻¹ *ᵥ Z' n ω - (Γ n)⁻¹ *ᵥ Z n ω =
      (Γ' n)⁻¹ *ᵥ (Z' n ω - Z n ω) + (Γ' n)⁻¹ *ᵥ ((Γ n - Γ' n) *ᵥ ((Γ n)⁻¹ *ᵥ Z n ω)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← inv_sub_inv_eq hu hu', mulVec_sub, sub_mulVec]
    abel
  rw [e]
  have h1 := norm_inv_mulVec_le_of_coercive hc hn' (Z' n ω - Z n ω)
  have h2 := norm_inv_mulVec_le_of_coercive hc hn' ((Γ n - Γ' n) *ᵥ ((Γ n)⁻¹ *ᵥ Z n ω))
  have h3 := norm_mulVec_le_sum_abs (Γ n - Γ' n) ((Γ n)⁻¹ *ᵥ Z n ω)
  have h4 := norm_inv_mulVec_le_of_coercive hc hn (Z n ω)
  have hs' : 0 ≤ s n := by positivity
  have hqc : 0 ≤ (q : ℝ) / c := by positivity
  simp only [Matrix.sub_apply] at h3
  refine (norm_add_le _ _).trans ?_
  have : ‖(Γ' n)⁻¹ *ᵥ ((Γ n - Γ' n) *ᵥ ((Γ n)⁻¹ *ᵥ Z n ω))‖ ≤ K * s n * ‖Z n ω‖ := by
    calc _ ≤ q / c * ‖(Γ n - Γ' n) *ᵥ ((Γ n)⁻¹ *ᵥ Z n ω)‖ := h2
      _ ≤ q / c * (s n * ‖(Γ n)⁻¹ *ᵥ Z n ω‖) := by gcongr
      _ ≤ q / c * (s n * (q / c * ‖Z n ω‖)) := by gcongr
      _ = K * s n * ‖Z n ω‖ := by ring
  have h5 : 0 ≤ q / c * ‖Z' n ω - Z n ω‖ + K * s n * ‖Z n ω‖ := by positivity
  rw [abs_of_nonneg h5]
  linarith

/-- `‖x‖² ≤ xᵀx` (sup norm) and `|xᵀBx| ≤ (∑ᵢⱼ|Bᵢⱼ|) xᵀx`. -/
lemma abs_dotProduct_mulVec_le_sum (B : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    |x ⬝ᵥ B *ᵥ x| ≤ (∑ i, ∑ j, |B i j|) * (x ⬝ᵥ x) := by
  have hx : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := sq_norm_le_dotProduct_self x
  have h1 : |x ⬝ᵥ B *ᵥ x| ≤ ∑ i, ∑ j, |B i j| * ‖x‖ ^ 2 := by
    calc |x ⬝ᵥ B *ᵥ x| = |∑ i, ∑ j, x i * B i j * x j| := by
          simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, |∑ j, x i * B i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i * B i j * x j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |B i j| * ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hi : |x i| ≤ ‖x‖ := by simpa using norm_le_pi_norm x i
          have hj : |x j| ≤ ‖x‖ := by simpa using norm_le_pi_norm x j
          rw [abs_mul, abs_mul, pow_two]
          have := abs_nonneg (B i j)
          calc |x i| * |B i j| * |x j| = |B i j| * (|x i| * |x j|) := by ring
            _ ≤ |B i j| * (‖x‖ * ‖x‖) := by gcongr
  have h2 : ∑ i, ∑ j, |B i j| * ‖x‖ ^ 2 = (∑ i, ∑ j, |B i j|) * ‖x‖ ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  rw [h2] at h1
  exact h1.trans (by gcongr)

/-- **Coercivity is stable under vanishing perturbations**: if `c xᵀx ≤ xᵀΓₙx` eventually and `Γ'ₙ - Γₙ → 0` entrywise,
then `(c/2) xᵀx ≤ xᵀΓ'ₙx` eventually. -/
theorem coercive_of_tendsto_sub {Γ Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hΓ : ∀ i j, Tendsto (fun n => Γ' n i j - Γ n i j) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x, c / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ' n *ᵥ x := by
  set s : ℕ → ℝ := fun n => ∑ i, ∑ j, |Γ' n i j - Γ n i j|
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have : Tendsto s atTop (𝓝 (∑ i : Fin q, ∑ j : Fin q, |(0 : ℝ)|)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hΓ i j).abs
    simpa using this
  filter_upwards [hcoer, hs0.eventually (gt_mem_nhds (half_pos hc))] with n hn hsn x
  have h1 := abs_dotProduct_mulVec_le_sum (Γ' n - Γ n) x
  simp only [Matrix.sub_apply] at h1
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa using (sq_nonneg ‖x‖).trans (sq_norm_le_dotProduct_self x)
  rw [sub_mulVec, dotProduct_sub] at h1
  have h2 := (abs_le.1 h1).1
  have h3 : s n * (x ⬝ᵥ x) ≤ c / 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hsn.le hxx
  have := hn x
  change -(s n * (x ⬝ᵥ x)) ≤ _ at h2
  linarith

end Centering

/-! ### Linear images of Gaussian laws; the law of the contrasts -/

section GaussianImage

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The continuous linear map `x ↦ Bx` of a rectangular matrix `B : κ × ι`, on Euclidean spaces. -/
noncomputable def matCLM (B : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
/-- `(Bx)` in coordinates. -/
lemma matCLM_ofLp (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) : (matCLM B x).ofLp = B *ᵥ x.ofLp := by
  simp [matCLM, Matrix.toEuclideanLin]
/-- The Euclidean inner product in coordinates. -/
lemma inner_eq_dot (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
/-- `⟪Bx, t⟫ = ⟪x, Bᵀt⟫`. -/
lemma inner_matCLM (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ κ) :
    ⟪matCLM B x, t⟫ = ⟪x, matCLM Bᵀ t⟫ := by
  rw [inner_eq_dot, inner_eq_dot, matCLM_ofLp, matCLM_ofLp, mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
/-- Characteristic function of a linear image: `φ_{B_*μ}(t) = φ_μ(Bᵀt)`. -/
lemma charFun_map_matCLM (μ : Measure (EuclideanSpace ℝ ι)) (B : Matrix κ ι ℝ) (t : EuclideanSpace ℝ κ) :
    charFun (μ.map (matCLM B)) t = charFun μ (matCLM Bᵀ t) := by
  rw [charFun_apply, charFun_apply, integral_map (matCLM B).measurable.aemeasurable (by fun_prop)]
  simp only [inner_matCLM]
/-- **Linear image of a Gaussian law, rectangular matrix**: `B_* N(μ, S) = N(Bμ, BSBᵀ)`. -/
theorem map_multivariateGaussian_rect (B : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (matCLM B) = multivariateGaussian (matCLM B μ) (B * S * Bᵀ) := by
  have hS' : (B * S * Bᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same B
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_matCLM, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  congr 3
  · rw [real_inner_comm, ← inner_matCLM, real_inner_comm]
  · rw [matCLM_ofLp, Matrix.mul_assoc, ← mulVec_mulVec t.ofLp B, dotProduct_mulVec t.ofLp B, ← mulVec_transpose,
      mulVec_mulVec]

/-- **Contrasts do not see the mean**, pointwise: if `AᵀM = 0` then `Aᵀ(Mξ + y) = Aᵀy`. -/
lemma contrast_add_mean {ρ : Type*} [Fintype ρ] {A : Matrix ι κ ℝ} {M : Matrix ι ρ ℝ} (hAM : Aᵀ * M = 0)
    (ξ : ρ → ℝ) (y : ι → ℝ) : Aᵀ *ᵥ (M *ᵥ ξ + y) = Aᵀ *ᵥ y := by
  rw [mulVec_add, mulVec_mulVec, hAM, zero_mulVec, zero_add]

/-- **The law of the contrasts does not depend on the mean**: if `AᵀM = 0`, then under `N(Mξ, S)` the contrasts `Aᵀy`
have law `N(0, AᵀSA)`, for every `ξ`. -/
theorem map_contrast_multivariateGaussian {ρ : Type*} [Fintype ρ] {A : Matrix ι κ ℝ} {M : Matrix ι ρ ℝ}
    (hAM : Aᵀ * M = 0) (ξ : ρ → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (WithLp.toLp 2 (M *ᵥ ξ)) S).map (matCLM Aᵀ) = multivariateGaussian 0 (Aᵀ * S * A) := by
  rw [map_multivariateGaussian_rect _ _ hS, transpose_transpose]
  congr 1
  ext i
  simp only [PiLp.zero_apply]
  have := congrFun (contrast_add_mean hAM ξ 0) i
  rw [add_zero, mulVec_zero] at this
  rw [matCLM_ofLp]
  exact this

end GaussianImage

/-! ### Generalized least squares and Harville's identity -/

section GLS

variable {n κ ι : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- `AᵀSA ≻ 0` for `S ≻ 0` and `A` injective. -/
lemma posDef_AtSA {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} (hA : Function.Injective A.mulVec) :
    (Aᵀ * S * A).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same hA

/-- A positive definite matrix is injective. -/
lemma eq_zero_of_mulVec_posDef {K : Matrix κ κ ℝ} (hK : K.PosDef) {a : κ → ℝ} (h : K *ᵥ a = 0) : a = 0 := by
  by_contra ha
  have := hK.dotProduct_mulVec_pos ha
  simp [h] at this

/-- If `AᵀM = 0`, `A`, `M` injective and `#κ + #ι = #n`, the columns of `SA` and `M` span `ℝⁿ`. -/
lemma gls_span {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ} (hAM : Aᵀ * M = 0)
    (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) (y : n → ℝ) :
    ∃ a b, y = S *ᵥ (A *ᵥ a) + M *ᵥ b := by
  let L : ((κ → ℝ) × (ι → ℝ)) →ₗ[ℝ] (n → ℝ) :=
    (Matrix.mulVecLin (S * A)).comp (LinearMap.fst ℝ _ _) + (Matrix.mulVecLin M).comp (LinearMap.snd ℝ _ _)
  have hL : ∀ p, L p = S *ᵥ (A *ᵥ p.1) + M *ᵥ p.2 := fun p => by
    simp [L, mulVec_mulVec]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hL] at hp
    have h1 : (Aᵀ * S * A) *ᵥ p.1 = 0 := by
      have := congrArg (fun v => Aᵀ *ᵥ v) hp
      simp only [mulVec_add, mulVec_mulVec, hAM, zero_mulVec, add_zero, mulVec_zero] at this
      simpa [Matrix.mul_assoc] using this
    have ha := eq_zero_of_mulVec_posDef (posDef_AtSA hS hA) h1
    rw [ha, mulVec_zero, mulVec_zero, zero_add] at hp
    have hb : p.2 = 0 := hM (by rw [hp, mulVec_zero])
    exact Prod.ext ha hb
  have hsurj : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    simp [Module.finrank_prod, hcard]
  obtain ⟨p, hp⟩ := hsurj y
  exact ⟨p.1, p.2, by rw [← hp, hL]⟩

/-- A matrix killing every vector is zero. -/
lemma eq_zero_of_mulVec_eq_zero {D : Matrix n n ℝ} (h : ∀ y, D *ᵥ y = 0) : D = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

/-- **GLS decomposition**: `S⁻¹ = A(AᵀSA)⁻¹Aᵀ + S⁻¹M(MᵀS⁻¹M)⁻¹MᵀS⁻¹` when `AᵀM = 0`, `A`, `M` injective and
`#κ + #ι = #n` (the range of `A` is the orthogonal complement of the range of `M`). -/
theorem gls_inv_decomp {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) :
    S⁻¹ = A * (Aᵀ * S * A)⁻¹ * Aᵀ + S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hK := posDef_AtSA hS hA
  have hG := posDef_AtSA hS.inv hM
  have hMA : Mᵀ * A = 0 := by rw [← transpose_transpose (Mᵀ * A), transpose_mul, transpose_transpose, hAM,
    transpose_zero]
  set K := Aᵀ * S * A
  set G := Mᵀ * S⁻¹ * M
  set D := S⁻¹ - A * K⁻¹ * Aᵀ - S⁻¹ * M * G⁻¹ * Mᵀ * S⁻¹ with hD
  have h1 : D * (S * A) = 0 := by
    have e1 : S⁻¹ * (S * A) = A := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul]
    have e2 : A * K⁻¹ * Aᵀ * (S * A) = A := by
      rw [show A * K⁻¹ * Aᵀ * (S * A) = A * (K⁻¹ * K) by simp only [K, Matrix.mul_assoc],
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hK.det_pos.ne'), Matrix.mul_one]
    have e3 : S⁻¹ * M * G⁻¹ * Mᵀ * S⁻¹ * (S * A) = 0 := by
      rw [show S⁻¹ * M * G⁻¹ * Mᵀ * S⁻¹ * (S * A) = S⁻¹ * M * G⁻¹ * (Mᵀ * (S⁻¹ * S) * A) by
        simp only [Matrix.mul_assoc], nonsing_inv_mul _ hSu, Matrix.mul_one, hMA, Matrix.mul_zero]
    rw [hD, Matrix.sub_mul, Matrix.sub_mul, e1, e2, e3]; simp
  have h2 : D * M = 0 := by
    have e2 : A * K⁻¹ * Aᵀ * M = 0 := by rw [Matrix.mul_assoc, hAM, Matrix.mul_zero]
    have e3 : S⁻¹ * M * G⁻¹ * Mᵀ * S⁻¹ * M = S⁻¹ * M := by
      rw [show S⁻¹ * M * G⁻¹ * Mᵀ * S⁻¹ * M = S⁻¹ * M * (G⁻¹ * G) by simp only [G, Matrix.mul_assoc],
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'), Matrix.mul_one]
    rw [hD, Matrix.sub_mul, Matrix.sub_mul, e2, e3]; simp
  have hD0 : D = 0 := eq_zero_of_mulVec_eq_zero fun y => by
    obtain ⟨a, b, rfl⟩ := gls_span hS hAM hA hM hcard y
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h1, h2, zero_mulVec,
      zero_mulVec, add_zero]
  have : S⁻¹ - A * K⁻¹ * Aᵀ - S⁻¹ * M * G⁻¹ * Mᵀ * S⁻¹ = 0 := hD0
  rw [sub_sub, sub_eq_zero] at this
  exact this

/-- `(S⁻¹)ᵀ = S⁻¹` for `S ≻ 0`. -/
lemma transpose_inv_of_posDef {S : Matrix n n ℝ} (hS : S.PosDef) : (S⁻¹)ᵀ = S⁻¹ := by
  rw [transpose_nonsing_inv]
  congr 1
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.1.eq

/-- **GLS quadratic decomposition**: `(x - Mξ)ᵀS⁻¹(x - Mξ) = xᵀA(AᵀSA)⁻¹Aᵀx + wᵀ(MᵀS⁻¹M)⁻¹w`,
`w = MᵀS⁻¹(x - Mξ)`. -/
theorem gls_quad {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) (x : n → ℝ) (ξ : ι → ℝ) :
    (x - M *ᵥ ξ) ⬝ᵥ S⁻¹ *ᵥ (x - M *ᵥ ξ) = x ⬝ᵥ (A * (Aᵀ * S * A)⁻¹ * Aᵀ) *ᵥ x +
      (Mᵀ *ᵥ (S⁻¹ *ᵥ (x - M *ᵥ ξ))) ⬝ᵥ (Mᵀ * S⁻¹ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ (x - M *ᵥ ξ))) := by
  set r := x - M *ᵥ ξ
  have hAr : Aᵀ *ᵥ r = Aᵀ *ᵥ x := by
    simp only [r, mulVec_sub, mulVec_mulVec, hAM, zero_mulVec, sub_zero]
  conv_lhs => rw [gls_inv_decomp hS hAM hA hM hcard]
  rw [add_mulVec, dotProduct_add]
  congr 1
  · have e : ∀ v, v ⬝ᵥ (A * (Aᵀ * S * A)⁻¹ * Aᵀ) *ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ v) := by
      intro v
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [e, e, hAr]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, transpose_inv_of_posDef hS]

/-- **GLS minimum** (lower bound): `xᵀA(AᵀSA)⁻¹Aᵀx ≤ (x - Mξ)ᵀS⁻¹(x - Mξ)` for every `ξ`. -/
theorem gls_min {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) (x : n → ℝ) (ξ : ι → ℝ) :
    x ⬝ᵥ (A * (Aᵀ * S * A)⁻¹ * Aᵀ) *ᵥ x ≤ (x - M *ᵥ ξ) ⬝ᵥ S⁻¹ *ᵥ (x - M *ᵥ ξ) := by
  rw [gls_quad hS hAM hA hM hcard]
  have hG := (posDef_AtSA hS.inv hM).inv
  have := hG.posSemidef.dotProduct_mulVec_nonneg (Mᵀ *ᵥ (S⁻¹ *ᵥ (x - M *ᵥ ξ)))
  simp only [star_trivial] at this
  linarith

/-- **GLS minimum** (attained) at `ξ̂ = (MᵀS⁻¹M)⁻¹MᵀS⁻¹x`. -/
theorem gls_min_attained {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) (x : n → ℝ) :
    (x - M *ᵥ ((Mᵀ * S⁻¹ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ x)))) ⬝ᵥ S⁻¹ *ᵥ
      (x - M *ᵥ ((Mᵀ * S⁻¹ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ x)))) = x ⬝ᵥ (A * (Aᵀ * S * A)⁻¹ * Aᵀ) *ᵥ x := by
  rw [gls_quad hS hAM hA hM hcard]
  have hG := posDef_AtSA hS.inv hM
  have hw : Mᵀ *ᵥ (S⁻¹ *ᵥ (x - M *ᵥ ((Mᵀ * S⁻¹ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ x))))) = 0 := by
    simp only [mulVec_sub, mulVec_mulVec]
    rw [show Mᵀ * (S⁻¹ * (M * ((Mᵀ * S⁻¹ * M)⁻¹ * (Mᵀ * S⁻¹)))) =
        (Mᵀ * S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹) * (Mᵀ * S⁻¹) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'), Matrix.one_mul, sub_self]
  rw [hw]; simp

/-- `det(TᵀST) = det(TᵀT) det S` for `T : n × (κ ⊕ ι)` square up to an equivalence of index types. -/
lemma det_transpose_mul_mul_rect (S : Matrix n n ℝ) (T : Matrix n (κ ⊕ ι) ℝ) (e : n ≃ κ ⊕ ι) :
    (Tᵀ * S * T).det = (Tᵀ * T).det * S.det := by
  set T' : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := T.submatrix e.symm id
  have h1 : Tᵀ * S * T = T'ᵀ * S.submatrix e.symm e.symm * T' := by
    simp only [T', transpose_submatrix]
    rw [submatrix_mul_equiv Tᵀ S id e.symm e.symm, submatrix_mul_equiv _ T id e.symm id]
    simp
  have h2 : Tᵀ * T = T'ᵀ * T' := by
    simp only [T', transpose_submatrix]
    rw [submatrix_mul_equiv Tᵀ T id e.symm id]
    simp
  rw [h1, h2, det_mul, det_mul, det_mul, det_submatrix_equiv_self]
  ring

/-- **Harville's identity** (Harville 1974): `det(AᵀSA) · det(MᵀM) = det S · det(MᵀS⁻¹M) · det(AᵀA)` when `AᵀM = 0`,
`A`, `M` injective and `#κ + #ι = #n`. Proof: Schur complement of `TᵀST`, `T = [A M]`, with the GLS decomposition. -/
theorem harville_det {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) :
    (Aᵀ * S * A).det * (Mᵀ * M).det = S.det * (Mᵀ * S⁻¹ * M).det * (Aᵀ * A).det := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hK := posDef_AtSA hS hA
  have hG := posDef_AtSA hS.inv hM
  have hMM : (Mᵀ * M).PosDef := by simpa using posDef_AtSA PosDef.one hM
  have hMA : Mᵀ * A = 0 := by rw [← transpose_transpose (Mᵀ * A), transpose_mul, transpose_transpose, hAM,
    transpose_zero]
  have e : n ≃ κ ⊕ ι := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hcard])
  set T := fromCols A M
  have hT := det_transpose_mul_mul_rect S T e
  have hTST : Tᵀ * S * T = fromBlocks (Aᵀ * S * A) (Aᵀ * S * M) (Mᵀ * S * A) (Mᵀ * S * M) := by
    simp only [T, transpose_fromCols]
    rw [fromRows_mul, fromRows_mul_fromCols]
  have hTT : Tᵀ * T = fromBlocks (Aᵀ * A) 0 0 (Mᵀ * M) := by
    simp only [T, transpose_fromCols, fromRows_mul_fromCols, hAM, hMA]
  -- Schur complement via GLS: `S - S A K⁻¹ Aᵀ S = M G⁻¹ Mᵀ`
  have hgls := gls_inv_decomp hS hAM hA hM hcard
  have hschur : Mᵀ * S * M - Mᵀ * S * A * (Aᵀ * S * A)⁻¹ * (Aᵀ * S * M) =
      (Mᵀ * M) * (Mᵀ * S⁻¹ * M)⁻¹ * (Mᵀ * M) := by
    have h1 : S = S * A * (Aᵀ * S * A)⁻¹ * Aᵀ * S + M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ := by
      calc S = S * S⁻¹ * S := by rw [mul_nonsing_inv _ hSu, Matrix.one_mul]
        _ = S * (A * (Aᵀ * S * A)⁻¹ * Aᵀ + S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) * S := by rw [← hgls]
        _ = S * A * (Aᵀ * S * A)⁻¹ * Aᵀ * S + (S * S⁻¹) * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * (S⁻¹ * S) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [mul_nonsing_inv _ hSu, nonsing_inv_mul _ hSu, Matrix.one_mul, Matrix.mul_one]
    have h2 : S - S * A * (Aᵀ * S * A)⁻¹ * Aᵀ * S = M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ := by
      rw [sub_eq_iff_eq_add']; exact h1
    calc _ = Mᵀ * (S - S * A * (Aᵀ * S * A)⁻¹ * Aᵀ * S) * M := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]
  let _ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hK.det_pos.ne')
  rw [hTST, hTT, det_fromBlocks₁₁, invOf_eq_nonsing_inv, hschur,
    det_fromBlocks_zero₂₁, det_mul, det_mul, det_nonsing_inv] at hT
  have hG0 : (Mᵀ * S⁻¹ * M).det ≠ 0 := hG.det_pos.ne'
  have hM0 : (Mᵀ * M).det ≠ 0 := hMM.det_pos.ne'
  rw [Ring.inverse_eq_inv'] at hT
  field_simp at hT
  linear_combination hT

/-- **Harville's identity, logarithmic form**:
`log det(AᵀSA) = log det S + log det(MᵀS⁻¹M) + (log det(AᵀA) - log det(MᵀM))`. -/
theorem harville_logDet {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) :
    Real.log (Aᵀ * S * A).det = Real.log S.det + Real.log (Mᵀ * S⁻¹ * M).det +
      (Real.log (Aᵀ * A).det - Real.log (Mᵀ * M).det) := by
  have h := harville_det hS hAM hA hM hcard
  have h1 := (posDef_AtSA hS hA).det_pos
  have h2 := (posDef_AtSA hS.inv hM).det_pos
  have h3 : 0 < (Aᵀ * A).det := by simpa using (posDef_AtSA PosDef.one hA).det_pos
  have h4 : 0 < (Mᵀ * M).det := by simpa using (posDef_AtSA PosDef.one hM).det_pos
  have h5 := hS.det_pos
  have := congrArg Real.log h
  rw [Real.log_mul h1.ne' h4.ne', Real.log_mul (by positivity) h3.ne', Real.log_mul h5.ne' h2.ne'] at this
  linarith

/-- The Gaussian log-likelihood with mean `Mξ` (up to the constant `-(n/2)log 2π`):
`-½ log det S - ½ (x - Mξ)ᵀS⁻¹(x - Mξ)`. -/
noncomputable def meanLogLik (S : Matrix n n ℝ) (M : Matrix n ι ℝ) (x : n → ℝ) (ξ : ι → ℝ) : ℝ :=
  -(1 / 2) * Real.log S.det - (1 / 2) * ((x - M *ᵥ ξ) ⬝ᵥ S⁻¹ *ᵥ (x - M *ᵥ ξ))

/-- The restricted (REML) log-likelihood: the Gaussian log-likelihood of the contrasts `Aᵀx ~ N(0, AᵀSA)` (up to the
constant): `-½ log det(AᵀSA) - ½ (Aᵀx)ᵀ(AᵀSA)⁻¹(Aᵀx)`. -/
noncomputable def remlLogLik (S : Matrix n n ℝ) (A : Matrix n κ ℝ) (x : n → ℝ) : ℝ :=
  -(1 / 2) * Real.log (Aᵀ * S * A).det - (1 / 2) * ((Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ x))

/-- **Profile likelihood = REML + `½ log det(MᵀS⁻¹M)` + constant**: the supremum over `ξ` of the log-likelihood with mean
`Mξ` is attained, and equals `remlLogLik S A x + ½ log det(MᵀS⁻¹M) + ½(log det(AᵀA) - log det(MᵀM))` (Harville's
identity and the GLS minimum). -/
theorem isGreatest_meanLogLik {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) (x : n → ℝ) :
    IsGreatest (Set.range (meanLogLik S M x)) (remlLogLik S A x + (1 / 2) * Real.log (Mᵀ * S⁻¹ * M).det +
      (1 / 2) * (Real.log (Aᵀ * A).det - Real.log (Mᵀ * M).det)) := by
  have hq : ∀ v : n → ℝ, v ⬝ᵥ (A * (Aᵀ * S * A)⁻¹ * Aᵀ) *ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ v) := by
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hH := harville_logDet hS hAM hA hM hcard
  refine ⟨⟨(Mᵀ * S⁻¹ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ x)), ?_⟩, ?_⟩
  · rw [meanLogLik, gls_min_attained hS hAM hA hM hcard, hq, remlLogLik, hH]
    ring
  · rintro _ ⟨ξ, rfl⟩
    have := gls_min hS hAM hA hM hcard x ξ
    rw [hq] at this
    rw [meanLogLik, remlLogLik, hH]
    linarith

end GLS

end AsymptoticStats
