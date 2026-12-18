import Mathlib
import GaussianLean.HilbertSchmidt.ProjectionLimits
import GaussianLean.Densities.ScoreMean
import GaussianLean.FisherInformation.Operator
import GaussianLean.GaussianFields.ProjectionConditioning
import GaussianLean.GaussianFields.DesignSpan
import AsymptoticStats.MatrixExpansions

/-!
# Part 3: information of finite designs (`prop:infolimit`) and the score at a wrong nuisance (`prop:nuisbias`)

Source: `supp/part3.tex`, Propositions `prop:infolimit` and `prop:nuisbias` and their proofs.

**`prop:infolimit`.** On the Gaussian space `H_D = gaussianSpace μ D` of the stationary field with spectral measure
`μ`, `𝒜 = gaussFisherOp` is the operator `𝒞^{-1/2}(∂_v𝒞)𝒞^{-1/2}` transported to `H_D` (bounded, since `|∂_v f| ≤ C f`
is `|s| ≤ B`, `s = ∂_v f/f`), and `𝓘_∞ = fisherInfo = ½‖𝒜‖²_HS` (`GaussianLean.FisherInformation.Operator`). For a
finite design `T ⊆ D`, `P_T` is the projection onto `span{Y(t) : t ∈ T}` in `H_D` and `I_T = ½‖P_T 𝒜 P_T‖²_HS`:
* `P3_designInfo_eq_trace`: `I_T = ½ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `Σ_{ij} = Cov(Y(x_i), Y(x_j))`, `Σ̇_{ij} = ⟨𝒜Y(x_i), Y(x_j)⟩`
  (`= ∂_vK(x_i - x_j)` for densities, `inner_gaussFisherOp_fieldL2_density`): `I_T` is the Gaussian Fisher information
  of `(Y(t))_{t ∈ T}`;
* `P3_prop_infolimit`: if every `t ∈ D` is a limit of points of `T_n`, `I_{T_n} → 𝓘_∞` in `[0, ∞]`;
* `P3_prop_infolimit_dichotomy`: the "consequently" clause, from Theorem 2 of Castruccio (2026) as the named input
  (formalized in the companion library as `Microergodic.thm_fisher_paper`).

**`prop:nuisbias`** (smoothness known), in the finite trace representation at `(ϑ₀, η*)`:
* `P3_prop_nuisbias_a`: `E₀ ∂_v ℓ_h(ϑ₀, η*) = ½ tr(S*_v Π* R* Π*)` exactly;
* `P3_prop_nuisbias_b`: for the free log-scale `τ` (`s*_τ ≡ 1`), `E Z_{h,τ}(η*) = ½Δ_{h,ττ}{c_D ∑ r*λ + o(∑ mλ) + O(1)}`
  (finite form of `∫_{C_h} r*_h`, `∫_{C_h} m_{γ'}`), from the Christoffel bounds of `lem:pc-facts`(ii) and of the taper
  argument (named input `hChr`) and `|r*_h| ≤ C m_{γ'}` (`lem:pc-symb`(c));
  `P3_prop_nuisbias_b_ratio`: if `∑ mλ → ∞` the remainder is `o(∑ mλ)`;
* `P3_prop_nuisbias_c`: `E Z_h(η*) → 0`, from the exact identity `E = -½tr(WE)` (whitened at `η₀`) and the bounds of
  the proof of `thm:lk-main`(c2) (`tr((W - B₀)²) → 0`, `tr(E²) ≤ C`, `tr(B₀E) → 0`).
-/

namespace MLEJets

open MeasureTheory ProbabilityTheory Filter Topology GaussianLean Matrix
open scoped InnerProductSpace ENNReal

/-! ### `prop:infolimit` -/

section InfoLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

-- `designSpan`, `map_designSpan`, `starProjection_congr`, `designSpan_starProjection_tendsto` and
-- `isSymmetric_gaussFisherOp` are in the library (`GaussianLean.GaussianFields.DesignSpan`, round 17b).

variable {s : E → ℝ} (hs : AEStronglyMeasurable s μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |s ω| ≤ B)

/-- **The information of the design `T`**: `I_T = ½‖P_T 𝒜 P_T‖²_HS` (`P3_designInfo_eq_trace`: the Gaussian Fisher
information `½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` of `(Y(t))_{t ∈ T}`). -/
noncomputable def designInfo (D : Set E) (T : Finset E) : ℝ≥0∞ :=
  2⁻¹ * hsNormSq ((designSpan μ D T).starProjection ∘L gaussFisherOp μ hs hB D ∘L
    (designSpan μ D T).starProjection)

/-- **`I_T` is the Gaussian Fisher information of the observations.** For points `x_1, …, x_k ∈ D` with linearly
independent `Y(x_i)`, `I_T = ½ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` with `Σ_{ij} = ⟨Y(x_i), Y(x_j)⟩` and `Σ̇_{ij} = ⟨𝒜Y(x_i), Y(x_j)⟩`,
`T = {x_1, …, x_k}`. -/
theorem P3_designInfo_eq_trace (D : Set E) {k : ℕ} (x : Fin k → E) (hxD : ∀ i, x i ∈ D)
    (hli : LinearIndependent ℝ fun i => fieldL2 μ (x i)) :
    designInfo μ hs hB D (Finset.univ.image x) =
      ENNReal.ofReal (2⁻¹ * ((Matrix.of fun i j => ⟪fieldL2 μ (x i), fieldL2 μ (x j)⟫_ℝ)⁻¹ *
        (Matrix.of fun i j => ⟪gaussFisherOp μ hs hB D ⟨fieldL2 μ (x i), fieldL2_mem_gaussianSpace μ (hxD i)⟩,
          ⟨fieldL2 μ (x j), fieldL2_mem_gaussianSpace μ (hxD j)⟩⟫_ℝ) *
        (Matrix.of fun i j => ⟪fieldL2 μ (x i), fieldL2 μ (x j)⟫_ℝ)⁻¹ *
        (Matrix.of fun i j => ⟪gaussFisherOp μ hs hB D ⟨fieldL2 μ (x i), fieldL2_mem_gaussianSpace μ (hxD i)⟩,
          ⟨fieldL2 μ (x j), fieldL2_mem_gaussianSpace μ (hxD j)⟩⟫_ℝ)).trace) := by
  set y : Fin k → gaussianSpace μ D := fun i => ⟨fieldL2 μ (x i), fieldL2_mem_gaussianSpace μ (hxD i)⟩
  have hy : LinearIndependent ℝ y := LinearIndependent.of_comp (gaussianSpace μ D).subtype hli
  have hK : designSpan μ D (Finset.univ.image x) = Submodule.span ℝ (Set.range y) := by
    rw [designSpan]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨t, ht, -⟩, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hxD i⟩, rfl⟩
  have h := ofReal_trace_gram_eq_hsNormSq hy (designSpan μ D (Finset.univ.image x)) hK
    (gaussFisherOp μ hs hB D) (isSymmetric_gaussFisherOp μ hs hB D)
  rw [designInfo, ← h, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]
  rfl

/-- **`prop:infolimit`.** If every `t ∈ D` is a limit of points `t_n ∈ T_n ⊆ D`, the informations of the finite
designs converge to the information of the path: `I_{T_n} → 𝓘_∞ = ½‖𝒜‖²_HS` in `[0, ∞]`. -/
theorem P3_prop_infolimit (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t)) :
    Tendsto (fun n => designInfo μ hs hB D (T n)) atTop (𝓝 (fisherInfo μ hs hB D)) := by
  unfold designInfo fisherInfo
  rw [← hsNormSq_gaussFisherOp]
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp))
  exact tendsto_hsNormSq_compress _ (fun n => Submodule.starProjection_norm_le _)
    (designSpan_starProjection_tendsto μ D T hTD hT)

/-- **`prop:infolimit`, last statement.** Named input `hThm2`: Theorem 2 of Castruccio (2026) — `𝓘_∞ = ∞` exactly when
the direction moves the `d`-jet (`Microergodic.thm_fisher_paper`). Then the informations of finite designs tend to
`∞` along jet directions and to the finite limit `𝓘_∞` along the others. -/
theorem P3_prop_infolimit_dichotomy (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t)) (movesJet : Prop)
    (hThm2 : (movesJet → fisherInfo μ hs hB D = ⊤) ∧ (¬ movesJet → fisherInfo μ hs hB D < ⊤)) :
    (movesJet → Tendsto (fun n => designInfo μ hs hB D (T n)) atTop (𝓝 ⊤)) ∧
      (¬ movesJet → fisherInfo μ hs hB D < ⊤ ∧
        Tendsto (fun n => designInfo μ hs hB D (T n)) atTop (𝓝 (fisherInfo μ hs hB D))) := by
  have h := P3_prop_infolimit μ hs hB D T hTD hT
  exact ⟨fun hm => hThm2.1 hm ▸ h, fun hm => ⟨hThm2.2 hm, h⟩⟩

end InfoLimit

/-! ### `prop:nuisbias` -/

section NuisBias

/-- **`prop:nuisbias`(a)**: in the representation `Σ* = ΦᵀΦ`, `∂_vΣ* = Φᵀ S*_v Φ`, `Σ₀ - Σ* = Φᵀ R* Φ` at
`(ϑ₀, η*)`, the score `∂_v ℓ_h(ϑ₀, η*)` (derivative of the Gaussian log-likelihood along `t ↦ Σ(t)`, `Σ(t₀) = Σ*`) has
mean `½ tr(S*_v Π* R* Π*)` under `P₀ = N(0, Σ₀)`, exactly. -/
theorem P3_prop_nuisbias_a {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Sv R : Matrix (Fin N) (Fin N) ℝ)
    {Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} {D S₀ : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hd : HasDerivAt Sig D t₀) (hpos : (Sig t₀).PosDef) (hS₀ : S₀.PosDef) (hΦ : Sig t₀ = Φᵀ * Φ)
    (hD : D = Φᵀ * Sv * Φ) (hR : S₀ - Sig t₀ = Φᵀ * R * Φ) :
    ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sig t) y)) t₀ ∂(multivariateGaussian 0 S₀) =
      (1 / 2) * (Sv * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) * R * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ)).trace := by
  rw [Density.integral_deriv_log_mvGaussianPDFReal hd hpos hS₀.posSemidef]
  exact Density.score_mean_trace_rep Φ Sv R hΦ hD hR

/-- **`prop:nuisbias`(b)** (finite form). Along a sequence of representations (`n` indexes `h → 0`): `Π_n` an
idempotent (`Π*`), `r_n` the values of `r*_h` at the frequencies, `λ_n ≥ 0` the cell volumes, `m_n ≥ 0` the values
of `m_{γ'}`, `Δ_n > 0` (`Δ_{h,ττ}`), and the mean of the score of the free log-scale `τ` given by (a) with
`S*_v = Δ_n I` (`s*_τ ≡ 1`). Named inputs: `hChr` (the Christoffel function is `c_D = |D|/(2π)^d` up to `ε` off a
set whose `m λ`-mass is `≤ ε ∑ mλ + K_ε`: `lem:pc-facts`(ii), the taper lower bound, the shell and low-frequency
estimates), `hup` (`0 ≤ Π(ω,ω) ≤ C₀`), `hr` (`|r*_h| ≤ C m_{γ'}`, `lem:pc-symb`(c)). Then
`2 E Z_{h,τ}/Δ_{h,ττ} = c_D ∑ r λ + o(∑ mλ) + O(1)`, in the form: for every `ε > 0` there is `K` with
`|2E/Δ - c_D ∑ rλ| ≤ ε ∑ mλ + K` eventually. -/
theorem P3_prop_nuisbias_b {N : ℕ → ℕ} (Pi : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hPi : ∀ n, Pi n * Pi n = Pi n) (r lam m : ∀ n, Fin (N n) → ℝ) (Δ mean : ℕ → ℝ) {c C₀ C : ℝ}
    (hc : 0 ≤ c) (hcC : c ≤ C₀) (hΔ : ∀ n, 0 < Δ n) (hlam : ∀ n j, 0 ≤ lam n j) (hm : ∀ n j, 0 ≤ m n j)
    (hmean : ∀ n, mean n = (1 / 2) * ((Δ n • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)) * Pi n *
      diagonal (r n) * Pi n).trace)
    (hChr : ∀ ε > 0, ∃ K, ∀ᶠ n in atTop, ∃ G : Finset (Fin (N n)),
      (∀ j ∈ G, |Pi n j j - c * lam n j| ≤ ε * lam n j) ∧
        ∑ j ∈ Finset.univ.filter (· ∉ G), m n j * lam n j ≤ ε * ∑ j, m n j * lam n j + K)
    (hup : ∀ n j, 0 ≤ Pi n j j ∧ Pi n j j ≤ C₀ * lam n j) (hC : 0 ≤ C) (hr : ∀ n j, |r n j| ≤ C * m n j) :
    ∀ ε > 0, ∃ K, ∀ᶠ n in atTop,
      |2 * mean n / Δ n - c * ∑ j, r n j * lam n j| ≤ ε * ∑ j, m n j * lam n j + K := by
  intro ε hε
  have hC₀ : 0 ≤ C₀ := hc.trans hcC
  set A := C + 2 * C₀ * C + 1 with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨K, hK⟩ := hChr (ε / A) (div_pos hε hA)
  refine ⟨2 * C₀ * C * K, ?_⟩
  filter_upwards [hK] with n ⟨G, hG, hsh⟩
  have h2 : 2 * mean n / Δ n = ∑ j, r n j * Pi n j j := by
    rw [hmean, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Density.trace_one_proj_diagonal_proj (Pi n) (hPi n), smul_eq_mul]
    field_simp [(hΔ n).ne']
  rw [h2]
  have hb := Density.abs_sum_mul_sub_le_of_christoffel G (fun j => Pi n j j) (lam n) (r n)
    (fun j => C * m n j) c C₀ (ε / A) hc hcC (hlam n) hG (hup n) (hr n)
  set M := ∑ j, m n j * lam n j
  have hml : ∀ j, 0 ≤ m n j * lam n j := fun j => mul_nonneg (hm n j) (hlam n j)
  have hGle : ∑ j ∈ G, C * m n j * lam n j ≤ C * M := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun j _ _ => hml j) hC
  have hsh' : ∑ j ∈ Finset.univ.filter (· ∉ G), C * m n j * lam n j ≤ C * (ε / A * M + K) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsh hC
  have hεA : 0 ≤ ε / A := (div_pos hε hA).le
  refine hb.trans ?_
  calc ε / A * ∑ j ∈ G, C * m n j * lam n j +
        2 * C₀ * ∑ j ∈ Finset.univ.filter (· ∉ G), C * m n j * lam n j
      ≤ ε / A * (C * M) + 2 * C₀ * (C * (ε / A * M + K)) :=
        add_le_add (mul_le_mul_of_nonneg_left hGle hεA) (mul_le_mul_of_nonneg_left hsh' (by positivity))
    _ = ε / A * ((C + 2 * C₀ * C) * M) + 2 * C₀ * C * K := by ring
    _ ≤ ε / A * (A * M) + 2 * C₀ * C * K := by
        have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hml j
        gcongr
        rw [hAdef]; linarith
    _ = ε * M + 2 * C₀ * C * K := by field_simp

/-- **`prop:nuisbias`(b), the case `∫_{C_h} m_{γ'} → ∞`** (`γ' ≤ d`): the remainder is `o(∫ m)`. -/
theorem P3_prop_nuisbias_b_ratio {N : ℕ → ℕ} (r lam m : ∀ n, Fin (N n) → ℝ) (Δ mean : ℕ → ℝ) (c : ℝ)
    (hbound : ∀ ε > 0, ∃ K, ∀ᶠ n in atTop,
      |2 * mean n / Δ n - c * ∑ j, r n j * lam n j| ≤ ε * ∑ j, m n j * lam n j + K)
    (hM : Tendsto (fun n => ∑ j, m n j * lam n j) atTop atTop) :
    Tendsto (fun n => (2 * mean n / Δ n - c * ∑ j, r n j * lam n j) / ∑ j, m n j * lam n j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := hbound (ε / 2) (half_pos hε)
  have hev : ∀ᶠ n in atTop, max (2 * |K| / ε) 1 < ∑ j, m n j * lam n j := hM.eventually_gt_atTop _
  obtain ⟨n₀, hn₀⟩ := (hK.and hev).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  set M := ∑ j, m n j * lam n j
  have hMpos : 0 < M := (lt_of_lt_of_le one_pos (le_max_right _ _)).trans h2
  have hKM : 2 * |K| < ε * M := by
    have := lt_of_le_of_lt (le_max_left _ _) h2
    rw [div_lt_iff₀ hε] at this
    linarith
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos]
  have := le_abs_self K
  linarith

/-- **`prop:nuisbias`(c)**: `E Z_h(η*) → 0` for every jet coordinate. In coordinates whitened at `(ϑ₀, η₀)` (`P₀ = N(0, I)`),
`Σ* = I + E_n`, and `B_n` the derivative of the covariance at `(ϑ₀, η*)` in the direction `v = Δ_hu`, the mean of the
score at `η*` is exactly `-½ tr(W_n E_n)`, `W_n = (I+E_n)⁻¹B_n(I+E_n)⁻¹` (by (a)). Named inputs, the bounds of the proof of
`thm:lk-main`(c2): `‖W_n - B_{0n}‖_HS → 0`, `‖E_n‖_HS ≤ C`, `tr(B_{0n}E_n) → 0`. -/
theorem P3_prop_nuisbias_c {k : ℕ → ℕ} (En Bn B0 : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ)
    (Sig : ∀ n, ℝ → Matrix (Fin (k n)) (Fin (k n)) ℝ) {t₀ : ℝ}
    (hd : ∀ n, HasDerivAt (Sig n) (Bn n) t₀) (hSig : ∀ n, Sig n t₀ = 1 + En n) (hpos : ∀ n, (1 + En n).PosDef)
    (hE : ∀ n, (En n).IsHermitian) (hB : ∀ n, (Bn n).IsHermitian) (hB0 : ∀ n, (B0 n).IsHermitian) {C : ℝ}
    (hW : Tendsto (fun n => (((1 + En n)⁻¹ * Bn n * (1 + En n)⁻¹ - B0 n) *
      ((1 + En n)⁻¹ * Bn n * (1 + En n)⁻¹ - B0 n)).trace) atTop (𝓝 0))
    (hEb : ∀ n, (En n * En n).trace ≤ C) (hB0E : Tendsto (fun n => (B0 n * En n).trace) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sig n t) y)) t₀
      ∂(multivariateGaussian 0 (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ))) atTop (𝓝 0) := by
  set W := fun n => (1 + En n)⁻¹ * Bn n * (1 + En n)⁻¹ with hWdef
  have hmean : ∀ n, ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sig n t) y)) t₀
      ∂(multivariateGaussian 0 (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ)) = -(1 / 2) * (W n * En n).trace := by
    intro n
    rw [Density.integral_deriv_log_mvGaussianPDFReal (hd n) (hSig n ▸ hpos n) Matrix.PosSemidef.one, hSig n]
    rw [show (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ) - (1 + En n) = -En n by abel, Matrix.mul_neg,
      Matrix.trace_neg]
    ring
  simp_rw [hmean]
  rw [show (0 : ℝ) = -(1 / 2) * 0 by ring]
  refine Tendsto.const_mul _ ?_
  have hWh : ∀ n, (W n).IsHermitian := by
    intro n
    have hi : ((1 + En n)⁻¹).IsHermitian := (hpos n).isHermitian.inv
    have := Matrix.isHermitian_mul_mul_conjTranspose ((1 + En n)⁻¹) (hB n)
    rwa [hi.eq] at this
  have hsplit : ∀ n, (W n * En n).trace = ((W n - B0 n) * En n).trace + (B0 n * En n).trace := by
    intro n; rw [Matrix.sub_mul, Matrix.trace_sub]; ring
  simp_rw [hsplit]
  rw [show (0 : ℝ) = 0 + 0 by ring]
  refine Tendsto.add ?_ hB0E
  -- `|tr((W - B₀)E)| ≤ √tr((W-B₀)²) √tr(E²) → 0`
  have hC : 0 ≤ C := (AsymptoticStats.trace_mul_self_nonneg (hE 0)).trans (hEb 0)
  refine squeeze_zero_norm (fun n => (AsymptoticStats.abs_trace_mul_le ((hWh n).sub (hB0 n)) (hE n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEb n)) (Real.sqrt_nonneg _))) ?_
  rw [show (0 : ℝ) = √0 * √C by simp]
  exact ((Real.continuous_sqrt.tendsto 0).comp hW).mul_const _

end NuisBias

end MLEJets
