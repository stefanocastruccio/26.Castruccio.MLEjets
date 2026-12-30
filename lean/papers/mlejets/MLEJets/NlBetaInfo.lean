import Mathlib
import MLEJets.NlBetaCentre
import MLEJets.Bridge.P2NaturalNorm

/-!
# `thm:part2`(c), the information in centred coordinates, the statement of `prop:nlbeta`(a),
`ass:nlbeta`(iii), and the Matérn decomposition of `ass:nlbeta`(iv)

Paper: `supp/part2.tex`, §`sec:nuggetbeta`, `ass:nlbeta`, `prop:nlbeta`(a) and the Matérn verification after
`ass:nlbeta`.

* `infoOf S D`: the information `½tr(S⁻¹D_aS⁻¹D_b)` of covariance derivatives `D_a` at `S`; `rawInfo` of the noisy
  model is `infoOf (S0) (rawDS)` (`rawInfo_eq_infoOf`).
* **`infoOf_lin`**: a linear change of coordinates `D'_a = Σ_c M_{ca}D_c` transforms the information as `MᵀIM`.
* `shearMat`: the matrix of the centring change `s^c_β = s_β + c s_τ` (`c = 2L`, or `c = 2log M` between two
  centring scales); `shearMat_inv`: its inverse is the shear by `−c` (the "linear change with bounded inverse" of the
  proof of `prop:nlbeta`(a)); **`infoOf_shear`**: the information in centred coordinates is `MᵀIM`.
* `specCov_add`, `specCov_shear`: the covariance derivative of the centred score is `D_β + cD_τ`.
* `NlBetaInfoConcl`: the statement of `prop:nlbeta`(a) (orders of the information in centred coordinates:
  `I^c_{ττ}, I^c_{ββ} ≍ N_n^d`, `λ_min` of the normalised information bounded below).
* `AssNlBetaBand`: `ass:nlbeta`(iii) (separation on bands) as a predicate on a log-density family.
* **`matern_logratio_decomp`**: the exact decomposition of the proof of (iv) for Matérn,
  `log(f_ϑ/f_{ϑ₀}) = (τ^c − τ^c₀) + (β−β₀)L_a − β₀(a−a₀)B̄`, `L_a = −log{(a+|ω|²)/K²}`,
  `B̄ = ∫₀¹(a_t+|ω|²)⁻¹dt` (centring at `log K`), with `matern_Bbar_le`: `0 ≤ B̄ ≤ (min(a,a₀)+|ω|²)⁻¹`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton
open scoped InnerProductSpace

/-! ### The information of covariance derivatives and linear changes of coordinates -/

section Info

variable {k ι : Type*} [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

/-- The information `I_{ab} = ½tr(S⁻¹D_aS⁻¹D_b)`. -/
def infoOf (S : Matrix k k ℝ) (D : ι → Matrix k k ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (S⁻¹ * D a * S⁻¹ * D b).trace / 2

/-- **Linear change of coordinates**: `D'_a = Σ_c M_{ca}D_c` gives `I' = MᵀIM`. -/
theorem infoOf_lin (S : Matrix k k ℝ) (D : ι → Matrix k k ℝ) (M : Matrix ι ι ℝ) :
    infoOf S (fun a => ∑ c, M c a • D c) = Mᵀ * infoOf S D * M := by
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, transpose_apply]
  simp only [infoOf, of_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
    trace_smul, smul_eq_mul, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

variable (iτ iβ : ι)

/-- The shear `e_β ↦ e_β + c e_τ`: `M = 1 + c E_{τβ}`. -/
def shearMat (c : ℝ) : Matrix ι ι ℝ := 1 + c • Matrix.single iτ iβ 1

variable {iτ iβ}

lemma shearMat_mul (h : iτ ≠ iβ) (c c' : ℝ) : shearMat iτ iβ c * shearMat iτ iβ c' = shearMat iτ iβ (c + c') := by
  have h0 : Matrix.single iτ iβ (1 : ℝ) * Matrix.single iτ iβ 1 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.1.trans h1.2.symm) h
    all_goals simp
  simp only [shearMat, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h0, smul_zero,
    add_smul]
  abel

/-- The centring change has a bounded inverse: the shear by `−c`. -/
theorem shearMat_inv (h : iτ ≠ iβ) (c : ℝ) : shearMat iτ iβ c * shearMat iτ iβ (-c) = 1 := by
  rw [shearMat_mul h, add_neg_cancel]; simp [shearMat]

/-- The sheared derivatives: `D'_β = D_β + cD_τ`, `D'_a = D_a` otherwise. -/
lemma shear_sum (h' : iτ ≠ iβ) (D : ι → Matrix k k ℝ) (c : ℝ) (a : ι) :
    ∑ e, shearMat iτ iβ c e a • D e = D a + (if a = iβ then c else 0) • D iτ := by
  by_cases ha : a = iβ
  · subst ha
    rw [Fintype.sum_eq_add a iτ (Ne.symm h') (fun e he => ?_)]
    · simp [shearMat, Matrix.single_apply, h', Ne.symm h']
    · simp [shearMat, Matrix.single_apply, he.1, he.2, Ne.symm he.2]
  · rw [Fintype.sum_eq_single a (fun e he => ?_)]
    · simp [shearMat, Matrix.single_apply, ha, Ne.symm ha]
    · simp [shearMat, Matrix.single_apply, ha, he, Ne.symm ha]

/-- **The information in centred coordinates**: if `D^c_β = D_β + cD_τ` and `D^c_a = D_a` otherwise, then
`I^c = MᵀIM` with `M = shearMat c`. -/
theorem infoOf_shear (h : iτ ≠ iβ) (S : Matrix k k ℝ) (D Dc : ι → Matrix k k ℝ) (c : ℝ)
    (hDc : ∀ a, Dc a = D a + (if a = iβ then c else 0) • D iτ) :
    infoOf S Dc = (shearMat iτ iβ c)ᵀ * infoOf S D * shearMat iτ iβ c := by
  rw [← infoOf_lin]
  congr 1
  funext a
  rw [hDc a, shear_sum h]

end Info

/-! ### The noisy information of the family is `infoOf` -/

section Raw

variable {q r d : ℕ} (P : MLEJets.Bridge.P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

lemma rawInfo_eq_infoOf (n : ℕ) :
    P.rawInfo K x σ0sq n = infoOf (P.S0 K x σ0sq n) (P.rawDS K x n) := rfl

end Raw

/-! ### The covariance derivative of the centred score -/

section Spec

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

lemma specCov_add {n : ℕ} (x : Fin n → V) {w₁ w₂ : V → ℝ} (h₁ : Integrable w₁ μ) (h₂ : Integrable w₂ μ) :
    specCov μ x (fun ω => w₁ ω + w₂ ω) = specCov μ x w₁ + specCov μ x w₂ := by
  ext i j
  simp only [specCov, of_apply, add_apply, mul_add]
  have hc : Continuous fun ω : V => Real.cos ⟪ω, x i - x j⟫_ℝ :=
    Real.continuous_cos.comp (continuous_id.inner continuous_const)
  have hb : ∀ ω : V, ‖Real.cos ⟪ω, x i - x j⟫_ℝ‖ ≤ 1 := fun ω => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  exact integral_add (h₁.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hb))
    (h₂.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hb))

/-- **`Σ[(s_β + cs_τ)f₀] = Σ[s_βf₀] + cΣ[s_τf₀]`**: the covariance derivative of the centred `β`-score. -/
lemma specCov_shear {n : ℕ} (x : Fin n → V) {f₀ sβ sτ : V → ℝ} (c : ℝ) (hβ : Integrable (fun ω => sβ ω * f₀ ω) μ)
    (hτ : Integrable (fun ω => sτ ω * f₀ ω) μ) :
    specCov μ x (fun ω => (sβ ω + c * sτ ω) * f₀ ω) = specCov μ x (fun ω => sβ ω * f₀ ω) +
      c • specCov μ x (fun ω => sτ ω * f₀ ω) := by
  rw [← specCov_const_mul, ← specCov_add x hβ (hτ.const_mul c)]
  congr 1; funext ω; ring

end Spec

/-! ### Statements: `prop:nlbeta`(a) and `ass:nlbeta`(iii) -/

/-- **`prop:nlbeta`(a), statement** (orders of the information in centred coordinates): for the information `I n`
(in centred coordinates, jet coordinates and `σ_ε²`), `I_{ττ}` and `I_{ββ}` are of order `N_n^d`, and the
information normalised by its diagonal has eigenvalues bounded below (`ass:infoeps`). -/
def NlBetaInfoConcl {ι : Type*} [Fintype ι] (I : ℕ → Matrix ι ι ℝ) (iτ iβ : ι) (N : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c * N n ^ d ≤ I n iτ iτ ∧ I n iτ iτ ≤ C * N n ^ d ∧
    c * N n ^ d ≤ I n iβ iβ ∧ I n iβ iβ ≤ C * N n ^ d ∧
    ∀ v : ι → ℝ, c * ∑ a, v a ^ 2 * I n a a ≤ v ⬝ᵥ (I n *ᵥ v)

/-- **`ass:nlbeta`(iii)** (separation on bands) for a log-density family `ℓ ϑ η ω = log f_{ϑ,η}(ω)` with smoothness
coordinate `β ϑ`: for `ϑ ∈ Θ`, `η ∈ H`, large `K` and `|β − β₀| ≥ 1/log K`,
`inf_a K^{-d}∫_{K/2≤|ω|≤K}min{(ℓ_{ϑ,η} − ℓ₀ − a)², 1} ≥ c min{(β−β₀)², 1}`. -/
def AssNlBetaBand {d : ℕ} {Θt Nt : Type*} (ℓ : Θt → Nt → EuclideanSpace ℝ (Fin d) → ℝ) (β : Θt → ℝ)
    (ϑ₀ : Θt) (η₀ : Nt) (Θ : Set Θt) (H : Set Nt) : Prop :=
  ∃ c K₀ : ℝ, 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ ϑ ∈ Θ, ∀ η ∈ H, 1 / Real.log K ≤ |β ϑ - β ϑ₀| → ∀ a : ℝ,
    c * min ((β ϑ - β ϑ₀) ^ 2) 1 ≤ K⁻¹ ^ d * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
      min ((ℓ ϑ η ω - ℓ ϑ₀ η₀ ω - a) ^ 2) 1

/-! ### The Matérn decomposition used for `ass:nlbeta`(iv) -/

section Matern

/-- `B̄ = ∫₀¹(a_t + ρ)⁻¹dt`, `a_t = a₀ + t(a − a₀)`, `ρ = |ω|²`. -/
def maternBbar (a a₀ ρ : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (a₀ + t * (a - a₀) + ρ)⁻¹

/-- `(a − a₀)B̄ = log(a+ρ) − log(a₀+ρ)` for `a, a₀ > 0`, `ρ ≥ 0`. -/
theorem maternBbar_mul (a a₀ ρ : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (hρ : 0 ≤ ρ) :
    (a - a₀) * maternBbar a a₀ ρ = Real.log (a + ρ) - Real.log (a₀ + ρ) := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < a₀ + t * (a - a₀) + ρ := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have : a₀ + t * (a - a₀) = (1 - t) * a₀ + t * a := by ring
    rw [this]
    rcases ht with ⟨h0, h1⟩
    have : 0 < (1 - t) * a₀ + t * a := by
      rcases eq_or_lt_of_le h1 with h1 | h1
      · subst h1; simp [ha]
      · have : 0 < 1 - t := by linarith
        positivity
    linarith
  unfold maternBbar
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (a₀ + t * (a - a₀) + ρ)) ((a - a₀) * (a₀ + t * (a - a₀) + ρ)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => a₀ + t * (a - a₀) + ρ) (a - a₀) t := by
      simpa using ((hasDerivAt_id t).mul_const (a - a₀)).const_add a₀ |>.add_const ρ
    have := h1.log (hpos t ht).ne'
    convert this using 1; field_simp
  have hcont : ContinuousOn (fun t => (a - a₀) * (a₀ + t * (a - a₀) + ρ)⁻¹) (Set.uIcc 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ ((continuous_const.add (continuous_id.mul
      continuous_const)).add continuous_const).continuousOn fun t ht => (hpos t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

/-- `0 ≤ B̄ ≤ (min(a,a₀)+ρ)⁻¹`. -/
theorem maternBbar_le (a a₀ ρ : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (hρ : 0 ≤ ρ) :
    0 ≤ maternBbar a a₀ ρ ∧ maternBbar a a₀ ρ ≤ (min a a₀ + ρ)⁻¹ := by
  have hm : 0 < min a a₀ + ρ := by have := lt_min ha ha₀; linarith
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, min a a₀ + ρ ≤ a₀ + t * (a - a₀) + ρ := fun t ⟨h0, h1⟩ => by
    have : a₀ + t * (a - a₀) = (1 - t) * a₀ + t * a := by ring
    rw [this]
    have e1 : (1 - t) * min a a₀ ≤ (1 - t) * a₀ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have e2 : t * min a a₀ ≤ t * a := mul_le_mul_of_nonneg_left (min_le_left _ _) h0
    nlinarith
  unfold maternBbar
  constructor
  · refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
    exact (inv_pos.2 (hm.trans_le (hbd t ht))).le
  · calc ∫ t in (0 : ℝ)..1, (a₀ + t * (a - a₀) + ρ)⁻¹ ≤ ∫ _ in (0 : ℝ)..1, (min a a₀ + ρ)⁻¹ := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun t ht =>
            inv_anti₀ hm (hbd t ht)
          refine (ContinuousOn.inv₀ ((continuous_const.add (continuous_id.mul
            continuous_const)).add continuous_const).continuousOn fun t ht => ?_).intervalIntegrable
          rw [Set.uIcc_of_le zero_le_one] at ht
          exact (hm.trans_le (hbd t ht)).ne'
      _ = (min a a₀ + ρ)⁻¹ := by simp

/-- **The Matérn decomposition** (proof of `ass:nlbeta`(iv), `d ≥ 4`): for `log f_ϑ = τ − β log(a+|ω|²)` and
coordinates centred at `log K`, `τ^c = τ − 2(β−β₀)log K`,
`log(f_ϑ/f_{ϑ₀}) = (τ^c − τ^c₀) + (β−β₀)L_a − β₀(a−a₀)B̄`, `L_a = −log{(a+|ω|²)/K²}`. -/
theorem matern_logratio_decomp (τ β a τ₀ β₀ a₀ K ρ : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (hK : 0 < K) (hρ : 0 ≤ ρ) :
    (τ - β * Real.log (a + ρ)) - (τ₀ - β₀ * Real.log (a₀ + ρ)) =
      ((τ - 2 * (β - β₀) * Real.log K) - (τ₀ - 2 * (β₀ - β₀) * Real.log K)) +
        (β - β₀) * (-Real.log ((a + ρ) / K ^ 2)) - β₀ * ((a - a₀) * maternBbar a a₀ ρ) := by
  rw [maternBbar_mul a a₀ ρ ha ha₀ hρ, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

end Matern

end MLEJets.NlBeta
