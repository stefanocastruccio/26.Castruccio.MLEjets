import Mathlib
import GaussianLean.Matrices.SimultaneousDiag

/-!
# Positive definiteness of the limit matrix `G` (paper: Lemma `lem:G`, last part; Theorem `thm:clt`)

On the block `{γ < d/2}`, `G = Υ ∘ R` with `R_ij = 2√(xᵢxⱼ)/(xᵢ+xⱼ)`, `xᵢ = d/2 - γᵢ > 0`, and `Υ` positive
semidefinite with unit diagonal. The paper argues: `1/(xᵢ+xⱼ)` is the Gram matrix of the linearly independent
functions `e^{-xᵢ s}`, so `R` is positive definite, and the Schur product theorem gives `G` positive definite.

* `rpow_sum_eq_zero`: generalized polynomials `∑ cᵢ t^{aᵢ}` with distinct exponents vanishing on `(0,1)`
  have all `cᵢ = 0` (the linear independence used);
* `cauchy_posDef`: `[1/(xᵢ+xⱼ)]` is positive definite for distinct `xᵢ > 0`;
* `R_posDef`: `R` is positive definite;
* `posDef_hadamard_of_posSemidef`: Schur product, PSD with positive diagonal `∘` PD is PD;
* `G_posDef`: the matrix `G_ij = Υ_ij √((d-2γᵢ)(d-2γⱼ))/(d-γᵢ-γⱼ)` is positive definite when
  `γ` is injective (the paper's `γ₀ < γ₁ < …`), `γᵢ < d/2`, and `Υ` is PSD with unit diagonal.
-/

open Matrix Real Set

namespace GaussianLean

/-- Distinct real exponents: if `∑ cᵢ t^{aᵢ} = 0` for all `t ∈ (0,1)`, then `c = 0`. -/
theorem rpow_sum_eq_zero : ∀ (k : ℕ) (c a : Fin k → ℝ), Function.Injective a →
    (∀ t ∈ Ioo (0:ℝ) 1, ∑ i, c i * t ^ a i = 0) → c = 0 := by
  intro k
  induction k with
  | zero => intro c a _ _; funext i; exact i.elim0
  | succ k ih =>
    intro c a ha h
    -- `g t = t^{-a₀} f t = ∑ cᵢ t^{aᵢ - a₀}` vanishes on `(0,1)`
    have hg : ∀ t ∈ Ioo (0:ℝ) 1, ∑ i, c i * t ^ (a i - a 0) = 0 := by
      intro t ht
      have h0 := h t ht
      have : ∑ i, c i * t ^ (a i - a 0) = t ^ (-a 0) * ∑ i, c i * t ^ a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_eq_add_neg, rpow_add ht.1]; ring
      rw [this, h0, mul_zero]
    -- its derivative vanishes on `(0,1)`
    have hd : ∀ t ∈ Ioo (0:ℝ) 1, ∑ i, c i * ((a i - a 0) * t ^ (a i - a 0 - 1)) = 0 := by
      intro t ht
      have hder : HasDerivAt (fun s => ∑ i, c i * s ^ (a i - a 0))
          (∑ i, c i * ((a i - a 0) * t ^ (a i - a 0 - 1))) t := by
        apply HasDerivAt.fun_sum
        intro i _
        exact (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul (c i)
      have hev : (fun s => ∑ i, c i * s ^ (a i - a 0)) =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hg s hs
      have := hder.deriv
      rw [hev.deriv_eq] at this
      simp at this
      exact this.symm
    -- apply the induction hypothesis to the coefficients `c_{i+1} (a_{i+1} - a₀)`
    have hih := ih (fun j => c j.succ * (a j.succ - a 0)) (fun j => a j.succ - a 0 - 1)
      (fun j j' hjj => Fin.succ_injective _ (ha (by simpa using hjj)))
      (fun t ht => by
        have := hd t ht
        rw [Fin.sum_univ_succ] at this
        simp only [sub_self, zero_mul, mul_zero, zero_add] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring)
    have hsucc : ∀ j : Fin k, c j.succ = 0 := by
      intro j
      have h1 := congrFun hih j
      simp only [Pi.zero_apply] at h1
      have h2 : a j.succ - a 0 ≠ 0 := sub_ne_zero.mpr (fun h => Fin.succ_ne_zero j (ha h))
      exact (mul_eq_zero.mp h1).resolve_right h2
    have hc0 : c 0 = 0 := by
      have := h (1/2) ⟨by norm_num, by norm_num⟩
      rw [Fin.sum_univ_succ] at this
      simp only [hsucc, zero_mul, Finset.sum_const_zero, add_zero] at this
      have hp : (0:ℝ) < (1/2 : ℝ) ^ a 0 := rpow_pos_of_pos (by norm_num) _
      exact (mul_eq_zero.mp this).resolve_right hp.ne'
    funext i
    refine Fin.cases hc0 (fun j => hsucc j) i

/-- `[1/(xᵢ+xⱼ)]` (Cauchy matrix) is positive definite for distinct positive `xᵢ`. -/
theorem cauchy_posDef {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    (Matrix.of fun i j => 1 / (x i + x j)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c hc => ?_⟩
  · ext i j; simp [add_comm]
  simp only [star_trivial]
  set p : ℝ → ℝ := fun t => ∑ i, c i * t ^ (x i - 1 / 2)
  set F : ℝ → ℝ := fun t => ∑ i, ∑ j, c i * c j * t ^ (x i + x j - 1)
  have hexp : ∀ i j, -1 < x i + x j - 1 := fun i j => by linarith [hx i, hx j]
  have hpF : ∀ t, 0 < t → p t ^ 2 = F t := by
    intro t ht
    simp only [p, F, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show x i + x j - 1 = (x i - 1 / 2) + (x j - 1 / 2) by ring, rpow_add ht]; ring
  have hFi : ∀ i j, IntervalIntegrable (fun t : ℝ => c i * c j * t ^ (x i + x j - 1)) MeasureTheory.volume 0 1 :=
    fun i j => (intervalIntegral.intervalIntegrable_rpow' (hexp i j)).const_mul _
  have hFint : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    have : F = ∑ i, ∑ j, fun t : ℝ => c i * c j * t ^ (x i + x j - 1) := by
      funext t; simp [F, Finset.sum_apply]
    rw [this]
    exact IntervalIntegrable.sum _ fun i _ => IntervalIntegrable.sum _ fun j _ => hFi i j
  have hQ : c ⬝ᵥ ((Matrix.of fun i j => 1 / (x i + x j)) *ᵥ c) = ∫ t in (0:ℝ)..1, F t := by
    have hrow : ∀ i, IntervalIntegrable (fun t : ℝ => ∑ j, c i * c j * t ^ (x i + x j - 1))
        MeasureTheory.volume 0 1 := by
      intro i
      have : (fun t : ℝ => ∑ j, c i * c j * t ^ (x i + x j - 1)) =
          ∑ j, fun t : ℝ => c i * c j * t ^ (x i + x j - 1) := by
        funext t; simp [Finset.sum_apply]
      rw [this]; exact IntervalIntegrable.sum _ fun j _ => hFi i j
    simp only [F]
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, c i * c j * t ^ (x i + x j - 1))
      fun i _ => hrow i]
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := fun j t => c i * c j * t ^ (x i + x j - 1))
      fun j _ => hFi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (hexp i j))]
    have hpos : 0 < x i + x j := by linarith [hx i, hx j]
    rw [show x i + x j - 1 + 1 = x i + x j by ring, one_rpow, zero_rpow hpos.ne']
    field_simp
    ring
  rw [hQ, intervalIntegral.integral_of_le zero_le_one]
  -- `∫_{(0,1]} F = ∫_{(0,1]} p² > 0`
  have hFp : ∫ t in Ioc (0:ℝ) 1, F t = ∫ t in Ioc (0:ℝ) 1, p t ^ 2 :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => (hpF t ht.1).symm
  have hpint : MeasureTheory.IntegrableOn (fun t => p t ^ 2) (Ioc (0:ℝ) 1) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hFint
    exact this.congr_fun (fun t ht => (hpF t ht.1).symm) measurableSet_Ioc
  rw [hFp, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => sq_nonneg _) hpint]
  -- some `t₀ ∈ (0,1)` with `p t₀ ≠ 0`
  obtain ⟨t0, ht0, hpt0⟩ : ∃ t0 ∈ Ioo (0:ℝ) 1, p t0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (rpow_sum_eq_zero k c (fun i => x i - 1 / 2)
      (fun i j hij => hinj (by simpa using hij)) hcon)
  have hcont : ContinuousAt p t0 := by
    simp only [p]
    exact tendsto_finsetSum _ fun i _ =>
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht0.1.ne'))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hpt0)
  set lo := max (t0 - ε) 0
  set hi := min (t0 + ε) 1
  have hlohi : lo < hi := by
    simp only [lo, hi, max_lt_iff, lt_min_iff]
    have := ht0.1; have := ht0.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Ioo lo hi ⊆ Function.support (fun t => p t ^ 2) ∩ Ioc 0 1 := by
    intro t ht
    have h1 : t0 - ε < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have h2 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    have h3 : t < t0 + ε := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have h4 : t < 1 := lt_of_lt_of_le ht.2 (min_le_right _ _)
    refine ⟨?_, h2, h4.le⟩
    have : dist t t0 < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    simpa [Function.mem_support] using hball this
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
  simp [Real.volume_Ioo, hlohi]

/-- `R_ij = 2√(xᵢxⱼ)/(xᵢ+xⱼ)` is positive definite for distinct positive `xᵢ` (Lemma `lem:G`). -/
theorem R_posDef {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    (Matrix.of fun i j => 2 * Real.sqrt (x i * x j) / (x i + x j)).PosDef := by
  set D : Matrix (Fin k) (Fin k) ℝ := diagonal fun i => Real.sqrt (2 * x i)
  have hDinj : Function.Injective D.mulVec := by
    intro u v huv
    funext i
    have := congrFun huv i
    simp only [D, mulVec_diagonal] at this
    have hs : Real.sqrt (2 * x i) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hx i])).ne'
    exact mul_left_cancel₀ hs this
  have h := (cauchy_posDef x hx hinj).conjTranspose_mul_mul_same hDinj
  convert h using 1
  ext i j
  simp only [D, conjTranspose_eq_transpose_of_trivial, diagonal_transpose, diagonal_mul, mul_diagonal,
    Matrix.of_apply]
  have h1 : Real.sqrt (2 * x i) * Real.sqrt (2 * x j) = 2 * Real.sqrt (x i * x j) := by
    rw [← Real.sqrt_mul (by linarith [hx i]), show 2 * x i * (2 * x j) = 2 ^ 2 * (x i * x j) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [← h1]; ring

/-- **Schur product theorem, as used in `lem:G`**: a positive semidefinite matrix with positive diagonal,
multiplied entrywise by a positive definite matrix, is positive definite. -/
theorem posDef_hadamard_of_posSemidef {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef)
    (hdiag : ∀ i, 0 < A i i) (hB : B.PosDef) : (A ⊙ B).PosDef := by
  obtain ⟨hBd, hU⟩ := GaussianLean.real_spectral B hB.isHermitian
  set U : Matrix (Fin k) (Fin k) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set lam := hB.isHermitian.eigenvalues
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  obtain ⟨c, hc, hcl⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ lam i := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_min lam
      exact ⟨lam i0, hB.eigenvalues_pos i0, hi0⟩
  have hBc : (B - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
    have hd : (diagonal fun i => lam i - c).PosSemidef :=
      PosSemidef.diagonal (fun i => sub_nonneg.mpr (hcl i))
    have h2 := hd.mul_mul_conjTranspose_same U
    simp only [conjTranspose_eq_transpose_of_trivial] at h2
    convert h2 using 1
    have : diagonal (fun i => lam i - c) = diagonal (fun i => lam i) - c • 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU', ← hBd]
  have hsplit : A ⊙ B = A ⊙ (B - c • 1) + c • diagonal A.diag := by
    rw [← hadamard_one, ← hadamard_smul, ← hadamard_add, sub_add_cancel]
  rw [hsplit]
  refine PosDef.posSemidef_add (hA.hadamard hBc) ?_
  rw [← diagonal_smul]
  exact posDef_diagonal_iff.mpr fun i => mul_pos hc (hdiag i)

/-- **`G` is positive definite** (Lemma `lem:G`): for distinct orders `γᵢ < d/2` and `Υ` positive semidefinite with
unit diagonal, `G_ij = Υ_ij √((d-2γᵢ)(d-2γⱼ))/(d-γᵢ-γⱼ)` is positive definite. -/
theorem G_posDef {k : ℕ} (d : ℝ) (γ : Fin k → ℝ) (hγ : ∀ i, γ i < d / 2) (hinj : Function.Injective γ)
    (Υ : Matrix (Fin k) (Fin k) ℝ) (hΥ : Υ.PosSemidef) (hdiag : ∀ i, Υ i i = 1) :
    (Matrix.of fun i j => Υ i j * (Real.sqrt ((d - 2 * γ i) * (d - 2 * γ j)) / (d - γ i - γ j))).PosDef := by
  set x : Fin k → ℝ := fun i => d / 2 - γ i
  have hx : ∀ i, 0 < x i := fun i => by simp only [x]; linarith [hγ i]
  have hxinj : Function.Injective x := fun i j h => hinj (by simpa [x] using h)
  have h := posDef_hadamard_of_posSemidef Υ _ hΥ (fun i => by rw [hdiag]; norm_num) (R_posDef x hx hxinj)
  convert h using 1
  ext i j
  simp only [hadamard_apply, Matrix.of_apply, x]
  congr 1
  have h1 : (d - 2 * γ i) * (d - 2 * γ j) = 2 ^ 2 * ((d / 2 - γ i) * (d / 2 - γ j)) := by ring
  rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  congr 1; ring

end GaussianLean
