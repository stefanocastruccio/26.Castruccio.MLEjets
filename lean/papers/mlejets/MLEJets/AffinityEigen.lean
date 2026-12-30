import GaussianLean.Eigenvalues.PencilBounds
import GaussianLean.Elementary.LogCoshBounds

/-!
# Affinity with noise (`lem:nlaffinity`), matrix form

Setting of the paper, restricted to the two principal blocks `𝒦₊ = {x_k ≥ -1}` and `𝒦₋ = {x_k < -1}` of the statistic
`𝐗 = (U_k, V_k)`. On each block `A₀ = A[f₀] + σ²_{ε,0} A^ε` and `A_g = A[g] + s² A^ε` are positive definite, `B` diagonalizes the
pencil (`B A₀ Bᵀ = 1`, `B A_g Bᵀ = diag μ`, `μ` the eigenvalues of `A₀⁻¹ A_g`), and `D₀ = diag d₀`, `D_g = diag d_g` are the
nominal diagonals (`d_g / d₀ = e^{x_k}`, each `k` contributing two coordinates). The norm hypotheses (FR2)
`‖D^{-1/2} A D^{-1/2} - I‖ ≤ ε` are used in their equivalent Loewner form `(1-ε) D ≤ A ≤ (1+ε) D` (equivalent for symmetric `A`);
`‖D₀^{-1/2} s² A^ε D₀^{-1/2}‖ ≤ ε'` with `A^ε ≥ 0` is `0 ≤ s² A^ε ≤ ε' D₀`. With `Φ = ½ ∑ min{ζ(log μᵢ), 1}`:

* `nlaffinity_minus` (block `𝒦₋`, `d_g ≤ e⁻¹ d₀`): every `μᵢ ≤ e^{-1/2}` and `Φ₋ ≥ ½ ζ(½) m₋`;
* `nlaffinity_plus` (block `𝒦₊`, `d₀ ≤ e d_g`): `Φ₊ ≥ ¼ ∑ min{ζ(log(d_g/d₀)), 1} - (81/16) m₊ ε̄²` (Lemma `far-affinity` with `3ε̄`);
* `nlaffinity` (combination): `½(Φ₊ + Φ₋) ≥ c ∑ᵢ min{aᵢ², 1} - (81/32) m ε̄²` per coordinate, `aᵢ = log(d_g/d₀)ᵢ` on `𝒦₊`
  (any `aᵢ` on `𝒦₋`), with `c = ¼ min{c_ζ/2, ζ(½)}`, `c_ζ = 1/9` (`min{ζ(x),1} ≥ c_ζ min{x²,1}`). As each `k` gives two
  coordinates this is `c_A ∑_k min{x_k², 1} - C_A m ε̄²` with `c_A = ½ min{½c_ζ, ζ(½)}` and `C_A = 81/32 ≤ 9/2`, the
  paper's constants.

The remaining step of the paper, `-log 𝒜 ≥ max_± Φ_± ≥ ½(Φ₊ + Φ₋)` (affinity of a subvector, and Hellinger affinity of
Gaussian vectors), is measure-theoretic and not formalized here.

The scalar facts about `ζ` are in `GaussianLean.Elementary.LogCoshBounds`, `mu_le_of_quad` and `smul_diag_sub` in
`GaussianLean.Eigenvalues.PencilBounds`.
-/

namespace GaussianLean

open Matrix Finset Real

variable {n : ℕ}

/-- `((1+ε) e⁻¹ + ε') / (1 - ε - ε') ≤ e^{-1/2}` for `ε, ε' ≥ 0`, `ε + ε' ≤ 1/20`. -/
lemma minus_ratio_le (ε ε' : ℝ) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (h : ε + ε' ≤ 1 / 20) :
    ((1 + ε) * Real.exp (-1) + ε') / (1 - (ε + ε')) ≤ Real.exp (-1 / 2) := by
  have he1 : Real.exp (-1) ≤ 1 / 2.7 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; linarith
  have he2 : 0.6 ≤ Real.exp (-1 / 2) := by
    have hsq : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; norm_num
    have hlt := Real.exp_one_lt_d9
    have : Real.exp (-1) ≥ 1 / 2.72 := by
      rw [Real.exp_neg, ge_iff_le, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith
    nlinarith [Real.exp_pos (-1 / 2)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-1)]

/-! ### The two blocks -/

/-- **`lem:nlaffinity`, block `𝒦₋`.** If `(1 - ε̄) D₀ ≤ A₀`, `A_g = A_sig + A_noise` with `A_sig ≤ (1+ε) D_g`,
`A_noise ≤ ε' D₀`, `d_g ≤ e⁻¹ d₀` (`x_k < -1`), `ε̄ = ε + ε' ≤ 1/20`, then every generalized eigenvalue is
`μᵢ ≤ e^{-1/2}` and `Φ₋ = ½ ∑ min{ζ(log μᵢ), 1} ≥ ½ ζ(½) m₋`. -/
theorem nlaffinity_minus (A₀ Asig An B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu d₀ dg : Fin n → ℝ)
    (ε ε' : ℝ) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20)
    (hd₀ : ∀ i, 0 < d₀ i) (hdg : ∀ i, dg i ≤ Real.exp (-1) * d₀ i) (hmu : ∀ i, 0 < mu i)
    (h₀ : B * A₀ * Bᵀ = 1) (hg : B * (Asig + An) * Bᵀ = diagonal mu)
    (hA₀ : (A₀ - (1 - (ε + ε')) • diagonal d₀).PosSemidef)
    (hsig : ((1 + ε) • diagonal dg - Asig).PosSemidef) (hn : (ε' • diagonal d₀ - An).PosSemidef) :
    (∀ i, mu i ≤ Real.exp (-1 / 2)) ∧
      (1 / 2) * zeta (1 / 2) * n ≤ (1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1 := by
  set s := (1 + ε) * Real.exp (-1) + ε'
  set c := s / (1 - (ε + ε'))
  have hden : 0 < 1 - (ε + ε') := by linarith
  have hs0 : 0 ≤ s := by positivity
  have hq : ∀ x, x ⬝ᵥ (Asig + An) *ᵥ x ≤ c * (x ⬝ᵥ A₀ *ᵥ x) := by
    intro x
    have q1 := quad_le_of_posSemidef hsig x
    have q2 := quad_le_of_posSemidef hn x
    have q3 := quad_le_of_posSemidef hA₀ x
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_diagonal] at q1 q2 q3
    have hD0 : 0 ≤ ∑ i, d₀ i * x i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hd₀ i).le (sq_nonneg _)
    have hDg : ∑ i, dg i * x i ^ 2 ≤ Real.exp (-1) * ∑ i, d₀ i * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hdg i, sq_nonneg (x i)]
    rw [Matrix.add_mulVec, dotProduct_add]
    have : s * ∑ i, d₀ i * x i ^ 2 ≤ c * (x ⬝ᵥ A₀ *ᵥ x) := by
      have hc : s = c * (1 - (ε + ε')) := by simp only [c]; field_simp
      rw [hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left q3 (div_nonneg hs0 hden.le)
    have : (1 + ε) * ∑ i, dg i * x i ^ 2 ≤ (1 + ε) * (Real.exp (-1) * ∑ i, d₀ i * x i ^ 2) :=
      mul_le_mul_of_nonneg_left hDg (by linarith)
    nlinarith
  have hc : c ≤ Real.exp (-1 / 2) := minus_ratio_le ε ε' h0 h0' hε
  have hmu_le : ∀ i, mu i ≤ Real.exp (-1 / 2) := fun i =>
    (mu_le_of_quad A₀ (Asig + An) B hB mu h₀ hg c hq i).trans hc
  refine ⟨hmu_le, ?_⟩
  have hterm : ∀ i, zeta (1 / 2) ≤ min (zeta (Real.log (mu i))) 1 := by
    intro i
    have hl : Real.log (mu i) ≤ -1 / 2 := by
      rw [Real.log_le_iff_le_exp (hmu i)]; exact hmu_le i
    exact le_min (zeta_half_le _ hl) zeta_half_le_one
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  nlinarith

/-- **`lem:nlaffinity`, block `𝒦₊`.** If `(1 ∓ ε̄) D₀` brackets `A₀`, `(1 ∓ ε) D_g` brackets `A_sig`, `0 ≤ A_noise ≤ ε' D₀`,
`d₀ ≤ e d_g` (`x_k ≥ -1`), `ε̄ = ε + ε' ≤ 1/9`, then with `A_g = A_sig + A_noise`, Lemma `far-affinity` with `3ε̄ ≤ 1/3`
gives `Φ₊ ≥ ¼ ∑ min{ζ(log(d_g/d₀)ᵢ), 1} - (81/16) m₊ ε̄²`. -/
theorem nlaffinity_plus (A₀ Asig An B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu d₀ dg : Fin n → ℝ)
    (ε ε' : ℝ) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 9)
    (hd₀ : ∀ i, 0 < d₀ i) (hdg : ∀ i, 0 < dg i) (hd : ∀ i, d₀ i ≤ Real.exp 1 * dg i) (hmu : ∀ i, 0 < mu i)
    (h₀ : B * A₀ * Bᵀ = 1) (hg : B * (Asig + An) * Bᵀ = diagonal mu)
    (hA₀u : ((1 + (ε + ε')) • diagonal d₀ - A₀).PosSemidef) (hA₀l : (A₀ - (1 - (ε + ε')) • diagonal d₀).PosSemidef)
    (hsu : ((1 + ε) • diagonal dg - Asig).PosSemidef) (hsl : (Asig - (1 - ε) • diagonal dg).PosSemidef)
    (hn0 : An.PosSemidef) (hn : (ε' • diagonal d₀ - An).PosSemidef) :
    (1 / 4) * ∑ i, min (zeta (Real.log (dg i / d₀ i))) 1 - (81 / 16) * n * (ε + ε') ^ 2 ≤
      (1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1 := by
  set e := ε + ε'
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  -- brackets with `3ε̄`
  have b1 : ((1 + 3 * e) • diagonal d₀ - A₀).PosSemidef := by
    have : (1 + 3 * e) • diagonal d₀ - A₀ = ((1 + e) • diagonal d₀ - A₀) + diagonal fun i => (2 * e) * d₀ i := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h] <;> ring
    rw [this]
    exact hA₀u.add (posSemidef_diagonal_iff.mpr fun i => by have := hd₀ i; positivity)
  have b2 : (A₀ - (1 - 3 * e) • diagonal d₀).PosSemidef := by
    have : A₀ - (1 - 3 * e) • diagonal d₀ = (A₀ - (1 - e) • diagonal d₀) + diagonal fun i => (2 * e) * d₀ i := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h] <;> ring
    rw [this]
    exact hA₀l.add (posSemidef_diagonal_iff.mpr fun i => by have := hd₀ i; positivity)
  have b3 : ((1 + 3 * e) • diagonal dg - (Asig + An)).PosSemidef := by
    have : (1 + 3 * e) • diagonal dg - (Asig + An) = (((1 + ε) • diagonal dg - Asig) + (ε' • diagonal d₀ - An)) +
        diagonal fun i => (3 * e - ε) * dg i - ε' * d₀ i := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h] <;> ring
    rw [this]
    refine (hsu.add hn).add (posSemidef_diagonal_iff.mpr fun i => ?_)
    have := hd i; have := hdg i
    have : ε' * d₀ i ≤ ε' * (3 * dg i) := mul_le_mul_of_nonneg_left (by nlinarith) h0'
    simp only [e]; nlinarith
  have b4 : ((Asig + An) - (1 - 3 * e) • diagonal dg).PosSemidef := by
    have : (Asig + An) - (1 - 3 * e) • diagonal dg = ((Asig - (1 - ε) • diagonal dg) + An) +
        diagonal fun i => (3 * e - ε) * dg i := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h] <;> ring
    rw [this]
    refine (hsl.add hn0).add (posSemidef_diagonal_iff.mpr fun i => ?_)
    have := hdg i; simp only [e]; nlinarith
  have main := affinity_bound A₀ (Asig + An) B hB mu d₀ dg (3 * e) (by positivity) (by linarith) hd₀ hdg hmu h₀ hg
    b1 b2 b3 b4
  have : (9 / 16) * (n : ℝ) * (3 * e) ^ 2 = (81 / 16) * n * e ^ 2 := by ring
  linarith

/-- **`lem:nlaffinity`, combination.** From the block bounds `Φ₊ ≥ ¼ ∑₊ min{ζ(aᵢ),1} - (81/16) m₊ ε̄²` and
`Φ₋ ≥ ½ ζ(½) m₋`: `½(Φ₊ + Φ₋) ≥ c (∑₊ min{aᵢ²,1} + ∑₋ min{bⱼ²,1}) - (81/32)(m₊ + m₋) ε̄²` with
`c = ¼ min{c_ζ/2, ζ(½)}`, `c_ζ = 1/9`, for any reals `bⱼ` (the `x_k` on `𝒦₋`). -/
theorem nlaffinity {mp mm : ℕ} (Φp Φm e : ℝ) (a : Fin mp → ℝ) (b : Fin mm → ℝ)
    (hp : (1 / 4) * ∑ i, min (zeta (a i)) 1 - (81 / 16) * mp * e ^ 2 ≤ Φp)
    (hm : (1 / 2) * zeta (1 / 2) * mm ≤ Φm) :
    (1 / 4) * min (1 / 18) (zeta (1 / 2)) * (∑ i, min (a i ^ 2) 1 + ∑ j, min (b j ^ 2) 1) -
        (81 / 32) * (mp + mm) * e ^ 2 ≤ (1 / 2) * (Φp + Φm) := by
  set c := min (1 / 18 : ℝ) (zeta (1 / 2))
  have hc0 : 0 ≤ c := le_min (by norm_num) (zeta_nonneg _)
  have hc1 : c ≤ 1 / 18 := min_le_left _ _
  have hc2 : c ≤ zeta (1 / 2) := min_le_right _ _
  have sp : (1 / 9) * ∑ i, min (a i ^ 2) 1 ≤ ∑ i, min (zeta (a i)) 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => min_zeta_ge_sq (a i)
  have sp0 : 0 ≤ ∑ i, min (a i ^ 2) 1 := Finset.sum_nonneg fun i _ => le_min (sq_nonneg _) (by norm_num)
  have sm : ∑ j, min (b j ^ 2) 1 ≤ mm := by
    calc ∑ j, min (b j ^ 2) 1 ≤ ∑ _j : Fin mm, (1 : ℝ) := Finset.sum_le_sum fun j _ => min_le_right _ _
      _ = mm := by simp
  have sm0 : 0 ≤ ∑ j, min (b j ^ 2) 1 := Finset.sum_nonneg fun j _ => le_min (sq_nonneg _) (by norm_num)
  have t1 : c * ∑ i, min (a i ^ 2) 1 ≤ (1 / 18) * ∑ i, min (a i ^ 2) 1 := mul_le_mul_of_nonneg_right hc1 sp0
  have t2 : c * ∑ j, min (b j ^ 2) 1 ≤ zeta (1 / 2) * mm :=
    mul_le_mul hc2 sm sm0 (zeta_nonneg _)
  nlinarith

end GaussianLean
