import GaussianLean.Tapers.CubeExponentials

/-!
# Fourier tapers V: noise components of the test vectors (`lem:tv-noise`) (route 3)

The noise coefficients `a(g) = (a_j(g))_j` of Construction 2/4 are an abstract linear map `A` from functions to an
inner product space `H` (the paper's `ℓ²(T_n)`), assumed to satisfy `(W4)`: `‖A g‖² ≤ κ ‖g‖₂²` for `g ∈ L²`
supported in `K₁`. The test functions are `g_k = χ e^{-i⟨k,·⟩}`, `k ∈ Λ = (2π/L)ℤ^d`, with `χ` real, continuous,
`|χ| ≤ B`, supported in `K₁ ∩ Q_L`. `pn k` stands for `‖p_k‖ > 0`.

* `tv_noise_main`: `‖∑_k c_k σ a(g_k)/‖p_k‖‖² ≤ σ² κ L^d B² ∑|c_k|²/‖p_k‖²` (the proof of `lem:tv-noise`, through
  orthogonality on `Q_L`, `taper_laurent`);
* `tv_noise`: with `‖p_k‖² ≥ c f(k)` and `f(k) ≥ f_min`, `ε_W² = C σ² κ / f_min`, `C = L^d B²/c`
  (`max_k f(k)⁻¹ = 1/f_min`);
* `tv_noise_power_h`, `tv_noise_power_n`: the two cases `κ = C₁h^d`, `K' = M⁻¹h^{-d/(2β)}` and `κ = C₁/n`,
  `K' = M⁻¹n^{1/(2β)}` (`K' ≥ 1`) give `κ (1+K')^{2β} ≤ C₁ 2^{2β} M^{-2β}`, hence `ε_W² ≤ C σ² M^{-2β}` when
  `f ≥ c₀(1+|ω|)^{-2β}`, `|k| ≤ K'`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory

variable {d : ℕ}

/-- **`lem:tv-noise`, main bound.** -/
theorem tv_noise_main (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {K1 : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (EuclideanSpace ℝ (Fin d) → ℂ) →ₗ[ℂ] H) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW4 : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 → Function.support g ⊆ K1 →
      ‖A g‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK : Function.support χ ⊆ K1)
    (S : Finset (Fin d → ℤ)) (pn : (Fin d → ℤ) → ℝ) (σ : ℝ) (c : (Fin d → ℤ) → ℂ) :
    ‖∑ k ∈ S, c k • (((σ / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x))‖ ^ 2 ≤
      σ ^ 2 * κ * L ^ d * B ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 / pn k ^ 2 := by
  set c' : (Fin d → ℤ) → ℂ := fun k => c k / (pn k : ℂ)
  set G : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (χ x : ℂ) * ∑ k ∈ S, c' k * emi (lat L k) x
  have hsum : ∑ k ∈ S, c k • (((σ / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x)) =
      (σ : ℂ) • A G := by
    have hG : G = ∑ k ∈ S, c' k • (fun x => (χ x : ℂ) * emi (lat L k) x) := by
      funext x; simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hG, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, smul_smul, smul_smul]
    congr 1; simp only [c']; push_cast; ring
  rw [hsum, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- `G` is continuous with compact support
  have hGc : Continuous G := (Complex.continuous_ofReal.comp hc).mul
    (continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_emi _)))
  have hGs : Function.support G ⊆ Function.support χ := by
    intro x hx; by_contra h
    exact hx (by simp only [G, Function.notMem_support.1 h, Complex.ofReal_zero, zero_mul])
  have hGcs : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_cube a L) (fun x hx => by
      by_contra h; exact hx (hQ (hGs h)))
  have hW := hW4 G (hGc.memLp_of_hasCompactSupport hGcs) (hGs.trans hK)
  obtain ⟨-, -, h3⟩ := taper_laurent a hL hc hB hQ S c'
  have hGn : ∫ x, ‖G x‖ ^ 2 = ∫ x, χ x ^ 2 * ‖∑ n ∈ S, c' n * emi (lat L n) x‖ ^ 2 := by
    congr 1; ext x; simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hc' : ∑ n ∈ S, ‖c' n‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 / pn k ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [c', norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  calc σ ^ 2 * ‖A G‖ ^ 2 ≤ σ ^ 2 * (κ * ∫ x, ‖G x‖ ^ 2) := by gcongr
    _ ≤ σ ^ 2 * (κ * (B ^ 2 * (L ^ d * ∑ n ∈ S, ‖c' n‖ ^ 2))) := by
        rw [hGn]; gcongr
    _ = σ ^ 2 * κ * L ^ d * B ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 / pn k ^ 2 := by rw [hc']; ring

/-- **`lem:tv-noise`**: if `‖p_k‖² ≥ c f(k)` and `f(k) ≥ f_min > 0` on `S`, then
`‖∑_k c_k r_k^{-1/2} w_k‖² ≤ ε_W² |c|²` with `ε_W² = C σ² κ f_min⁻¹`, `C = L^d B² / c`. -/
theorem tv_noise (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {K1 : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (EuclideanSpace ℝ (Fin d) → ℂ) →ₗ[ℂ] H) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW4 : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 → Function.support g ⊆ K1 →
      ‖A g‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK : Function.support χ ⊆ K1)
    (S : Finset (Fin d → ℤ)) (pn : (Fin d → ℤ) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {cc fmin : ℝ} (hcc : 0 < cc) (hfmin : 0 < fmin) (hlow : ∀ k ∈ S, cc * f (lat L k) ≤ pn k ^ 2)
    (hfm : ∀ k ∈ S, fmin ≤ f (lat L k)) (σ : ℝ) (c : (Fin d → ℤ) → ℂ) :
    ‖∑ k ∈ S, c k • (((σ / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x))‖ ^ 2 ≤
      (L ^ d * B ^ 2 / cc) * σ ^ 2 * κ / fmin * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  refine (tv_noise_main a hL A hκ hW4 hc hB hQ hK S pn σ c).trans ?_
  have hterm : ∀ k ∈ S, ‖c k‖ ^ 2 / pn k ^ 2 ≤ ‖c k‖ ^ 2 / (cc * fmin) := by
    intro k hk
    have h1 : cc * fmin ≤ pn k ^ 2 := (mul_le_mul_of_nonneg_left (hfm k hk) hcc.le).trans (hlow k hk)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
  have hs := Finset.sum_le_sum hterm
  rw [← Finset.sum_div] at hs
  have hpre : 0 ≤ σ ^ 2 * κ * L ^ d * B ^ 2 := by
    have : 0 ≤ L ^ d := by positivity
    positivity
  calc σ ^ 2 * κ * L ^ d * B ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 / pn k ^ 2
      ≤ σ ^ 2 * κ * L ^ d * B ^ 2 * ((∑ k ∈ S, ‖c k‖ ^ 2) / (cc * fmin)) :=
        mul_le_mul_of_nonneg_left hs hpre
    _ = _ := by field_simp

/-- Arithmetic of `lem:tv-noise`: for `K' = M⁻¹ X^{1/(2β)} ≥ 1`, `(1+K')^{2β} ≤ 2^{2β} M^{-2β} X`. -/
lemma one_add_K_rpow_le {β M X : ℝ} (hβ : 0 < β) (hM : 0 < M) (hX : 0 < X)
    (hK : 1 ≤ M⁻¹ * X ^ (1 / (2 * β))) :
    (1 + M⁻¹ * X ^ (1 / (2 * β))) ^ (2 * β) ≤ 2 ^ (2 * β) * M ^ (-(2 * β)) * X := by
  set K := M⁻¹ * X ^ (1 / (2 * β))
  have h1 : (1 + K) ^ (2 * β) ≤ (2 * K) ^ (2 * β) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h2 : (2 * K) ^ (2 * β) = 2 ^ (2 * β) * M ^ (-(2 * β)) * X := by
    simp only [K]
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, ← Real.rpow_mul hX.le]
    have : 1 / (2 * β) * (2 * β) = 1 := by field_simp
    rw [this, Real.rpow_one]; ring
  linarith

/-- **`lem:tv-noise`, case `κ = C₁h^d`, `K' = M⁻¹h^{-d/(2β)}`**: `κ (1+K')^{2β} ≤ C₁ 2^{2β} M^{-2β}`. -/
theorem tv_noise_power_h {β M h C1 dd : ℝ} (hβ : 0 < β) (hM : 0 < M) (hh : 0 < h) (hC1 : 0 ≤ C1)
    (hK : 1 ≤ M⁻¹ * (h ^ (-dd)) ^ (1 / (2 * β))) :
    C1 * h ^ dd * (1 + M⁻¹ * (h ^ (-dd)) ^ (1 / (2 * β))) ^ (2 * β) ≤ C1 * 2 ^ (2 * β) * M ^ (-(2 * β)) := by
  have hX : 0 < h ^ (-dd) := Real.rpow_pos_of_pos hh _
  have h1 := one_add_K_rpow_le hβ hM hX hK
  have hhd : h ^ dd * h ^ (-dd) = 1 := by rw [← Real.rpow_add hh]; simp
  calc C1 * h ^ dd * (1 + M⁻¹ * (h ^ (-dd)) ^ (1 / (2 * β))) ^ (2 * β)
      ≤ C1 * h ^ dd * (2 ^ (2 * β) * M ^ (-(2 * β)) * h ^ (-dd)) := by
        gcongr
    _ = C1 * 2 ^ (2 * β) * M ^ (-(2 * β)) * (h ^ dd * h ^ (-dd)) := by ring
    _ = _ := by rw [hhd, mul_one]

/-- **`lem:tv-noise`, case `κ = C₁/n`, `K' = M⁻¹n^{1/(2β)}`**: `κ (1+K')^{2β} ≤ C₁ 2^{2β} M^{-2β}`. -/
theorem tv_noise_power_n {β M n C1 : ℝ} (hβ : 0 < β) (hM : 0 < M) (hn : 0 < n) (hC1 : 0 ≤ C1)
    (hK : 1 ≤ M⁻¹ * n ^ (1 / (2 * β))) :
    C1 / n * (1 + M⁻¹ * n ^ (1 / (2 * β))) ^ (2 * β) ≤ C1 * 2 ^ (2 * β) * M ^ (-(2 * β)) := by
  have h1 := one_add_K_rpow_le hβ hM hn hK
  calc C1 / n * (1 + M⁻¹ * n ^ (1 / (2 * β))) ^ (2 * β)
      ≤ C1 / n * (2 ^ (2 * β) * M ^ (-(2 * β)) * n) := by gcongr
    _ = _ := by field_simp

/-- The lower bound `f ≥ c₀(1+|ω|)^{-2β}` on `|k| ≤ K'` gives `f(k)⁻¹ ≤ c₀⁻¹ (1+K')^{2β}`. -/
lemma inv_f_le {V : Type*} [NormedAddCommGroup V] {f : V → ℝ} {c0 β K' : ℝ} (hc0 : 0 < c0) (hβ : 0 ≤ β)
    (hf : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) (k : V) (hk : ‖k‖ ≤ K') :
    (f k)⁻¹ ≤ c0⁻¹ * (1 + K') ^ (2 * β) := by
  have hp : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
  have hpos : 0 < c0 * (1 + ‖k‖) ^ (-(2 * β)) := by positivity
  have h1 := hf k
  calc (f k)⁻¹ ≤ (c0 * (1 + ‖k‖) ^ (-(2 * β)))⁻¹ := inv_anti₀ hpos h1
    _ = c0⁻¹ * (1 + ‖k‖) ^ (2 * β) := by rw [mul_inv, Real.rpow_neg hp.le, inv_inv]
    _ ≤ c0⁻¹ * (1 + K') ^ (2 * β) := by
        gcongr

end GaussianLean.Taper
