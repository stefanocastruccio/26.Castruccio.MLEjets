import Mathlib
import MLEJets.GridTaper.CompanionConjJ0
import MLEJets.Bridge.ContPathAssBridge_52s
import GaussianLean.Fourier.ContPathCLTJ0_52s

/-!
# Companion `thm:clt` (continuous path), `J = 0`: the conjugate terms of Step 2

Companion paper, proof of `thm:clt`, Step 2, item 4, for one basis function: the weights are flat,
`u_t(k) = t₀/√#𝒦_N`, and `|p_{kℓ}|² ≤ K²(1+|k+ℓ|)^{-2M}` (Lemma `lem:loc`, `spec_loc_bounds_52s`). Both `k` and `ℓ`
lie in the half lattice, so `|k+ℓ| ≥ a k₁ ≥ 0` (first coordinates); summing over `ℓ` costs a constant, summing a
function of `k₁` over the box `[-X, X]^d` costs `(2X+1)^{d-1} = O(N^{d-1})`, while `#𝒦_N ≥ cN^d` (Lemma `lem:G`,
`gram_scaled_tendsto_52s`). Hence the conjugate term is `O(1/N)`. The grid lemmas `sum_box_first`,
`sum_abs_rpow_le`, `first_nonneg` (`GridTaper/CompanionConjJ0.lean`) are reused.

* `uW_const_one_52s`: `u_t(k) = t₀/√#𝒦` for constant regressors;
* **`step2_conj_J0_cont_52s`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Finset
open scoped Topology

namespace MLEJets.ContPathBridgeR52s

open GaussianLean GaussianLean.ContPathR52s Microergodic

/-- With constant regressors `a ≡ 1` the weights are flat, `u_t(k) = t₀/√#𝒦`. -/
lemma uW_const_one_52s {ι : Type*} {K : Finset ι} {a : ι → Fin 1 → ℝ} (ha : ∀ k, a k = fun _ => 1)
    (hK : 0 < K.card) (t : Fin 1 → ℝ) (k : ι) : uW K a t k = t 0 / Real.sqrt K.card := by
  have hn : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hG : gramOn K a = (K.card : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [gramOn, Matrix.sum_apply, Matrix.vecMulVec_apply, ha]
  have hGi : (gramOn K a)⁻¹ = (K.card : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hG, smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hn.ne', one_smul]
  have hD : gramDiag K a 0 = K.card := by simp [gramDiag, ha]
  unfold uW sqrtD
  rw [hGi, ha k]
  have hs : Real.sqrt (K.card : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply]
  simp
  field_simp
  rw [hD, mul_assoc, Real.mul_self_sqrt hn.le]

/-- Half-lattice frequencies have a nonnegative first coordinate. -/
lemma first_nonneg_52s {d' : ℕ} {m : Fin (d' + 1) → ℤ} (hm : GaussianLean.lexPos m) : 0 ≤ m 0 := by
  obtain ⟨i, hi, hj⟩ := hm
  rcases eq_or_ne i 0 with rfl | h0
  · exact hi.le
  · exact (hj 0 (Fin.pos_iff_ne_zero.2 h0)).ge

variable {d : ℕ}

/-- **Step 2, conjugate terms, `J = 0`, continuous path**:
`∑_{k,ℓ ∈ 𝒦_N} |u_t(k)||u_t(ℓ)||p_{kℓ}|² → 0`. -/
theorem step2_conj_J0_cont_52s {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ} {μ : Fin 1 → ℝ} {β : ℝ}
    {γ : Fin 1 → ℝ} {γR L K₀ : ℝ}
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR) (hd : 0 < d)
    (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀) (t : Fin 1 → ℝ) :
    Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N, ∑ l ∈ KN_52s d L K₀ N,
      |uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k| *
      |uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t l| *
      specPSq_52s (sgL_52s f χ (2 * π / L)) (pgL_52s f χ (2 * π / L)) k l) atTop (𝓝 0) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  set Mx : ℝ := ((d' + 1 : ℕ) : ℝ) + 1 with hMx_def
  have hMx0 : 0 ≤ Mx := by positivity
  have hMxd : ((d' + 1 : ℕ) : ℝ) < Mx := by linarith
  have hMx1 : 1 < Mx := by simp only [Mx]; push_cast; linarith [(Nat.cast_nonneg d' : (0 : ℝ) ≤ d')]
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  have hs : 0 ≤ 2 * β := by linarith [HD.beta_nonneg]
  obtain ⟨Kc, hKc0, hKc⟩ := spec_loc_bounds_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hs HD.f_meas
    hχ hcs hχ0 (latticePt (d' + 1) a) hMx0
  obtain ⟨Z1, hZ1⟩ := CompanionLoc.sum_abs_rpow_le hMx1 ha
  have hZ10 : 0 ≤ Z1 := (hZ1 ∅).trans_eq' (by simp)
  set Z := 2 * latticeConst (d' + 1) a Mx
  have hrowW := lattice_rowWeight_le_52s (d := d' + 1) ha hMxd
  have hv := specVar_pos_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hs HD.f_meas hχ hcs hχ0
    (latticePt (d' + 1) a)
  -- the regressor is `1`
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨c0, hc0, hB0⟩ := HD.B0_lower hA hAc hχ0
  have hB0ne : ∀ m, contB0_52s (b 0) χ a m ≠ 0 := fun m =>
    (lt_of_lt_of_le (mul_pos hc0 (rpow_pos_of_pos (by positivity) _)) (hB0 _)).ne'
  have hone := contReg_J0_52s hB0ne
  -- the cardinality grows like `N^d`
  have hγ00 : γ 0 + γ 0 < ((d' + 1 : ℕ) : ℝ) := by
    rw [HV.gamma_zero, add_zero]; exact_mod_cast Nat.succ_pos d'
  have hscal := gram_scaled_tendsto_52s HV he_even hχ hcs hχ0 hd hL hK 0 0 hγ00
  have hI := integral_profC_sq_pos_52s HV he_even hd 0 hγ00 (hne 0)
  set cK := (L / (2 * π)) ^ (d' + 1) *
    (∫ u in closedBall (0 : Freq (d' + 1)) 1, profC_52s e γ 0 u * profC_52s e γ 0 u) / 2
  have hcK : 0 < cK := by
    have hL2 : 0 < (L / (2 * π)) ^ (d' + 1) := by positivity
    exact div_pos (mul_pos hL2 hI) two_pos
  have hcard : ∀ N : ℕ, gramOn (KN_52s (d' + 1) L K₀ N) (contReg_52s b χ a) 0 0 =
      ((KN_52s (d' + 1) L K₀ N).card : ℝ) := fun N => by
    rw [gramOn_apply']; simp [hone]
  have hev := hscal.eventually (lt_mem_nhds (half_lt_self hcK))
  -- the bound
  set B : ℝ := t 0 ^ 2 * (Kc ^ 2 * Z * Z1 * (L / π + 3) ^ d' * (2 / cK))
  have hlim : Tendsto (fun N : ℕ => B * ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul B
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k _ => Finset.sum_nonneg
    fun l _ => mul_nonneg (by positivity)
      (div_nonneg (sq_nonneg _) (mul_pos (hv k) (hv l)).le)) ?_ hlim
  filter_upwards [hev] with N hN
  set K := KN_52s (d' + 1) L K₀ N
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [hcard N] at hN
  -- `n ≥ (cK/2)(N+1)^{d'+1}`
  have hRp : ((N : ℝ) + 1)⁻¹ ^ (((d' + 1 : ℕ) : ℝ) - (γ 0 + γ 0)) = (((N : ℝ) + 1) ^ (d' + 1))⁻¹ := by
    rw [HV.gamma_zero, add_zero, sub_zero, rpow_natCast, inv_pow]
  rw [hRp] at hN
  set n : ℝ := (K.card : ℝ)
  have hnlow : cK / 2 * ((N : ℝ) + 1) ^ (d' + 1) ≤ n := by
    have hp : 0 < ((N : ℝ) + 1) ^ (d' + 1) := by positivity
    have := hN.le
    rw [inv_mul_eq_div, le_div_iff₀ hp] at this
    linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hnlow
  have hKcard : 0 < K.card := Nat.cast_pos.1 hn
  simp only [uW_const_one_52s hone hKcard t]
  have eU : |t 0 / √n| * |t 0 / √n| = t 0 ^ 2 / n := by
    rw [abs_mul_abs_self, ← sq, div_pow, Real.sq_sqrt hn.le]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, eU]
  -- pointwise: `|p_{kℓ}|² ≤ K² (1+|k+ℓ|)^{-M} g(k₁)`
  set g : ℤ → ℝ := fun j => (1 + a * |(j : ℝ)|) ^ (-Mx)
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hp : ∀ k ∈ K, ∀ l ∈ K, specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l ≤
      Kc ^ 2 * ((1 + ‖latticePt (d' + 1) a k + latticePt (d' + 1) a l‖) ^ (-Mx) * g (k 0)) := by
    intro k hk l hl
    set x := (1 + ‖latticePt (d' + 1) a k + latticePt (d' + 1) a l‖) ^ (-Mx)
    have hx0 : 0 ≤ x := by positivity
    have hkm := (GaussianLean.mem_freqSet hL).1 hk
    have hlm := (GaussianLean.mem_freqSet hL).1 hl
    have hk0 := first_nonneg_52s hkm.1
    have hl0 := first_nonneg_52s hlm.1
    have hnorm : a * |((k 0 : ℤ) : ℝ)| ≤ ‖latticePt (d' + 1) a k + latticePt (d' + 1) a l‖ := by
      have h1 := abs_apply_le_norm (latticePt (d' + 1) a k + latticePt (d' + 1) a l) 0
      simp only [PiLp.add_apply, latticePt_apply] at h1
      have hk0' : (0 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk0
      have hl0' : (0 : ℝ) ≤ (l 0 : ℝ) := by exact_mod_cast hl0
      rw [abs_of_nonneg hk0']
      refine le_trans ?_ h1
      rw [← mul_add, abs_mul, abs_of_pos ha, abs_of_nonneg (by linarith)]
      nlinarith
    have hxg : x ≤ g (k 0) := rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hvp : 0 < specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l := mul_pos (hv k) (hv l)
    have hPi := (hKc k l).2
    unfold specPSq_52s
    rw [div_le_iff₀ hvp]
    have hsq : (Kc * x * √(specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l)) ^ 2 =
        Kc ^ 2 * x ^ 2 * (specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l) := by
      rw [mul_pow, mul_pow, sq_sqrt hvp.le]
    have h1 : ‖pgL_52s f χ a k l‖ ^ 2 ≤ Kc ^ 2 * x ^ 2 *
        (specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l) := by
      rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hPi 2
    have h2 : x ^ 2 ≤ x * g (k 0) := by rw [sq]; exact mul_le_mul_of_nonneg_left hxg hx0
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg Kc)
    nlinarith
  -- rows
  have hrow : ∀ k ∈ K, ∑ l ∈ K, specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l ≤ Kc ^ 2 * Z * g (k 0) := by
    intro k hk
    refine (Finset.sum_le_sum (hp k hk)).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hz : ∑ l ∈ K, (1 + ‖latticePt (d' + 1) a k + latticePt (d' + 1) a l‖) ^ (-Mx) ≤ Z := by
      refine le_trans ?_ (hrowW k K)
      exact Finset.sum_le_sum fun l _ => le_add_of_nonneg_left (by positivity)
    have := mul_le_mul_of_nonneg_right hz (hg0 (k 0))
    nlinarith [sq_nonneg Kc]
  -- columns
  set X := ⌈((N : ℝ) + 1) * L / (2 * π)⌉₊
  have hsub : K ⊆ GaussianLean.box (d' + 1) X := by
    intro m hm
    have hm' : m ∈ GaussianLean.freqSet (d' + 1) L K₀ ((N : ℝ) + 1) := hm
    unfold GaussianLean.freqSet at hm'
    exact (Finset.mem_filter.1 hm').1
  have hcol : ∑ k ∈ K, g (k 0) ≤ Z1 * ((2 * X + 1 : ℕ) : ℝ) ^ d' := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg0 _).trans ?_
    rw [CompanionLoc.sum_box_first]
    exact mul_le_mul_of_nonneg_right (hZ1 _) (by positivity)
  have hX : ((2 * X + 1 : ℕ) : ℝ) ≤ (L / π + 3) * ((N : ℝ) + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((N : ℝ) + 1) * L / (2 * π))).le
    push_cast
    have e : 2 * (((N : ℝ) + 1) * L / (2 * π) + 1) + 1 = (L / π) * ((N : ℝ) + 1) + 3 := by field_simp; ring
    have : 2 * (X : ℝ) + 1 ≤ (L / π) * ((N : ℝ) + 1) + 3 := by rw [← e]; linarith
    nlinarith
  have hZ0 : 0 ≤ Z := by
    have := hrowW 0 ∅; simp only [Finset.sum_empty] at this; simp only [Z]; linarith
  have htot : ∑ k ∈ K, ∑ l ∈ K, specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l ≤
      Kc ^ 2 * Z * (Z1 * ((L / π + 3) * ((N : ℝ) + 1)) ^ d') := by
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [← Finset.mul_sum]
    have h3 : ((2 * X + 1 : ℕ) : ℝ) ^ d' ≤ ((L / π + 3) * ((N : ℝ) + 1)) ^ d' :=
      pow_le_pow_left₀ (by positivity) hX d'
    have : 0 ≤ Kc ^ 2 * Z := by positivity
    calc Kc ^ 2 * Z * ∑ k ∈ K, g (k 0) ≤ Kc ^ 2 * Z * (Z1 * ((2 * X + 1 : ℕ) : ℝ) ^ d') :=
          mul_le_mul_of_nonneg_left hcol this
      _ ≤ _ := by gcongr
  have hpow : ((L / π + 3) * ((N : ℝ) + 1)) ^ d' = (L / π + 3) ^ d' * ((N : ℝ) + 1) ^ d' := mul_pow _ _ _
  calc t 0 ^ 2 / n * ∑ k ∈ K, ∑ l ∈ K, specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l
      ≤ t 0 ^ 2 / n * (Kc ^ 2 * Z * (Z1 * ((L / π + 3) * ((N : ℝ) + 1)) ^ d')) := by gcongr
    _ = t 0 ^ 2 * (Kc ^ 2 * Z * Z1 * (L / π + 3) ^ d') * (((N : ℝ) + 1) ^ d' / n) := by
        rw [hpow]; ring
    _ ≤ t 0 ^ 2 * (Kc ^ 2 * Z * Z1 * (L / π + 3) ^ d') * ((2 / cK) * ((N : ℝ) + 1)⁻¹) := by
        gcongr
        rw [div_le_iff₀ hn]
        calc ((N : ℝ) + 1) ^ d' = (2 / cK) * ((N : ℝ) + 1)⁻¹ * (cK / 2 * ((N : ℝ) + 1) ^ (d' + 1)) := by
              rw [pow_succ]; field_simp
          _ ≤ (2 / cK) * ((N : ℝ) + 1)⁻¹ * n := by gcongr
    _ = B * ((N : ℝ) + 1)⁻¹ := by simp only [B]; ring

end MLEJets.ContPathBridgeR52s
