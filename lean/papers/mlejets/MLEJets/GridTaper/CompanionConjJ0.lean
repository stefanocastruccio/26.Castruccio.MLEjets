import MLEJets.GridTaper.CompanionJ0
/-!
# Companion Theorem `thm:grid`(a), `J = 0`: the conjugate terms of Step 2
(companion paper: `proofs.tex`, proof of `thm:clt`, Step 2, item 4; `appendix.tex`, Section `app:grid`)

With one basis function `u_t(k) = t₀/√#𝒦_N` (`uW_J0`), so the conjugate term of Step 2 is
`t₀² #𝒦_N⁻¹ ∑_{k,ℓ ∈ 𝒦_N} |p_{kℓ}|²`. By the uniform `lem:loc` (`loc_bound`),
`|p_{kℓ}|² ≤ 2C²(1+|k+ℓ|)^{-2M} + 2C²h^{2M}`. Both `k` and `ℓ` lie in the half lattice, so the first coordinates
satisfy `(k+ℓ)₀ ≥ k₀ ≥ 0` and `∑_ℓ (1+|k+ℓ|)^{-2M} ≤ Z(1+ak₀)^{-M}`; summing a function of the first coordinate over
the box `[-X, X]^d` costs `(2X+1)^{d-1}` (`sum_box_first`), which is `o(#𝒦_N) = o(h^{-d})`.

* `sum_box_first`: `∑_{m ∈ [-X,X]^{d+1}} g(m₀) = (∑_{|j| ≤ X} g(j)) (2X+1)^d` (general);
* `sum_abs_rpow_le`: `∑_{j ∈ S} (1+a|j|)^{-M} ≤ Z` uniformly over finite `S ⊆ ℤ`, `M > 1` (general);
* `uW_J0`: `u_t(k) = t₀/√#𝒦_N`;
* **`step2_conj_J0`**: the conjugate term tends to 0.
-/

open MeasureTheory Filter GaussianLean
open scoped Real Topology

noncomputable section

namespace Microergodic.CompanionLoc

/-- Summing a function of the first coordinate over the box `[-X, X]^{d+1}`. -/
lemma sum_box_first (d X : ℕ) (g : ℤ → ℝ) :
    ∑ m ∈ GaussianLean.box (d + 1) X, g (m 0) =
      (∑ j ∈ Finset.Icc (-(X : ℤ)) X, g j) * ((2 * X + 1 : ℕ) : ℝ) ^ d := by
  classical
  set F : Fin (d + 1) → ℤ → ℝ := fun i j => if i = 0 then g j else 1
  have h := Finset.prod_univ_sum (t := fun _ : Fin (d + 1) => Finset.Icc (-(X : ℤ)) X) F
  have hL : ∀ x : Fin (d + 1) → ℤ, ∏ i, F i (x i) = g (x 0) := by
    intro x
    rw [Fin.prod_univ_succ]
    simp [F, Fin.succ_ne_zero]
  simp only [hL] at h
  rw [GaussianLean.box, ← h, Fin.prod_univ_succ]
  simp only [F, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [Int.card_Icc, show ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 by omega]

/-- One-dimensional lattice sums of `(1+a|j|)^{-M}`, `M > 1`, are bounded uniformly over finite sets. -/
lemma sum_abs_rpow_le {M : ℝ} (hM : 1 < M) {a : ℝ} (ha : 0 < a) :
    ∃ Z, ∀ S : Finset ℤ, ∑ j ∈ S, (1 + a * |(j : ℝ)|) ^ (-M) ≤ Z := by
  classical
  obtain ⟨Z, hZ⟩ := lattice_bracket_sum_le (d := 1) (by simpa using hM) ha
  refine ⟨Z, fun S => ?_⟩
  have e : ∀ j : ℤ, ‖latticePt 1 a (fun _ => j)‖ = a * |(j : ℝ)| := by
    intro j
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [latticePt_apply, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos ha]
  have := hZ (S.image fun j => fun _ : Fin 1 => j)
  rw [Finset.sum_image (fun x _ y _ hxy => by simpa using congrFun hxy 0)] at this
  simpa [e] using this

end Microergodic.CompanionLoc

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d : ℕ} {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- With one basis function the weights are flat: `u_t(k) = t₀/√#𝒦_N`. -/
lemma uW_J0 (N : ℕ) (hK : 0 < (D.K N).card) (t : Fin 1 → ℝ) (k : Fin d → ℤ) :
    uW (D.K N) (D.a N) t k = t 0 / Real.sqrt (D.K N).card := by
  have ha : ∀ q, D.a N q = fun _ => 1 := M.a_eq_one_J0 N
  have hn : (0 : ℝ) < (D.K N).card := by exact_mod_cast hK
  have hG : gramOn (D.K N) (D.a N) = ((D.K N).card : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [gramOn, Matrix.sum_apply, Matrix.vecMulVec_apply, ha]
  have hGi : (gramOn (D.K N) (D.a N))⁻¹ = ((D.K N).card : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hG, smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hn.ne', one_smul]
  have hD := M.gramDiag_zero N
  unfold uW sqrtD
  rw [hGi, ha k]
  have hs : Real.sqrt ((D.K N).card : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply]
  simp
  field_simp
  rw [hD, mul_assoc, Real.mul_self_sqrt hn.le]

omit M in
/-- Half-lattice frequencies have a nonnegative first coordinate. -/
lemma first_nonneg {d' : ℕ} {m : Fin (d' + 1) → ℤ} (hm : lexPos m) : 0 ≤ m 0 := by
  obtain ⟨i, hi, hj⟩ := hm
  rcases eq_or_ne i 0 with rfl | h0
  · exact hi.le
  · exact (hj 0 (Fin.pos_iff_ne_zero.2 h0)).ge

omit M in
/-- `𝒦_N` lies in the box `[-X_N, X_N]^d`, `X_N = ⌈cπ/h_N · L/(2π)⌉`. -/
lemma K_sub_box (N : ℕ) : D.K N ⊆ GaussianLean.box d ⌈D.c * π / D.h N * D.L / (2 * π)⌉₊ := by
  classical
  intro m hm
  unfold GridDesign.K freqSet at hm
  exact (Finset.mem_filter.1 hm).1

lemma pSq_nonneg' (N : ℕ) (k : Fin d → ℤ) (hk : k ∈ D.K N) (l : Fin d → ℤ) (hl : l ∈ D.K N) :
    0 ≤ pSq (D.S f N) (D.w N) k l := by
  unfold pSq
  have := M.positivity.var_pos N k hk
  have := M.positivity.var_pos N l hl
  positivity

/-- `2X_N + 1 ≤ (cL+3)/h_N` for `h_N ≤ 1`. -/
lemma two_X_le (N : ℕ) (hh1 : D.h N ≤ 1) :
    ((2 * ⌈D.c * π / D.h N * D.L / (2 * π)⌉₊ + 1 : ℕ) : ℝ) ≤ (D.c * D.L + 3) / D.h N := by
  have hh := M.design.h_pos N
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ D.c * π / D.h N * D.L / (2 * π))).le
  have e : D.c * π / D.h N * D.L / (2 * π) = D.c * D.L / (2 * D.h N) := by field_simp
  rw [e] at h1
  push_cast
  rw [le_div_iff₀ hh]
  have : (2 * (⌈D.c * π / D.h N * D.L / (2 * π)⌉₊ : ℝ) + 1) * D.h N ≤
      (2 * (D.c * D.L / (2 * D.h N) + 1) + 1) * D.h N := by gcongr; rwa [e]
  refine this.trans ?_
  have e2 : (2 * (D.c * D.L / (2 * D.h N) + 1) + 1) * D.h N = D.c * D.L + 3 * D.h N := by field_simp; ring
  rw [e2]; linarith

/-- **Step 2, conjugate terms, for `J = 0`**: `∑_{k,ℓ ∈ 𝒦_N} |u_t(k)||u_t(ℓ)||p_{kℓ}|² → 0`. -/
theorem step2_conj_J0 (t : Fin 1 → ℝ) : Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N,
    |uW (D.K N) (D.a N) t k| * |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := M.d_pos; omega⟩
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  set a := 2 * π / D.L with ha_def
  have ha : 0 < a := by positivity
  set Mx : ℝ := ((d' + 1 : ℕ) : ℝ) + 1 with hMx_def
  have hMx0 : 0 ≤ Mx := by positivity
  have hMxd : ((d' + 1 : ℕ) : ℝ) < Mx := by linarith
  have hMx1 : 1 < Mx := by simp only [Mx]; push_cast; linarith [(Nat.cast_nonneg d' : (0 : ℝ) ≤ d')]
  obtain ⟨C, hC, h0, hh0, hh01, H⟩ := M.loc_bound Mx hMx0
  obtain ⟨Z, hZ⟩ := shift_sum_le hMxd ha
  obtain ⟨Z1, hZ1⟩ := sum_abs_rpow_le hMx1 ha
  obtain ⟨c0, hc0, hev⟩ := M.diag_rate_zero
  have hd : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) / 2 := by positivity
  have hγ0 : γ 0 < ((d' + 1 : ℕ) : ℝ) / 2 := by rw [M.gamma_zero]; exact hd
  simp only [M.gamma_zero, mul_zero, zero_sub, hd, ↓reduceIte] at hev
  have hZ0 : 0 ≤ Z := (hZ 0 ∅).1.trans_eq' (by simp)
  have hZ10 : 0 ≤ Z1 := (hZ1 ∅).trans_eq' (by simp)
  set A1 := 2 * C ^ 2 * Z * Z1 * (D.c * D.L + 3) ^ d' / c0
  set A2 := 2 * C ^ 2 * (D.c * D.L + 1) ^ (d' + 1)
  have hlim : Tendsto (fun N => t 0 ^ 2 * (A1 * D.h N + A2 * D.h N ^ Mx)) atTop (𝓝 0) := by
    have h1 := M.design.h_tendsto
    have h2 : Tendsto (fun N => D.h N ^ Mx) atTop (𝓝 0) := by
      have := ((Real.continuous_rpow_const hMx0).tendsto 0).comp h1
      rwa [Function.comp_def, Real.zero_rpow (by linarith)] at this
    simpa using ((h1.const_mul A1).add (h2.const_mul A2)).const_mul (t 0 ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k _ => Finset.sum_nonneg
    fun l _ => mul_nonneg (by positivity) (pSq_nonneg' M N k ‹_› l ‹_›)) ?_ hlim
  filter_upwards [hev, M.h_eventually_le hh0] with N hN hN0
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN0.trans hh01
  rw [M.gramDiag_zero N] at hN
  have hn : (0 : ℝ) < (D.K N).card := lt_of_lt_of_le (by positivity) hN
  have hK : 0 < (D.K N).card := by exact_mod_cast hn
  simp only [M.uW_J0 N hK t]
  have eU : |t 0 / √((D.K N).card : ℝ)| * |t 0 / √((D.K N).card : ℝ)| = t 0 ^ 2 / (D.K N).card := by
    rw [abs_mul_abs_self, ← sq, div_pow, Real.sq_sqrt hn.le]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, eU]
  -- the pointwise bound
  set g : ℤ → ℝ := fun j => (1 + a * |(j : ℝ)|) ^ (-Mx)
  set hM2 := D.h N ^ Mx * D.h N ^ Mx
  have hp : ∀ k ∈ D.K N, ∀ l ∈ D.K N, pSq (D.S f N) (D.w N) k l ≤
      2 * C ^ 2 * ((1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx) * g (k 0)) + 2 * C ^ 2 * hM2 := by
    intro k hk l hl
    have r := sq_le_of_div_sqrt_le (M.positivity.var_pos N k hk) (M.positivity.var_pos N l hl)
      (norm_nonneg _) (H N hN0 k hk l hl).2
    set x := (1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx)
    have hx0 : 0 ≤ x := by positivity
    have hk0 := first_nonneg ((mem_freqSet hL).1 hk).1
    have hl0 := first_nonneg ((mem_freqSet hL).1 hl).1
    have hnorm : a * |((k 0 : ℤ) : ℝ)| ≤ ‖freqPt D.L k + freqPt D.L l‖ := by
      have h1 := abs_apply_le_norm (freqPt D.L k + freqPt D.L l) 0
      simp only [PiLp.add_apply, latticePt_apply] at h1
      have hk0' : (0 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk0
      have hl0' : (0 : ℝ) ≤ (l 0 : ℝ) := by exact_mod_cast hl0
      rw [abs_of_nonneg hk0']
      refine le_trans ?_ h1
      rw [← mul_add, abs_mul, abs_of_pos ha, abs_of_nonneg (by linarith)]
      nlinarith
    have hxg : x ≤ g (k 0) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hsq : x ^ 2 ≤ x * g (k 0) := by rw [sq]; exact mul_le_mul_of_nonneg_left hxg hx0
    have e : (D.h N ^ Mx) ^ 2 = hM2 := sq _
    refine r.trans ?_
    nlinarith [sq_nonneg (C * x - C * D.h N ^ Mx), mul_le_mul_of_nonneg_left hsq (sq_nonneg C)]
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hM20 : 0 ≤ hM2 := by positivity
  set n : ℝ := ((D.K N).card : ℝ)
  -- rows
  have hrow : ∀ k ∈ D.K N, ∑ l ∈ D.K N, pSq (D.S f N) (D.w N) k l ≤
      2 * C ^ 2 * Z * g (k 0) + n * (2 * C ^ 2 * hM2) := by
    intro k hk
    refine (Finset.sum_le_sum (hp k hk)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hz := (hZ k (D.K N)).2
    have : (∑ l ∈ D.K N, (1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx)) * g (k 0) ≤ Z * g (k 0) :=
      mul_le_mul_of_nonneg_right hz (hg0 _)
    nlinarith [sq_nonneg C]
  -- columns: a function of the first coordinate, summed over the box
  set X := ⌈D.c * π / D.h N * D.L / (2 * π)⌉₊
  have hcol : ∑ k ∈ D.K N, g (k 0) ≤ Z1 * ((2 * X + 1 : ℕ) : ℝ) ^ d' := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (K_sub_box N) fun _ _ _ => hg0 _).trans ?_
    rw [sum_box_first]
    exact mul_le_mul_of_nonneg_right (hZ1 _) (by positivity)
  have htot : ∑ k ∈ D.K N, ∑ l ∈ D.K N, pSq (D.S f N) (D.w N) k l ≤
      2 * C ^ 2 * Z * (Z1 * ((2 * X + 1 : ℕ) : ℝ) ^ d') + n * (n * (2 * C ^ 2 * hM2)) := by
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have : 0 ≤ 2 * C ^ 2 * Z := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcol this]
  have hX : ((2 * X + 1 : ℕ) : ℝ) ^ d' ≤ ((D.c * D.L + 3) / D.h N) ^ d' :=
    pow_le_pow_left₀ (by positivity) (M.two_X_le N hh1) d'
  have hnh : n * D.h N ^ Mx ≤ (D.c * D.L + 1) ^ (d' + 1) := M.card_K_mul_le hh1
  have hinv : 1 / n ≤ D.h N ^ (d' + 1) / c0 := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast] at hN
    rw [div_le_div_iff₀ hn hc0]
    have := mul_le_mul_of_nonneg_right hN (pow_nonneg hh.le (d' + 1))
    rw [mul_assoc, inv_mul_cancel₀ (pow_pos hh _).ne', mul_one] at this
    linarith
  have hY : ((2 * X + 1 : ℕ) : ℝ) ^ d' / n ≤ (D.c * D.L + 3) ^ d' * D.h N / c0 := by
    calc ((2 * X + 1 : ℕ) : ℝ) ^ d' / n = ((2 * X + 1 : ℕ) : ℝ) ^ d' * (1 / n) := by ring
      _ ≤ ((D.c * D.L + 3) / D.h N) ^ d' * (D.h N ^ (d' + 1) / c0) := by
          gcongr
      _ = (D.c * D.L + 3) ^ d' * D.h N / c0 := by
          rw [div_pow, pow_succ]; field_simp
  have hMpos : 0 ≤ D.h N ^ Mx := by positivity
  calc t 0 ^ 2 / n * ∑ k ∈ D.K N, ∑ l ∈ D.K N, pSq (D.S f N) (D.w N) k l
      ≤ t 0 ^ 2 / n * (2 * C ^ 2 * Z * (Z1 * ((2 * X + 1 : ℕ) : ℝ) ^ d') + n * (n * (2 * C ^ 2 * hM2))) := by
        gcongr
    _ = t 0 ^ 2 * (2 * C ^ 2 * Z * Z1 * (((2 * X + 1 : ℕ) : ℝ) ^ d' / n) +
          2 * C ^ 2 * (n * D.h N ^ Mx) * D.h N ^ Mx) := by
        simp only [hM2]; field_simp
    _ ≤ t 0 ^ 2 * (2 * C ^ 2 * Z * Z1 * ((D.c * D.L + 3) ^ d' * D.h N / c0) +
          2 * C ^ 2 * (D.c * D.L + 1) ^ (d' + 1) * D.h N ^ Mx) := by
        gcongr
    _ = t 0 ^ 2 * (A1 * D.h N + A2 * D.h N ^ Mx) := by
        simp only [A1, A2]; ring

end Microergodic.GridModelPaper
