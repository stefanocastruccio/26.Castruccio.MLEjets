import MLEJets.Bridge.P1NuisRemPt51o

/-!
# The chaos part of the pointwise nuisance remainder: a Hilbert–Schmidt bound

In whitened `L²` coordinates `Nₙ(v,ξ) = 1 − (1 + E(v,ξ))⁻¹`, so with `E_a = E(u,η)`, `E_b = E(0,η)`,
`E_c = E(u,η₀)` (`E(0,η₀) = 0`) the matrix of the remainder chaos is
`D' = −(1+E_a)⁻¹ + (1+E_b)⁻¹ + (1+E_c)⁻¹ − 1`. The resolvent identities give
`D' = −(1+E_c)⁻¹E_c(E_a − E_c)(1+E_a)⁻¹ + (E_a − E_c − E_b)(1+E_a)⁻¹ − E_b(1+E_a)⁻¹(E_a − E_b)(1+E_b)⁻¹`, hence
(with the spectra of `1 + E` at least `c > 0`)
`‖D'‖²_HS ≤ 4c⁻⁴‖E_c‖²‖E_a − E_c‖²_HS + 4c⁻²‖E_a − E_c − E_b‖²_HS + 2c⁻⁴‖E_a − E_b‖²‖E_b‖²_HS`:
small when the `u`-increments `E_c`, `E_a − E_b` are small in operator norm ((F2)-type), the nuisance increments
`E_a − E_c`, `E_b` are bounded in Hilbert–Schmidt norm (Step 1 transfer) and the mixed increment `E_a − E_c − E_b`
is small in Hilbert–Schmidt norm.

* `nuisDm'_eq`, **`hs2_nuisDm'_le`** (general matrices).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Matrix
open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

/-- **The resolvent decomposition of the remainder chaos matrix.** -/
lemma nuisDm'_eq {Ea Eb Ec : Matrix (Fin k) (Fin k) ℝ} (ha : IsUnit (1 + Ea).det) (hb : IsUnit (1 + Eb).det)
    (hc : IsUnit (1 + Ec).det) :
    -(1 + Ea)⁻¹ + (1 + Eb)⁻¹ + (1 + Ec)⁻¹ - 1 =
      -((1 + Ec)⁻¹ * Ec * (Ea - Ec) * (1 + Ea)⁻¹) + (Ea - Ec - Eb) * (1 + Ea)⁻¹ -
        Eb * (1 + Ea)⁻¹ * (Ea - Eb) * (1 + Eb)⁻¹ := by
  set A := (1 + Ea)⁻¹ with hA
  set B := (1 + Eb)⁻¹ with hB
  set C := (1 + Ec)⁻¹ with hC
  have hA1 : (1 + Ea) * A = 1 := mul_nonsing_inv _ ha
  have hA2 : A * (1 + Ea) = 1 := nonsing_inv_mul _ ha
  have hB1 : (1 + Eb) * B = 1 := mul_nonsing_inv _ hb
  have hB2 : B * (1 + Eb) = 1 := nonsing_inv_mul _ hb
  have hC2 : C * (1 + Ec) = 1 := nonsing_inv_mul _ hc
  -- `C − A = C(Ea − Ec)A`
  have e1 : C * (Ea - Ec) * A = C - A := by
    have : Ea - Ec = (1 + Ea) - (1 + Ec) := by abel
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc C (1 + Ea) A, hA1, Matrix.mul_one, hC2,
      Matrix.one_mul]
  -- `C − 1 = −C Ec`
  have e2 : C * Ec = 1 - C := by
    have h := hC2; rw [Matrix.mul_add, Matrix.mul_one] at h; rw [← h]; abel
  -- `B Eb = Eb B = 1 − B`
  have e3 : Eb * B = 1 - B := by
    have h := hB1; rw [Matrix.add_mul, Matrix.one_mul] at h; rw [← h]; abel
  have e3' : B * Eb = 1 - B := by
    have h := hB2; rw [Matrix.mul_add, Matrix.mul_one] at h; rw [← h]; abel
  -- `A − B = −A(Ea − Eb)B`
  have e4 : A * (Ea - Eb) * B = B - A := by
    have : Ea - Eb = (1 + Ea) - (1 + Eb) := by abel
    rw [this, Matrix.mul_sub, Matrix.sub_mul, hA2, Matrix.one_mul, Matrix.mul_assoc A (1 + Eb) B, hB1,
      Matrix.mul_one]
  have l1 : C * Ec * (Ea - Ec) * A = (Ea - Ec) * A - C * (Ea - Ec) * A := by
    rw [e2, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
  have l2 : Eb * A * (Ea - Eb) * B = Eb * (B - A) := by
    rw [← e4]; simp only [Matrix.mul_assoc]
  rw [l1, l2, e1, Matrix.mul_sub, e3]
  have : (Ea - Ec - Eb) * A = (Ea - Ec) * A - Eb * A := by rw [Matrix.sub_mul]
  rw [this]
  abel

/-- **The Hilbert–Schmidt bound of the remainder chaos matrix.** -/
theorem hs2_nuisDm'_le {Ea Eb Ec : Matrix (Fin k) (Fin k) ℝ} (ha : Ea.IsHermitian) (hb : Eb.IsHermitian)
    (hc : Ec.IsHermitian) {c : ℝ} (hc0 : 0 < c) (hsa : ∀ i, c ≤ 1 + ha.eigenvalues i)
    (hsb : ∀ i, c ≤ 1 + hb.eigenvalues i) (hsc : ∀ i, c ≤ 1 + hc.eigenvalues i) :
    hs2 (-(1 + Ea)⁻¹ + (1 + Eb)⁻¹ + (1 + Ec)⁻¹ - 1) ≤
      4 * (c⁻¹ ^ 4 * ‖Ec‖ ^ 2 * hs2 (Ea - Ec)) + 4 * (c⁻¹ ^ 2 * hs2 (Ea - Ec - Eb)) +
        2 * (c⁻¹ ^ 4 * ‖Ea - Eb‖ ^ 2 * hs2 Eb) := by
  rw [nuisDm'_eq (isUnit_det_one_add ha hc0 hsa) (isUnit_det_one_add hb hc0 hsb) (isUnit_det_one_add hc hc0 hsc)]
  have nA := norm_inv_one_add_le ha hc0 hsa
  have nB := norm_inv_one_add_le hb hc0 hsb
  have nC := norm_inv_one_add_le hc hc0 hsc
  have hci : 0 ≤ c⁻¹ := by positivity
  set A := (1 + Ea)⁻¹
  set B := (1 + Eb)⁻¹
  set C := (1 + Ec)⁻¹
  have hAs : ‖A‖ ^ 2 ≤ c⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nA 2
  have hBs : ‖B‖ ^ 2 ≤ c⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nB 2
  have hCs : ‖C‖ ^ 2 ≤ c⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nC 2
  have hF0 := hs2_nonneg (Ea - Ec)
  have hEb0 := hs2_nonneg Eb
  have t1 : hs2 (C * Ec * (Ea - Ec) * A) ≤ c⁻¹ ^ 4 * ‖Ec‖ ^ 2 * hs2 (Ea - Ec) := by
    have a1 : hs2 (C * Ec * (Ea - Ec) * A) ≤ hs2 (C * Ec * (Ea - Ec)) * ‖A‖ ^ 2 := hs2_mul_right _ _
    have a2 : hs2 (C * Ec * (Ea - Ec)) ≤ ‖C * Ec‖ ^ 2 * hs2 (Ea - Ec) := hs2_mul_left _ _
    have a3 : ‖C * Ec‖ ≤ c⁻¹ * ‖Ec‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right nC (norm_nonneg _))
    have a4 : ‖C * Ec‖ ^ 2 ≤ (c⁻¹ * ‖Ec‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a3 2
    have a5 : hs2 (C * Ec * (Ea - Ec)) ≤ (c⁻¹ * ‖Ec‖) ^ 2 * hs2 (Ea - Ec) :=
      a2.trans (mul_le_mul_of_nonneg_right a4 hF0)
    have a6 : hs2 (C * Ec * (Ea - Ec)) * ‖A‖ ^ 2 ≤ ((c⁻¹ * ‖Ec‖) ^ 2 * hs2 (Ea - Ec)) * c⁻¹ ^ 2 :=
      mul_le_mul a5 hAs (sq_nonneg _) (by positivity)
    calc _ ≤ _ := a1.trans a6
      _ = c⁻¹ ^ 4 * ‖Ec‖ ^ 2 * hs2 (Ea - Ec) := by ring
  have t2 : hs2 ((Ea - Ec - Eb) * A) ≤ c⁻¹ ^ 2 * hs2 (Ea - Ec - Eb) := by
    have := (hs2_mul_right (Ea - Ec - Eb) A).trans (mul_le_mul_of_nonneg_left hAs (hs2_nonneg _))
    linarith [mul_comm (hs2 (Ea - Ec - Eb)) (c⁻¹ ^ 2)]
  have t3 : hs2 (Eb * A * (Ea - Eb) * B) ≤ c⁻¹ ^ 4 * ‖Ea - Eb‖ ^ 2 * hs2 Eb := by
    have b1 : hs2 (Eb * A * (Ea - Eb) * B) ≤ hs2 (Eb * A * (Ea - Eb)) * ‖B‖ ^ 2 := hs2_mul_right _ _
    have b2 : hs2 (Eb * A * (Ea - Eb)) ≤ hs2 (Eb * A) * ‖Ea - Eb‖ ^ 2 := hs2_mul_right _ _
    have b3 : hs2 (Eb * A) ≤ hs2 Eb * c⁻¹ ^ 2 :=
      (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_left hAs hEb0)
    have b4 : hs2 (Eb * A * (Ea - Eb)) ≤ hs2 Eb * c⁻¹ ^ 2 * ‖Ea - Eb‖ ^ 2 :=
      b2.trans (mul_le_mul_of_nonneg_right b3 (sq_nonneg _))
    have b5 : hs2 (Eb * A * (Ea - Eb)) * ‖B‖ ^ 2 ≤ (hs2 Eb * c⁻¹ ^ 2 * ‖Ea - Eb‖ ^ 2) * c⁻¹ ^ 2 :=
      mul_le_mul b4 hBs (sq_nonneg _) (by positivity)
    calc _ ≤ _ := b1.trans b5
      _ = c⁻¹ ^ 4 * ‖Ea - Eb‖ ^ 2 * hs2 Eb := by ring
  have h1 := hs2_sub_le (-(C * Ec * (Ea - Ec) * A) + (Ea - Ec - Eb) * A) (Eb * A * (Ea - Eb) * B)
  have h2 := hs2_add_le (-(C * Ec * (Ea - Ec) * A)) ((Ea - Ec - Eb) * A)
  rw [hs2_neg] at h2
  linarith
