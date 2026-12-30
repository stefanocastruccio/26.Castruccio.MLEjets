import MLEJets.Bridge.P1CorVerifyPeriodicRiemann

/-!
# `cor:verify`(b), periodic designs, part 54: oscillation of the `Ĩ^per` integrand

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* ("the termwise bounds on `f(ω_q)/f(k_q)` give
`(1−ε)G'_h(k) ≤ G'_h(ω) ≤ (1+ε)G'_h(k)`", oscillation of `s`). General matrix analysis (namespace
`MLEJets.Periodic.Lower`): if `G₀ ≤ (1+η)G₁` as forms and `|y^*(M₁−M₀)y| ≤ εy^*G₀y`, then
`tr(G₁⁻¹M₁G₁⁻¹M₁) ≤ (1+η)²(√tr(G₀⁻¹M₀G₀⁻¹M₀) + ε√p)²`.

* `re_star_dot_self_nonneg`, `herm_quad_real`;
* **`inv_quad_le`**: `A` Hermitian, `A ⪰ cI` (`c > 0`) ⇒ `A` invertible and `A⁻¹ ⪯ c⁻¹I`, `A⁻¹ ⪰ 0`;
* **`re_trace_sq_le_of_form`**: `|y^*Ey| ≤ ε|y|²` ⇒ `Re tr E² ≤ pε²`;
* **`sqrt_trace_sq_add_le`**: `√Re tr(X+Y)² ≤ √Re tr X² + √Re tr Y²` (Hermitian, Frobenius triangle);
* `posSemidef_of_quad`; **`trI_osc_le`**: the oscillation bound above.

General: `sq_sqrt_add_le`, **`integral_biUnion_le_cell_sum`** (`∫_{⋃Q_m}F ≤ νΣΦ_m` when `F ≤ Φ_m` on `Q_m`).

Pattern-level: `trace_conj_unitary`, `trI_eq_Gp`, **`trI_le_of_slow`** (`trI_h(ω) ≤ (1+η)²(√trI_h(k) + ε√p)²`),
`trI_nonneg_of_whiten`, **`integral_trI_cells_le`** (`∫_{⋃Q_m}trI_h ≤ ν(1+η)²Σ_m((1+δ)trI_h(k_m) + (1+δ⁻¹)ε²p)`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.Lower

open Matrix
open scoped MatrixOrder ComplexOrder

variable {p : ℕ}

lemma re_star_dot_self_nonneg (v : Fin p → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [MLEJets.Periodic.re_star_dot_self]; positivity

/-- **Scalar inverse bound**: `A` Hermitian with `c|y|² ≤ Re(y^*Ay)` (`c > 0`) is invertible, and
`0 ≤ Re(y^*A⁻¹y) ≤ c⁻¹|y|²`. -/
theorem inv_quad_le {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ y : Fin p → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (A *ᵥ y)).re) :
    IsUnit A.det ∧ ∀ y : Fin p → ℂ,
      0 ≤ (star y ⬝ᵥ (A⁻¹ *ᵥ y)).re ∧ (star y ⬝ᵥ (A⁻¹ *ᵥ y)).re ≤ c⁻¹ * (star y ⬝ᵥ y).re := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hlow v
    rw [hAv, dotProduct_zero, Complex.zero_re] at h1
    have h2 : (star v ⬝ᵥ v).re ≤ 0 := by nlinarith
    have h3 : (star v ⬝ᵥ v).re = 0 := le_antisymm h2 (re_star_dot_self_nonneg v)
    rw [MLEJets.Periodic.re_star_dot_self] at h3
    apply hv
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h3 j (Finset.mem_univ j)
    simpa using this
  refine ⟨hdet, fun y => ?_⟩
  set z := A⁻¹ *ᵥ y
  have hAz : A *ᵥ z = y := by simp only [z, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have hyz : (star y ⬝ᵥ z).re = (star z ⬝ᵥ (A *ᵥ z)).re := by
    rw [← hAz, star_mulVec, hA.eq, ← dotProduct_mulVec]
  have hlz := hlow z
  have hz0 := re_star_dot_self_nonneg z
  refine ⟨by rw [hyz]; nlinarith, ?_⟩
  -- `0 ≤ |y - cz|²`
  have hsq := re_star_dot_self_nonneg (y - c • z)
  have e : (star (y - c • z) ⬝ᵥ (y - c • z)).re =
      (star y ⬝ᵥ y).re - 2 * c * (star y ⬝ᵥ z).re + c ^ 2 * (star z ⬝ᵥ z).re := by
    have hzy : (star z ⬝ᵥ y).re = (star y ⬝ᵥ z).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      Complex.sub_re, Complex.smul_re, smul_eq_mul, smul_sub, star_trivial]
    rw [hzy]
    ring
  rw [hyz] at e ⊢
  have : c * (star z ⬝ᵥ (A *ᵥ z)).re ≤ (star y ⬝ᵥ y).re := by nlinarith
  rw [le_inv_mul_iff₀ hc]
  linarith

lemma herm_quad_im_eq_zero {N : Matrix (Fin p) (Fin p) ℂ} (hN : N.IsHermitian) (x : Fin p → ℂ) :
    (star x ⬝ᵥ (N *ᵥ x)).im = 0 := by
  have := hN.star_dotProduct_mulVec_comm x x
  rw [Complex.star_def] at this
  exact Complex.conj_eq_iff_im.1 this

/-- **`Re tr E² ≤ pε²`** for Hermitian `E` with `|Re(y^*Ey)| ≤ ε|y|²`. -/
theorem re_trace_sq_le_of_form {E : Matrix (Fin p) (Fin p) ℂ} (hE : E.IsHermitian) {ε : ℝ}
    (hb : ∀ y : Fin p → ℂ, |(star y ⬝ᵥ (E *ᵥ y)).re| ≤ ε * (star y ⬝ᵥ y).re) :
    (E * E).trace.re ≤ p * ε ^ 2 := by
  have hS : ∀ x : Fin p → ℂ, ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ε * (star x ⬝ᵥ x).re := fun x => by
    rw [← Complex.abs_re_eq_norm.2 (herm_quad_im_eq_zero hE x)]; exact hb x
  rw [MLEJets.Periodic.herm_trace_sq_eq hE, Complex.re_sum]
  simp only [Complex.ofReal_re]
  calc ∑ i, hE.eigenvalues i ^ 2 ≤ ∑ _i : Fin p, ε ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (MLEJets.Periodic.herm_eig_abs_le hE hS i) 2
    _ = p * ε ^ 2 := by simp

/-- `Re tr X² = Σ_{i,j}|X_{ij}|²` for Hermitian `X`. -/
lemma re_trace_sq_eq_sum {X : Matrix (Fin p) (Fin p) ℂ} (hX : X.IsHermitian) :
    (X * X).trace.re = ∑ x : Fin p × Fin p, ‖X x.1 x.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : X j i = star (X i j) := by
    have := congrFun (congrFun hX j) i
    rw [conjTranspose_apply] at this
    exact this.symm
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **Frobenius triangle inequality**: `√Re tr(X+Y)² ≤ √Re tr X² + √Re tr Y²` for Hermitian `X`, `Y`. -/
theorem sqrt_trace_sq_add_le {X Y : Matrix (Fin p) (Fin p) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    √((X + Y) * (X + Y)).trace.re ≤ √(X * X).trace.re + √(Y * Y).trace.re := by
  rw [re_trace_sq_eq_sum (hX.add hY), re_trace_sq_eq_sum hX, re_trace_sq_eq_sum hY]
  set a : Fin p × Fin p → ℝ := fun x => ‖X x.1 x.2‖
  set b : Fin p × Fin p → ℝ := fun x => ‖Y x.1 x.2‖
  have hA : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ x, b x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ x, a x * b x ≤ √(∑ x, a x ^ 2) * √(∑ x, b x ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ x : Fin p × Fin p, ‖(X + Y) x.1 x.2‖ ^ 2 ≤ ∑ x, (a x + b x) ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (by
          simp only [Matrix.add_apply, a, b]; exact norm_add_le _ _) 2
    _ = ∑ x, a x ^ 2 + 2 * ∑ x, a x * b x + ∑ x, b x ^ 2 := by
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
    _ ≤ ∑ x, a x ^ 2 + 2 * (√(∑ x, a x ^ 2) * √(∑ x, b x ^ 2)) + ∑ x, b x ^ 2 := by linarith
    _ = (√(∑ x, a x ^ 2) + √(∑ x, b x ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring

lemma posSemidef_of_quad {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian)
    (h : ∀ y : Fin p → ℂ, 0 ≤ (star y ⬝ᵥ (A *ᵥ y)).re) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [Complex.nonneg_iff]
  exact ⟨h x, (herm_quad_im_eq_zero hA x).symm⟩

/-- **Oscillation of the `Ĩ^per` integrand**: for `S^*G₀S = 1`, `G₀ ≤ (1+η)G₁` as forms and
`|Re y^*(M₁−M₀)y| ≤ ε·Re y^*G₀y` (`M₀`, `M₁` Hermitian, `ε ≥ 0`),
`Re tr(G₁⁻¹M₁G₁⁻¹M₁) ≤ (1+η)²(√Re tr(G₀⁻¹M₀G₀⁻¹M₀) + ε√p)²`. With `G = G'_h[f]`, `M = G'_h[g]` at `ω` and at the
block frequency `k` (`quad_Gp_slow_fam`, `abs_quad_Gp_sub_le`) this bounds `trI_h(ω)` by `trI_h(k)` on a lattice cell;
exchanging the roles gives the reverse bound. -/
theorem trI_osc_le {G0 G1 M0 M1 S : Matrix (Fin p) (Fin p) ℂ} (hG1 : G1.IsHermitian) (hM0 : M0.IsHermitian)
    (hM1 : M1.IsHermitian) (hS : Sᴴ * G0 * S = 1) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hG : ∀ y : Fin p → ℂ, (star y ⬝ᵥ (G0 *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (G1 *ᵥ y)).re)
    (hM : ∀ y : Fin p → ℂ, |(star y ⬝ᵥ ((M1 - M0) *ᵥ y)).re| ≤ ε * (star y ⬝ᵥ (G0 *ᵥ y)).re) :
    (G1⁻¹ * M1 * G1⁻¹ * M1).trace.re ≤
      (1 + η) ^ 2 * (√(G0⁻¹ * M0 * G0⁻¹ * M0).trace.re + ε * √p) ^ 2 := by
  have h1η : 0 < 1 + η := by linarith
  set A := Sᴴ * G1 * S with hAdef
  have hAH : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S hG1
  have hz : ∀ z : Fin p → ℂ, (star z ⬝ᵥ z).re = (star (S *ᵥ z) ⬝ᵥ (G0 *ᵥ (S *ᵥ z))).re := fun z => by
    rw [← MLEJets.Periodic.quad_conjTranspose, hS, one_mulVec]
  have hlow : ∀ z : Fin p → ℂ, (1 + η)⁻¹ * (star z ⬝ᵥ z).re ≤ (star z ⬝ᵥ (A *ᵥ z)).re := fun z => by
    rw [hAdef, MLEJets.Periodic.quad_conjTranspose, hz, inv_mul_le_iff₀ h1η]
    exact hG _
  obtain ⟨hAdet, hAinv⟩ := inv_quad_le hAH (inv_pos.2 h1η) hlow
  simp only [inv_inv] at hAinv
  -- `S` is invertible and `G₁⁻¹ = S A⁻¹ S^*`
  have hS' : S * (Sᴴ * G0) = 1 := mul_eq_one_comm.1 hS
  have hSS : S * (S⁻¹) = 1 := by
    have : S⁻¹ = Sᴴ * G0 := Matrix.inv_eq_right_inv hS'
    rw [this]; exact hS'
  have hG1inv : G1⁻¹ = S * A⁻¹ * Sᴴ := by
    refine (Matrix.inv_eq_left_inv ?_)
    calc S * A⁻¹ * Sᴴ * G1 = S * A⁻¹ * (Sᴴ * G1 * S) * S⁻¹ := by
          simp only [Matrix.mul_assoc, hSS, Matrix.mul_one]
      _ = S * S⁻¹ := by rw [← hAdef, Matrix.mul_assoc S, Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
      _ = 1 := hSS
  set X1 := Sᴴ * M1 * S
  set X0 := Sᴴ * M0 * S
  set Er := Sᴴ * (M1 - M0) * S
  have hX1 : X1 = X0 + Er := by simp only [X1, X0, Er]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have htr1 : (G1⁻¹ * M1 * G1⁻¹ * M1).trace = (X1 * A⁻¹ * X1 * A⁻¹).trace := by
    rw [hG1inv]
    calc (S * A⁻¹ * Sᴴ * M1 * (S * A⁻¹ * Sᴴ) * M1).trace
        = (S * (A⁻¹ * Sᴴ * M1 * S * A⁻¹ * Sᴴ * M1)).trace := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * Sᴴ * M1 * S * A⁻¹ * Sᴴ * M1 * S).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (A⁻¹ * (X1 * A⁻¹ * X1)).trace := by simp only [X1, Matrix.mul_assoc]
      _ = (X1 * A⁻¹ * X1 * A⁻¹).trace := by
          rw [Matrix.trace_mul_comm]
  -- `A⁻¹ ⪰ 0`, `(1+η)I − A⁻¹ ⪰ 0`
  have hAiH : (A⁻¹).IsHermitian := by
    unfold IsHermitian; rw [Matrix.conjTranspose_nonsing_inv, hAH.eq]
  have hAi0 : (A⁻¹).PosSemidef := posSemidef_of_quad hAiH fun y => (hAinv y).1
  have hHG : ((((1 + η : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) - A⁻¹).PosSemidef := by
    refine posSemidef_of_quad (IsHermitian.sub ?_ hAiH) fun y => ?_
    · simp only [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    · simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul]
      linarith [(hAinv y).2]
  have hX1H : X1.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S hM1
  have hmono := MLEJets.Periodic.Lower.re_trace_sq_mono hX1H hAi0 hHG
  have e1 : (X1 * (((1 + η : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) * X1 *
      (((1 + η : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ))).trace.re = (1 + η) ^ 2 * (X1 * X1).trace.re := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  rw [e1] at hmono
  -- the `M`-variation
  have hErH : Er.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S (hM1.sub hM0)
  have hX0H : X0.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S hM0
  have hEr : (Er * Er).trace.re ≤ p * ε ^ 2 := by
    refine re_trace_sq_le_of_form hErH fun z => ?_
    rw [MLEJets.Periodic.quad_conjTranspose, hz]
    exact hM _
  have htri := sqrt_trace_sq_add_le hX0H hErH
  rw [← hX1] at htri
  have hsE : √(Er * Er).trace.re ≤ ε * √p := by
    calc √(Er * Er).trace.re ≤ √(p * ε ^ 2) := Real.sqrt_le_sqrt hEr
      _ = ε * √p := by rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hε, mul_comm]
  have hX0 : (X0 * X0).trace = (G0⁻¹ * M0 * G0⁻¹ * M0).trace := by
    have := MLEJets.Periodic.PerPattern.trace_whiten_sq (G := G0) (G' := M0) (S := S) (D := 1) (by simp) (by simpa using hS)
    simpa [X0] using this
  rw [hX0] at htri
  have hX1nn : 0 ≤ (X1 * X1).trace.re := by
    rw [re_trace_sq_eq_sum hX1H]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (X1 * X1).trace.re ≤ (√(G0⁻¹ * M0 * G0⁻¹ * M0).trace.re + ε * √p) ^ 2 := by
    rw [← Real.sq_sqrt hX1nn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (htri.trans (by linarith)) 2
  rw [htr1]
  calc (X1 * A⁻¹ * X1 * A⁻¹).trace.re ≤ (1 + η) ^ 2 * (X1 * X1).trace.re := hmono
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end MLEJets.Periodic.Lower

namespace MLEJets.Periodic.PerPattern

open Matrix

variable {d p : ℕ} (P : PerPattern d p)

omit P in
/-- Unitary invariance: `tr((D^*GD)⁻¹(D^*G'D)(D^*GD)⁻¹(D^*G'D)) = tr(G⁻¹G'G⁻¹G')` for `D^*D = 1`. -/
lemma trace_conj_unitary {G G' D : Matrix (Fin p) (Fin p) ℂ} (hD : Dᴴ * D = 1) :
    ((Dᴴ * G * D)⁻¹ * (Dᴴ * G' * D) * (Dᴴ * G * D)⁻¹ * (Dᴴ * G' * D)).trace = (G⁻¹ * G' * G⁻¹ * G').trace := by
  have hD' : D * Dᴴ = 1 := mul_eq_one_comm.1 hD
  have hDi : D⁻¹ = Dᴴ := Matrix.inv_eq_left_inv hD
  have hDhi : (Dᴴ)⁻¹ = D := Matrix.inv_eq_left_inv hD'
  have hinv : (Dᴴ * G * D)⁻¹ = Dᴴ * G⁻¹ * D := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDi, hDhi, Matrix.mul_assoc]
  have key : ∀ X : Matrix (Fin p) (Fin p) ℂ, D * (Dᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hD', Matrix.one_mul]
  rw [hinv]
  calc (Dᴴ * G⁻¹ * D * (Dᴴ * G' * D) * (Dᴴ * G⁻¹ * D) * (Dᴴ * G' * D)).trace
      = (Dᴴ * (G⁻¹ * G' * G⁻¹ * G' * D)).trace := by simp only [Matrix.mul_assoc, key]
    _ = (G⁻¹ * G' * G⁻¹ * G').trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hD', Matrix.mul_one]

/-- `trI_h(f,g,g)(ω) = Re tr(G'_h[f]⁻¹G'_h[g]G'_h[f]⁻¹G'_h[g])(ω)` (the phase `D(ω)` is unitary). -/
lemma trI_eq_Gp (h : ℝ) (f g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    P.trI h f g g ω = ((P.Gp h f ω)⁻¹ * P.Gp h g ω * (P.Gp h f ω)⁻¹ * P.Gp h g ω).trace.re := by
  unfold trI Gp
  rw [trace_conj_unitary (P.conj_mul_Dph h ω)]

/-- **Oscillation of `trI` on a lattice cell**: if `S^*G'_h[f](k)S = 1`, `G'_h[f](k) ≤ (1+η)G'_h[f](ω)` and
`|Re y^*(G'_h[g](ω) − G'_h[g](k))y| ≤ ε Re y^*G'_h[f](k)y` (`quad_Gp_slow_fam`, `abs_quad_Gp_sub_le`), then
`trI_h(f,g,g)(ω) ≤ (1+η)²(√trI_h(f,g,g)(k) + ε√p)²`. -/
theorem trI_le_of_slow (h : ℝ) (f g : (Fin d → ℝ) → ℝ) {ω k : Fin d → ℝ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : Sᴴ * P.Gp h f k * S = 1) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hG : ∀ y : Fin p → ℂ, (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re)
    (hM : ∀ y : Fin p → ℂ, |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re| ≤
      ε * (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re) :
    P.trI h f g g ω ≤ (1 + η) ^ 2 * (√(P.trI h f g g k) + ε * √p) ^ 2 := by
  rw [P.trI_eq_Gp, P.trI_eq_Gp]
  refine MLEJets.Periodic.Lower.trI_osc_le (P.Gp_isHermitian h f ω) (P.Gp_isHermitian h g k)
    (P.Gp_isHermitian h g ω) hS hη hε hG fun y => ?_
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  exact hM y

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic

open MeasureTheory

/-- `(√a + b)² ≤ (1+δ)a + (1+δ⁻¹)b²` (`a ≥ 0`, `δ > 0`). -/
lemma sq_sqrt_add_le {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    (√a + b) ^ 2 ≤ (1 + δ) * a + (1 + δ⁻¹) * b ^ 2 := by
  have hs := Real.sq_sqrt ha
  have h2 : 2 * √a * b ≤ δ * a + δ⁻¹ * b ^ 2 := by
    have : 0 ≤ (δ * √a - b) ^ 2 := sq_nonneg _
    have e : δ⁻¹ * (δ * √a - b) ^ 2 = δ * √a ^ 2 + δ⁻¹ * b ^ 2 - 2 * √a * b := by
      field_simp; ring
    rw [hs] at e
    have : 0 ≤ δ⁻¹ * (δ * √a - b) ^ 2 := by positivity
    linarith
  nlinarith [Real.sqrt_nonneg a]

/-- **Cells bound the integral from above**: disjoint measurable cells `Q_m` (`m ∈ K`) of measure `ν`,
`F ≤ Φ_m` on `Q_m` ⇒ `∫_{⋃Q_m}F ≤ νΣ_mΦ_m`. -/
theorem integral_biUnion_le_cell_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι)
    (Q : ι → Set α) (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {ν : ℝ}
    (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤) {F : α → ℝ}
    (hFi : ∀ k ∈ K, IntegrableOn F (Q k) μ) (Φ : ι → ℝ) (hF : ∀ k ∈ K, ∀ ω ∈ Q k, F ω ≤ Φ k) :
    ∫ ω in ⋃ k ∈ K, Q k, F ω ∂μ ≤ ν * ∑ k ∈ K, Φ k := by
  rw [integral_biUnion_finset K hm hdisj hFi, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hc : ∫ ω in Q k, Φ k ∂μ = ν * Φ k := by
    rw [setIntegral_const, smul_eq_mul, hν k hk]
  rw [← hc]
  exact setIntegral_mono_on (hFi k hk) (integrableOn_const (hfin k hk).ne) (hm k hk) (hF k hk)

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Matrix

variable {d p : ℕ} (P : PerPattern d p)

/-- `trI_h(f,g,g)(k) ≥ 0` when `G'_h[f](k)` admits a whitening `S^*G'S = 1`. -/
lemma trI_nonneg_of_whiten (h : ℝ) (f g : (Fin d → ℝ) → ℝ) {k : Fin d → ℝ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : Sᴴ * P.Gp h f k * S = 1) : 0 ≤ P.trI h f g g k := by
  rw [P.trI_eq_Gp]
  have e := trace_whiten_sq (G := P.Gp h f k) (G' := P.Gp h g k) (S := S) (D := 1) (by simp) (by simpa using hS)
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at e
  rw [← e]
  have hX : (Sᴴ * P.Gp h g k * S).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S (P.Gp_isHermitian h g k)
  rw [MLEJets.Periodic.Lower.re_trace_sq_eq_sum hX]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The cell integral of the `Ĩ^per` integrand is controlled by its values at the block frequencies**: disjoint
measurable cells `Q_m ∋ ω` of measure `ν` around points `k_m` (`m ∈ K`), whitenings `S_m^*G'_h[f](k_m)S_m = 1`, and on
each cell the slow-variation bounds of `trI_le_of_slow` with uniform `η, ε ≥ 0`; then for every `δ > 0`
`∫_{⋃Q_m}trI_h ≤ ν(1+η)²Σ_m((1+δ)trI_h(k_m) + (1+δ⁻¹)ε²p)`. -/
theorem integral_trI_cells_le (h : ℝ) (f g : (Fin d → ℝ) → ℝ) {ι : Type*} (K : Finset ι)
    (Q : ι → Set (Fin d → ℝ)) (hm : ∀ m ∈ K, MeasurableSet (Q m)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {ν : ℝ}
    (hν : ∀ m ∈ K, volume.real (Q m) = ν) (hfin : ∀ m ∈ K, volume (Q m) < ⊤)
    (hFi : ∀ m ∈ K, IntegrableOn (P.trI h f g g) (Q m)) (k : ι → Fin d → ℝ)
    (S : ι → Matrix (Fin p) (Fin p) ℂ) (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (k m) * S m = 1) {η ε δ : ℝ}
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hG : ∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (P.Gp h f (k m) *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re)
    (hM : ∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g (k m) *ᵥ y)).re| ≤
        ε * (star y ⬝ᵥ (P.Gp h f (k m) *ᵥ y)).re) :
    ∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω ≤
      ν * ∑ m ∈ K, (1 + η) ^ 2 * ((1 + δ) * P.trI h f g g (k m) + (1 + δ⁻¹) * (ε ^ 2 * p)) := by
  refine MLEJets.Periodic.integral_biUnion_le_cell_sum volume K Q hm hdisj hν hfin hFi _ fun m hm' ω hω => ?_
  have h1 := P.trI_le_of_slow h f g (hS m hm') hη hε (hG m hm' ω hω) (hM m hm' ω hω)
  have h0 := P.trI_nonneg_of_whiten h f g (hS m hm')
  have h2 := MLEJets.Periodic.sq_sqrt_add_le (b := ε * √p) h0 hδ
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at h2
  calc P.trI h f g g ω ≤ (1 + η) ^ 2 * (√(P.trI h f g g (k m)) + ε * √p) ^ 2 := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end MLEJets.Periodic.PerPattern
