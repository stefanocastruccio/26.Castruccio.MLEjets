import MLEJets.NlBetaRep

/-!
# `prop:nlbeta`(b): the field symbol of the Matérn noisy model in centred coordinates

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b), (V2) for the smoothness score. For the Matérn family
`f = e^τ(a+|ω|²)^{-b(β)}` (`maternNlBeta`), in the centred coordinates `ϑ(n,u) = ϑ₀ + uncentre_{Lₙ}(Δₙu)`,
`f_u/f₀ = exp gₙ(u)` with

  `gₙ(u) = Δ_τu_τ + 2LₙΔ_βu_β − s(e^{Δ_βu_β/s} − 1)λ(ω)`,  `s = β₀ − β₋`, `λ = log(a(η₀)+|ω|²)`,

so the factor `exp(Δu·log)` of the symbol is `e^{-s(e^{cu_β}-1)λ}`.

* `symG`, `symGD` (general, three coordinates): `g(u) = Au₀ + Bu₁ − s(e^{cu₁}−1)λ` and its derivative;
  `hasFDerivAt_symG`;
* `symDr`, `symD2r`: `∂_u(e^g − 1) = e^g Dg` and `∂_u∂_{u_a}(e^g − 1)`; `hasFDerivAt_symR`,
  `hasFDerivAt_symDr` (the two derivative clauses of (V2));
* **`maternNlBeta_ratio`**: `f_{ϑ(n,u),η₀}/f₀ = exp gₙ(u)` for the Matérn family;
* `maternDrE`, `maternD2rE`: the concrete symbol derivatives (field part from `symDr`/`symD2r`, noise part
  `∂_u(e^{cₑuₑ} − 1)`); **`maternRep_hasFDeriv`**: the two derivative clauses of (V2) for
  `noisyRepM … maternDrE maternD2rE Me` at `η₀`, every `u`, every point;
* `exp_symG_le`, `abs_symDr_le`, `abs_symD2r_le_env`, `symD2r_two` (general): the bound clauses on
  `|δ₀u₀| ≤ 1, |2Lδ₁u₁| ≤ 1, |δ₁u₁/s| ≤ ε ≤ 1` with the envelope `fieldEnv = e²e^{2sε|λ|}·e(1+2|L|+|λ|)`;
* **`maternRep_V2`**: the full pointwise (V2) for the concrete representation on `maternU` with the envelopes
  `maternEnv`, `C_b = 1 + e/s`.

Note. The link `b` has `b''(β₀) = 1/s ≠ 0`, so `∂²_{u_β}r ∋ -Δ_β²(e^{cu_β}/s)λ`. Any `M_β` with
`|∂²_{u_β}r| ≤ M_β²` (clause (E) of `LocalM`, already at `u = 0`) is `≥ Δ_β(|λ|/s)^{1/2}` where `2Lₙ ≈ λ`, and
then `∫M_β²Π` grows like `log N_n` under the natural norming (`Δ_β² ≍ N_n^{-d}`), against the `L²` bound of (F4).
The envelope here is therefore used for (V2) only; `LocalM` for this family needs a link with `b'' = 0` near `β₀`
(or an (E) with an additive Hessian remainder).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

/-! ### The scalar symbol in three coordinates -/

section Symb

variable (A B c s l : ℝ)

/-- `g(u) = Au₀ + Bu₁ − s(e^{cu₁} − 1)λ` on `Fin 3 → ℝ`. -/
def symG (u : Fin 3 → ℝ) : ℝ := A * u 0 + B * u 1 - s * (Real.exp (c * u 1) - 1) * l

/-- `Dg(u) = A·proj₀ + (B − sce^{cu₁}λ)·proj₁`. -/
def symGD (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  A • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    (B - s * c * Real.exp (c * u 1) * l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1

lemma symGD_apply (u v : Fin 3 → ℝ) : symGD A B c s l u v = A * v 0 + (B - s * c * Real.exp (c * u 1) * l) * v 1 := by
  simp [symGD]

lemma hasFDerivAt_symG (u : Fin 3 → ℝ) : HasFDerivAt (symG A B c s l) (symGD A B c s l u) u := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := u)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := u)
  have he := ((h1.const_mul c).exp.sub_const 1).const_mul s
  have h := ((h0.const_mul A).add (h1.const_mul B)).sub (he.mul_const l)
  refine h.congr_fderiv ?_
  ext v
  simp [symGD]
  ring

/-- `∂_u(e^g − 1) = e^g Dg`. -/
def symDr (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ := Real.exp (symG A B c s l u) • symGD A B c s l u

/-- `∂_u∂_{u_a}(e^g − 1) = e^g((Dg eₐ)Dg + ∂_u(Dg eₐ))`, `∂_u(Dg e₁) = −sc²e^{cu₁}λ·proj₁`. -/
def symD2r (a : Fin 3) (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  Real.exp (symG A B c s l u) • (symGD A B c s l u (Pi.single a 1) • symGD A B c s l u +
    (if a = 1 then -(s * c * c * Real.exp (c * u 1) * l) else 0) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)

lemma hasFDerivAt_symR (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v => Real.exp (symG A B c s l v) - 1) (symDr A B c s l u) u :=
  ((hasFDerivAt_symG A B c s l u).exp.sub_const 1)

lemma hasFDerivAt_symGD_single (a : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v => symGD A B c s l v (Pi.single a 1))
      ((if a = 1 then -(s * c * c * Real.exp (c * u 1) * l) else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) u := by
  simp_rw [symGD_apply]
  by_cases h : a = 1
  · subst h
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := u)
    have he := (((h1.const_mul c).exp.const_mul (s * c)).mul_const l).const_sub B
    have hc : HasFDerivAt (fun _ : Fin 3 → ℝ => A * (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) u := hasFDerivAt_const _ _
    have h := hc.add (he.mul_const ((Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext v; simp; ring
    · simp only [Pi.add_apply, ContinuousLinearMap.proj_apply]
  · have e : ∀ v : Fin 3 → ℝ, A * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) 0 +
        (B - s * c * Real.exp (c * v 1) * l) * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) 1 =
        A * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) 0 := fun v => by
      simp [Pi.single_apply, Ne.symm h]
    simp_rw [e]
    simp only [h, ite_false, zero_smul]
    exact hasFDerivAt_const _ _

lemma hasFDerivAt_symDr (a : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v => symDr A B c s l v (Pi.single a 1)) (symD2r A B c s l a u) u := by
  have h := (hasFDerivAt_symG A B c s l u).exp.mul (hasFDerivAt_symGD_single A B c s l a u)
  show HasFDerivAt (fun v => Real.exp (symG A B c s l v) * symGD A B c s l v (Pi.single a 1)) _ u
  refine h.congr_fderiv ?_
  ext v
  simp only [symD2r]
  simp
  ring

/-! ### Pointwise bounds on the scalar symbol (the bound clauses of (V2)) -/

variable {A B c s l}

/-- **The `exp(Δu·log)` factor**: for `|Au₀| ≤ 1`, `|Bu₁| ≤ 1`, `|cu₁| ≤ ε ≤ 1`, `s ≥ 0`,
`e^{g(u)} ≤ e²·exp(2sε|λ|)`. -/
lemma exp_symG_le {u : Fin 3 → ℝ} {ε : ℝ} (hs : 0 ≤ s) (hA : |A * u 0| ≤ 1) (hB : |B * u 1| ≤ 1)
    (hc : |c * u 1| ≤ ε) (hε : ε ≤ 1) :
    Real.exp (symG A B c s l u) ≤ Real.exp 2 * Real.exp (2 * s * ε * |l|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have he := Real.abs_exp_sub_one_le (hc.trans hε)
  have h1 : -(s * (Real.exp (c * u 1) - 1) * l) ≤ s * (2 * ε) * |l| := by
    have : |s * (Real.exp (c * u 1) - 1) * l| ≤ s * (2 * ε) * |l| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he.trans (by linarith)) hs) (abs_nonneg _)
    linarith [neg_abs_le (s * (Real.exp (c * u 1) - 1) * l)]
  have hA' := le_abs_self (A * u 0)
  have hB' := le_abs_self (B * u 1)
  unfold symG
  nlinarith

lemma symDr_apply (u v : Fin 3 → ℝ) :
    symDr A B c s l u v = Real.exp (symG A B c s l u) * symGD A B c s l u v := rfl

/-- `|∂_{u₀}(e^g − 1)| = e^g|A|`. -/
lemma abs_symDr_zero (u : Fin 3 → ℝ) :
    |symDr A B c s l u (Pi.single 0 1)| = Real.exp (symG A B c s l u) * |A| := by
  simp [symDr, symGD_apply, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- `|∂_{u₁}(e^g − 1)| ≤ e^g(|B| + s|c|e^{cu₁}|λ|)`. -/
lemma abs_symDr_one_le (hs : 0 ≤ s) (u : Fin 3 → ℝ) :
    |symDr A B c s l u (Pi.single 1 1)| ≤
      Real.exp (symG A B c s l u) * (|B| + s * |c| * Real.exp (c * u 1) * |l|) := by
  rw [symDr_apply, symGD_apply]
  simp only [Pi.single_apply, show (0 : Fin 3) ≠ 1 by decide, ite_false, ite_true, mul_zero, zero_add, mul_one]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (le_of_eq ?_)) (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _)]

/-- `∂_{u₂}(e^g − 1) = 0`. -/
lemma symDr_two (u : Fin 3 → ℝ) : symDr A B c s l u (Pi.single 2 1) = 0 := by
  simp [symDr, symGD_apply, Pi.single_apply]

lemma symD2r_apply (b : Fin 3) (u v : Fin 3 → ℝ) :
    symD2r A B c s l b u v = Real.exp (symG A B c s l u) * (symGD A B c s l u (Pi.single b 1) * symGD A B c s l u v +
      (if b = 1 then -(s * c * c * Real.exp (c * u 1) * l) else 0) * v 1) := by
  by_cases h : b = 1
  · subst h; simp [symD2r]; ring
  · simp [symD2r, h]

/-- `|∂_{u_b}∂_{u_a}(e^g − 1)| ≤ e^g(|Dg eᵦ||Dg eₐ| + 1_{a=b=1}sc²e^{cu₁}|λ|)`. -/
lemma abs_symD2r_le (hs : 0 ≤ s) (a b : Fin 3) (u : Fin 3 → ℝ) :
    |symD2r A B c s l b u (Pi.single a 1)| ≤ Real.exp (symG A B c s l u) *
      (|symGD A B c s l u (Pi.single b 1)| * |symGD A B c s l u (Pi.single a 1)| +
        if a = 1 ∧ b = 1 then s * c ^ 2 * Real.exp (c * u 1) * |l| else 0) := by
  rw [symD2r_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) ?_))
    (Real.exp_pos _).le
  have hc2 : |c| * |c| = c ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  by_cases hab : a = 1 ∧ b = 1
  · rw [ite_eq_left hab, ite_eq_left hab.2, hab.1, Pi.single_eq_same, mul_one, abs_neg]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _)]
    rw [show s * |c| * |c| * Real.exp (c * u 1) * |l| = s * (|c| * |c|) * Real.exp (c * u 1) * |l| by ring, hc2]
  · simp only [hab, ite_false]
    by_cases hb : b = 1
    · subst hb
      have ha : a ≠ 1 := fun h => hab ⟨h, rfl⟩
      simp [Ne.symm ha]
    · simp [hb]

/-! ### The bound clauses of (V2) for the centred Matérn symbol -/

/-- The field envelope `m = e²e^{2sε|λ|}·e(1 + 2|L| + |λ|)` (the `exp(Δu·log)` factor times the centred score). -/
def fieldEnv (s ε Lv l : ℝ) : ℝ := Real.exp 2 * Real.exp (2 * s * ε * |l|) * (Real.exp 1 * (1 + 2 * |Lv| + |l|))

lemma one_le_fieldEnv {s ε Lv l : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) : 1 ≤ fieldEnv s ε Lv l := by
  unfold fieldEnv
  have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h2 : 1 ≤ Real.exp (2 * s * ε * |l|) := Real.one_le_exp (by positivity)
  have h3 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h4 : 1 ≤ 1 + 2 * |Lv| + |l| := by have := abs_nonneg Lv; have := abs_nonneg l; linarith
  calc (1 : ℝ) = 1 * 1 * (1 * 1) := by norm_num
    _ ≤ _ := by gcongr

variable {δ : Fin 3 → ℝ} {s ε Lv l : ℝ}

/-- `|Dg(u)eₐ| ≤ δₐ·e(1 + 2|L| + |λ|)` for `a ≠ 2` (`|cu₁| ≤ 1`). -/
lemma abs_symGD_le (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hs : 0 < s) {u : Fin 3 → ℝ} (hu : |δ 1 / s * u 1| ≤ 1)
    (a : Fin 3) (ha : a ≠ 2) :
    |symGD (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u (Pi.single a 1)| ≤
      δ a * (Real.exp 1 * (1 + 2 * |Lv| + |l|)) := by
  have he : Real.exp (δ 1 / s * u 1) ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self _).trans hu)
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hL := abs_nonneg Lv
  have hl := abs_nonneg l
  rw [symGD_apply]
  fin_cases a
  · have h01 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
    simp only [Fin.zero_eta, Fin.isValue] at *
    rw [Pi.single_eq_same, h01, mul_one, mul_zero, add_zero]
    rw [abs_of_pos hδ0]
    have : 1 ≤ Real.exp 1 * (1 + 2 * |Lv| + |l|) := by nlinarith
    nlinarith
  · have h10 : (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    simp only [Fin.mk_one, Fin.isValue] at *
    rw [Pi.single_eq_same, h10, mul_one, mul_zero, zero_add]
    have e : 2 * Lv * δ 1 - s * (δ 1 / s) * Real.exp (δ 1 / s * u 1) * l =
        δ 1 * (2 * Lv - Real.exp (δ 1 / s * u 1) * l) := by field_simp
    rw [e, abs_mul, abs_of_pos hδ1]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hδ1.le
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_two]
    have := mul_le_mul_of_nonneg_right he hl
    nlinarith
  · exact absurd rfl ha

/-- **The first-order bound clause of (V2)**: on `|δ₀u₀| ≤ 1`, `|2Lδ₁u₁| ≤ 1`, `|δ₁u₁/s| ≤ ε ≤ 1`,
`|∂_{u_a}(e^g − 1)| ≤ δₐ·fieldEnv` for `a ≠ 2`. -/
lemma abs_symDr_le (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hs : 0 < s) {u : Fin 3 → ℝ} (hu0 : |δ 0 * u 0| ≤ 1)
    (hu1 : |2 * Lv * δ 1 * u 1| ≤ 1) (hu2 : |δ 1 / s * u 1| ≤ ε) (hε : ε ≤ 1) (a : Fin 3) (ha : a ≠ 2) :
    |symDr (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u (Pi.single a 1)| ≤ δ a * fieldEnv s ε Lv l := by
  rw [symDr_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE := exp_symG_le (l := l) hs.le hu0 hu1 hu2 hε
  have hG := abs_symGD_le (Lv := Lv) (l := l) hδ0 hδ1 hs (hu2.trans hε) a ha
  have hδa : 0 ≤ δ a := by fin_cases a <;> simp_all [le_of_lt]
  calc _ ≤ (Real.exp 2 * Real.exp (2 * s * ε * |l|)) * (δ a * (Real.exp 1 * (1 + 2 * |Lv| + |l|))) :=
        mul_le_mul hE hG (abs_nonneg _) (by positivity)
    _ = _ := by unfold fieldEnv; ring

/-- **The second-order bound clause of (V2)**: on the same set, for `a, b ≠ 2`,
`|∂_{u_b}∂_{u_a}(e^g − 1)| ≤ (1 + e/s)(δₐ·fieldEnv)(δᵦ·fieldEnv)`. -/
lemma abs_symD2r_le_env (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hs : 0 < s) {u : Fin 3 → ℝ} (hu0 : |δ 0 * u 0| ≤ 1)
    (hu1 : |2 * Lv * δ 1 * u 1| ≤ 1) (hu2 : |δ 1 / s * u 1| ≤ ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (a b : Fin 3)
    (ha : a ≠ 2) (hb : b ≠ 2) :
    |symD2r (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l b u (Pi.single a 1)| ≤
      (1 + Real.exp 1 / s) * ((δ a * fieldEnv s ε Lv l) * (δ b * fieldEnv s ε Lv l)) := by
  set m' := Real.exp 1 * (1 + 2 * |Lv| + |l|) with hm'
  set E := Real.exp 2 * Real.exp (2 * s * ε * |l|) with hE'
  have hfe : fieldEnv s ε Lv l = E * m' := rfl
  have hE := exp_symG_le (l := l) hs.le hu0 hu1 hu2 hε
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (Real.one_le_exp (by positivity))
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hL := abs_nonneg Lv
  have hl := abs_nonneg l
  have hm1 : 1 + |l| ≤ m' := by rw [hm']; nlinarith
  have hlm : |l| ≤ m' ^ 2 := by nlinarith
  have hGa := abs_symGD_le (Lv := Lv) (l := l) hδ0 hδ1 hs (hu2.trans hε) a ha
  have hGb := abs_symGD_le (Lv := Lv) (l := l) hδ0 hδ1 hs (hu2.trans hε) b hb
  have hδ : ∀ c : Fin 3, c ≠ 2 → 0 < δ c := fun c hc => by
    fin_cases c
    · exact hδ0
    · exact hδ1
    · exact absurd rfl hc
  have hδa := hδ a ha
  have hδb := hδ b hb
  have hm0 : 0 ≤ m' := by positivity
  have hs' : 0 ≤ Real.exp 1 / s := by positivity
  -- the bracket
  have hbr : |symGD (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u (Pi.single b 1)| *
      |symGD (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u (Pi.single a 1)| +
      (if a = 1 ∧ b = 1 then s * (δ 1 / s) ^ 2 * Real.exp (δ 1 / s * u 1) * |l| else 0) ≤
      (1 + Real.exp 1 / s) * (δ a * δ b * m' ^ 2) := by
    have hp : |symGD (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u (Pi.single b 1)| *
        |symGD (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u (Pi.single a 1)| ≤ δ a * δ b * m' ^ 2 := by
      calc _ ≤ (δ b * m') * (δ a * m') := mul_le_mul hGb hGa (abs_nonneg _) (by positivity)
        _ = _ := by ring
    split_ifs with hab
    · obtain ⟨ha1, hb1⟩ := hab
      have hx : Real.exp (δ 1 / s * u 1) ≤ Real.exp 1 :=
        Real.exp_le_exp.2 ((le_abs_self _).trans (hu2.trans hε))
      have hq : s * (δ 1 / s) ^ 2 * Real.exp (δ 1 / s * u 1) * |l| ≤ Real.exp 1 / s * (δ 1 * δ 1 * m' ^ 2) := by
        have e : s * (δ 1 / s) ^ 2 * Real.exp (δ 1 / s * u 1) * |l| =
            (δ 1 * δ 1 / s) * (Real.exp (δ 1 / s * u 1) * |l|) := by field_simp
        have e2 : Real.exp 1 / s * (δ 1 * δ 1 * m' ^ 2) = (δ 1 * δ 1 / s) * (Real.exp 1 * m' ^ 2) := by ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hx hlm hl (by positivity)) (by positivity)
      have hq' : s * (δ 1 / s) ^ 2 * Real.exp (δ 1 / s * u 1) * |l| ≤ Real.exp 1 / s * (δ a * δ b * m' ^ 2) := by
        rw [ha1, hb1]; exact hq
      have e3 : (1 + Real.exp 1 / s) * (δ a * δ b * m' ^ 2) =
          δ a * δ b * m' ^ 2 + Real.exp 1 / s * (δ a * δ b * m' ^ 2) := by ring
      rw [e3]
      exact add_le_add hp hq'
    · have : 0 ≤ Real.exp 1 / s * (δ a * δ b * m' ^ 2) := by positivity
      nlinarith
  have h := abs_symD2r_le (A := δ 0) (B := 2 * Lv * δ 1) (c := δ 1 / s) (l := l) hs.le a b u
  calc _ ≤ Real.exp (symG (δ 0) (2 * Lv * δ 1) (δ 1 / s) s l u) * ((1 + Real.exp 1 / s) * (δ a * δ b * m' ^ 2)) :=
        h.trans (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
    _ ≤ (E * E) * ((1 + Real.exp 1 / s) * (δ a * δ b * m' ^ 2)) :=
        mul_le_mul_of_nonneg_right (hE.trans (le_mul_of_one_le_left (by linarith) hE1)) (by positivity)
    _ = _ := by rw [hfe]; ring

variable {A B c : ℝ}

lemma symGD_two (u : Fin 3 → ℝ) : symGD A B c s l u (Pi.single 2 1) = 0 := by
  rw [symGD_apply]
  have h0 : (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  have h1 : (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
  rw [h0, h1]; ring

/-- The field symbol does not move in the noise coordinate: `∂_{u_b}∂_{u_a}(e^g − 1) = 0` if `a = 2` or `b = 2`. -/
lemma symD2r_two (a b : Fin 3) (h : a = 2 ∨ b = 2) (u : Fin 3 → ℝ) :
    symD2r A B c s l b u (Pi.single a 1) = 0 := by
  rw [symD2r_apply]
  rcases h with rfl | rfl
  · have h1 : (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [symGD_two, h1]; ring
  · have h2 : ¬ ((2 : Fin 3) = 1) := by decide
    rw [symGD_two, ite_eq_right h2]; ring

end Symb

/-! ### The Matérn ratio in centred coordinates -/

section Matern

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) (βm β0 : ℝ) (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The Matérn ratio in centred coordinates**: `f_{ϑ(n,u),η₀}(ω)/f₀(ω) = exp gₙ(u)` with
`A = Δₙ₀`, `B = 2LₙΔₙ₁`, `c = Δₙ₁/s`, `s = β₀ − β₋`, `λ = log(a(η₀)+|ω|²)`. -/
theorem maternNlBeta_ratio (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (u : P2Vec (2 + 1))
    (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).ℓ ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).cpt L Δ n u)
        η0 ω) / (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).f0 ω =
      Real.exp (symG (Δ n 0) (2 * L n * Δ n 1) (Δ n 1 / (β0 - βm)) (β0 - βm) (Real.log (a η0 + ‖ω‖ ^ 2))
        (fun i => u i)) := by
  have hs : β0 - βm ≠ 0 := by linarith
  simp only [NlBetaFamily.f0]
  rw [div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
  simp only [NlBetaFamily.cpt, maternNlBeta, maternEll, cmap, uncentreCLM_apply,
    symG, smLink]
  congr 1
  simp [P1ScoreFamily.jetΔ]
  field_simp
  ring_nf

/-- **The concrete symbol derivative** of the Matérn noisy representation (based at `η₀`): `e^{gₙ}Dgₙ` on the field
part, `∂_u(e^{cₑuₑ} − 1) = cₑe^{cₑuₑ}proj_e` on the noise atoms (`cₑ = Δₙₑ/σ₀²`). -/
def maternDrE (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r) :
    (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => symDr (Δ n 0) (2 * L n * Δ n 1) (Δ n 1 / (β0 - βm)) (β0 - βm) (Real.log (a η0 + ‖p.1‖ ^ 2)) u)
    fun _ => (Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

/-- **The concrete second symbol derivative** of the Matérn noisy representation. -/
def maternD2rE (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (b : Fin (2 + 1)) (u : Fin (2 + 1) → ℝ)
    (η : P2Vec r) : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim
    (fun p => symD2r (Δ n 0) (2 * L n * Δ n 1) (Δ n 1 / (β0 - βm)) (β0 - βm) (Real.log (a η0 + ‖p.1‖ ^ 2)) b u)
    fun _ => if b = 2 then (Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 else 0

lemma hasFDerivAt_noiseR (C : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v : Fin 3 → ℝ => Real.exp (C * v 2) - 1)
      ((Real.exp (C * u 2) * C) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) u := by
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := u)
  refine (((h2.const_mul C).exp).sub_const 1).congr_fderiv ?_
  ext v; simp; ring

lemma hasFDerivAt_noiseDr (C : ℝ) (b : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v : Fin 3 → ℝ =>
        ((Real.exp (C * v 2) * C) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) (Pi.single b 1))
      (if b = 2 then (Real.exp (C * u 2) * C * C) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
        else 0) u := by
  by_cases hb : b = 2
  · subst hb
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := u)
    refine ((((h2.const_mul C).exp).mul_const C).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    · ext v; simp; ring
    · simp
  · simp only [hb, ite_false]
    refine (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp [Ne.symm hb]

/-- **The derivative clauses of (V2) for the concrete Matérn representation** at `η₀`: with the symbol derivatives
`maternDrE`, `maternD2rE` (any envelopes `Me`), `u ↦ R_u(z)` has derivative `Dr`, and `u ↦ Dr_u(z)eᵦ` has
derivative `D2rᵦ`, at every `u` and `z`. -/
theorem maternRep_hasFDeriv (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ)
    (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) :
    let R := (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (maternDrE a βm β0 η0 L Δ σ0sq) (maternD2rE a βm β0 η0 L Δ σ0sq) Me
    HasFDerivAt (fun v => R.r n v R.η₀ z) (R.Dr n u R.η₀ z) u ∧
      ∀ b, HasFDerivAt (fun v => R.Dr n v R.η₀ z (Pi.single b 1)) (R.D2r n b u R.η₀ z) u := by
  intro R
  cases z with
  | inl p =>
    have hr : (fun v => R.r n v R.η₀ (Sum.inl p)) = fun v =>
        Real.exp (symG (Δ n 0) (2 * L n * Δ n 1) (Δ n 1 / (β0 - βm)) (β0 - βm) (Real.log (a η0 + ‖p.1‖ ^ 2)) v)
          - 1 := by
      funext v
      have h := maternNlBeta_ratio a βm β0 ha hdm hmβ τ0 η0 L Δ n (WithLp.toLp 2 v) p.1
      exact congrArg (· - 1) h
    rw [hr]
    exact ⟨hasFDerivAt_symR _ _ _ _ _ u, fun b => hasFDerivAt_symDr _ _ _ _ _ b u⟩
  | inr j =>
    have hr : (fun v => R.r n v R.η₀ (Sum.inr j)) = fun v : Fin 3 → ℝ => Real.exp (Δ n 2 / σ0sq * v 2) - 1 := by
      funext v
      show σ0sq * Real.exp (Δ n (Fin.last 2) * v (Fin.last 2) / σ0sq) / σ0sq - 1 = _
      rw [mul_div_cancel_left₀ _ hσ.ne']
      have e : (Fin.last 2 : Fin (2 + 1)) = 2 := rfl
      rw [e]; ring_nf
    rw [hr]
    exact ⟨hasFDerivAt_noiseR _ u, fun b => hasFDerivAt_noiseDr _ b u⟩

/-- **The local set** `𝒰ₙ = {|Δ₀u₀| ≤ 1, |2LΔ₁u₁| ≤ 1, |Δ₁u₁/s| ≤ εₙ, |Δₑuₑ/σ₀²| ≤ 1}`. -/
def maternU (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (εn : ℕ → ℝ) (n : ℕ) : Set (Fin (2 + 1) → ℝ) :=
  {u | |Δ n 0 * u 0| ≤ 1 ∧ |2 * L n * Δ n 1 * u 1| ≤ 1 ∧ |Δ n 1 / (β0 - βm) * u 1| ≤ εn n ∧
    |Δ n 2 / σ0sq * u 2| ≤ 1}

/-- **The envelopes**: `fieldEnv` (with `λ = log(a(η₀)+|ω|²)`) for the jet coordinates on the field part, `e/σ₀²`
for the noise coordinate on the noise atoms, `0` otherwise. -/
def maternEnv (L : ℕ → ℝ) (σ0sq : ℝ) (εn : ℕ → ℝ) (n : ℕ) (b : Fin (2 + 1)) :
    (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => if b = 2 then 0 else fieldEnv (β0 - βm) (εn n) (L n) (Real.log (a η0 + ‖p.1‖ ^ 2)))
    fun _ => if b = 2 then Real.exp 1 / σ0sq else 0

/-- **(V2) for the concrete Matérn representation** on `maternU` with the envelopes `maternEnv`, `C_b = 1 + e/s`:
derivatives (`maternRep_hasFDeriv`) and the two bound clauses, at every point. -/
theorem maternRep_V2 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (hε1 : ∀ n, εn n ≤ 1) (n : ℕ) :
    let R := (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (maternDrE a βm β0 η0 L Δ σ0sq) (maternD2rE a βm β0 η0 L Δ σ0sq) Me
    ∀ u ∈ maternU βm β0 L Δ σ0sq εn n, ∀ z,
      HasFDerivAt (fun v => R.r n v R.η₀ z) (R.Dr n u R.η₀ z) u ∧
      (∀ b, HasFDerivAt (fun v => R.Dr n v R.η₀ z (Pi.single b 1)) (R.D2r n b u R.η₀ z) u) ∧
      (∀ b, |R.Dr n u R.η₀ z (Pi.single b 1)| ≤
        (1 + Real.exp 1 / (β0 - βm)) * (Δ n b * maternEnv a βm β0 η0 L σ0sq εn n b z)) ∧
      (∀ b c, |R.D2r n b u R.η₀ z (Pi.single c 1)| ≤ (1 + Real.exp 1 / (β0 - βm)) *
        ((Δ n b * maternEnv a βm β0 η0 L σ0sq εn n b z) * (Δ n c * maternEnv a βm β0 η0 L σ0sq εn n c z))) := by
  intro R u hu z
  obtain ⟨hD⟩ := And.intro (maternRep_hasFDeriv a βm β0 ha hdm hmβ τ0 η0 L K xd Δ hΔ σ0sq hσ Me n u z) trivial
  have hs : 0 < β0 - βm := by linarith
  have hCb : 1 ≤ 1 + Real.exp 1 / (β0 - βm) := by
    have : 0 < Real.exp 1 / (β0 - βm) := div_pos (Real.exp_pos 1) hs
    linarith
  obtain ⟨hu0, hu1, hu2, hu3⟩ := hu
  refine ⟨hD.1, hD.2, ?_, ?_⟩
  · intro b
    cases z with
    | inl p =>
      show |symDr (Δ n 0) (2 * L n * Δ n 1) (Δ n 1 / (β0 - βm)) (β0 - βm) (Real.log (a η0 + ‖p.1‖ ^ 2)) u
        (Pi.single b 1)| ≤ _
      by_cases hb : b = 2
      · subst hb
        rw [symDr_apply, symGD_two, mul_zero, abs_zero]
        simp [maternEnv]
      · have h := abs_symDr_le (δ := Δ n) (Lv := L n) (l := Real.log (a η0 + ‖p.1‖ ^ 2)) (hΔ n 0) (hΔ n 1) hs
          hu0 hu1 hu2 (hε1 n) b hb
        have hm : maternEnv a βm β0 η0 L σ0sq εn n b (Sum.inl p) =
            fieldEnv (β0 - βm) (εn n) (L n) (Real.log (a η0 + ‖p.1‖ ^ 2)) := by simp [maternEnv, hb]
        rw [hm]
        have := mul_nonneg (hΔ n b).le (zero_le_one.trans (one_le_fieldEnv (l := Real.log (a η0 + ‖p.1‖ ^ 2))
          (Lv := L n) hs.le (hε0 n)))
        nlinarith
    | inr j =>
      change |Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 2| ≤ _
      by_cases hb : b = 2
      · subst hb
        have hm : maternEnv (d := d) a βm β0 η0 L σ0sq εn n 2 (Sum.inr j) = Real.exp 1 / σ0sq := by simp [maternEnv]
        rw [hm]
        rw [Pi.single_eq_same, mul_one]
        have hx : Real.exp (Δ n 2 / σ0sq * u 2) ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self _).trans hu3)
        have hc : 0 < Δ n 2 / σ0sq := div_pos (hΔ n 2) hσ
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hc]
        have e : Δ n 2 * (Real.exp 1 / σ0sq) = Real.exp 1 * (Δ n 2 / σ0sq) := by ring
        rw [e]
        have h1 : Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) ≤ Real.exp 1 * (Δ n 2 / σ0sq) :=
          mul_le_mul_of_nonneg_right hx hc.le
        have h2 : 0 ≤ Real.exp 1 * (Δ n 2 / σ0sq) := by positivity
        nlinarith
      · have h0 : (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 2 = 0 := Pi.single_eq_of_ne (Ne.symm hb) _
        rw [h0, mul_zero, abs_zero]
        have : 0 ≤ maternEnv (d := d) a βm β0 η0 L σ0sq εn n b (Sum.inr j) := by simp [maternEnv, hb]
        have := hΔ n b
        positivity
  · intro b c
    have hRnn : ∀ e : Fin (2 + 1), 0 ≤ Δ n e * maternEnv (d := d) a βm β0 η0 L σ0sq εn n e z := fun e => by
      refine mul_nonneg (hΔ n e).le ?_
      cases z with
      | inl p =>
        by_cases he : e = 2
        · simp [maternEnv, he]
        · simp only [maternEnv, Sum.elim_inl, he, ite_false]
          exact zero_le_one.trans (one_le_fieldEnv hs.le (hε0 n))
      | inr j =>
        by_cases he : e = 2
        · simp only [maternEnv, Sum.elim_inr, he, ite_true]; exact (div_pos (Real.exp_pos 1) hσ).le
        · simp [maternEnv, he]
    have hR0 : 0 ≤ (1 + Real.exp 1 / (β0 - βm)) * ((Δ n b * maternEnv (d := d) a βm β0 η0 L σ0sq εn n b z) *
        (Δ n c * maternEnv (d := d) a βm β0 η0 L σ0sq εn n c z)) :=
      mul_nonneg (zero_le_one.trans hCb) (mul_nonneg (hRnn b) (hRnn c))
    cases z with
    | inl p =>
      change |symD2r (Δ n 0) (2 * L n * Δ n 1) (Δ n 1 / (β0 - βm)) (β0 - βm) (Real.log (a η0 + ‖p.1‖ ^ 2)) b u
        (Pi.single c 1)| ≤ _
      by_cases h2 : c = 2 ∨ b = 2
      · rw [symD2r_two c b h2, abs_zero]; exact hR0
      · push Not at h2
        have h := abs_symD2r_le_env (δ := Δ n) (Lv := L n) (l := Real.log (a η0 + ‖p.1‖ ^ 2)) (hΔ n 0) (hΔ n 1) hs
          hu0 hu1 hu2 (hε0 n) (hε1 n) c b h2.1 h2.2
        have hmb : maternEnv (d := d) a βm β0 η0 L σ0sq εn n b (Sum.inl p) =
            fieldEnv (β0 - βm) (εn n) (L n) (Real.log (a η0 + ‖p.1‖ ^ 2)) := by simp [maternEnv, h2.2]
        have hmc : maternEnv (d := d) a βm β0 η0 L σ0sq εn n c (Sum.inl p) =
            fieldEnv (β0 - βm) (εn n) (L n) (Real.log (a η0 + ‖p.1‖ ^ 2)) := by simp [maternEnv, h2.1]
        rw [hmb, hmc]
        refine h.trans (le_of_eq ?_)
        ring
    | inr j =>
      by_cases hbc : b = 2 ∧ c = 2
      · obtain ⟨hb, hc⟩ := hbc
        subst hb; subst hc
        change |Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) *
          (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2| ≤ _
        have hm : maternEnv (d := d) a βm β0 η0 L σ0sq εn n 2 (Sum.inr j) = Real.exp 1 / σ0sq := by
          simp [maternEnv]
        rw [hm, Pi.single_eq_same, mul_one]
        have hx : Real.exp (Δ n 2 / σ0sq * u 2) ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self _).trans hu3)
        have hC : 0 < Δ n 2 / σ0sq := div_pos (hΔ n 2) hσ
        have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        rw [abs_of_pos (by positivity)]
        have e : Δ n 2 * (Real.exp 1 / σ0sq) * (Δ n 2 * (Real.exp 1 / σ0sq)) =
          Real.exp 1 * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by ring
        rw [e]
        have hCC : 0 < (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) := by positivity
        calc Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)
            = Real.exp (Δ n 2 / σ0sq * u 2) * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by ring
          _ ≤ Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := mul_le_mul_of_nonneg_right hx hCC.le
          _ ≤ 1 * (Real.exp 1 * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq))) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hCb (by positivity)
      · have h0 : R.D2r n b u R.η₀ (Sum.inr j) (Pi.single c 1) = 0 := by
          by_cases hb : b = 2
          · have hc : c ≠ 2 := fun hc => hbc ⟨hb, hc⟩
            subst hb
            change Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) *
              (Pi.single c (1 : ℝ) : Fin 3 → ℝ) 2 = 0
            rw [Pi.single_eq_of_ne (Ne.symm hc), mul_zero]
          · change (if b = 2 then _ else (0 : (Fin (2 + 1) → ℝ) →L[ℝ] ℝ)) (Pi.single c 1) = 0
            rw [ite_eq_right hb]; rfl
        rw [h0, abs_zero]; exact hR0

end Matern

end MLEJets.NlBeta
