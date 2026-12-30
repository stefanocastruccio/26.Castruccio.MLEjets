import MLEJets.Bridge.L2TailHS
import MLEJets.Bridge.L2ResSymbL4

/-!
# Hilbert–Schmidt growth bounds of `TailHSBody` with unbounded (log) envelopes

`lkTailHS_l2` (`MLEJets.Bridge.L2TailHS`) proves the two growth bounds of `TailHSBody`
(`tr N² ≤ C_g(1+‖u‖)²` and `tr (∂ᵥN)² ≤ C_g`) through `BddSymb` symbols: the envelopes `Mₐ` and the derivative
fields are bounded at each `n` (`RegEnv`, `BddOn`). For a Matérn family with unknown smoothness the envelope is
`Δ·log(a + |ω|²)`, unbounded. The bounds only use the Bessel inequality and `(a+b)² ≤ 2a² + 2b²` under the integral,
which hold for square-integrable symbols. This file restates them under `RegEnvL4`.

* `L2Rep.int_sq_le_of_abs_le_L4`: `∫g²Π ≤ 2∫a²Π + 2∫b²Π` for `|g| ≤ a + b`, `a²Π, b²Π ∈ L¹`;
* `L2Rep.int_sumM_sq_le_of`, `L2Rep.int_sumM_sq_le_L4`: `∫(∑ₐMₐ)²Π ≤ q(qC_M)` under (F4) and `Mₐ²Π ∈ L¹`
  (e.g. from `RegL4` or `RegEnvL4`);
* `L2Rep.int_sq_le_of_abs_le_mul`, `L2Rep.trace_chaosMat_comp_sq_le_int`, `L2Rep.trace_sandwich_env_sq_le`:
  envelope-free forms at the base point `H₁ = {η₀}` (`tr N'² ≤ c₁⁻²∫r²Π`, `tr(∂ᵥN)² ≤ c₁⁻⁴‖v‖²∫(∑Mₐ)²Π`);
* **`L2Rep.trace_chaosMat_comp_sq_le_L4`**: `tr N'² ≤ c₁⁻²(2K²C_w + 2Q_M)(1+‖u‖)²` for the reparametrized data,
  from the pointwise symbol bound `|r| ≤ Kw(ρ) + ‖u‖∑Mₐ` (the `(b)` input of `TailHSBody`);
* **`L2Rep.trace_sandwich_l2Mat_sq_le_L4`**: `tr (S⁻¹Q(ΠDΠ)QᵀS⁻¹)² ≤ c₁⁻⁴∫D²Π` for a square-integrable derivative
  symbol `D` (the `(c)` input: `dirMat Np' v` has this form), and
  **`L2Rep.int_der_sq_le_L4`**: `∫D²Π ≤ 2‖v₁‖²Q_M + 2c²C_w` from `|D| ≤ ‖v₁‖∑Mₐ + c·w(ρ)`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis AsymptoticStats MLEJets.DeriveSup MLEJets.DeriveRes

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- **`∫g²Π ≤ 2∫a²Π + 2∫b²Π`** when `|g| ≤ a + b`, with `a²Π`, `b²Π` integrable (no boundedness);
`g²Π` is then integrable. -/
lemma int_sq_le_of_abs_le_L4 {n : ℕ} {g a b : X → ℝ} (hgm : AEStronglyMeasurable g (R.ν n))
    (ia : Integrable (fun x => a x ^ 2 * chrW (R.φ n) x) (R.ν n))
    (ib : Integrable (fun x => b x ^ 2 * chrW (R.φ n) x) (R.ν n)) (hg : ∀ x, |g x| ≤ a x + b x) :
    Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤
      2 * ∫ x, a x ^ 2 * chrW (R.φ n) x ∂R.ν n + 2 * ∫ x, b x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  have hpt : ∀ x, g x ^ 2 * chrW (R.φ n) x ≤ 2 * (a x ^ 2 * chrW (R.φ n) x) + 2 * (b x ^ 2 * chrW (R.φ n) x) :=
    fun x => by
      have h1 : g x ^ 2 ≤ (a x + b x) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
      have h2 : (a x + b x) ^ 2 ≤ 2 * a x ^ 2 + 2 * b x ^ 2 := by nlinarith [sq_nonneg (a x - b x)]
      have hc := chrW_nonneg (R.φ n) x
      nlinarith
  have iab := (ia.const_mul 2).add (ib.const_mul 2)
  have ig : Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    iab.mono' ((hgm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]
      exact hpt x)
  refine ⟨ig, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ia.const_mul 2) (ib.const_mul 2)]
  exact integral_mono ig iab hpt

/-- **`∫(∑ₐMₐ)²Π ≤ q(qC_M)`** ((F4), unbounded envelopes with `Mₐ²Π ∈ L¹`), with integrability. -/
lemma int_sumM_sq_le_of (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n)) :
    ∃ Qm, 0 ≤ Qm ∧ ∀ᶠ n in atTop, Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm := by
  obtain ⟨CM, hCM⟩ := h4.2.1
  refine ⟨q * (q * |CM|), by positivity, ?_⟩
  filter_upwards [hCM, hI] with n hCMn iM
  have iS : Integrable (fun x => (q : ℝ) * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    (integrable_finsetSum _ fun a _ => iM a).const_mul _
  have hpt : ∀ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ≤ (q : ℝ) * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x :=
    fun x => by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun a => R.M n a x)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have := mul_le_mul_of_nonneg_right h (chrW_nonneg (R.φ n) x)
      calc _ ≤ _ := this
        _ = _ := by rw [mul_assoc, Finset.sum_mul]
  have hSm : AEStronglyMeasurable (fun x => ∑ a, R.M n a x) (R.ν n) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => hMm n a
  have ig : Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    iS.mono' ((hSm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]
      exact hpt x)
  refine ⟨ig, ?_⟩
  calc ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, (q : ℝ) * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := integral_mono ig iS hpt
    _ = q * ∑ a, ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => iM a]
    _ ≤ q * ∑ _a : Fin q, |CM| := by
        gcongr with a; exact (hCMn a).trans (le_abs_self _)
    _ = q * (q * |CM|) := by simp

/-- `int_sumM_sq_le_of` under `RegEnvL4`. -/
lemma int_sumM_sq_le_L4 {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnvL4 w) :
    ∃ Qm, 0 ≤ Qm ∧ ∀ᶠ n in atTop, Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm :=
  R.int_sumM_sq_le_of h4 hreg.2.2.1 (hreg.2.2.2.mono fun n hn a => (hn a).1)

/-- `∫(c·h)²Π = c²∫h²Π`, and integrability of `(c·h)²Π` from that of `h²Π`. -/
lemma integrable_const_mul_sq {n : ℕ} (c : ℝ) {h : X → ℝ}
    (ih : Integrable (fun x => h x ^ 2 * chrW (R.φ n) x) (R.ν n)) :
    Integrable (fun x => (c * h x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
  (ih.const_mul (c ^ 2)).congr (ae_of_all _ fun x => by ring)

/-- `w(ρ)²Π ∈ L¹` (`0 ≤ w ≤ 1`). -/
lemma integrable_wsq_L4 {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnvL4 w) (n : ℕ) :
    Integrable (fun x => w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
  integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq_L4 hw hreg n)

/-- **`∫g²Π ≤ (2K²C_w + 2Q_M)(1+t)²`** for `|g| ≤ Kw(ρ) + t∑ₐMₐ`, `t ≥ 0`, with `∫w(ρ)²Π ≤ C_w`,
`∫(∑Mₐ)²Π ≤ Q_M`. -/
lemma int_sq_le_growth_L4 {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnvL4 w) {n : ℕ} {g : X → ℝ}
    (hgm : AEStronglyMeasurable g (R.ν n)) {K t Cw Qm : ℝ} (ht : 0 ≤ t)
    (hCw : ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cw)
    (iS : Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n))
    (hQm : ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm) (hQm0 : 0 ≤ Qm)
    (hg : ∀ x, |g x| ≤ K * w (R.ρ n x) + t * ∑ a, R.M n a x) :
    Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ (2 * (K ^ 2 * |Cw|) + 2 * Qm) * (1 + t) ^ 2 := by
  have iw := R.integrable_wsq_L4 hw hreg n
  obtain ⟨ig, h3⟩ := R.int_sq_le_of_abs_le_L4 hgm (R.integrable_const_mul_sq K iw)
    (R.integrable_const_mul_sq t iS) hg
  refine ⟨ig, ?_⟩
  rw [R.int_const_mul_sq n K (fun x => w (R.ρ n x)), R.int_const_mul_sq n t] at h3
  have e1 : K ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ K ^ 2 * |Cw| :=
    mul_le_mul_of_nonneg_left (hCw.trans (le_abs_self _)) (sq_nonneg _)
  have e2 : t ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ t ^ 2 * Qm :=
    mul_le_mul_of_nonneg_left hQm (sq_nonneg _)
  have e3 : 0 ≤ K ^ 2 * |Cw| := by positivity
  nlinarith [sq_nonneg t]

/-- **The `(b)` bound of `TailHSBody`, unbounded envelopes**: for the reparametrized data `C' = C.comp ψ 0`,
`ψ(p) = Lp + η₀`, at `(u, p)` with (F1) `c₁ ≤ 1 + λᵢ(ΠR_{u,ψ p}Π)` and the pointwise symbol bound
`|r_{u,ψ p}| ≤ Kw(ρ) + ‖u‖∑ₐMₐ`, `tr N'² ≤ c₁⁻²(2K²C_w + 2Q_M)(1+‖u‖)²`. -/
theorem trace_chaosMat_comp_sq_le_L4 {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] N) {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnvL4 w) {n : ℕ} {u : Fin q → ℝ} {p : P}
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u (L p + C.η₀))).eigenvalues i)
    (hrm : AEStronglyMeasurable (R.r n u (L p + C.η₀)) (R.ν n)) {K Cw Qm : ℝ}
    (hCw : ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cw)
    (iS : Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n))
    (hQm : ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm) (hQm0 : 0 ≤ Qm)
    (hpt : ∀ x, |R.r n u (L p + C.η₀) x| ≤ K * w (R.ρ n x) + ‖u‖ * ∑ a, R.M n a x) :
    ((C.comp (fun p => L p + C.η₀) 0).chaosMat n u p * (C.comp (fun p => L p + C.η₀) 0).chaosMat n u p).trace ≤
      c₁⁻¹ ^ 2 * (2 * (K ^ 2 * |Cw|) + 2 * Qm) * (1 + ‖u‖) ^ 2 := by
  have hQ : IsOrth (C.wh n C.η₀ * V n) := (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  have h1 := trace_chaosMat_sq_le_gen (C' := C.comp (fun p => L p + C.η₀) 0) hQ (l2Mat_isHermitian _ _) hc₁ hsp
    (L2Rep.St_comp_eq hW hη L n u p)
  obtain ⟨ig, h3⟩ := R.int_sq_le_growth_L4 hw hreg hrm (norm_nonneg u) hCw iS hQm hQm0 hpt
  have h2 := R.hs2_l2Mat_le_of_sq hrm ig
  calc _ ≤ c₁⁻¹ ^ 2 * hs2 (l2Mat (R.ν n) (R.φ n) (R.r n u (L p + C.η₀))) := h1
    _ ≤ c₁⁻¹ ^ 2 * ((2 * (K ^ 2 * |Cw|) + 2 * Qm) * (1 + ‖u‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = _ := by ring

/-- **The `(c)` bound of `TailHSBody`, unbounded symbols**: for `S = Q(I + ΠR Π)Qᵀ` with (F1) and a
square-integrable derivative symbol `D`, `tr (S⁻¹Q(ΠDΠ)QᵀS⁻¹)² ≤ c₁⁻⁴∫D²Π`. -/
theorem trace_sandwich_l2Mat_sq_le_L4 {n : ℕ} {S Q : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hQ : IsOrth Q)
    {g D : X → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) g).eigenvalues i)
    (hS : S = cj Q (1 + l2Mat (R.ν n) (R.φ n) g)) (hDm : AEStronglyMeasurable D (R.ν n))
    (iD : Integrable (fun x => D x ^ 2 * chrW (R.φ n) x) (R.ν n)) :
    ((S⁻¹ * cj Q (l2Mat (R.ν n) (R.φ n) D) * S⁻¹) * (S⁻¹ * cj Q (l2Mat (R.ν n) (R.φ n) D) * S⁻¹)).trace ≤
      c₁⁻¹ ^ 4 * ∫ x, D x ^ 2 * chrW (R.φ n) x ∂R.ν n :=
  (trace_sandwich_sq_le_gen hQ (l2Mat_isHermitian _ _) (l2Mat_transpose _ _) hc₁ hsp hS).trans
    (mul_le_mul_of_nonneg_left (R.hs2_l2Mat_le_of_sq hDm iD) (by positivity))

/-- **`∫D²Π ≤ (2Q_M + 2c²C_w)(1 + t)²`** for a derivative symbol with `|D| ≤ t∑ₐMₐ + c·w(ρ)` (the form of
`abs_der_apply_le` with `t = ‖v₁‖`, `c = ‖L_f∘L‖‖v₂‖`); with `t ≤ 1` this is the uniform bound of `(c)`. -/
lemma int_der_sq_le_L4 {w : ℝ → ℝ} (hw : R.HW w) (hreg : R.RegEnvL4 w) {n : ℕ} {D : X → ℝ}
    (hDm : AEStronglyMeasurable D (R.ν n)) {c t Cw Qm : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hCw : ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cw)
    (iS : Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n))
    (hQm : ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm) (hQm0 : 0 ≤ Qm)
    (hD : ∀ x, |D x| ≤ t * ∑ a, R.M n a x + c * w (R.ρ n x)) :
    Integrable (fun x => D x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    ∫ x, D x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ 4 * (2 * (c ^ 2 * |Cw|) + 2 * Qm) := by
  obtain ⟨ig, h⟩ := R.int_sq_le_growth_L4 hw hreg hDm ht hCw iS hQm hQm0 (K := c)
    (fun x => (hD x).trans (le_of_eq (add_comm _ _)))
  refine ⟨ig, h.trans ?_⟩
  have h0 : 0 ≤ 2 * (c ^ 2 * |Cw|) + 2 * Qm := by positivity
  have : (1 + t) ^ 2 ≤ 4 := by nlinarith
  nlinarith

/-! ### Base point `H₁ = {η₀}`: envelope-free forms -/

/-- `∫g²Π ≤ t²∫S²Π` when `|g| ≤ t·S`, `S²Π ∈ L¹` (no weight `w`); `g²Π` is then integrable. -/
lemma int_sq_le_of_abs_le_mul {n : ℕ} {g S : X → ℝ} {t : ℝ} (hgm : AEStronglyMeasurable g (R.ν n))
    (iS : Integrable (fun x => S x ^ 2 * chrW (R.φ n) x) (R.ν n)) (hg : ∀ x, |g x| ≤ t * S x) :
    Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ t ^ 2 * ∫ x, S x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  have hpt : ∀ x, g x ^ 2 * chrW (R.φ n) x ≤ t ^ 2 * (S x ^ 2 * chrW (R.φ n) x) := fun x => by
    have h1 : g x ^ 2 ≤ (t * S x) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    have hc := chrW_nonneg (R.φ n) x
    nlinarith
  have ig : Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    (iS.const_mul (t ^ 2)).mono' ((hgm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]
        exact hpt x)
  refine ⟨ig, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono ig (iS.const_mul _) hpt

/-- **`(b)` at a point, integral form**: `tr N'² ≤ c₁⁻²∫r²Π` for the reparametrized data, for a square-integrable
symbol `r_{u,ψ p}` with (F1). -/
theorem trace_chaosMat_comp_sq_le_int {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] N) {n : ℕ} {u : Fin q → ℝ} {p : P} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u (L p + C.η₀))).eigenvalues i)
    (hrm : AEStronglyMeasurable (R.r n u (L p + C.η₀)) (R.ν n))
    (ir : Integrable (fun x => R.r n u (L p + C.η₀) x ^ 2 * chrW (R.φ n) x) (R.ν n)) :
    ((C.comp (fun p => L p + C.η₀) 0).chaosMat n u p * (C.comp (fun p => L p + C.η₀) 0).chaosMat n u p).trace ≤
      c₁⁻¹ ^ 2 * ∫ x, R.r n u (L p + C.η₀) x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  have hQ : IsOrth (C.wh n C.η₀ * V n) := (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  exact (trace_chaosMat_sq_le_gen (C' := C.comp (fun p => L p + C.η₀) 0) hQ (l2Mat_isHermitian _ _) hc₁ hsp
    (L2Rep.St_comp_eq hW hη L n u p)).trans
    (mul_le_mul_of_nonneg_left (R.hs2_l2Mat_le_of_sq hrm ir) (by positivity))

/-- **`(c)` at a point, envelope form**: for `S = Q(I + ΠRΠ)Qᵀ` with (F1) and a derivative symbol with
`|D| ≤ t·S_M`, `S_M²Π ∈ L¹`, `tr (S⁻¹Q(ΠDΠ)QᵀS⁻¹)² ≤ c₁⁻⁴t²∫S_M²Π`. With `S_M = ∑ₐMₐ`, `t = ‖v‖` (the bound
`|∂ᵥr| ≤ ‖v‖∑ₐMₐ` of (E)) this is the uniform `tr (∂ᵢN)² ≤ C_g` of `TailHSBody` at `H₁ = {η₀}`. -/
theorem trace_sandwich_env_sq_le {n : ℕ} {S Q : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hQ : IsOrth Q)
    {g D SM : X → ℝ} {c₁ t : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) g).eigenvalues i)
    (hS : S = cj Q (1 + l2Mat (R.ν n) (R.φ n) g)) (hDm : AEStronglyMeasurable D (R.ν n))
    (iS : Integrable (fun x => SM x ^ 2 * chrW (R.φ n) x) (R.ν n)) (hD : ∀ x, |D x| ≤ t * SM x) :
    ((S⁻¹ * cj Q (l2Mat (R.ν n) (R.φ n) D) * S⁻¹) * (S⁻¹ * cj Q (l2Mat (R.ν n) (R.φ n) D) * S⁻¹)).trace ≤
      c₁⁻¹ ^ 4 * (t ^ 2 * ∫ x, SM x ^ 2 * chrW (R.φ n) x ∂R.ν n) := by
  obtain ⟨iD, h⟩ := R.int_sq_le_of_abs_le_mul hDm iS hD
  exact (R.trace_sandwich_l2Mat_sq_le_L4 hQ hc₁ hsp hS hDm iD).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

/-- **`(b)` at a point, compressed-symbol form**: `tr N'² ≤ c₁⁻²tr(Eₙ(u,ψp)²)` for the reparametrized data under
(F1) at `(u, ψp)`. -/
theorem trace_chaosMat_comp_sq_le_Eη {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] N) {n : ℕ} {u : Fin q → ℝ} {p : P} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u (L p + C.η₀))).eigenvalues i) :
    ((C.comp (fun p => L p + C.η₀) 0).chaosMat n u p * (C.comp (fun p => L p + C.η₀) 0).chaosMat n u p).trace ≤
      c₁⁻¹ ^ 2 * (R.Eη n u (L p + C.η₀) * R.Eη n u (L p + C.η₀)).trace := by
  have hQ : IsOrth (C.wh n C.η₀ * V n) := (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  have h := trace_chaosMat_sq_le_gen (C' := C.comp (fun p => L p + C.η₀) 0) hQ (l2Mat_isHermitian _ _) hc₁ hsp
    (L2Rep.St_comp_eq hW hη L n u p)
  rwa [hs2_of_symm (l2Mat_transpose _ _)] at h

end L2Rep

end MLEJets.Bridge
