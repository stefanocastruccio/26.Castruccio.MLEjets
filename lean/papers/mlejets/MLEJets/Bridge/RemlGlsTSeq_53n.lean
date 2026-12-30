import MLEJets.Bridge.RemlGlsT_53n

/-!
# the GLS form `T` is continuous in probability along whitened perturbations

For `Σ₀ = VVᵀ` and `Sᵢ = V(I+Eᵢ)Vᵀ` with the spectra of `I+Eᵢ` in `[c,C]` (`c > 0`):

* `R53n.specFun_smul_53n`, `R53n.inv_norm_le_53n` (`‖(I+E)⁻¹‖ ≤ c⁻¹`), `R53n.inv_loewner_53n`
  (`(I+E)⁻² ⪯ (2/c)(I+E)⁻¹`), `R53n.one_le_inv_53n` (`I ⪯ 2C(I+E)⁻¹`): spectral facts;
* `R53n.whiten_hyp_53n`: the three Loewner hypotheses of `prob_glsT_sub_ge_le_53n` for `Rᵢ = Sᵢ⁻¹`, with
  `κ = 2/c`, `ρ = 2Cd²`, `ρ' = 2Cd`, `d = ‖(I+E₁)⁻¹ − (I+E₂)⁻¹‖ ≤ c⁻²‖E₁ − E₂‖`;
* **`R53n.glsT_sub_tendsto_53n`**: if `‖E₁ₙ − E₂ₙ‖ → 0`, then `T(S₁ₙ, y) − T(S₂ₙ, y) → 0` in `N(0,Σ₀ₙ)`-probability
  (no Hilbert–Schmidt information: `T` has rank `r₀`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53n

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory GaussianLean
open AsymptoticStats (specFun specFun_mul specFun_sub norm_specFun inv_one_add_eq_specFun posDef_specFun specFun_one
  isHermitian_specFun)
open scoped ENNReal Matrix.Norms.L2Operator

section Spectral

variable {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ}

/-- `a • f(E) = (a f)(E)`. -/
lemma specFun_smul_53n (hE : E.IsHermitian) (a : ℝ) (f : ℝ → ℝ) :
    a • specFun hE f = specFun hE (fun x => a * f x) := by
  unfold specFun
  have e : (fun i => a * f (hE.eigenvalues i)) = a • fun i => f (hE.eigenvalues i) := by
    funext i; simp
  rw [e, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

variable (hE : E.IsHermitian) {c C : ℝ} (hc : 0 < c)
  (hsp : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C)
include hE hc hsp

lemma ne_zero_53n : ∀ i, 1 + hE.eigenvalues i ≠ 0 := fun i => (lt_of_lt_of_le hc (hsp i).1).ne'

/-- `‖(I+E)⁻¹‖ ≤ c⁻¹`. -/
lemma inv_norm_le_53n : ‖(1 + E)⁻¹‖ ≤ c⁻¹ := by
  rw [inv_one_add_eq_specFun hE (ne_zero_53n hE hc hsp), norm_specFun]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hc.le)).2 fun i => ?_
  have h1 := (hsp i).1
  have hp : 0 < 1 + hE.eigenvalues i := lt_of_lt_of_le hc h1
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  exact inv_anti₀ hc h1

/-- `(2/c)(I+E)⁻¹ − (I+E)⁻²` is positive semidefinite. -/
lemma inv_loewner_53n : ((2 / c) • (1 + E)⁻¹ - (1 + E)⁻¹ * (1 + E)⁻¹).PosSemidef := by
  rw [inv_one_add_eq_specFun hE (ne_zero_53n hE hc hsp), specFun_mul, specFun_smul_53n, specFun_sub]
  refine (posDef_specFun hE fun i => ?_).posSemidef
  have h1 := (hsp i).1
  have hp : 0 < 1 + hE.eigenvalues i := lt_of_lt_of_le hc h1
  set f := (1 + hE.eigenvalues i)⁻¹
  have hf : 0 < f := inv_pos.2 hp
  have hfc : f ≤ c⁻¹ := inv_anti₀ hc h1
  show 0 < 2 / c * f - f * f
  have : f * f ≤ c⁻¹ * f := mul_le_mul_of_nonneg_right hfc hf.le
  have e : 2 / c * f = 2 * (c⁻¹ * f) := by rw [div_eq_mul_inv]; ring
  have : 0 < c⁻¹ * f := mul_pos (inv_pos.2 hc) hf
  linarith

/-- `2C(I+E)⁻¹ − I` is positive semidefinite. -/
lemma one_le_inv_53n : ((2 * C) • (1 + E)⁻¹ - 1).PosSemidef := by
  rw [inv_one_add_eq_specFun hE (ne_zero_53n hE hc hsp), specFun_smul_53n, ← specFun_one hE, specFun_sub]
  refine (posDef_specFun hE fun i => ?_).posSemidef
  have h1 := (hsp i).1
  have h2 := (hsp i).2
  have hp : 0 < 1 + hE.eigenvalues i := lt_of_lt_of_le hc h1
  show 0 < 2 * C * (1 + hE.eigenvalues i)⁻¹ - 1
  have : 1 ≤ C * (1 + hE.eigenvalues i)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp]; linarith
  linarith

end Spectral

section Whiten

variable {k : ℕ}

/-- `(V A Vᵀ)⁻¹ = (V⁻¹)ᵀ A⁻¹ V⁻¹`. -/
lemma inv_congr_53n (V A : Matrix (Fin k) (Fin k) ℝ) : (V * A * Vᵀ)⁻¹ = (V⁻¹)ᵀ * A⁻¹ * V⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]

/-- `V⁻¹ (VVᵀ) (V⁻¹)ᵀ = I`. -/
lemma whiten_one_53n {V : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) : V⁻¹ * (V * Vᵀ) * (V⁻¹)ᵀ = 1 := by
  have hVt : IsUnit Vᵀ.det := by rwa [det_transpose]
  rw [transpose_nonsing_inv, show V⁻¹ * (V * Vᵀ) * Vᵀ⁻¹ = (V⁻¹ * V) * (Vᵀ * Vᵀ⁻¹) by
    simp only [Matrix.mul_assoc], nonsing_inv_mul _ hV, mul_nonsing_inv _ hVt, Matrix.one_mul]

/-- **The Loewner hypotheses of `prob_glsT_sub_ge_le_53n` in whitened coordinates** (`Σ₀ = VVᵀ`,
`Sᵢ = V(I+Eᵢ)Vᵀ`, `Rᵢ = Sᵢ⁻¹`, `d = ‖(I+E₁)⁻¹ − (I+E₂)⁻¹‖`). -/
theorem whiten_hyp_53n {V E₁ E₂ : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (h₁ : E₁.IsHermitian)
    (h₂ : E₂.IsHermitian) {c C : ℝ} (hc : 0 < c)
    (hsp₁ : ∀ i, c ≤ 1 + h₁.eigenvalues i ∧ 1 + h₁.eigenvalues i ≤ C)
    (hsp₂ : ∀ i, c ≤ 1 + h₂.eigenvalues i ∧ 1 + h₂.eigenvalues i ≤ C) :
    ((2 / c) • (V * (1 + E₂) * Vᵀ)⁻¹ - (V * (1 + E₂) * Vᵀ)⁻¹ * (V * Vᵀ) * (V * (1 + E₂) * Vᵀ)⁻¹).PosSemidef ∧
    ((2 * C * ‖(1 + E₁)⁻¹ - (1 + E₂)⁻¹‖ ^ 2) • (V * (1 + E₂) * Vᵀ)⁻¹ -
      ((V * (1 + E₁) * Vᵀ)⁻¹ - (V * (1 + E₂) * Vᵀ)⁻¹) * (V * Vᵀ) *
        ((V * (1 + E₁) * Vᵀ)⁻¹ - (V * (1 + E₂) * Vᵀ)⁻¹)).PosSemidef ∧
    (∀ v : Fin k → ℝ, |v ⬝ᵥ ((V * (1 + E₁) * Vᵀ)⁻¹ - (V * (1 + E₂) * Vᵀ)⁻¹) *ᵥ v| ≤
      (2 * C * ‖(1 + E₁)⁻¹ - (1 + E₂)⁻¹‖) * (v ⬝ᵥ (V * (1 + E₂) * Vᵀ)⁻¹ *ᵥ v)) ∧
    ‖(1 + E₁)⁻¹ - (1 + E₂)⁻¹‖ ≤ c⁻¹ * ‖E₁ - E₂‖ * c⁻¹ := by
  set W := V⁻¹
  set A₁ := (1 + E₁)⁻¹
  set A₂ := (1 + E₂)⁻¹
  set D := A₁ - A₂
  have hW : W * (V * Vᵀ) * Wᵀ = 1 := whiten_one_53n hV
  have e₁ : (V * (1 + E₁) * Vᵀ)⁻¹ = Wᵀ * A₁ * W := inv_congr_53n V _
  have e₂ : (V * (1 + E₂) * Vᵀ)⁻¹ = Wᵀ * A₂ * W := inv_congr_53n V _
  have eD : Wᵀ * A₁ * W - Wᵀ * A₂ * W = Wᵀ * D * W := by simp only [D, Matrix.mul_sub, Matrix.sub_mul]
  have hsand : ∀ X Y : Matrix (Fin k) (Fin k) ℝ, Wᵀ * X * W * (V * Vᵀ) * (Wᵀ * Y * W) = Wᵀ * (X * Y) * W := by
    intro X Y
    calc Wᵀ * X * W * (V * Vᵀ) * (Wᵀ * Y * W) = Wᵀ * X * (W * (V * Vᵀ) * Wᵀ) * Y * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hA₁s : A₁ᵀ = A₁ := by
    have hh : A₁.IsHermitian := by
      rw [show A₁ = _ from inv_one_add_eq_specFun h₁ (ne_zero_53n h₁ hc hsp₁)]
      exact isHermitian_specFun h₁ _
    simpa [conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hA₂s : A₂ᵀ = A₂ := by
    have hh : A₂.IsHermitian := by
      rw [show A₂ = _ from inv_one_add_eq_specFun h₂ (ne_zero_53n h₂ hc hsp₂)]
      exact isHermitian_specFun h₂ _
    simpa [conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hDs : Dᵀ = D := by simp [D, transpose_sub, hA₁s, hA₂s]
  -- norm of `D`
  have hDn : ‖D‖ ≤ c⁻¹ * ‖E₁ - E₂‖ * c⁻¹ := by
    have hu₁ : IsUnit (1 + E₁).det := by
      rw [AsymptoticStats.one_add_eq_specFun h₁, AsymptoticStats.det_specFun]
      exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_53n h₁ hc hsp₁ i)
    have hu₂ : IsUnit (1 + E₂).det := by
      rw [AsymptoticStats.one_add_eq_specFun h₂, AsymptoticStats.det_specFun]
      exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_53n h₂ hc hsp₂ i)
    have eq : D = A₁ * (E₂ - E₁) * A₂ := by
      have : E₂ - E₁ = (1 + E₂) - (1 + E₁) := by abel
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu₂, Matrix.mul_one,
        nonsing_inv_mul _ hu₁, Matrix.one_mul]
    rw [eq]
    calc ‖A₁ * (E₂ - E₁) * A₂‖ ≤ ‖A₁ * (E₂ - E₁)‖ * ‖A₂‖ := l2_opNorm_mul _ _
      _ ≤ (‖A₁‖ * ‖E₂ - E₁‖) * ‖A₂‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (c⁻¹ * ‖E₁ - E₂‖) * c⁻¹ := by
          rw [norm_sub_rev]
          gcongr
          · exact inv_norm_le_53n h₁ hc hsp₁
          · exact inv_norm_le_53n h₂ hc hsp₂
  have hI₂ := one_le_inv_53n h₂ hc hsp₂
  refine ⟨?_, ?_, ?_, hDn⟩
  · rw [e₂, hsand]
    have := posSemidef_congr' (inv_loewner_53n h₂ hc hsp₂) W
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this
  · rw [e₁, e₂, eD, hsand]
    have hDD : (‖D‖ ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) - D * D).PosSemidef := by
      have hs : (D * D)ᵀ = D * D := by rw [transpose_mul, hDs]
      refine (AsymptoticStats.Contrast.posSemidef_of_opNorm_le hs ?_).1
      calc ‖D * D‖ ≤ ‖D‖ * ‖D‖ := l2_opNorm_mul _ _
        _ = ‖D‖ ^ 2 := by ring
    have hsum : ((2 * C * ‖D‖ ^ 2) • A₂ - D * D).PosSemidef := by
      have h3 := hI₂.smul (sq_nonneg ‖D‖)
      have := h3.add hDD
      have e : ‖D‖ ^ 2 • ((2 * C) • A₂ - 1) + (‖D‖ ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) - D * D) =
          (2 * C * ‖D‖ ^ 2) • A₂ - D * D := by
        rw [smul_sub, smul_smul, sub_add_sub_cancel]
        congr 2; ring
      rwa [e] at this
    have := posSemidef_congr' hsum W
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this
  · intro v
    rw [e₁, e₂, eD]
    have q1 : v ⬝ᵥ (Wᵀ * D * W) *ᵥ v = (W *ᵥ v) ⬝ᵥ D *ᵥ (W *ᵥ v) := by
      have := dot_conj_53n Wᵀ D v
      rw [transpose_transpose] at this; exact this.symm
    have q2 : v ⬝ᵥ (Wᵀ * A₂ * W) *ᵥ v = (W *ᵥ v) ⬝ᵥ A₂ *ᵥ (W *ᵥ v) := by
      have := dot_conj_53n Wᵀ A₂ v
      rw [transpose_transpose] at this; exact this.symm
    rw [q1, q2]
    set x := W *ᵥ v
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i)
    have h1 : |x ⬝ᵥ D *ᵥ x| ≤ ‖D‖ * (x ⬝ᵥ x) := abs_dotProduct_mulVec_le_opNorm D x
    have h2 : x ⬝ᵥ x ≤ 2 * C * (x ⬝ᵥ A₂ *ᵥ x) := by
      have := quad_nonneg_53n hI₂ x
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
      linarith
    calc |x ⬝ᵥ D *ᵥ x| ≤ ‖D‖ * (x ⬝ᵥ x) := h1
      _ ≤ ‖D‖ * (2 * C * (x ⬝ᵥ A₂ *ᵥ x)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 * C * ‖D‖ * (x ⬝ᵥ A₂ *ᵥ x) := by ring

/-- `V(I+E)Vᵀ ≻ 0` for `V` invertible and the spectrum of `I+E` positive. -/
lemma posDef_congr_53n {V E : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (hE : E.IsHermitian) {c C : ℝ}
    (hc : 0 < c) (hsp : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) :
    (V * (1 + E) * Vᵀ).PosDef := by
  have hA : (1 + E).PosDef := by
    rw [AsymptoticStats.one_add_eq_specFun hE]
    exact posDef_specFun hE fun i => lt_of_lt_of_le hc (hsp i).1
  have hinj : Function.Injective (Vᵀ).mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, det_transpose]; exact hV
  simpa using AsymptoticStats.posDef_AtSA hA hinj

end Whiten

section Seq

variable {m : ℕ → ℕ} {r : ℕ}

/-- **The GLS form along vanishing whitened perturbations, one-sided** (`Σ₀ₙ = VₙVₙᵀ`,
`Sᵢₙ = Vₙ(I+Eᵢₙ)Vₙᵀ`, spectra in `[c,C]` eventually, `‖E₁ₙ − E₂ₙ‖ → 0`). -/
theorem glsT_sub_tendsto_53n (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (hV : ∀ n, IsUnit (V n).det)
    (E₁ E₂ : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (h₁ : ∀ n, (E₁ n).IsHermitian) (h₂ : ∀ n, (E₂ n).IsHermitian)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hsp : ∀ᶠ n in atTop, (∀ i, c ≤ 1 + (h₁ n).eigenvalues i ∧ 1 + (h₁ n).eigenvalues i ≤ C) ∧
      (∀ i, c ≤ 1 + (h₂ n).eigenvalues i ∧ 1 + (h₂ n).eigenvalues i ≤ C))
    (hδ : Tendsto (fun n => ‖E₁ n - E₂ n‖) atTop (𝓝 0)) (M : ∀ n, Matrix (Fin (m n)) (Fin r) ℝ)
    (hM : ∀ n, Function.Injective (M n).mulVec) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => multivariateGaussian 0 (V n * (V n)ᵀ) {y : EuclideanSpace ℝ (Fin (m n)) |
      ε ≤ glsT_53n (V n * (1 + E₂ n) * (V n)ᵀ)⁻¹ (M n) y.ofLp -
        glsT_53n (V n * (1 + E₁ n) * (V n)ᵀ)⁻¹ (M n) y.ofLp}) atTop (𝓝 0) := by
  set d : ℕ → ℝ := fun n => ‖(1 + E₁ n)⁻¹ - (1 + E₂ n)⁻¹‖ with hd
  set l : ℕ → ℝ := fun n => d n + 1 / ((n : ℝ) + 1) with hl
  have hd0 : ∀ n, 0 ≤ d n := fun n => norm_nonneg _
  have hl0 : ∀ n, 0 < l n := fun n => add_pos_of_nonneg_of_pos (hd0 n) (by positivity)
  have hdt : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hd0) ?_ (by simpa using (hδ.const_mul c⁻¹).mul_const c⁻¹)
    filter_upwards [hsp] with n hn
    exact (whiten_hyp_53n (hV n) (h₁ n) (h₂ n) hc hn.1 hn.2).2.2.2
  have hlt : Tendsto l atTop (𝓝 0) := by
    have := hdt.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at this
    exact this
  set b : ℕ → ℝ := fun n => ((l n + 2 * C * d n) * ((2 / c) * r) + (l n)⁻¹ * ((2 * C * d n ^ 2) * r)) / ε
  set b' : ℕ → ℝ := fun n => ((l n + 2 * C * d n) * ((2 / c) * r) + (2 * C * d n) * r) / ε
  have hbb : ∀ n, b n ≤ b' n := fun n => by
    simp only [b, b']
    refine div_le_div_of_nonneg_right ?_ hε.le
    have hdl : d n ≤ l n := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [l]; linarith
    have : (l n)⁻¹ * ((2 * C * d n ^ 2) * r) ≤ (2 * C * d n) * r := by
      rw [inv_mul_le_iff₀ (hl0 n)]
      have h0 : 0 ≤ 2 * C * d n * r := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hdl h0]
    linarith
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [b]
    have := hl0 n
    have := hd0 n
    positivity
  have hb't : Tendsto b' atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => l n + 2 * C * d n) atTop (𝓝 0) := by simpa using hlt.add (hdt.const_mul (2 * C))
    have h2 : Tendsto (fun n => 2 * C * d n) atTop (𝓝 0) := by simpa using hdt.const_mul (2 * C)
    have := ((h1.mul_const ((2 / c) * r)).add (h2.mul_const (r : ℝ))).div_const ε
    simpa using this
  have hbt : Tendsto b atTop (𝓝 0) := squeeze_zero hb0 hbb hb't
  have hE : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hbt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hsp] with n hn
  obtain ⟨k1, k2, k3, -⟩ := whiten_hyp_53n (hV n) (h₁ n) (h₂ n) hc hn.1 hn.2
  have hS₁ := posDef_congr_53n (hV n) (h₁ n) hc hn.1
  have hS₂ := posDef_congr_53n (hV n) (h₂ n) hc hn.2
  have hS₀ : (V n * (V n)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (V n)
  exact prob_glsT_sub_ge_le_53n hS₀ (AsymptoticStats.transpose_inv_of_posDef hS₁)
    (AsymptoticStats.transpose_inv_of_posDef hS₂) (AsymptoticStats.posDef_AtSA hS₁.inv (hM n))
    (AsymptoticStats.posDef_AtSA hS₂.inv (hM n)) k1 k2 k3 (hl0 n) (by have := hl0 n; have := hd0 n; positivity) hε

/-- **The GLS form along vanishing whitened perturbations**: `T(S₁ₙ) − T(S₂ₙ) → 0` in `N(0,Σ₀ₙ)`-probability. -/
theorem glsT_abs_tendsto_53n (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (hV : ∀ n, IsUnit (V n).det)
    (E₁ E₂ : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (h₁ : ∀ n, (E₁ n).IsHermitian) (h₂ : ∀ n, (E₂ n).IsHermitian)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hsp : ∀ᶠ n in atTop, (∀ i, c ≤ 1 + (h₁ n).eigenvalues i ∧ 1 + (h₁ n).eigenvalues i ≤ C) ∧
      (∀ i, c ≤ 1 + (h₂ n).eigenvalues i ∧ 1 + (h₂ n).eigenvalues i ≤ C))
    (hδ : Tendsto (fun n => ‖E₁ n - E₂ n‖) atTop (𝓝 0)) (M : ∀ n, Matrix (Fin (m n)) (Fin r) ℝ)
    (hM : ∀ n, Function.Injective (M n).mulVec) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => multivariateGaussian 0 (V n * (V n)ᵀ) {y : EuclideanSpace ℝ (Fin (m n)) |
      ε ≤ |glsT_53n (V n * (1 + E₁ n) * (V n)ᵀ)⁻¹ (M n) y.ofLp -
        glsT_53n (V n * (1 + E₂ n) * (V n)ᵀ)⁻¹ (M n) y.ofLp|}) atTop (𝓝 0) := by
  have hA := glsT_sub_tendsto_53n V hV E₁ E₂ h₁ h₂ hc hC hsp hδ M hM hε
  have hB := glsT_sub_tendsto_53n V hV E₂ E₁ h₂ h₁ hc hC (hsp.mono fun n hn => ⟨hn.2, hn.1⟩)
    (by simpa [norm_sub_rev] using hδ) M hM hε
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le) fun n => ?_
  refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hy ⊢
  rcases le_abs'.1 hy with h | h
  · left; linarith
  · right; linarith

end Seq

end MLEJets.Bridge.R53n
