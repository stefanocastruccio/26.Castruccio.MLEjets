import MLEJets.NlSparseRowsBandB
import MLEJets.NlSparseNoiseRows
import MLEJets.NlBetaQuFR2Class
import MLEJets.Bridge.FarSetting_56c
import MLEJets.Bridge.NlRegularPerturb_55f

/-!
# The class `𝒢` of `sec:far-sparse` and reduction of (FR2) to densities differentiable at the origin

* `ClassG`: the class `𝒢` of `lem:nlsparse`: even, continuous, `c(1+|ω|)^{-2b} ≤ g ≤ C(1+|ω|)^{-2b}` for some
  `b ∈ [(β₋+d/2)/2, β₊+1]`, `C¹` off the origin with `|∇ log g| ≤ Cw₁` there. The upper brackets of the paper are not
  differentiable at `0`, so nothing is assumed there.
* `exists_smoothing`: `g ∈ 𝒢` equals, for `|ω| ≥ 1`, two densities `g₁ ≤ g₂` with `|∇ log g_i| ≤ C'w₁` everywhere and
  `|g - g₁| ≤ Λ(g₂ - g₁)`, all constants uniform.
* `norm_rows_le_of_smooth`: hence `‖MΣ[g]Mᵀ - I‖ ≤ ε₁ + Λ(ε₁+ε₂)` if `‖MΣ[g_i]Mᵀ - I‖ ≤ ε_i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Operator norms from quadratic forms -/

/-- For symmetric `X, Y` with `|xᵀXx| ≤ Λ xᵀYx`: `‖X‖ ≤ Λ‖Y‖`. -/
lemma opNorm_le_of_quad {κ : Type*} [Fintype κ] [DecidableEq κ] {X Y : Matrix κ κ ℝ} (hX : Xᵀ = X) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ x : κ → ℝ, |x ⬝ᵥ (X *ᵥ x)| ≤ Λ * (x ⬝ᵥ (Y *ᵥ x))) : ‖X‖ ≤ Λ * ‖Y‖ := by
  have hY : ∀ x : κ → ℝ, x ⬝ᵥ (Y *ᵥ x) ≤ ‖Y‖ * (x ⬝ᵥ x) := by
    intro x
    have h1 := Matrix.l2_opNorm_mulVec Y (WithLp.toLp 2 x)
    have h2 := real_inner_le_norm (WithLp.toLp 2 (Y *ᵥ x)) (WithLp.toLp 2 x)
    have h3 : inner ℝ (WithLp.toLp 2 (Y *ᵥ x)) (WithLp.toLp 2 x) = x ⬝ᵥ (Y *ᵥ x) := by
      simp [PiLp.inner_apply, dotProduct]
    have h4 : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [← h3, ← h4]
    refine h2.trans ?_
    calc _ ≤ (‖Y‖ * ‖WithLp.toLp 2 x‖) * ‖WithLp.toLp 2 x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  -- polarisation
  have hpol : ∀ x y : κ → ℝ, x ⬝ᵥ (X *ᵥ y) ≤ Λ * ‖Y‖ / 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    intro x y
    have hs : y ⬝ᵥ (X *ᵥ x) = x ⬝ᵥ (X *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hX, dotProduct_comm]
    have e1 : (x + y) ⬝ᵥ (X *ᵥ (x + y)) - (x - y) ⬝ᵥ (X *ᵥ (x - y)) = 4 * (x ⬝ᵥ (X *ᵥ y)) := by
      simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, hs]; ring
    have e2 : (x + y) ⬝ᵥ (x + y) + (x - y) ⬝ᵥ (x - y) = 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
      simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]; ring
    have h1 := (abs_le.1 (h (x + y))).2
    have h2 := (abs_le.1 (h (x - y))).1
    have h3 := mul_le_mul_of_nonneg_left (hY (x + y)) hΛ
    have h4 := mul_le_mul_of_nonneg_left (hY (x - y)) hΛ
    have h5 : Λ * (‖Y‖ * ((x + y) ⬝ᵥ (x + y))) + Λ * (‖Y‖ * ((x - y) ⬝ᵥ (x - y))) =
        Λ * ‖Y‖ * (2 * (x ⬝ᵥ x + y ⬝ᵥ y)) := by rw [← e2]; ring
    linarith
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set x : κ → ℝ := WithLp.ofLp v
  set z : κ → ℝ := X *ᵥ x
  show ‖(WithLp.toLp 2 z : EuclideanSpace ℝ κ)‖ ≤ Λ * ‖Y‖ * ‖v‖
  set a := ‖v‖
  set b := ‖(WithLp.toLp 2 z : EuclideanSpace ℝ κ)‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha : x ⬝ᵥ x = a ^ 2 := by
    simp only [a]; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, x]
  have hb : z ⬝ᵥ z = b ^ 2 := by
    simp only [b]; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  -- apply `hpol` to `a z`, `b x`
  have hk := hpol (a • z) (b • x)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hk
  rw [show X *ᵥ x = z from rfl, hb, ha] at hk
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · have : v = 0 := norm_eq_zero.1 h0.symm
    have hz : z = 0 := by simp only [z, x, this]; simp
    have : b = 0 := by simp only [b, hz]; simp
    rw [this]; positivity
  rcases eq_or_lt_of_le hb0 with h0' | h0'
  · rw [← h0']; positivity
  have hk2 : (a * b ^ 2) * b ≤ (a * b ^ 2) * (Λ * ‖Y‖ * a) := by nlinarith
  exact le_of_mul_le_mul_left hk2 (by positivity)

/-- The quadratic form of `MΣ[g]Mᵀ`. -/
lemma quad_rows {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ (Fin n) ℝ)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g) (x : κ → ℝ) :
    x ⬝ᵥ ((M * specCov volume t g * Mᵀ) *ᵥ x) = gramForm volume (innerSL ℝ) t g (Mᵀ *ᵥ x) := by
  rw [← covMat_quad volume (innerSL ℝ) t hg, ← specCov_eq_covMat, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

/-- **Reduction of (FR2) to smooth densities.** -/
theorem norm_rows_le_of_smooth {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ (Fin n) ℝ)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) {g g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g)
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) {Λ ε₁ ε₂ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ ω, |g ω - g₁ ω| ≤ Λ * (g₂ ω - g₁ ω))
    (h₁ : ‖M * specCov volume t g₁ * Mᵀ - 1‖ ≤ ε₁) (h₂ : ‖M * specCov volume t g₂ * Mᵀ - 1‖ ≤ ε₂) :
    ‖M * specCov volume t g * Mᵀ - 1‖ ≤ ε₁ + Λ * (ε₁ + ε₂) := by
  have hsym : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, (M * specCov volume t g * Mᵀ)ᵀ = M * specCov volume t g * Mᵀ := by
    intro g; rw [transpose_mul, transpose_mul, transpose_transpose, specCov_symm, Matrix.mul_assoc]
  have hd := opNorm_le_of_quad (X := M * specCov volume t g * Mᵀ - M * specCov volume t g₁ * Mᵀ)
    (Y := M * specCov volume t g₂ * Mᵀ - M * specCov volume t g₁ * Mᵀ) (by rw [transpose_sub, hsym, hsym]) hΛ
    fun x => by
      rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, quad_rows M t hg, quad_rows M t hg₁, quad_rows M t hg₂]
      set b := Mᵀ *ᵥ x
      have i0 := integrable_gramForm volume (innerSL ℝ) t hg b
      have i1 := integrable_gramForm volume (innerSL ℝ) t hg₁ b
      have i2 := integrable_gramForm volume (innerSL ℝ) t hg₂ b
      unfold gramForm
      rw [← integral_sub i0 i1, ← integral_sub i2 i1, ← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono (i0.sub i1).abs ((i2.sub i1).const_mul Λ) fun ω => ?_)
      have hb := bhatSq_nonneg (innerSL ℝ) t b ω
      show |g ω * _ - g₁ ω * _| ≤ Λ * (g₂ ω * _ - g₁ ω * _)
      rw [← sub_mul, ← sub_mul, abs_mul, abs_of_nonneg hb, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hle ω) hb
  have h3 : ‖M * specCov volume t g₂ * Mᵀ - M * specCov volume t g₁ * Mᵀ‖ ≤ ε₁ + ε₂ := by
    have : M * specCov volume t g₂ * Mᵀ - M * specCov volume t g₁ * Mᵀ =
        (M * specCov volume t g₂ * Mᵀ - 1) - (M * specCov volume t g₁ * Mᵀ - 1) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have : M * specCov volume t g * Mᵀ - 1 = (M * specCov volume t g₁ * Mᵀ - 1) +
      (M * specCov volume t g * Mᵀ - M * specCov volume t g₁ * Mᵀ) := by abel
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add h₁ (hd.trans ?_))
  exact mul_le_mul_of_nonneg_left h3 hΛ

/-! ### The class `𝒢` -/

/-- `b₋ = (β₋ + d/2)/2`. -/
def bMin (d : ℕ) (βlo : ℝ) : ℝ := (βlo + d / 2) / 2

/-- **The class `𝒢`** with smoothness `b`. -/
structure ClassGb (b c C : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  even : ∀ ω, g (-ω) = g ω
  cont : Continuous g
  lower : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω
  upper : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-(2 * b))
  c1 : ∀ ω, ω ≠ 0 → ContDiffAt ℝ 1 g ω
  grad : ∀ ω, ω ≠ 0 → ‖fderiv ℝ (fun x => Real.log (g x)) ω‖ ≤ C * (1 + ‖ω‖)⁻¹

/-- **The class `𝒢` of `lem:nlsparse`**: some smoothness in `[b₋, β₊ + 1]`. -/
def ClassG (d : ℕ) (βlo βhi c C : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ b, bMin d βlo ≤ b ∧ b ≤ βhi + 1 ∧ ClassGb b c C g

/-- A bump centred at `0`, even, with a bounded gradient. -/
lemma exists_bump (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ G > (0 : ℝ), ContDiff ℝ 1 ψ ∧ (∀ ω, ψ (-ω) = ψ ω) ∧ (∀ ω, 0 ≤ ψ ω ∧ ψ ω ≤ 1) ∧
      (∀ ω, ‖ω‖ ≤ r → ψ ω = 1) ∧ (∀ ω, R ≤ ‖ω‖ → ψ ω = 0) ∧ (∀ ω, ‖fderiv ℝ ψ ω‖ ≤ G) := by
  let B : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨r, R, hr, hrR⟩
  have hc : ContDiff ℝ 1 (B : EuclideanSpace ℝ (Fin d) → ℝ) := B.contDiff
  have hcs : HasCompactSupport (fderiv ℝ (B : EuclideanSpace ℝ (Fin d) → ℝ)) := B.hasCompactSupport.fderiv ℝ
  obtain ⟨G, hG⟩ := (hc.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hcs
  refine ⟨B, |G| + 1, by positivity, hc, fun ω => B.neg ω, fun ω => ⟨B.nonneg, B.le_one⟩, fun ω hω => ?_, fun ω hω => ?_,
    fun ω => (hG ω).trans (by linarith [le_abs_self G])⟩
  · exact B.one_of_mem_closedBall (by simpa using hω)
  · exact B.zero_of_le_dist (by simpa using hω)

/-- **Smoothing at the origin**, with constants uniform in `b ∈ [0,B]` and `g`. -/
theorem exists_smoothing {c C B : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ c' > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ Cg Λ : ℝ, 0 ≤ Λ ∧ ∀ (b : ℝ), 0 ≤ b → b ≤ B →
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ClassGb b c C g →
      ∃ g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i : Fin 2, LogGrad (![g₁, g₂] i) Cg ∧ (∀ ω, (![g₁, g₂] i) (-ω) = (![g₁, g₂] i) ω) ∧
          (∀ ω, c' * (1 + ‖ω‖) ^ (-(2 * b)) ≤ (![g₁, g₂] i) ω) ∧
          (∀ ω, (![g₁, g₂] i) ω ≤ C' * (1 + ‖ω‖) ^ (-(2 * b))) ∧ ∀ ω, 1 ≤ ‖ω‖ → (![g₁, g₂] i) ω = g ω) ∧
        ∀ ω, |g ω - g₁ ω| ≤ Λ * (g₂ ω - g₁ ω) := by
  obtain ⟨ψ, G, hG, hψc, hψe, hψ01, hψ1, hψ0, hψG⟩ := exists_bump (d := d) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨φ, G', hG', hφc, hφe, hφ01, hφ1, hφ0, hφG⟩ := exists_bump (d := d) (1 / 2) 1 (by norm_num) (by norm_num)
  set c₁ := min c 1
  set C₁ := max C 1 * 2 ^ (2 * B)
  have hc₁ : 0 < c₁ := lt_min hc one_pos
  have h2B : (1 : ℝ) ≤ 2 ^ (2 * B) := Real.one_le_rpow (by norm_num) (by linarith)
  have hmC : 1 ≤ max C 1 := le_max_right _ _
  have hC₁ : 0 < C₁ := by positivity
  set A := |Real.log c| + |Real.log C| + 2 * B
  have hA : 0 ≤ A := by positivity
  refine ⟨c₁, hc₁, 2 * C₁, by positivity, C + 2 * (A * G) + 2 * G', C₁ / c₁ + 1, by positivity, fun b hb0 hbB g hg => ?_⟩
  have hgpos : ∀ ω, 0 < g ω := fun ω => lt_of_lt_of_le (by positivity) (hg.lower ω)
  -- `|log g| ≤ A` on the ball
  have hlog : ∀ ω : E, ‖ω‖ ≤ 1 → |Real.log (g ω)| ≤ A := by
    intro ω hω
    have h1 : (0 : ℝ) < 1 + ‖ω‖ := by positivity
    have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
    have hl2 : Real.log (1 + ‖ω‖) ≤ 1 := (Real.log_le_sub_one_of_pos h1).trans (by linarith)
    have e1 := Real.log_le_log (by positivity) (hg.lower ω)
    have e2 := Real.log_le_log (hgpos ω) (hg.upper ω)
    rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow h1] at e1
    rw [Real.log_mul hC.ne' (by positivity), Real.log_rpow h1] at e2
    have h3 : 2 * b * Real.log (1 + ‖ω‖) ≤ 2 * B := by nlinarith
    have h4 : 0 ≤ 2 * b * Real.log (1 + ‖ω‖) := by positivity
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]
  set ℓ : E → ℝ := fun ω => (1 - ψ ω) * Real.log (g ω)
  set g₁ : E → ℝ := fun ω => Real.exp (ℓ ω)
  set g₂ : E → ℝ := fun ω => g₁ ω * (1 + φ ω)
  have hw1 : ∀ ω : E, 0 < (1 + ‖ω‖)⁻¹ := fun ω => by positivity
  have hwhalf : ∀ ω : E, ‖ω‖ ≤ 1 → 1 ≤ 2 * (1 + ‖ω‖)⁻¹ := fun ω hω => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  -- `ℓ` is differentiable with the gradient bound
  have hℓ : ∀ ω, DifferentiableAt ℝ ℓ ω ∧ ‖fderiv ℝ ℓ ω‖ ≤ (C + 2 * (A * G)) * (1 + ‖ω‖)⁻¹ := by
    intro ω
    by_cases h0 : ‖ω‖ < 1 / 4
    · have : ℓ =ᶠ[𝓝 ω] fun _ => 0 := by
        have ho : {x : E | ‖x‖ < 1 / 4} ∈ 𝓝 ω := (isOpen_lt continuous_norm continuous_const).mem_nhds h0
        filter_upwards [ho] with x hx
        simp only [ℓ]; rw [hψ1 x (le_of_lt hx)]; ring
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq this, ?_⟩
      rw [this.fderiv_eq]; simp; positivity
    · push Not at h0
      have hne : ω ≠ 0 := by rintro rfl; norm_num at h0
      have hlg : DifferentiableAt ℝ (fun x => Real.log (g x)) ω :=
        ((hg.c1 ω hne).differentiableAt (by norm_num)).log (hgpos ω).ne'
      have hψd := (hψc.differentiable (by norm_num) ω).hasFDerivAt
      have h1 := (hψd.const_sub 1).mul hlg.hasFDerivAt
      refine ⟨h1.differentiableAt, ?_⟩
      have h2 : fderiv ℝ ℓ ω = _ := h1.fderiv
      rw [h2]
      have h3 : ‖(1 - ψ ω) • fderiv ℝ (fun x => Real.log (g x)) ω‖ ≤ C * (1 + ‖ω‖)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hψ01 ω).2])]
        calc _ ≤ 1 * (C * (1 + ‖ω‖)⁻¹) := mul_le_mul (by linarith [(hψ01 ω).1]) (hg.grad ω hne) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have h4 : ‖Real.log (g ω) • -fderiv ℝ ψ ω‖ ≤ 2 * (A * G) * (1 + ‖ω‖)⁻¹ := by
        by_cases h5 : ‖ω‖ ≤ 1
        · rw [norm_smul, norm_neg, Real.norm_eq_abs]
          calc _ ≤ A * G := mul_le_mul (hlog ω h5) (hψG ω) (norm_nonneg _) hA
            _ ≤ (A * G) * (2 * (1 + ‖ω‖)⁻¹) := le_mul_of_one_le_right (by positivity) (hwhalf ω h5)
            _ = _ := by ring
        · push Not at h5
          have : ψ =ᶠ[𝓝 ω] fun _ => 0 := by
            have ho : {x : E | 1 < ‖x‖} ∈ 𝓝 ω := (isOpen_lt continuous_const continuous_norm).mem_nhds h5
            filter_upwards [ho] with x hx
            exact hψ0 x (by have : 1 < ‖x‖ := hx
                            linarith)
          rw [this.fderiv_eq]; simp; positivity
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ C * (1 + ‖ω‖)⁻¹ + 2 * (A * G) * (1 + ‖ω‖)⁻¹ := add_le_add h3 h4
        _ = _ := by ring
  have hg₁pos : ∀ ω, 0 < g₁ ω := fun ω => Real.exp_pos _
  have hφp : ∀ ω, 0 < 1 + φ ω := fun ω => by linarith [(hφ01 ω).1]
  have hfar : ∀ ω, 1 / 2 ≤ ‖ω‖ → g₁ ω = g ω := fun ω hω => by
    simp only [g₁, ℓ]; rw [hψ0 ω hω, sub_zero, one_mul, Real.exp_log (hgpos ω)]
  -- power bounds for `g₁`
  have hpw : ∀ ω : E, ‖ω‖ ≤ 1 → (1 : ℝ) ≤ 2 ^ (2 * B) * (1 + ‖ω‖) ^ (-(2 * b)) := fun ω hω => by
    have h1 : (0 : ℝ) < 1 + ‖ω‖ := by positivity
    have h2 : (1 + ‖ω‖) ^ (2 * b) ≤ 2 ^ (2 * B) :=
      (Real.rpow_le_rpow h1.le (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]; exact h2
  have hpw1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * b)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hpp : ∀ ω : E, 0 < (1 + ‖ω‖) ^ (-(2 * b)) := fun ω => by positivity
  have hmin : ∀ ω, min (g ω) 1 ≤ g₁ ω ∧ g₁ ω ≤ max (g ω) 1 := by
    intro ω
    obtain ⟨p0, p1⟩ := hψ01 ω
    have e : g₁ ω = Real.exp ((1 - ψ ω) * Real.log (g ω)) := rfl
    rcases le_total (g ω) 1 with h | h
    · have hl : Real.log (g ω) ≤ 0 := Real.log_nonpos (hgpos ω).le h
      rw [min_eq_left h, max_eq_right h, e]
      constructor
      · calc g ω = Real.exp (Real.log (g ω)) := (Real.exp_log (hgpos ω)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
      · exact Real.exp_le_one_iff.2 (by nlinarith)
    · have hl : 0 ≤ Real.log (g ω) := Real.log_nonneg h
      rw [min_eq_right h, max_eq_left h, e]
      constructor
      · exact Real.one_le_exp (by nlinarith)
      · calc _ ≤ Real.exp (Real.log (g ω)) := Real.exp_le_exp.2 (by nlinarith)
          _ = g ω := Real.exp_log (hgpos ω)
  have hlo₁ : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g₁ ω := fun ω => by
    refine le_trans (le_min ?_ ?_) (hmin ω).1
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hpp ω).le).trans (hg.lower ω)
    · calc c₁ * (1 + ‖ω‖) ^ (-(2 * b)) ≤ 1 * 1 := mul_le_mul (min_le_right _ _) (hpw1 ω) (hpp ω).le zero_le_one
        _ = 1 := one_mul 1
  have hup₀ : ∀ ω, g ω ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * b)) := fun ω => (hg.upper ω).trans (by
    refine mul_le_mul_of_nonneg_right ?_ (hpp ω).le
    simp only [C₁]; nlinarith [le_max_left C 1])
  have hup₁ : ∀ ω, g₁ ω ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * b)) := fun ω => by
    by_cases h5 : ‖ω‖ ≤ 1
    · refine (hmin ω).2.trans (max_le (hup₀ ω) ?_)
      calc (1 : ℝ) ≤ 1 * (2 ^ (2 * B) * (1 + ‖ω‖) ^ (-(2 * b))) := by rw [one_mul]; exact hpw ω h5
        _ ≤ max C 1 * (2 ^ (2 * B) * (1 + ‖ω‖) ^ (-(2 * b))) := mul_le_mul_of_nonneg_right hmC (by positivity)
        _ = _ := by simp only [C₁]; ring
    · rw [hfar ω (by push Not at h5; linarith)]; exact hup₀ ω
  have he₁ : ∀ ω, g₁ (-ω) = g₁ ω := fun ω => by simp only [g₁, ℓ]; rw [hψe, hg.even]
  refine ⟨g₁, g₂, fun i => ?_, fun ω => ?_⟩
  · fin_cases i
    · refine ⟨⟨fun ω => (hℓ ω).1.exp, fun ω => ?_⟩, he₁, hlo₁, fun ω => (hup₁ ω).trans ?_, fun ω hω => hfar ω (by linarith)⟩
      · have : (fun x => Real.log (g₁ x)) = ℓ := funext fun x => Real.log_exp _
        show ‖fderiv ℝ (fun x => Real.log (g₁ x)) ω‖ ≤ _
        rw [this]
        refine (hℓ ω).2.trans (mul_le_mul_of_nonneg_right (by linarith) (hw1 ω).le)
      · refine mul_le_mul_of_nonneg_right (by linarith) (hpp ω).le
    · refine ⟨⟨fun ω => (hℓ ω).1.exp.mul ((hφc.differentiable (by norm_num) ω).const_add 1), fun ω => ?_⟩, fun ω => ?_,
        fun ω => ?_, fun ω => ?_, fun ω hω => ?_⟩
      · have : (fun x => Real.log (g₂ x)) = fun x => ℓ x + Real.log (1 + φ x) := funext fun x => by
          simp only [g₂]; rw [Real.log_mul (hg₁pos x).ne' (hφp x).ne', Real.log_exp]
        show ‖fderiv ℝ (fun x => Real.log (g₂ x)) ω‖ ≤ _
        rw [this]
        have hφd := ((hφc.differentiable (by norm_num) ω).hasFDerivAt.const_add 1).log (hφp ω).ne'
        have hs := (hℓ ω).1.hasFDerivAt.add hφd
        have h2 : fderiv ℝ (fun x => ℓ x + Real.log (1 + φ x)) ω = _ := hs.fderiv
        rw [h2]
        have h4 : ‖(1 + φ ω)⁻¹ • fderiv ℝ φ ω‖ ≤ 2 * G' * (1 + ‖ω‖)⁻¹ := by
          by_cases h5 : ‖ω‖ ≤ 1
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hφp ω))]
            calc _ ≤ 1 * G' := mul_le_mul (inv_le_one_of_one_le₀ (by linarith [(hφ01 ω).1])) (hφG ω) (norm_nonneg _) zero_le_one
              _ ≤ (1 * G') * (2 * (1 + ‖ω‖)⁻¹) := le_mul_of_one_le_right (by positivity) (hwhalf ω h5)
              _ = _ := by ring
          · push Not at h5
            have : φ =ᶠ[𝓝 ω] fun _ => 0 := by
              have ho : {x : E | 1 < ‖x‖} ∈ 𝓝 ω := (isOpen_lt continuous_const continuous_norm).mem_nhds h5
              filter_upwards [ho] with x hx
              exact hφ0 x (le_of_lt hx)
            rw [this.fderiv_eq]; simp; positivity
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ (C + 2 * (A * G)) * (1 + ‖ω‖)⁻¹ + 2 * G' * (1 + ‖ω‖)⁻¹ := add_le_add (hℓ ω).2 h4
          _ = _ := by ring
      · show g₁ (-ω) * (1 + φ (-ω)) = g₁ ω * (1 + φ ω)
        rw [he₁, hφe]
      · refine (hlo₁ ω).trans ?_
        show g₁ ω ≤ g₁ ω * (1 + φ ω)
        exact le_mul_of_one_le_right (hg₁pos ω).le (by linarith [(hφ01 ω).1])
      · show g₁ ω * (1 + φ ω) ≤ _
        calc _ ≤ (C₁ * (1 + ‖ω‖) ^ (-(2 * b))) * 2 := mul_le_mul (hup₁ ω) (by linarith [(hφ01 ω).2]) (hφp ω).le (by positivity)
          _ = _ := by ring
      · show g₁ ω * (1 + φ ω) = g ω
        rw [hφ0 ω hω, hfar ω (by linarith)]; ring
  · show |g ω - g₁ ω| ≤ _ * (g₁ ω * (1 + φ ω) - g₁ ω)
    by_cases h5 : ‖ω‖ ≤ 1 / 2
    · rw [hφ1 ω h5, show g₁ ω * (1 + 1) - g₁ ω = g₁ ω by ring]
      have h6 : g ω ≤ C₁ / c₁ * g₁ ω := by
        calc g ω ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * b)) := hup₀ ω
          _ = C₁ / c₁ * (c₁ * (1 + ‖ω‖) ^ (-(2 * b))) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hlo₁ ω) (by positivity)
      have : 0 ≤ C₁ / c₁ := by positivity
      rw [abs_le]
      constructor
      · nlinarith [hgpos ω, hg₁pos ω, mul_nonneg this (hg₁pos ω).le]
      · nlinarith [hg₁pos ω]
    · push Not at h5
      rw [hfar ω h5.le, sub_self, abs_zero]
      have : 0 ≤ g ω * (1 + φ ω) - g ω := by nlinarith [hgpos ω, (hφ01 ω).1]
      positivity

/-- `DensityRatio` of a class member, with constants depending on the class only. -/
lemma densityRatio_class {b B c C : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hbB : b ≤ B)
    (hm : Measurable g) (hlo : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω) (hhi : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-(2 * b))) :
    DensityRatio g (C / c) (2 * B) :=
  MLEJets.QuFar.densityRatio_of_power (fun ω => lt_of_lt_of_le (by positivity) (hlo ω)) hm hc hb (by linarith) hlo hhi

/-- **`𝒢` contains `f_p`, `p ∈ 𝒫'`, and the brackets** (`sec:far-sparse`: "it contains `f₀` and the upper brackets"). -/
theorem FarSetting.classG {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) {p : Fin q → ℝ} (hp : p ∈ P') {a : ℝ} (ha : |a| ≤ 1) (hag : a ≤ βlo - d / 2) :
    ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) (br f p a) := by
  obtain ⟨r1, r2⟩ := S.range p hp
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have hCe : 0 < C * exp 1 := by positivity
  refine ⟨p iβ - a / 2, by unfold bMin; linarith, by linarith, fun ω => by unfold br; rw [S.even p hp, norm_neg],
    S.br_cont hp a, fun ω => (S.br_twoSided hc hC hp ha ω).1, fun ω => (S.br_twoSided hc hC hp ha ω).2.trans ?_,
    fun ω hω => ?_, fun ω hω => ?_⟩
  · gcongr; linarith
  · refine (S.c1 p hp ω hω).mul ?_
    refine (contDiffAt_const.mul (contDiffAt_const.add ((contDiffAt_const.add (contDiffAt_norm ℝ hω)).log ?_))).exp
    exact ne_of_gt (by have := norm_nonneg ω; show 0 < 1 + ‖ω‖; linarith)
  · have hd : DifferentiableAt ℝ (fun x => Real.log (f p x)) ω :=
      ((S.c1 p hp ω hω).differentiableAt (by norm_num)).log (S.pos hc hp ω).ne'
    obtain ⟨D, hD, hDn⟩ := far_brackets_i_grad (S.pos hc hp) hω hd.hasFDerivAt (S.grad p hp ω hω) a
    have : fderiv ℝ (fun x => Real.log (br f p a x)) ω = D := hD.fderiv
    rw [this]
    refine hDn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

end MLEJets.Far56c
