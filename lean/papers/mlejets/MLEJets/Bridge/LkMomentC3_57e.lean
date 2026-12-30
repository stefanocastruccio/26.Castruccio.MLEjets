import MLEJets.Bridge.ComposeLikThm
import MLEJets.Bridge.P2CNuisKLH_52c
import AsymptoticStats.ChaosMoments

/-!
# `thm:lk-main`(c3): `sup_n E₀ e^{(1+δ)Lₙ(η)} < ∞` for some `δ > 0`

In coordinates where `P₀ = N(0,I)` and `P_{ϑ₀,η} = N(0,diag λ)`, `λᵢ ∈ [c₁,C₁]`, `Lₙ(η) = ½∑(1-λᵢ⁻¹)(zᵢ²-1) - 𝒦ₙ`,
`𝒦ₙ ≥ 0`. For `(1+δ)(1-1/C₁) ≤ 1-κ` the moment is finite and at most `exp(K∑(λᵢ-1)²)`, `∑(λᵢ-1)² = ‖E_{0,η}‖²_HS ≤ C`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set Real
open scoped ENNReal

/-- `e^{-a}/√(1-2a) ≤ e^{(2a)²/(2κ)}` for `2a ≤ 1-κ`, `0 < κ ≤ 1`. -/
lemma exp_div_sqrt_le_57e {a κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ha : 2 * a ≤ 1 - κ) :
    exp (-a) / √(1 - 2 * a) ≤ exp ((2 * a) ^ 2 / (2 * κ)) := by
  set y := 2 * a with hy
  have hp : 0 < 1 - y := by linarith
  have h1 : -Real.log (1 - y) ≤ y + y ^ 2 / κ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
    rw [Real.log_inv] at h
    refine h.trans ?_
    have e : (1 - y)⁻¹ - 1 = y + y ^ 2 / (1 - y) := by field_simp; ring
    rw [e]
    have : y ^ 2 / (1 - y) ≤ y ^ 2 / κ := div_le_div_of_nonneg_left (sq_nonneg y) hκ (by linarith)
    linarith
  have h2 : √(1 - y) = exp (Real.log (1 - y) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; congr 1; ring
  rw [h2, ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  have e2 : y ^ 2 / (2 * κ) = y ^ 2 / κ / 2 := by rw [mul_comm, div_div]
  rw [e2, show a = y / 2 by rw [hy]; ring]
  linarith

/-- `E exp(∑ aᵢ(zᵢ²-1)) ≤ exp(∑(2aᵢ)²/(2κ))` for `2aᵢ ≤ 1-κ`. -/
lemma lintegral_exp_weighted_le_57e {k : ℕ} (a : Fin k → ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (ha : ∀ i, 2 * a i ≤ 1 - κ) :
    ∫⁻ z, ENNReal.ofReal (exp (∑ i, a i * (z i ^ 2 - 1))) ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (∑ i, (2 * a i) ^ 2 / (2 * κ))) := by
  set F : Fin k → ℝ → ENNReal := fun i x => ENNReal.ofReal (exp (a i * (x ^ 2 - 1))) with hF
  have hfun : ∀ z : Fin k → ℝ, ENNReal.ofReal (exp (∑ i, a i * (z i ^ 2 - 1))) = ∏ i, F i (z i) := by
    intro z
    rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
  have hmeas : ∀ i, Measurable (F i) := fun i => by fun_prop
  have hind : iIndepFun (fun i (z : Fin k → ℝ) => F i (z i)) (Measure.pi fun _ => gaussianReal 0 1) :=
    iIndepFun_pi fun i => (hmeas i).aemeasurable
  simp_rw [hfun]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun i => (hmeas i).comp (measurable_pi_apply i),
    exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i).lintegral_comp (hmeas i), hF,
    AsymptoticStats.lintegral_exp_mul_sq_sub_one (by linarith [ha i])]
  exact ENNReal.ofReal_le_ofReal (exp_div_sqrt_le_57e hκ hκ1 (ha i))

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {C : CovData m q N}

/-- **The moment bound at one `n`**. -/
theorem moment_le_57e (n : ℕ) (η : N) {c₁ C₁ p κ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hp : 0 ≤ p) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hpk : p * (1 - C₁⁻¹) ≤ 1 - κ)
    (hspec : ∀ x : Fin (m n) → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + C.Ef n 0 η) *ᵥ x) ∧
      x ⬝ᵥ ((1 + C.Ef n 0 η) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) :
    ∫⁻ y, ENNReal.ofReal (exp (p * C.logLik n 0 η y)) ∂multivariateGaussian 0 (C.Sig n 0 C.η₀) ≤
      ENNReal.ofReal (exp (p ^ 2 * (C.Ef n 0 η * C.Ef n 0 η).trace / (2 * κ * c₁ ^ 2))) := by
  set S₀ := C.Sig n 0 C.η₀
  set W := C.wh n C.η₀ with hWdef
  set S := 1 + C.Ef n 0 η with hSdef
  have hS : S.PosDef := C.posDef_one_add_Ef n 0 η
  have hSt : Sᵀ = S := hS.isHermitian
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hWS : W * S₀ * Wᵀ = 1 := C.wh_whiten n C.η₀
  obtain ⟨R, hR, lam, hlam⟩ := exists_factor_diag S₀ (Wᵀ * S * W) (C.Sig_pd n 0 C.η₀).posSemidef (by
    simp only [transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc])
  set P := W * R with hPdef
  have hPP : P * Pᵀ = 1 := by
    rw [hPdef, transpose_mul, show W * R * (Rᵀ * Wᵀ) = W * (R * Rᵀ) * Wᵀ by simp only [Matrix.mul_assoc], hR, hWS]
  have hPP' : Pᵀ * P = 1 := mul_eq_one_comm.1 hPP
  have hdS : Pᵀ * S * P = diagonal lam := by
    rw [← hlam, hPdef, transpose_mul]; simp only [Matrix.mul_assoc]
  have hlq : ∀ i, c₁ ≤ lam i ∧ lam i ≤ C₁ := by
    intro i
    set e : Fin (m n) → ℝ := Pi.single i 1
    have h1 : (P *ᵥ e) ⬝ᵥ (P *ᵥ e) = 1 := by
      have := AsymptoticStats.dotProduct_congr_rect P 1 e
      rw [Matrix.mul_one, hPP', one_mulVec, one_mulVec] at this
      rw [← this]; simp [e]
    have h2 : (P *ᵥ e) ⬝ᵥ S *ᵥ (P *ᵥ e) = lam i := by
      have := AsymptoticStats.dotProduct_congr_rect P S e
      rw [hdS] at this
      rw [← this]; simp [e, mulVec_diagonal]
    have h3 := hspec (P *ᵥ e)
    rw [h1, h2, mul_one, mul_one] at h3
    exact h3
  have hl0 : ∀ i, 0 < lam i := fun i => hc₁.trans_le (hlq i).1
  have hdSi : Pᵀ * S⁻¹ * P = diagonal fun i => (lam i)⁻¹ := by
    have h1 : (Pᵀ * S⁻¹ * P) * (Pᵀ * S * P) = 1 := by
      calc _ = Pᵀ * S⁻¹ * (P * Pᵀ) * S * P := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * (S⁻¹ * S) * P := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [nonsing_inv_mul _ hSu, Matrix.mul_one, hPP']
    have h2 : (diagonal lam) * (diagonal fun i => (lam i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hl0 i).ne'
    rw [hdS] at h1
    calc _ = (Pᵀ * S⁻¹ * P) * ((diagonal lam) * (diagonal fun i => (lam i)⁻¹)) := by rw [h2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  set τ : Fin (m n) → ℝ := fun i => 1 - (lam i)⁻¹ with hτdef
  have hN : C.chaosMat n 0 η = 1 - S⁻¹ := by
    have e : C.Ef n 0 η = S - 1 := by rw [hSdef]; abel
    rw [CovData.chaosMat, ← hSdef, e, Matrix.sub_mul, mul_nonsing_inv _ hSu, Matrix.one_mul]
  set M := Wᵀ * C.chaosMat n 0 η * W with hMdef
  have hdM : Rᵀ * M * R = diagonal τ := by
    have e : Rᵀ * M * R = Pᵀ * P - Pᵀ * S⁻¹ * P := by
      rw [hMdef, hN, hPdef, transpose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [e, hPP', hdSi, ← diagonal_one, diagonal_sub]
  have htrN : (C.chaosMat n 0 η).trace = ∑ i, τ i := by
    have h1 : (Pᵀ * C.chaosMat n 0 η * P).trace = (C.chaosMat n 0 η).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hPP, Matrix.mul_one]
    rw [← h1, hN, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP', hdSi, ← diagonal_one, diagonal_sub,
      trace_diagonal]
  have hlam2 : ∑ i, (lam i - 1) ^ 2 = (C.Ef n 0 η * C.Ef n 0 η).trace := by
    have e : Pᵀ * C.Ef n 0 η * P = diagonal fun i => lam i - 1 := by
      rw [show C.Ef n 0 η = S - 1 by rw [hSdef]; abel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP', hdS,
        ← diagonal_one, diagonal_sub]
    have h1 : ((Pᵀ * C.Ef n 0 η * P) * (Pᵀ * C.Ef n 0 η * P)).trace = (C.Ef n 0 η * C.Ef n 0 η).trace := by
      calc _ = (Pᵀ * (C.Ef n 0 η * (P * Pᵀ) * C.Ef n 0 η) * P).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP, Matrix.mul_one, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hPP, Matrix.mul_one]
    rw [← h1, e, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the likelihood ratio in the diagonal coordinates
  have hK : 0 ≤ C.klM n 0 η := by rw [← C.toReal_klDiv_eq_klM_eta n 0 η]; exact ENNReal.toReal_nonneg
  have hle : ∀ y, ENNReal.ofReal (exp (p * C.logLik n 0 η y)) ≤
      ENNReal.ofReal (exp (p / 2 * (quadForm M y - ∑ i, τ i))) := fun y => by
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    rw [C.logLik_eq_chaos_sub_kl, ← hWdef, ← hMdef, htrN]
    nlinarith [mul_nonneg hp hK]
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (exp (p / 2 * (t - ∑ i, τ i))) := by fun_prop
  refine (lintegral_mono hle).trans ?_
  rw [← lintegral_map (f := fun t : ℝ => ENNReal.ofReal (exp (p / 2 * (t - ∑ i, τ i)))) hf
    (continuous_quadForm M).measurable, map_quadForm_eq S₀ M R τ hR hdM, lintegral_map hf (by fun_prop)]
  have e : ∀ z : Fin (m n) → ℝ, p / 2 * (∑ i, τ i * z i ^ 2 - ∑ i, τ i) = ∑ i, (p / 2 * τ i) * (z i ^ 2 - 1) := by
    intro z
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  refine (lintegral_exp_weighted_le_57e _ hκ hκ1 fun i => ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  · have h1 : C₁⁻¹ ≤ (lam i)⁻¹ := inv_anti₀ (hl0 i) (hlq i).2
    have h2 : p * τ i ≤ p * (1 - C₁⁻¹) := mul_le_mul_of_nonneg_left (by simp only [hτdef]; linarith) hp
    linarith
  · rw [← hlam2, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : τ i ^ 2 ≤ (lam i - 1) ^ 2 / c₁ ^ 2 := by
      have e1 : τ i = (lam i - 1) / lam i := by
        simp only [hτdef]; rw [sub_div, div_self (hl0 i).ne', one_div]
      rw [e1, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hc₁.le (hlq i).1 2)
    calc (2 * (p / 2 * τ i)) ^ 2 / (2 * κ) = p ^ 2 / (2 * κ) * τ i ^ 2 := by ring
      _ ≤ p ^ 2 / (2 * κ) * ((lam i - 1) ^ 2 / c₁ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp

/-- **`sup_n E₀ e^{(1+δ)Lₙ(η)} < ∞`** for some `δ > 0` (over all large `n`). -/
theorem c3_moment_57e {η : N} (hη : NuisCondEigen C η) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ᶠ n in atTop,
      ∫⁻ y, ENNReal.ofReal (exp ((1 + δ) * C.toExper.L n 0 η y)) ∂(Pb C.toExper C.toExper.η₀ n) ≤ ENNReal.ofReal K := by
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hη.hspec
  obtain ⟨C', hC'⟩ := hη.htrF
  set b := max C₁ 1 with hb
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb0 : 0 < b := by linarith
  -- `(1+δ)(1 - 1/b) ≤ 1 - 1/(2b)` for `δ = 1/(2b)`
  refine ⟨(2 * b)⁻¹, by positivity, exp ((1 + (2 * b)⁻¹) ^ 2 * |C'| / (2 * (2 * b)⁻¹ * c₁ ^ 2)), ?_⟩
  filter_upwards [hspec, hC'] with n hs ht
  have hE : 1 + C.Ef n 0 η = C.W n η * (C.W n η)ᵀ := by
    rw [C.W_mul_transpose, CovData.Ef]; abel
  have hE' : C.Ef n 0 η = C.W n η * (C.W n η)ᵀ - 1 := by rw [← hE]; abel
  refine (moment_le_57e (C := C) n η (p := 1 + (2 * b)⁻¹) (κ := (2 * b)⁻¹) hc₁ hb0 (by positivity) (by positivity)
    (inv_le_one_of_one_le₀ (by linarith)) ?_ fun x => ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  · have : b⁻¹ = 2 * (2 * b)⁻¹ := by rw [mul_inv]; ring
    have h0 : 0 < (2 * b)⁻¹ := by positivity
    rw [this]; nlinarith
  · rw [hE]
    exact ⟨(hs x).1, (hs x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (GaussianLean.dotProduct_self_nonneg' x))⟩
  · rw [hE']
    have h1 : ((C.W n η * (C.W n η)ᵀ - 1) * (C.W n η * (C.W n η)ᵀ - 1)).trace ≤ |C'| := ht.trans (le_abs_self _)
    gcongr

end MLEJets.Bridge
#print axioms MLEJets.Bridge.c3_moment_57e
