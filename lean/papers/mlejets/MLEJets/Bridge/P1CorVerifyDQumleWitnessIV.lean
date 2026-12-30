import MLEJets.Bridge.P1CorVerifyDQumleWitnessG
import MLEJets.NlBetaQuBall

/-!
# `ass:nlbeta`(iv) for the witness `w2fam` (the input `hIV` of the final `prop:qumle` theorems)

General:
* `setIntegral_sq_two_sets`: for `f = x − bψ` with `ψ ≤ q₁` on `S₁` and `q₁ + 2Δ ≤ ψ`, `|ψ| ≤ M₂` on `S₂`
  (disjoint, finite measure): `Δ²b² min(|S₁|,|S₂|) ≤ ∫_{S₁∪S₂}f²` and `x²|S₂| ≤ 2∫_{S₁∪S₂}f² + 2M₂²b²|S₂|`
  (`1` and `ψ` are separated on two sets);
* `volume_real_closedAnnulus`: `|{a ≤ |ω| ≤ b}| = (b^d − a^d)|B₁|`.

Witness: for `w2fam` (`d = 1`, `log f = τ − β log(1+ω²)` near `β₀ = 1`), `log(f_ϑ/f₀) = x − δ_βψ_K`,
`ψ_K = log((1+ω²)/K²)`, `x = δ_τ − 2δ_βlog K`; `ψ_K ≤ log 2 − 4` on `{Ke^{-3} ≤ |ω| ≤ Ke^{-2}}`,
`ψ_K ∈ [−2log 2, log 2]` on `{K/2 ≤ |ω| ≤ K}`. Hence **`w2_hIV`**: `ass:nlbeta`(iv) in the form `hIV` of
`cor_verify_d_qumle_quasi` / `_F3` (with `C₄ = 0`), for any design with `|Lₙ − log Kₙ| ≤ B_L`, any norming `Δ`,
any `C₀ ≥ 0` and `Θ_n ⊆ Θ_c`; **`w2_model_inputs`**: with `w2_near_inputs_F3`, every model input of the final
`cor_verify_d_qumle_F3` holds for the witness on the 51g witness design.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 MLEJets.Part1Lower

/-- **Two separated sets** (see the module docstring). -/
theorem setIntegral_sq_two_sets {α : Type*} [MeasurableSpace α] {μ : Measure α} {S₁ S₂ : Set α}
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) (hf₁ : μ S₁ ≠ ⊤) (hf₂ : μ S₂ ≠ ⊤) (hD : Disjoint S₁ S₂)
    {ψ : α → ℝ} {x b q₁ Δ M₂ : ℝ} (hΔ : 0 < Δ)
    (hψ₁ : ∀ ω ∈ S₁, ψ ω ≤ q₁) (hψ₂ : ∀ ω ∈ S₂, q₁ + 2 * Δ ≤ ψ ω ∧ |ψ ω| ≤ M₂)
    (hint : IntegrableOn (fun ω => (x - b * ψ ω) ^ 2) (S₁ ∪ S₂) μ) :
    Δ ^ 2 * b ^ 2 * min (μ.real S₁) (μ.real S₂) ≤ ∫ ω in S₁ ∪ S₂, (x - b * ψ ω) ^ 2 ∂μ ∧
      x ^ 2 * μ.real S₂ ≤ 2 * (∫ ω in S₁ ∪ S₂, (x - b * ψ ω) ^ 2 ∂μ) + 2 * M₂ ^ 2 * b ^ 2 * μ.real S₂ := by
  set f : α → ℝ := fun ω => (x - b * ψ ω) ^ 2
  have hi₁ : IntegrableOn f S₁ μ := hint.mono_set subset_union_left
  have hi₂ : IntegrableOn f S₂ μ := hint.mono_set subset_union_right
  have hsplit : ∫ ω in S₁ ∪ S₂, f ω ∂μ = (∫ ω in S₁, f ω ∂μ) + ∫ ω in S₂, f ω ∂μ :=
    setIntegral_union hD h₂ hi₁ hi₂
  have hI₁ : 0 ≤ ∫ ω in S₁, f ω ∂μ := setIntegral_nonneg h₁ fun ω _ => sq_nonneg _
  have hI₂ : 0 ≤ ∫ ω in S₂, f ω ∂μ := setIntegral_nonneg h₂ fun ω _ => sq_nonneg _
  have hlow : ∀ {S : Set α} (c : ℝ), MeasurableSet S → μ S ≠ ⊤ → IntegrableOn f S μ → (∀ ω ∈ S, c ≤ f ω) →
      μ.real S * c ≤ ∫ ω in S, f ω ∂μ := fun {S} c hS hfin hi hc => by
    have := setIntegral_mono_on (integrableOn_const hfin) hi hS hc
    rwa [setIntegral_const, smul_eq_mul] at this
  have hm₁ : 0 ≤ μ.real S₁ := measureReal_nonneg
  have hm₂ : 0 ≤ μ.real S₂ := measureReal_nonneg
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    by_cases h : ∃ ω₁ ∈ S₁, |x - b * ψ ω₁| < Δ * |b|
    · obtain ⟨ω₁, hω₁, hlt⟩ := h
      have hc : ∀ ω ∈ S₂, Δ ^ 2 * b ^ 2 ≤ f ω := fun ω hω => by
        have hgap : 2 * Δ ≤ ψ ω - ψ ω₁ := by linarith [(hψ₂ ω hω).1, hψ₁ ω₁ hω₁]
        have hdiff : |(x - b * ψ ω) - (x - b * ψ ω₁)| = |b| * (ψ ω - ψ ω₁) := by
          rw [show (x - b * ψ ω) - (x - b * ψ ω₁) = -b * (ψ ω - ψ ω₁) by ring, abs_mul, abs_neg,
            abs_of_nonneg (show 0 ≤ ψ ω - ψ ω₁ by linarith)]
        have h3 : Δ * |b| ≤ |x - b * ψ ω| := by
          have := abs_sub_abs_le_abs_sub (x - b * ψ ω) (x - b * ψ ω₁)
          have h4 := abs_sub (x - b * ψ ω) (x - b * ψ ω₁)
          have h5 : 2 * Δ * |b| ≤ |b| * (ψ ω - ψ ω₁) := by nlinarith [abs_nonneg b]
          linarith
        have := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow, sq_abs, sq_abs] at this
        exact this
      have := hlow _ h₂ hf₂ hi₂ hc
      have hmin : min (μ.real S₁) (μ.real S₂) ≤ μ.real S₂ := min_le_right _ _
      have hpos : 0 ≤ Δ ^ 2 * b ^ 2 := by positivity
      nlinarith
    · push Not at h
      have hc : ∀ ω ∈ S₁, Δ ^ 2 * b ^ 2 ≤ f ω := fun ω hω => by
        have := pow_le_pow_left₀ (by positivity) (h ω hω) 2
        rw [mul_pow, sq_abs, sq_abs] at this
        exact this
      have := hlow _ h₁ hf₁ hi₁ hc
      have hmin : min (μ.real S₁) (μ.real S₂) ≤ μ.real S₁ := min_le_left _ _
      have hpos : 0 ≤ Δ ^ 2 * b ^ 2 := by positivity
      nlinarith
  · have hc : ∀ ω ∈ S₂, x ^ 2 / 2 - M₂ ^ 2 * b ^ 2 ≤ f ω := fun ω hω => by
      have hM := (hψ₂ ω hω).2
      have : ψ ω ^ 2 ≤ M₂ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hM 2; rwa [sq_abs] at this
      simp only [f]
      nlinarith [sq_nonneg (x - 2 * b * ψ ω), sq_nonneg b, mul_le_mul_of_nonneg_left this (sq_nonneg b)]
    have := hlow _ h₂ hf₂ hi₂ hc
    rw [hsplit]
    nlinarith

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma volume_real_closedAnnulus (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (closedAnnulus a b : Set E) = (b ^ d - a ^ d) * volume.real (ball (0 : E) 1) := by
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hU : (closedAnnulus a b : Set E) = closedBall (0 : E) b \ ball (0 : E) a := by
    ext ω
    simp only [closedAnnulus, mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt]
    tauto
  rw [hU, measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hab)) measurableSet_ball
    measure_closedBall_lt_top.ne]
  have hb : volume.real (closedBall (0 : E) b) = b ^ d * volume.real (ball (0 : E) 1) := by
    rw [Measure.real, Measure.real, MeasureTheory.Measure.addHaar_closedBall (volume : Measure E) (0 : E)
      (ha.trans hab), finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (ha.trans hab) d)]
  rw [hb, volume_real_ball hd ha]; ring

end MLEJets.NlBeta

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 MLEJets.Part1Lower
  GaussianLean.Skeleton MLEJets.Bridge

local notation "E1" => EuclideanSpace ℝ (Fin 1)

set_option maxHeartbeats 4000000 in
/-- **`ass:nlbeta`(iv) for `w2fam`** in the form `hIV` of `cor_verify_d_qumle_quasi` / `_F3` (see the module
docstring). -/
theorem w2_hIV (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E1) (Δ : ℕ → Fin 2 → ℝ) (γ : Fin 2 → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n) {BL : ℝ}
    (hL : ∀ n, |L n - Real.log (Kd n) / ((1 : ℕ) : ℝ)| ≤ BL) {C0 : ℝ} (hC0 : 0 ≤ C0)
    {Θn : Set (Fin 2 → ℝ)} (hΘn : Θn ⊆ Θcw) :
    ∃ c4 : ℝ, 0 < c4 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop, ∀ u ∈ w2fam.calU L Δ Θn (cutP C0 L) n,
      c4 * w2fam.QpT L Δ n u γ (s * (Kd n : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹)) ≤
        (∫ ω in closedBall (0 : E1) (s * (Kd n : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹)),
          (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2) + 0 := by
  classical
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  set V := volume.real (ball (0 : E1) 1)
  have hV : 0 < V := by
    have : (0 : ℝ) < 1 := one_pos
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ this).ne' measure_ball_lt_top.ne
  set Bφ : ℝ := 1 + C0 * (Real.log 2 + 2 + 2 * BL)
  set Δg : ℝ := 9 / 10
  set ce : ℝ := Real.exp (-2) - Real.exp (-3)
  have hce : 0 < ce := by simp only [ce]; exact sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))
  refine ⟨Real.exp (-Bφ) ^ 2 * Δg ^ 2 * V * ce / 13, by positivity, fun s hs0 hs2 => ?_⟩
  filter_upwards [hK.eventually_ge_atTop (Real.exp 2 / s)] with n hn u hu
  -- the scale
  have hKn : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK1 n
  have hpow1 : (Kd n : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹) = Kd n := by simp
  rw [hpow1]
  set K := s * (Kd n : ℝ)
  have hKe : Real.exp 2 ≤ K := by
    simp only [K]; rw [div_le_iff₀ hs0] at hn; linarith
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos 2) hKe
  have hK1' : 1 ≤ K := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hKe
  have hKKd : K ≤ Kd n := by simp only [K]; nlinarith
  -- the parameter
  obtain ⟨hθ, hb⟩ := hu
  set θ := w2fam.cptN L Δ n u
  have hθc := hΘn hθ
  have hβ78 := Θcw_beta hθc
  have hτ : |θ 0| < 1 / 16 := by
    have := (dist_le_pi_dist θ ![0, 1] 0).trans_lt (mem_ball.1 hθc)
    have e : (![0, 1] : Fin 2 → ℝ) 0 = 0 := rfl
    rw [Real.dist_eq, e, sub_zero] at this
    exact this
  set δτ := θ 0
  set δβ := θ 1 - 1
  have hδβ : |δβ| ≤ cutP C0 L n := by
    have := w2fam.cptN_beta L Δ n u
    have e : w2fam.ϑ0 w2fam.iβ = 1 := rfl
    have e2 : w2fam.cptN L Δ n u w2fam.iβ = θ 1 := rfl
    rw [e, e2] at this
    simp only [δβ, this]; simpa using hb
  -- the log ratio
  set xK := δτ - 2 * δβ * Real.log K
  set ψ : E1 → ℝ := fun ω => Real.log (1 + ‖ω‖ ^ 2) - 2 * Real.log K
  have hφ : ∀ ω : E1, w2fam.ℓ θ w2fam.η0 ω - w2fam.ℓ w2fam.ϑ0 w2fam.η0 ω = xK - δβ * ψ ω := fun ω => by
    show w2ℓ θ 0 ω - w2ℓ ![0, 1] 0 ω = _
    simp only [w2ℓ, b2_near hθc, xK, ψ, δτ, δβ]
    have e1 : (![0, 1] : Fin 2 → ℝ) 1 = 1 := rfl
    have e0 : (![0, 1] : Fin 2 → ℝ) 0 = 0 := rfl
    rw [e0, e1, b2_one]; ring
  have hrE : ∀ ω : E1, (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω = Real.exp (xK - δβ * ψ ω) - 1 := fun ω => by
    have := w2fam.one_add_rE L Kd x Δ n u w2fam.η0 ω
    rw [hφ ω] at this; linarith
  -- `|φ| ≤ Bφ` on `{|ω| ≤ K}`
  have hLpos : ∀ n, Real.log (Kd n) ≤ L n + BL := fun n => by
    have := hL n; simp only [Nat.cast_one, div_one] at this
    have := (abs_le.1 this).1; linarith
  have hφB : ∀ ω : E1, ‖ω‖ ≤ K → |xK - δβ * ψ ω| ≤ Bφ := fun ω hω => by
    have hlog1 : Real.log (1 + ‖ω‖ ^ 2) ≤ Real.log 2 + 2 * Real.log (Kd n) := by
      have h1 : 1 + ‖ω‖ ^ 2 ≤ 2 * (Kd n : ℝ) ^ 2 := by nlinarith [norm_nonneg ω]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      push_cast at h2; linarith
    have hlog0 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg ω])
    have e : xK - δβ * ψ ω = δτ - δβ * Real.log (1 + ‖ω‖ ^ 2) := by simp only [xK, ψ]; ring
    rw [e]
    have hm : (1 : ℝ) ≤ max (L n) 1 := le_max_right _ _
    have hcut : |δβ| * max (L n) 1 ≤ C0 := by
      have := hδβ; unfold cutP at this
      rwa [le_div_iff₀ (by linarith)] at this
    have hLm : L n ≤ max (L n) 1 := le_max_left _ _
    have hlogK : Real.log (Kd n) ≤ (1 + BL) * max (L n) 1 := by
      have := hLpos n; nlinarith
    have h3 : |δβ| * Real.log (1 + ‖ω‖ ^ 2) ≤ C0 * (Real.log 2 + 2 + 2 * BL) := by
      have h4 : Real.log (1 + ‖ω‖ ^ 2) ≤ (Real.log 2 + 2 + 2 * BL) * max (L n) 1 := by
        have : Real.log 2 ≤ Real.log 2 * max (L n) 1 :=
          le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hm
        nlinarith
      calc |δβ| * Real.log (1 + ‖ω‖ ^ 2) ≤ |δβ| * ((Real.log 2 + 2 + 2 * BL) * max (L n) 1) :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = (|δβ| * max (L n) 1) * (Real.log 2 + 2 + 2 * BL) := by ring
        _ ≤ C0 * (Real.log 2 + 2 + 2 * BL) :=
            mul_le_mul_of_nonneg_right hcut (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith)
    calc |δτ - δβ * Real.log (1 + ‖ω‖ ^ 2)| ≤ |δτ| + |δβ| * Real.log (1 + ‖ω‖ ^ 2) := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hlog0]
      _ ≤ _ := by simp only [Bφ]; linarith
  -- the two sets
  set S₁ : Set E1 := closedAnnulus (K * Real.exp (-3)) (K * Real.exp (-2))
  set S₂ : Set E1 := closedAnnulus (K / 2) K
  have he2 : Real.exp (-2) < 1 / 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
  have he3 : Real.exp (-3) < Real.exp (-2) := Real.exp_lt_exp.2 (by norm_num)
  have hD : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have := h1.2; have := h2.1
    nlinarith
  have hsub : S₁ ∪ S₂ ⊆ closedBall (0 : E1) K := by
    rintro ω (h | h)
    · rw [mem_closedBall, dist_zero_right]; have := h.2; nlinarith
    · rw [mem_closedBall, dist_zero_right]; exact h.2
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hψ₁ : ∀ ω ∈ S₁, ψ ω ≤ Real.log 2 - 4 := fun ω hω => by
    have h1 : ‖ω‖ ≤ K * Real.exp (-2) := hω.2
    have hK2 : 1 ≤ K ^ 2 * Real.exp (-4) := by
      have h0 : Real.exp 2 ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Real.exp_pos 2).le hKe 2
      have h4 : Real.exp 2 ^ 2 * Real.exp (-4) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
      have := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-4)).le
      linarith
    have h2 : 1 + ‖ω‖ ^ 2 ≤ 2 * Real.exp (-4) * K ^ 2 := by
      have : ‖ω‖ ^ 2 ≤ (K * Real.exp (-2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e : (K * Real.exp (-2)) ^ 2 = K ^ 2 * Real.exp (-4) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
      nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at h3
    simp only [ψ]; push_cast at h3; linarith
  have hψ₂ : ∀ ω ∈ S₂, Real.log 2 - 4 + 2 * Δg ≤ ψ ω ∧ |ψ ω| ≤ 2 := fun ω hω => by
    have h1 : K / 2 ≤ ‖ω‖ := hω.1
    have h2 : ‖ω‖ ≤ K := hω.2
    have hlo : K ^ 2 / 4 ≤ 1 + ‖ω‖ ^ 2 := by nlinarith
    have hhi : 1 + ‖ω‖ ^ 2 ≤ 2 * K ^ 2 := by nlinarith
    have l1 := Real.log_le_log (by positivity) hlo
    have l2 := Real.log_le_log (by positivity) hhi
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at l1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at l2
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    push_cast at l1 l2
    simp only [ψ, Δg]
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hmeas1 : MeasurableSet S₁ := closedAnnulus_measurableSet _ _
  have hmeas2 : MeasurableSet S₂ := closedAnnulus_measurableSet _ _
  have hfin : ∀ {S : Set E1}, S ⊆ closedBall (0 : E1) K → volume S ≠ ⊤ := fun hS =>
    (measure_mono hS).trans_lt measure_closedBall_lt_top |>.ne
  have hφcont : Continuous fun ω : E1 => (xK - δβ * ψ ω) ^ 2 := by
    simp only [ψ]
    have hne : ∀ ω : E1, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => by positivity
    fun_prop (disch := exact hne _)
  have hintφ : IntegrableOn (fun ω : E1 => (xK - δβ * ψ ω) ^ 2) (S₁ ∪ S₂) :=
    (hφcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E1) K)).mono_set hsub
  obtain ⟨hA, hB⟩ := setIntegral_sq_two_sets hmeas1 hmeas2 (hfin (subset_union_left.trans hsub))
    (hfin (subset_union_right.trans hsub)) hD (by norm_num : (0 : ℝ) < Δg) hψ₁ hψ₂ hintφ
  -- the measures
  have hμ₁ : volume.real S₁ = K * ce * V := by
    rw [volume_real_closedAnnulus (d := 1) one_pos (by positivity)
      (mul_le_mul_of_nonneg_left he3.le hK0.le)]
    simp only [pow_one, ce]; ring
  have hμ₂ : volume.real S₂ = K / 2 * V := by
    rw [volume_real_closedAnnulus (d := 1) one_pos (by positivity) (by linarith)]
    simp only [pow_one]; ring
  have hce2 : ce ≤ 1 / 2 := by simp only [ce]; have := Real.exp_pos (-3); linarith
  have hmin : min (volume.real S₁) (volume.real S₂) = K * ce * V := by
    rw [hμ₁, hμ₂, min_eq_left]
    have := mul_le_mul_of_nonneg_left hce2 (mul_pos hK0 hV).le
    calc K * ce * V = K * V * ce := by ring
      _ ≤ K * V * (1 / 2) := this
      _ = K / 2 * V := by ring
  rw [hmin] at hA
  rw [hμ₂] at hB
  set I := ∫ ω in S₁ ∪ S₂, (xK - δβ * ψ ω) ^ 2
  -- `(x² + δ_β²)K ≤ 13 I/(Δ²V c_e)`
  have hI0 : 0 ≤ I := setIntegral_nonneg (hmeas1.union hmeas2) fun ω _ => sq_nonneg _
  have hKV : 0 < K * V := mul_pos hK0 hV
  have hQ : Δg ^ 2 * V * ce * ((xK ^ 2 + δβ ^ 2) * K) ≤ 13 * I := by
    have h1 : Δg ^ 2 * δβ ^ 2 * (K * ce * V) ≤ I := by nlinarith
    have h2 : xK ^ 2 * (K / 2 * V) ≤ 2 * I + 2 * 2 ^ 2 * δβ ^ 2 * (K / 2 * V) := hB
    have hΔ1 : Δg ^ 2 ≤ 1 := by simp only [Δg]; norm_num
    have hc1 : ce ≤ 1 := by linarith
    have h3 : Δg ^ 2 * ce * xK ^ 2 * (K * V) ≤ 4 * I + 8 * Δg ^ 2 * ce * δβ ^ 2 * (K * V) := by
      have : xK ^ 2 * (K * V) ≤ 4 * I + 8 * δβ ^ 2 * (K * V) := by nlinarith
      have hdc : 0 ≤ Δg ^ 2 * ce := by positivity
      have hdc1 : Δg ^ 2 * ce ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_left this hdc
      nlinarith
    nlinarith [h1, h3]
  -- the symbol
  have hQp : w2fam.QpT L Δ n u γ K = (xK ^ 2 + δβ ^ 2) * K := by
    simp only [NlBetaFamily.QpT]
    have hsum : ∑ b, w2fam.BvT L Δ n u b ^ 2 * bSqP 1 (w2fam.γT γ b) K = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have : w2fam.BvT L Δ n u b = 0 := by
        simp only [NlBetaFamily.BvT]
        rw [ite_eq_left]
        fin_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [this]; ring
    rw [hsum, add_zero, pow_one]
    have e1 : w2fam.dlt L Δ n u w2fam.iτ = δτ := by
      simp only [NlBetaFamily.dlt, δτ]; show θ 0 - (![0, 1] : Fin 2 → ℝ) 0 = θ 0; simp
    have e2 : w2fam.dlt L Δ n u w2fam.iβ = δβ := by
      simp only [NlBetaFamily.dlt, δβ]; show θ 1 - (![0, 1] : Fin 2 → ℝ) 1 = θ 1 - 1; simp
    rw [e1, e2]
  rw [hQp, add_zero]
  -- `r² ≥ e^{-2B}φ²` on `{|ω| ≤ K}`
  have hrsq : ∀ ω : E1, ‖ω‖ ≤ K →
      Real.exp (-Bφ) ^ 2 * (xK - δβ * ψ ω) ^ 2 ≤ (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2 := by
    intro ω hω
    rw [hrE]
    have h := abs_exp_sub_one_ge (hφB ω hω)
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have hcontr : Continuous fun ω : E1 => (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2 := by
    have : (fun ω : E1 => (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2) =
        fun ω => (Real.exp (xK - δβ * ψ ω) - 1) ^ 2 := funext fun ω => by rw [hrE]
    rw [this]
    simp only [ψ]
    have hne : ∀ ω : E1, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => by positivity
    fun_prop (disch := exact hne _)
  have hintr : IntegrableOn (fun ω : E1 => (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2)
      (closedBall (0 : E1) K) := hcontr.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hball : Real.exp (-Bφ) ^ 2 * I ≤
      ∫ ω in closedBall (0 : E1) K, (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2 := by
    calc Real.exp (-Bφ) ^ 2 * I = ∫ ω in S₁ ∪ S₂, Real.exp (-Bφ) ^ 2 * (xK - δβ * ψ ω) ^ 2 := by
          rw [integral_const_mul]
      _ ≤ ∫ ω in S₁ ∪ S₂, (w2fam.p1CovC L Kd x Δ).rE n u w2fam.η0 ω ^ 2 :=
          setIntegral_mono_on (hintφ.const_mul _) (hintr.mono_set hsub) (hmeas1.union hmeas2)
            fun ω hω => hrsq ω (by have := hsub hω; rwa [mem_closedBall, dist_zero_right] at this)
      _ ≤ _ := setIntegral_mono_set hintr (Eventually.of_forall fun ω => sq_nonneg _)
          (Eventually.of_forall hsub)
  have hE := Real.exp_pos (-Bφ)
  calc Real.exp (-Bφ) ^ 2 * Δg ^ 2 * V * ce / 13 * ((xK ^ 2 + δβ ^ 2) * K) =
      Real.exp (-Bφ) ^ 2 * (Δg ^ 2 * V * ce * ((xK ^ 2 + δβ ^ 2) * K)) / 13 := by ring
    _ ≤ Real.exp (-Bφ) ^ 2 * (13 * I) / 13 := by
        gcongr
    _ = Real.exp (-Bφ) ^ 2 * I := by ring
    _ ≤ _ := hball

/-- **All model inputs of `cor_verify_d_qumle_F3` hold for the witness** on the design of the 51g witness
(`Kₙ = n + 1` points of `[0, 1]`, `Lₙ = log Kₙ`, `Θ_c = ball(ϑ₀, 1/16)`, `Θ_n = ball(ϑ₀, 1/32)`, `H = {0}`,
`C₀ = 1`, any norming `Δ`): `QuNearF`, `QuNearF2`, `QuNearF3` and `ass:nlbeta`(iv) (`hIV`, with `C₄ = 0`). -/
theorem w2_model_inputs (Δ : ℕ → Fin 2 → ℝ) :
    (w2fam.QuNearF Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (1 / 8) (Real.log 2) 0 ∧
      w2fam.QuNearF2 Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (Real.log 2) (fun _ _ _ _ => 0) ∧
      w2fam.QuNearF3 Θcw (fun _ => 0) 4) ∧
    ∃ c4 : ℝ, 0 < c4 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ w2fam.calU (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) Δ Θnw
        (cutP 1 (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) n,
      c4 * w2fam.QpT (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) Δ n u (fun _ => 0)
          (s * (((fun n : ℕ => n + 1) n : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹)) ≤
        (∫ ω in closedBall (0 : E1) (s * (((fun n : ℕ => n + 1) n : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹)),
          (w2fam.p1CovC (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
            (fun n => cubePt 1 (n + 1)) Δ).rE n u w2fam.η0 ω ^ 2) + 0 :=
  ⟨w2_near_inputs_F3, w2_hIV _ (fun n => n + 1) (fun n => cubePt 1 (n + 1)) Δ (fun _ => 0) w_hK
    (fun n => Nat.le_add_left 1 n) w_hL zero_le_one (ball_subset_ball (by norm_num))⟩

end MLEJets.NlBeta.Witness
