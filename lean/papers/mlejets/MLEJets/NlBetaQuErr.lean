import MLEJets.NlBetaQuBook
import MLEJets.Bridge.P1QuPbConcrete

/-!
# `prop:quorders`, unknown smoothness: `E_lat = o(Q)`, `E_diag ≤ C_b{R²o(1) + (τ² + ε'²)C}Q`

Paper: `supp/part1.tex` l.623-627 (proof of `prop:quorders`, *Lower bound*), with
`Q = (v'^2_τ + v_β²)K^d + Σ_av_a²b_a(K)²`: "`E_diag ≤ (Cτ_R² + Cϵ² + o(1))Q + CR²Σ_{a:γ_a=d/2}v_a²`; in `E_lat` the
cross terms […] are `o(Q)` […] and `∫_N(v'^2_τ + m²) = o(Q)`."

For envelopes `m ≤ C₀Σ_b|v_b|w_{γ_b} + A|v_β|Λ_K` and `o ≤ (1+|ω|)⁻¹(C₀Σ_b|v_b|w_{γ_b} + A|v_β|Λ_K)` on
`|ω| ≤ 2K` (`Λ_K = lamE K⁻¹`, `0 ≤ 2γ_b ≤ d`), with scales `K_n → ∞`, `2 ≤ ρ_n ≤ K_n`, `r < ρ_n`:

* **`qu_err_tendsto`**: there are `o_L, o_D → 0` and `C_S'` with, eventually in `n` and for all `c, v_β, v`, `m`, `o`,
  `R`, `τ`, `ε'`: `E_lat(c,m,o) ≤ o_L(n)Q` and `E_diag ≤ C_b(R²o_D(n)Q) + C_b((τ² + ε'²)C_S'Q)`, where
  `Q = (c² + v_β²)K_n^d + Σ_bv_b²b_{γ_b}(K_n)²`.

(The paper's extra `CR²Σ_{γ_a=d/2}v_a²` is absorbed: `ϑ_a(K)/b_a(K)² → 0` also for `γ_a = d/2`.)

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma wP_sq_inv_mul (γ : ℝ) (ω : E) : (1 + ‖ω‖)⁻¹ * wP γ ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ + 1)) := by
  rw [wP_sq, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; ring_nf

lemma wP_sq_inv2_mul (γ : ℝ) (ω : E) : ((1 + ‖ω‖) ^ 2)⁻¹ * wP γ ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ + 2)) := by
  rw [wP_sq, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
  push_cast; ring_nf

/-- **The error bookkeeping of `prop:quorders` with the logarithmic envelope** (see the module docstring). -/
theorem qu_err_tendsto (hd : 1 ≤ d) {q : ℕ} (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {Cc Cb C₀ A r : ℝ} (hCc : 0 ≤ Cc) (hCb : 0 ≤ Cb) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ∃ CS' : ℝ, 0 ≤ CS' ∧ ∀ {Kp ρ : ℕ → ℝ}, Tendsto Kp atTop atTop →
      (∀ᶠ n in atTop, 2 ≤ ρ n ∧ r < ρ n ∧ ρ n ≤ Kp n) →
    ∃ (oL oD : ℕ → ℝ), Tendsto oL atTop (𝓝 0) ∧ Tendsto oD atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (c vβ : ℝ) (v : Fin q → ℝ) (m o : E → ℝ) (R τ ε' : ℝ),
        (∀ ω, 0 ≤ m ω) → (∀ ω, 0 ≤ o ω) →
        (∀ ω : E, ‖ω‖ ≤ 2 * Kp n →
          m ω ≤ C₀ * ∑ b, |v b| * wP (γ b) ω + A * |vβ| * lamE (Kp n)⁻¹ ω) →
        (∀ ω : E, ‖ω‖ ≤ 2 * Kp n →
          o ω ≤ (1 + ‖ω‖)⁻¹ * (C₀ * ∑ b, |v b| * wP (γ b) ω + A * |vβ| * lamE (Kp n)⁻¹ ω)) →
        ElatC d Cc r (ρ n) (Kp n) c m o ≤
            oL n * ((c ^ 2 + vβ ^ 2) * Kp n ^ d + ∑ b, v b ^ 2 * bSqP d (γ b) (Kp n)) ∧
          EdiagC d Cb R τ ε' (ρ n) (Kp n) m o ≤
            Cb * (R ^ 2 * oD n * ((c ^ 2 + vβ ^ 2) * Kp n ^ d + ∑ b, v b ^ 2 * bSqP d (γ b) (Kp n))) +
              Cb * ((τ ^ 2 + ε' ^ 2) * CS' * ((c ^ 2 + vβ ^ 2) * Kp n ^ d +
                ∑ b, v b ^ 2 * bSqP d (γ b) (Kp n))) := by
  classical
  have hd0 : 0 < d := hd
  -- the ratios
  set M : ℝ := max (max (C₀ ^ 2) (A ^ 2)) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMC : C₀ ^ 2 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMA : A ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  set NN : ℝ := ((q + 2 : ℕ) : ℝ) with hNN
  have hNN0 : 0 ≤ NN := Nat.cast_nonneg _
  set CS := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  refine ⟨NN * M * (2 * 3 ^ d + CS), by positivity, fun {Kp ρ} hK hρ => ?_⟩
  set rL : ℕ → ℝ := fun n => (2 * (∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
        (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
          (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + Kp n + r) ^ max ((d : ℝ) - 1 - 0) 0)))) / Kp n ^ d
  have hrL : Tendsto rL atTop (𝓝 0) := (elat_log_ratio hd r hr).comp hK
  set rW : ℕ → ℝ := fun n => (∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) /
    Kp n ^ d
  have hrW : Tendsto rW atTop (𝓝 0) := (intLam_wsq_ratio hd).comp hK
  have hρ' : ∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ Kp n := hρ.mono fun n h => ⟨h.2.1, h.2.2⟩
  have hP := fun b => Part1Lower.wpow_ratio_tendsto hd0 (hγ b).1 (hγ b).2 hK hr hρ'
  set rP : Fin q → ℕ → ℝ := fun b n =>
    ((∫ ω in (closedAnnulus (1 / 2) (2 * Kp n) : Set E), (1 + ‖ω‖) ^ (-(2 * γ b + 1))) +
      ∫ ω in latN d (ρ n) (Kp n) r, (1 + ‖ω‖) ^ (-(2 * γ b))) / bSqP d (γ b) (Kp n)
  have hrP : ∀ b, Tendsto (rP b) atTop (𝓝 0) := fun b => by
    have := (hP b).2.1.add (hP b).2.2
    simpa only [rP, add_div, add_zero] using this
  set rT : Fin q → ℕ → ℝ := fun b n => varthetaP d (γ b) (Kp n) / bSqP d (γ b) (Kp n)
  have hrT : ∀ b, Tendsto (rT b) atTop (𝓝 0) := fun b => (hP b).1
  have hsum : ∀ F : Fin q → ℕ → ℝ, (∀ b, Tendsto (F b) atTop (𝓝 0)) →
      Tendsto (fun n => ∑ b, |F b n|) atTop (𝓝 0) := fun F hF => by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun b _ => (hF b).abs
    simpa using this
  set oL : ℕ → ℝ := fun n => Cc * NN * M * (∑ b, |rP b n| + |rL n|)
  set oD : ℕ → ℝ := fun n => NN * M * (∑ b, |rT b n| + |rW n|)
  set CS' : ℝ := NN * M * (2 * 3 ^ d + CS)
  refine ⟨oL, oD, ?_, ?_, ?_⟩
  · have := (((hsum rP hrP).add hrL.abs).const_mul (Cc * NN * M))
    simpa [oL] using this
  · have := (((hsum rT hrT).add hrW.abs).const_mul (NN * M))
    simpa [oD] using this
  -- eventual facts
  have hbig : ∀ b, ∀ᶠ n in atTop, (∫ ω in (closedAnnulus 0 1 : Set E), wP (γ b) ω ^ 2) ≤ bSqP d (γ b) (Kp n) :=
    fun b => ((Part1Lower.bSqP_tendsto_atTop hd0 (hγ b).1 (hγ b).2).comp hK).eventually_ge_atTop _
  filter_upwards [hρ, hK.eventually_ge_atTop 1, eventually_all.2 hbig,
    eventually_all.2 fun b => ((Part1Lower.bSqP_tendsto_atTop hd0 (hγ b).1 (hγ b).2).comp hK).eventually_gt_atTop 0]
    with n ⟨hρ2, hrρ, hρK⟩ hK1 hbign hbpos c vβ v m o R τ ε' hm0 ho0 hm ho
  set K := Kp n
  have hK0 : 0 < K := by linarith
  have hKd : 0 < K ^ d := by positivity
  set Λ : E → ℝ := lamE K⁻¹
  have hΛc : Continuous Λ := by
    have hne : ∀ ω : E, K⁻¹ * (1 + ‖ω‖) ≠ 0 := fun ω => by positivity
    show Continuous fun ω : E => lamE K⁻¹ ω
    unfold lamE
    fun_prop (disch := exact hne _)
  have hΛ1 : ∀ ω, 1 ≤ Λ ω := fun ω => one_le_lamE _ _
  have hΛ0 : ∀ ω, 0 ≤ Λ ω := fun ω => zero_le_one.trans (hΛ1 ω)
  -- the envelope family
  set a : Fin q ⊕ Fin 2 → ℝ := Sum.elim (fun b => C₀ * v b) ![c, A * vβ] with ha
  set φ : Fin q ⊕ Fin 2 → E → ℝ := Sum.elim (fun b => wP (γ b)) (fun _ => Λ) with hφ
  have hφc : ∀ i, Continuous (φ i) := fun i => by
    rcases i with b | j
    · exact continuous_wP (γ b)
    · exact hΛc
  have hφ0 : ∀ i ω, 0 ≤ φ i ω := fun i ω => by
    rcases i with b | j
    · exact Part1Lower.wP_nonneg _ _
    · exact hΛ0 ω
  have hsumφ : ∀ ω, ∑ i, |a i| * φ i ω = C₀ * ∑ b, |v b| * wP (γ b) ω + (|c| * Λ ω + A * |vβ| * Λ ω) := by
    intro ω
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.mul_sum]
    simp only [a, φ, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_mul, abs_of_nonneg hC₀, abs_of_nonneg hA]
    ring_nf
  have hm' : ∀ ω : E, ‖ω‖ ≤ 2 * K → |c| + m ω ≤ ∑ i, |a i| * φ i ω := fun ω hω => by
    rw [hsumφ]
    have := hm ω hω
    have : |c| ≤ |c| * Λ ω := le_mul_of_one_le_right (abs_nonneg _) (hΛ1 ω)
    linarith
  have ho' : ∀ ω : E, ‖ω‖ ≤ 2 * K → o ω ≤ (1 + ‖ω‖)⁻¹ * ∑ i, |a i| * φ i ω := fun ω hω => by
    rw [hsumφ]
    refine (ho ω hω).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 0 ≤ |c| * Λ ω := mul_nonneg (abs_nonneg _) (hΛ0 ω)
    linarith
  obtain ⟨hEl, hEd⟩ := elat_ediag_sum_le (d := d) a φ hφc hφ0 (Cc := Cc) (Cb := Cb) (r := r) (ρ := ρ n)
    (K := K) (R := R) (τ := τ) (ε' := ε') (c := c) hCc hCb (by linarith) hρ2 hρK hm0 ho0 hm' ho'
  have hcard : ((Fintype.card (Fin q ⊕ Fin 2) : ℕ) : ℝ) = NN := by
    simp [NN, Fintype.card_sum]
  rw [hcard] at hEl hEd
  -- the per-term integrals
  set Ah : Set E := closedAnnulus (1 / 2) (2 * K)
  set A1 : Set E := closedAnnulus 1 (2 * K)
  set B2 : Set E := closedBall (0 : E) (2 * K)
  have hAhB : Ah ⊆ B2 := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hA1B : A1 ⊆ B2 := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hNB : latN d (ρ n) K r ⊆ B2 := fun ω hω => by
    rw [mem_closedBall_zero_iff]
    rcases hω with h | h
    · have := (abs_le.1 h).2; linarith
    · have := (abs_le.1 h).2; linarith
  have hNm : MeasurableSet (latN d (ρ n) K r) := (Part1Lower.latN_isCompact (ρ n) K r).isClosed.measurableSet
  have hw1c : Continuous fun ω : E => (1 + ‖ω‖)⁻¹ := Continuous.inv₀ (continuous_const.add continuous_norm)
    fun ω => (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hw2c : Continuous fun ω : E => ((1 + ‖ω‖) ^ 2)⁻¹ :=
    Continuous.inv₀ ((continuous_const.add continuous_norm).pow 2) fun ω =>
      pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  -- power terms
  have hP1 : ∀ b, (∫ ω in Ah, (1 + ‖ω‖)⁻¹ * wP (γ b) ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * wP (γ b) ω ^ 2 ≤
      |rP b n| * bSqP d (γ b) K := fun b => by
    have e1 : (∫ ω in Ah, (1 + ‖ω‖)⁻¹ * wP (γ b) ω ^ 2) =
        ∫ ω in Ah, (1 + ‖ω‖) ^ (-(2 * γ b + 1)) := by simp_rw [wP_sq_inv_mul]
    have e2 : (∫ ω in latN d (ρ n) K r, 1 * wP (γ b) ω ^ 2) =
        ∫ ω in latN d (ρ n) K r, (1 + ‖ω‖) ^ (-(2 * γ b)) := by simp_rw [one_mul, wP_sq]
    rw [e1, e2]
    have hb := hbpos b
    have : (∫ ω in Ah, (1 + ‖ω‖) ^ (-(2 * γ b + 1))) + ∫ ω in latN d (ρ n) K r, (1 + ‖ω‖) ^ (-(2 * γ b)) =
        rP b n * bSqP d (γ b) K := by
      simp only [rP]; exact (div_mul_cancel₀ _ hb.ne').symm
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hb.le
  have hP2 : ∀ b, (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * wP (γ b) ω ^ 2) ≤ |rT b n| * bSqP d (γ b) K := fun b => by
    have e1 : (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * wP (γ b) ω ^ 2) = varthetaP d (γ b) K := by
      rw [varthetaP_eq]; simp_rw [wP_sq_inv2_mul]; rfl
    rw [e1]
    have hb := hbpos b
    have : varthetaP d (γ b) K = rT b n * bSqP d (γ b) K := by
      simp only [rT]; exact (div_mul_cancel₀ _ hb.ne').symm
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hb.le
  have hP3 : ∀ b, (∫ ω in Ah, 1 * wP (γ b) ω ^ 2) ≤ 2 * 3 ^ d * bSqP d (γ b) K := fun b => by
    have h3 := Part1Lower.ball_scale_le_bSqP (d := d) (hγ b).1 (l := 3) (R := K) (by norm_num) hK1
    have hsub : Ah ⊆ ball (0 : E) (3 * K) := fun ω hω => by
      rw [mem_ball_zero_iff]; have := hω.2; linarith
    have hint : IntegrableOn (fun ω : E => MLEJets.Bridge.wN (γ b) ‖ω‖ ^ 2) (ball (0 : E) (3 * K)) :=
      MLEJets.Bridge.integrableOn_wN_sq_ball (γ b) (hγ b).1 _
    have hle : (∫ ω in Ah, 1 * wP (γ b) ω ^ 2) ≤ ∫ ω in ball (0 : E) (3 * K), MLEJets.Bridge.wN (γ b) ‖ω‖ ^ 2 := by
      simp_rw [one_mul, Part1Lower.wP_sq_eq_wN_sq]
      exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball fun ω _ => sq_nonneg _)
        (Eventually.of_forall hsub)
    have h33 : (3 : ℝ) ^ d * ((∫ ω in (closedAnnulus 0 1 : Set E), wP (γ b) ω ^ 2) + bSqP d (γ b) K) ≤
        2 * 3 ^ d * bSqP d (γ b) K := by
      have := hbign b
      have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
      nlinarith
    exact hle.trans (h3.trans h33)
  -- logarithmic terms
  have hL1 : (∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2 ≤ |rL n| * K ^ d := by
    have i1 : (∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) ≤ ∫ ω in B2, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
      setIntegral_mono_ball (F := fun ω => (1 + ‖ω‖)⁻¹ * Λ ω ^ 2)
        (G := fun ω => lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) (fun ω => mul_nonneg (by positivity) (sq_nonneg _))
        ((hΛc.pow 2).mul hw1c)
        (closedAnnulus_measurableSet _ _) measurableSet_closedBall hAhB le_rfl
        (fun ω _ => le_of_eq (by ring)) (fun ω _ => mul_nonneg (sq_nonneg _) (by positivity))
    set ℓ := 1 + Real.log 3 + Real.log K
    have i2 : (∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2) ≤ ∫ ω in latN d (ρ n) K r, ℓ ^ 2 * (1 + ‖ω‖) ^ (-(0 : ℝ)) :=
      setIntegral_mono_ball (F := fun ω => 1 * Λ ω ^ 2) (G := fun ω => ℓ ^ 2 * (1 + ‖ω‖) ^ (-(0 : ℝ)))
        (fun ω => mul_nonneg zero_le_one (sq_nonneg _)) (continuous_const.mul
        ((continuous_const.add continuous_norm).rpow_const fun ω =>
          Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'))
        hNm hNm le_rfl hNB (fun ω hω => by
          rw [neg_zero, Real.rpow_zero, mul_one, one_mul]
          have hb : ‖ω‖ ≤ 2 * K := mem_closedBall_zero_iff.1 (hNB hω)
          exact pow_le_pow_left₀ (hΛ0 ω) (lamE_inv_le hK1 hb) 2)
        (fun ω _ => mul_nonneg (sq_nonneg _) (by positivity))
    have i3 := Part1Lower.latN_wpow_le (d := d) hd0 0 hr hrρ hρK
    have hℓ : 0 ≤ ℓ ^ 2 := sq_nonneg _
    have hI0 : 0 ≤ ∫ ω in B2, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
    have : (2 * (∫ ω in B2, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + ℓ ^ 2 *
        (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)))) = rL n * K ^ d := by
      simp only [rL]; exact (div_mul_cancel₀ _ hKd.ne').symm
    have hfin : (∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2 ≤ rL n * K ^ d := by
      rw [← this]
      exact (add_le_add i1 i2).trans (add_le_add (le_mul_of_one_le_left hI0 one_le_two)
        ((le_of_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left i3 hℓ)))
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hKd.le)
  have hL2 : (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * Λ ω ^ 2) ≤ |rW n| * K ^ d := by
    have i1 : (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * Λ ω ^ 2) ≤
        ∫ ω in B2, lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ :=
      setIntegral_mono_ball (F := fun ω => ((1 + ‖ω‖) ^ 2)⁻¹ * Λ ω ^ 2)
        (G := fun ω => lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) (fun ω => mul_nonneg (by positivity) (sq_nonneg _))
        ((hΛc.pow 2).mul hw2c)
        (closedAnnulus_measurableSet _ _) measurableSet_closedBall hA1B le_rfl
        (fun ω _ => le_of_eq (by ring)) (fun ω _ => mul_nonneg (sq_nonneg _) (by positivity))
    have : (∫ ω in B2, lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) = rW n * K ^ d := by
      simp only [rW]; exact (div_mul_cancel₀ _ hKd.ne').symm
    rw [this] at i1
    exact i1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hKd.le)
  have hL3 : (∫ ω in Ah, 1 * Λ ω ^ 2) ≤ CS * K ^ d := by
    have i1 : (∫ ω in Ah, 1 * Λ ω ^ 2) ≤ ∫ ω in B2, lamE K⁻¹ ω ^ 2 :=
      setIntegral_mono_ball (F := fun ω => 1 * Λ ω ^ 2) (G := fun ω => lamE K⁻¹ ω ^ 2)
        (fun ω => mul_nonneg zero_le_one (sq_nonneg _)) (hΛc.pow 2)
        (closedAnnulus_measurableSet _ _) measurableSet_closedBall hAhB le_rfl
        (fun ω _ => le_of_eq (by ring)) (fun ω _ => sq_nonneg _)
    exact i1.trans (intLam_ball_le hd hK1)
  -- assembly
  set Qx : ℝ := (c ^ 2 + vβ ^ 2) * K ^ d + ∑ b, v b ^ 2 * bSqP d (γ b) K
  have hvb : ∀ b, 0 ≤ v b ^ 2 * bSqP d (γ b) K := fun b => mul_nonneg (sq_nonneg _) (hbpos b).le
  have hSP : ∑ b, |rP b n| ≥ 0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hST : ∑ b, |rT b n| ≥ 0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsplit : ∀ F : Fin q ⊕ Fin 2 → ℝ, ∑ i, a i ^ 2 * F i =
      ∑ b, (C₀ * v b) ^ 2 * F (Sum.inl b) + (c ^ 2 * F (Sum.inr 0) + (A * vβ) ^ 2 * F (Sum.inr 1)) := by
    intro F
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [a, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcA : c ^ 2 + (A * vβ) ^ 2 ≤ M * (c ^ 2 + vβ ^ 2) := by
    rw [mul_pow]; nlinarith [sq_nonneg c, sq_nonneg vβ]
  have hsumle : ∀ (x y : Fin q → ℝ), (∀ b, 0 ≤ x b) → ∑ b, x b * y b ≤ (∑ b, |y b|) * ∑ b, x b := by
    intro x y hx
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    calc x b * y b ≤ x b * |y b| := mul_le_mul_of_nonneg_left (le_abs_self _) (hx b)
      _ ≤ ∑ j, |y b| * x j := by
          rw [mul_comm]; exact Finset.single_le_sum (f := fun j => |y b| * x j)
            (fun j _ => mul_nonneg (abs_nonneg _) (hx j)) (Finset.mem_univ b)
  constructor
  · refine hEl.trans ?_
    rw [hsplit]
    simp only [φ, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ b, (C₀ * v b) ^ 2 * ((∫ ω in Ah, (1 + ‖ω‖)⁻¹ * wP (γ b) ω ^ 2) +
        ∫ ω in latN d (ρ n) K r, 1 * wP (γ b) ω ^ 2) ≤ M * ((∑ b, |rP b n|) * ∑ b, v b ^ 2 * bSqP d (γ b) K) := by
      calc _ ≤ ∑ b, (C₀ * v b) ^ 2 * (|rP b n| * bSqP d (γ b) K) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hP1 b) (sq_nonneg _)
        _ ≤ ∑ b, M * (v b ^ 2 * bSqP d (γ b) K * |rP b n|) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [mul_pow]
            have := mul_le_mul_of_nonneg_right hMC (mul_nonneg (hvb b) (abs_nonneg (rP b n)))
            nlinarith [abs_nonneg (rP b n), hvb b]
        _ = M * ∑ b, v b ^ 2 * bSqP d (γ b) K * |rP b n| := by rw [Finset.mul_sum]
        _ ≤ M * ((∑ b, |rP b n|) * ∑ b, v b ^ 2 * bSqP d (γ b) K) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have := hsumle (fun b => v b ^ 2 * bSqP d (γ b) K) (fun b => |rP b n|) hvb
            simpa [abs_abs] using this
    have h2 : c ^ 2 * ((∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2) +
        (A * vβ) ^ 2 * ((∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2) ≤
        M * (|rL n| * ((c ^ 2 + vβ ^ 2) * K ^ d)) := by
      rw [← add_mul]
      calc _ ≤ (c ^ 2 + (A * vβ) ^ 2) * (|rL n| * K ^ d) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ ≤ (M * (c ^ 2 + vβ ^ 2)) * (|rL n| * K ^ d) :=
            mul_le_mul_of_nonneg_right hcA (mul_nonneg (abs_nonneg _) hKd.le)
        _ = _ := by ring
    have hQ1 : (∑ b, |rP b n|) * ∑ b, v b ^ 2 * bSqP d (γ b) K ≤ (∑ b, |rP b n|) * Qx :=
      mul_le_mul_of_nonneg_left (by simp only [Qx]; nlinarith [sq_nonneg c, sq_nonneg vβ]) hSP
    have hQ2 : |rL n| * ((c ^ 2 + vβ ^ 2) * K ^ d) ≤ |rL n| * Qx :=
      mul_le_mul_of_nonneg_left (by simp only [Qx]; linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hvb b])
        (abs_nonneg _)
    have hM0 : 0 ≤ M := by linarith
    calc Cc * (NN * (∑ b, (C₀ * v b) ^ 2 * ((∫ ω in Ah, (1 + ‖ω‖)⁻¹ * wP (γ b) ω ^ 2) +
          ∫ ω in latN d (ρ n) K r, 1 * wP (γ b) ω ^ 2) +
        (c ^ 2 * ((∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2) +
        (A * vβ) ^ 2 * ((∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Λ ω ^ 2) + ∫ ω in latN d (ρ n) K r, 1 * Λ ω ^ 2))))
        ≤ Cc * (NN * (M * ((∑ b, |rP b n|) * Qx) + M * (|rL n| * Qx))) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left hQ1 hM0)
          · exact h2.trans (mul_le_mul_of_nonneg_left hQ2 hM0)
      _ = oL n * Qx := by simp only [oL]; ring
  · refine hEd.trans ?_
    rw [hsplit]
    simp only [φ, Sum.elim_inl, Sum.elim_inr]
    set T2 := τ ^ 2 + ε' ^ 2
    have hT2 : 0 ≤ T2 := by positivity
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg _
    have hM0 : 0 ≤ M := by linarith
    have h1 : ∑ b, (C₀ * v b) ^ 2 * (R ^ 2 * (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * wP (γ b) ω ^ 2) +
        T2 * ∫ ω in Ah, 1 * wP (γ b) ω ^ 2) ≤
        M * (R ^ 2 * ((∑ b, |rT b n|) * ∑ b, v b ^ 2 * bSqP d (γ b) K) +
          T2 * (2 * 3 ^ d * ∑ b, v b ^ 2 * bSqP d (γ b) K)) := by
      calc _ ≤ ∑ b, M * (R ^ 2 * (v b ^ 2 * bSqP d (γ b) K * |rT b n|) +
            T2 * (2 * 3 ^ d * (v b ^ 2 * bSqP d (γ b) K))) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have e1 := mul_le_mul_of_nonneg_left (hP2 b) hR2
            have e2 := mul_le_mul_of_nonneg_left (hP3 b) hT2
            have hX : 0 ≤ R ^ 2 * (v b ^ 2 * bSqP d (γ b) K * |rT b n|) +
                T2 * (2 * 3 ^ d * (v b ^ 2 * bSqP d (γ b) K)) := by
              have := hvb b; positivity
            calc (C₀ * v b) ^ 2 * (R ^ 2 * (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * wP (γ b) ω ^ 2) +
                  T2 * ∫ ω in Ah, 1 * wP (γ b) ω ^ 2)
                ≤ C₀ ^ 2 * v b ^ 2 * (R ^ 2 * (|rT b n| * bSqP d (γ b) K) +
                  T2 * (2 * 3 ^ d * bSqP d (γ b) K)) := by
                  rw [mul_pow]
                  exact mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
              _ = C₀ ^ 2 * (R ^ 2 * (v b ^ 2 * bSqP d (γ b) K * |rT b n|) +
                  T2 * (2 * 3 ^ d * (v b ^ 2 * bSqP d (γ b) K))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hMC hX
        _ = M * (R ^ 2 * (∑ b, v b ^ 2 * bSqP d (γ b) K * |rT b n|) +
            T2 * (2 * 3 ^ d * ∑ b, v b ^ 2 * bSqP d (γ b) K)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ ≤ _ := by
            gcongr
            have := hsumle (fun b => v b ^ 2 * bSqP d (γ b) K) (fun b => |rT b n|) hvb
            simpa [abs_abs] using this
    have h2 : c ^ 2 * (R ^ 2 * (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * Λ ω ^ 2) + T2 * ∫ ω in Ah, 1 * Λ ω ^ 2) +
        (A * vβ) ^ 2 * (R ^ 2 * (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * Λ ω ^ 2) + T2 * ∫ ω in Ah, 1 * Λ ω ^ 2) ≤
        M * (R ^ 2 * (|rW n| * ((c ^ 2 + vβ ^ 2) * K ^ d)) + T2 * (CS * ((c ^ 2 + vβ ^ 2) * K ^ d))) := by
      rw [← add_mul]
      have e : R ^ 2 * (∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * Λ ω ^ 2) + T2 * ∫ ω in Ah, 1 * Λ ω ^ 2 ≤
          R ^ 2 * (|rW n| * K ^ d) + T2 * (CS * K ^ d) :=
        add_le_add (mul_le_mul_of_nonneg_left hL2 hR2) (mul_le_mul_of_nonneg_left hL3 hT2)
      calc _ ≤ (c ^ 2 + (A * vβ) ^ 2) * (R ^ 2 * (|rW n| * K ^ d) + T2 * (CS * K ^ d)) :=
            mul_le_mul_of_nonneg_left e (by positivity)
        _ ≤ (M * (c ^ 2 + vβ ^ 2)) * (R ^ 2 * (|rW n| * K ^ d) + T2 * (CS * K ^ d)) :=
            mul_le_mul_of_nonneg_right hcA (by positivity)
        _ = _ := by ring
    have hX1 : ∑ b, v b ^ 2 * bSqP d (γ b) K ≤ Qx := by
      simp only [Qx]; nlinarith [sq_nonneg c, sq_nonneg vβ]
    have hX2 : (c ^ 2 + vβ ^ 2) * K ^ d ≤ Qx := by
      simp only [Qx]; linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hvb b]
    have hS0 : 0 ≤ ∑ b, v b ^ 2 * bSqP d (γ b) K := Finset.sum_nonneg fun b _ => hvb b
    have hST0 : 0 ≤ ∑ b, |rT b n| := hST
    have k1 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 hST0) hR2)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 (by positivity)) hT2)) hM0)
    have k2 := h2.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX2 (abs_nonneg _)) hR2)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX2 hCS) hT2)) hM0)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add k1 k2) hNN0) hCb).trans
      (le_of_eq ?_)
    simp only [oD, CS']; ring

end MLEJets.NlBeta
