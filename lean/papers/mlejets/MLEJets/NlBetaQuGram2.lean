import MLEJets.NlBetaQuGram

/-!
# `prop:quorders` with unknown smoothness: the band and the nondegeneracy step (continued)

See `NlBetaQuGram` for the paper references.

* `band_le`: the band `1 ≤ |ω| ≤ ρ` at a fixed scale.
* **`nlbetaN_gram`**: `2c₁Q ≤ ∫_{ρₙ≤|ω|≤K}s_v²`, eventually, uniformly in `v`, `c₁` independent of the construction
  scale.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

set_option maxHeartbeats 2000000 in
/-- **The band `1 ≤ |ω| ≤ ρ`** at a fixed `K`: `∫_{1≤|ω|≤ρ}s_v² ≤ N{C_e²Σ_b(mkP v)_b²b_b(ρ)² + (c² + v_β²)ℓ²|A(1,ρ)|}`,
`ℓ = (2 + C_β)(1 + log 3 + log K)`. -/
lemma band_le (L : ℕ → ℝ) (n : ℕ) (v : Fin q → ℝ) (γ : Fin q → ℝ) {Ce : ℝ} (hsc : ∀ b, Continuous (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω) {K ρ : ℝ} (hK1 : 1 ≤ K)
    (hρK : ρ ≤ K) :
    ∫ ω in (closedAnnulus 1 ρ : Set E), P.symb L n v ω ^ 2 ≤ ((q + 2 : ℕ) : ℝ) *
      (max Ce 0 ^ 2 * ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) ρ +
        ((v P.iτ + 2 * v P.iβ * (L n - Real.log K)) ^ 2 + v P.iβ ^ 2) *
          ((2 + P.Cβ) * (1 + Real.log 3 + Real.log K)) ^ 2 * bSqP d 0 ρ) := by
  classical
  set c0 := v P.iτ + 2 * v P.iβ * (L n - Real.log K)
  set Cβ := P.Cβ
  have hCβ0 : 0 ≤ Cβ := (abs_nonneg _).trans (P.score_β 0)
  set NN : ℝ := ((q + 2 : ℕ) : ℝ)
  set Ce' := max Ce 0
  set ℓ : ℝ := (2 + Cβ) * (1 + Real.log 3 + Real.log K)
  have hK0 : (0 : ℝ) < K := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    simp only [ℓ]; nlinarith
  have hσβ : ∀ ω : E, ‖ω‖ ≤ 2 * K → |P.sc P.iβ ω + 2 * Real.log K| ≤ ℓ := fun ω hω => by
    have h1 := (logOsc_of_centred (g := P.sc P.iβ) (C := Cβ) (fun ω => P.score_β ω) hK0).2 ω
    exact h1.trans (mul_le_mul_of_nonneg_left (MLEJets.NlBeta.lamE_inv_le hK1 hω) (by positivity))
  set a : Fin q ⊕ Fin 2 → ℝ := Sum.elim (P.mkP v) ![c0, v P.iβ]
  set φ : Fin q ⊕ Fin 2 → E → ℝ := Sum.elim (fun b ω => Ce' * wP (γ b) ω) (fun _ _ => ℓ)
  have hφc : ∀ i, Continuous (φ i) := fun i => by
    rcases i with b | j
    · exact continuous_const.mul (continuous_wP _)
    · exact continuous_const
  have hpt : ∀ ω : E, ‖ω‖ ≤ 2 * K → P.symb L n v ω ^ 2 ≤ NN * ∑ i, a i ^ 2 * φ i ω ^ 2 := fun ω hω => by
    have hs : |∑ b, P.mkP v b * P.sc b ω| ≤ ∑ b, |P.mkP v b| * (Ce' * wP (γ b) ω) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      by_cases hb : b = P.iτ ∨ b = P.iβ
      · have : P.mkP v b = 0 := by simp only [mkP, hb, ite_true]
        simp [this]
      · push Not at hb
        exact mul_le_mul_of_nonneg_left ((hsenv b hb.1 hb.2 ω).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Part1Lower.wP_nonneg _ _))) (abs_nonneg _)
    have hβ' : |v P.iβ * (P.sc P.iβ ω + 2 * Real.log K)| ≤ |v P.iβ| * ℓ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσβ ω hω) (abs_nonneg _)
    have hc : |c0| ≤ |c0| * ℓ := le_mul_of_one_le_right (abs_nonneg _) hℓ1
    have hsum : ∑ i, |a i| * φ i ω = ∑ b, |P.mkP v b| * (Ce' * wP (γ b) ω) + (|c0| * ℓ + |v P.iβ| * ℓ) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [a, φ, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hle : |P.symb L n v ω| ≤ ∑ i, |a i| * φ i ω := by
      rw [hsum, P.symb_split_K L n v K ω]
      calc _ ≤ |c0| + (|v P.iβ * (P.sc P.iβ ω + 2 * Real.log K)| + |∑ b, P.mkP v b * P.sc b ω|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ _ := by linarith
    have h2 := sum_abs_mul_sq_le a φ ω
    have hcard : ((Fintype.card (Fin q ⊕ Fin 2) : ℕ) : ℝ) = NN := by simp [NN, Fintype.card_sum]
    rw [hcard] at h2
    calc P.symb L n v ω ^ 2 = |P.symb L n v ω| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i, |a i| * φ i ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ ≤ _ := h2
  have hBall : (closedAnnulus 1 ρ : Set E) ⊆ closedBall (0 : E) (2 * K) := fun ω hω => by
    rw [mem_closedBall_zero_iff]; have := hω.2; linarith
  have hQs : Continuous fun ω => ∑ i, a i ^ 2 * φ i ω ^ 2 := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((hφc i).pow 2)
  have hQc : Continuous fun ω => NN * ∑ i, a i ^ 2 * φ i ω ^ 2 := continuous_const.mul hQs
  have hC1 : ∫ ω in (closedAnnulus 1 ρ : Set E), P.symb L n v ω ^ 2 ≤
      ∫ ω in (closedAnnulus 1 ρ : Set E), 1 * (NN * ∑ i, a i ^ 2 * φ i ω ^ 2) :=
    setIntegral_mono_ball (G := fun ω => 1 * (NN * ∑ i, a i ^ 2 * φ i ω ^ 2)) (fun ω => sq_nonneg _)
      (continuous_const.mul hQc) (closedAnnulus_measurableSet _ _)
      (closedAnnulus_measurableSet _ _) le_rfl hBall (fun ω hω => by
        rw [one_mul]; exact hpt ω (by have := hω.2; linarith))
      (fun ω _ => by rw [one_mul]; exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hcard : ((Fintype.card (Fin q ⊕ Fin 2) : ℕ) : ℝ) = NN := by simp [NN, Fintype.card_sum]
  have hI := integral_sum_mul_le a φ (fun _ => (1 : ℝ)) hφc continuous_const hBall
  rw [hcard] at hI
  rw [hI, Fintype.sum_sum_type, Fin.sum_univ_two] at hC1
  simp only [a, φ, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hC1
  have hb : ∀ b, ∫ ω in (closedAnnulus 1 ρ : Set E), (Ce' * wP (γ b) ω) ^ 2 = Ce' ^ 2 * bSqP d (γ b) ρ := by
    intro b; simp_rw [mul_pow]; rw [integral_const_mul]; rfl
  have hl : ∫ ω in (closedAnnulus 1 ρ : Set E), ℓ ^ 2 = ℓ ^ 2 * bSqP d 0 ρ := by
    rw [bSqP_zero_eq, ← integral_const_mul]; simp
  simp only [hb, hl] at hC1
  refine hC1.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  have e : ∀ x, P.mkP v x ^ 2 * (Ce' ^ 2 * bSqP d (γ x) ρ) = Ce' ^ 2 * (P.mkP v x ^ 2 * bSqP d (γ x) ρ) :=
    fun x => by ring
  simp only [e]
  ring

set_option maxHeartbeats 4000000 in
/-- **`prop:quorders`, nondegeneracy and band** (see the module docstring). -/
theorem nlbetaN_gram (hd : 1 ≤ d) (L : ℕ → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce : ℝ}
    (hsc : ∀ b, Continuous (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) :
    ∃ c₁ > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      2 * c₁ * (((v P.iτ + 2 * v P.iβ * (L n - Real.log (t / h n))) ^ 2 + v P.iβ ^ 2) * (t / h n) ^ d +
          ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (t / h n)) ≤
        ∫ ω in (closedAnnulus (max 2 (Real.log (1 / h n))) (t / h n) : Set E), P.symb L n v ω ^ 2 := by
  classical
  have hd0 : 0 < d := hd
  obtain ⟨lam, hlam, Hgr⟩ := hgr
  obtain ⟨cb, hcb, Hbl⟩ := hbl
  obtain ⟨cβ, hcβ, Hβ⟩ := int_sigβ_ge hd (hsc P.iβ) (C := P.Cβ) (fun ω => P.score_β ω)
  obtain ⟨ca, hca, Ha⟩ := MLEJets.Bridge.P1ScoreFamily.bSqP_ge_pow_all (d := d) hd0 le_rfl
    (by rw [mul_zero]; positivity)
  set cmin := min (min ca cβ) cb
  have hcmin : 0 < cmin := lt_min (lt_min hca hcβ) hcb
  refine ⟨lam * cmin / 4, by positivity, fun t ht0 ht2 => ?_⟩
  -- scales
  set y : ℕ → ℝ := fun n => 1 / h n
  have hy : Tendsto y atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)
    refine this.congr fun n => ?_
    simp [y]
  have hKy : ∀ n, t / h n = t * y n := fun n => by simp [y, div_eq_mul_inv]
  have hK : Tendsto (fun n => t * y n) atTop atTop := hy.const_mul_atTop ht0
  -- the band ratios
  have hrb : ∀ b, Tendsto (fun n => bSqP d (γ b) (max 2 (Real.log (y n))) / bSqP d (γ b) (t * y n)) atTop (𝓝 0) :=
    fun b => bSqP_logRho_ratio_scaled hd0 (hγ b).1 (hγ b).2 hy ht0 (by linarith)
  have hrL := band_ratio_tendsto hd ht0 (by linarith) hy
  set Cβ := P.Cβ
  have hCβ0 : 0 ≤ Cβ := (abs_nonneg _).trans (P.score_β 0)
  set V0 : ℝ := (∫ ω in (closedAnnulus 0 1 : Set E), wP 0 ω ^ 2) + bSqP d 0 1
  set NN : ℝ := ((q + 2 : ℕ) : ℝ)
  set Ce2 : ℝ := max Ce 0 ^ 2
  set o : ℕ → ℝ := fun n => NN * (V0 * (2 + Cβ) ^ 2 * |(2 * max 2 (Real.log (y n))) ^ d *
      (1 + Real.log 3 + Real.log (t * y n)) ^ 2 / (t * y n) ^ d| +
    Ce2 * ∑ b, |bSqP d (γ b) (max 2 (Real.log (y n))) / bSqP d (γ b) (t * y n)|)
  have ho : Tendsto o atTop (𝓝 0) := by
    have h1 := hrL.abs.const_mul (V0 * (2 + Cβ) ^ 2)
    have h2 := (tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun b _ => (hrb b).abs).const_mul Ce2
    have := (h1.add h2).const_mul NN
    simpa [o] using this
  have hρK : ∀ᶠ n in atTop, max 2 (Real.log (y n)) ≤ t * y n := by
    have hlog : Tendsto (fun n => Real.log (y n) / (t * y n + 0)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop t 0 1 ht0.ne').comp hy
      simpa [Function.comp_def] using this
    filter_upwards [hlog.eventually (ge_mem_nhds one_pos), hK.eventually_ge_atTop 2, hy.eventually_gt_atTop 0]
      with n h1 h2 h3
    refine max_le h2 ?_
    have hp : 0 < t * y n + 0 := by positivity
    rw [div_le_one hp] at h1; linarith
  filter_upwards [hK.eventually Hgr, hK.eventually Hbl, hK.eventually Hβ, hK.eventually Ha,
    ho.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < lam * cmin / 2)), hρK, hK.eventually_ge_atTop 1,
    hy.eventually_gt_atTop 0, eventually_all.2 fun b => ((bSqP_tendsto_atTop hd0 (hγ b).1 (hγ b).2).comp
      hK).eventually_gt_atTop 0]
    with n hgrn hbln hβn han hon hρKn hK1 hy0 hbpos v
  rw [hKy n, show (1 : ℝ) / h n = y n from rfl]
  have hK0 : (0 : ℝ) < t * y n := by linarith
  have hKd : 0 < (t * y n) ^ d := by positivity
  have hQb0 : 0 ≤ ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (t * y n) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (bSqP_nonneg' _ _)
  -- Step A, B: nondegeneracy at the scale `K`
  have hA := hgrn (Function.update v P.iτ (v P.iτ + 2 * v P.iβ * (L n - Real.log (t * y n))))
  have hsv : ∫ ω in (closedAnnulus 1 (t * y n) : Set E), (∑ b, Function.update v P.iτ
      (v P.iτ + 2 * v P.iβ * (L n - Real.log (t * y n))) b * P.sigK (t * y n) b ω) ^ 2 =
      ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.symb L n v ω ^ 2 := by
    congr 1; funext ω; rw [P.sv_eq_sum_sigK L n v (t * y n) ω]
  rw [hsv] at hA
  have hIτ : ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.sigK (t * y n) P.iτ ω ^ 2 = bSqP d 0 (t * y n) := by
    rw [bSqP_zero_eq]; congr 1; funext ω; simp [sigK, P.τβ, P.sc_τ]
  have hIβ : ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.sigK (t * y n) P.iβ ω ^ 2 =
      ∫ ω in (closedAnnulus 1 (t * y n) : Set E), (P.sc P.iβ ω + 2 * Real.log (t * y n)) ^ 2 := by
    congr 1; funext ω; simp [sigK]
  have han' : ca * (t * y n) ^ d ≤ bSqP d 0 (t * y n) := by
    rw [mul_zero, sub_zero, Real.rpow_natCast] at han; exact han
  have hB := P.gram_alg v (v P.iτ + 2 * v P.iβ * (L n - Real.log (t * y n))) (t * y n)
    (fun b => ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.sigK (t * y n) b ω ^ 2) γ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
    hKd.le (by rw [hIτ]; exact han') (by rw [hIβ]; exact hβn)
    (fun b hb1 hb2 => by
      have hsig : ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.sigK (t * y n) b ω ^ 2 =
          ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.sc b ω ^ 2 := by
        congr 1; funext ω; simp [sigK, hb2]
      rw [hsig]; exact hbln b hb1 hb2)
  -- Step C: the band
  have hρ1 : (1 : ℝ) ≤ max 2 (Real.log (y n)) := le_trans (by norm_num) (le_max_left _ _)
  have hC := P.band_le L n v γ hsc hsenv hK1 hρKn
  -- the band constants against `Q`
  set c0 := v P.iτ + 2 * v P.iβ * (L n - Real.log (t * y n))
  set Q := (c0 ^ 2 + v P.iβ ^ 2) * (t * y n) ^ d + ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (t * y n)
  set ρ := max 2 (Real.log (y n))
  have hb0 : bSqP d 0 ρ ≤ V0 * (2 * ρ) ^ d := by
    have h3 := Part1Lower.ball_scale_le_bSqP (d := d) (le_refl (0 : ℝ)) (l := 2 * ρ) (R := 1) (by linarith)
      le_rfl
    have hsub : (closedAnnulus 1 ρ : Set E) ⊆ ball (0 : E) (2 * ρ * 1) := fun ω hω => by
      rw [mem_ball_zero_iff]; have := hω.2; linarith
    have hint : IntegrableOn (fun ω : E => MLEJets.Bridge.wN 0 ‖ω‖ ^ 2) (ball (0 : E) (2 * ρ * 1)) :=
      MLEJets.Bridge.integrableOn_wN_sq_ball 0 le_rfl _
    have hle : bSqP d 0 ρ ≤ ∫ ω in ball (0 : E) (2 * ρ * 1), MLEJets.Bridge.wN 0 ‖ω‖ ^ 2 := by
      unfold bSqP
      simp_rw [Part1Lower.wP_sq_eq_wN_sq]
      exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball fun ω _ => sq_nonneg _)
        (Eventually.of_forall hsub)
    refine hle.trans (h3.trans (le_of_eq ?_))
    simp only [V0]; ring
  have hlog : (2 + Cβ) * (1 + Real.log 3 + Real.log (t * y n)) ≥ 0 := by
    have := Real.log_nonneg hK1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity
  have hband : ∫ ω in (closedAnnulus 1 ρ : Set E), P.symb L n v ω ^ 2 ≤ o n * Q := by
    refine hC.trans ?_
    have hV0 : 0 ≤ V0 := by
      simp only [V0]
      exact add_nonneg (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
        (bSqP_nonneg' _ _)
    have e1 : max Ce 0 ^ 2 * ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) ρ ≤
        Ce2 * ((∑ b, |bSqP d (γ b) ρ / bSqP d (γ b) (t * y n)|) * Q) := by
      have hx : ∀ b, 0 ≤ P.mkP v b ^ 2 * bSqP d (γ b) (t * y n) := fun b =>
        mul_nonneg (sq_nonneg _) (bSqP_nonneg' _ _)
      have h1 := sum_mul_le_sum_abs_mul (fun b => P.mkP v b ^ 2 * bSqP d (γ b) (t * y n))
        (fun b => bSqP d (γ b) ρ / bSqP d (γ b) (t * y n)) hx
      have h2 : ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) ρ = ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (t * y n) *
          (bSqP d (γ b) ρ / bSqP d (γ b) (t * y n)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hbpos b).ne'
        simp only [Function.comp] at this
        field_simp
      have h3 : ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (t * y n) ≤ Q := by
        simp only [Q]; nlinarith [sq_nonneg c0, sq_nonneg (v P.iβ), hKd]
      rw [h2]
      refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (sq_nonneg _)
    have e2 : (c0 ^ 2 + v P.iβ ^ 2) * ((2 + Cβ) * (1 + Real.log 3 + Real.log (t * y n))) ^ 2 * bSqP d 0 ρ ≤
        V0 * (2 + Cβ) ^ 2 * |(2 * ρ) ^ d * (1 + Real.log 3 + Real.log (t * y n)) ^ 2 / (t * y n) ^ d| * Q := by
      have hq : (c0 ^ 2 + v P.iβ ^ 2) * (t * y n) ^ d ≤ Q := by simp only [Q]; linarith
      have hX : 0 ≤ (2 * ρ) ^ d * (1 + Real.log 3 + Real.log (t * y n)) ^ 2 / (t * y n) ^ d := by
        have : 0 ≤ 2 * ρ := by linarith
        positivity
      rw [abs_of_nonneg hX]
      have hc2 : 0 ≤ c0 ^ 2 + v P.iβ ^ 2 := by positivity
      calc (c0 ^ 2 + v P.iβ ^ 2) * ((2 + Cβ) * (1 + Real.log 3 + Real.log (t * y n))) ^ 2 * bSqP d 0 ρ
          ≤ (c0 ^ 2 + v P.iβ ^ 2) * ((2 + Cβ) * (1 + Real.log 3 + Real.log (t * y n))) ^ 2 *
              (V0 * (2 * ρ) ^ d) := mul_le_mul_of_nonneg_left hb0 (by positivity)
        _ = V0 * (2 + Cβ) ^ 2 * ((2 * ρ) ^ d * (1 + Real.log 3 + Real.log (t * y n)) ^ 2 / (t * y n) ^ d) *
              ((c0 ^ 2 + v P.iβ ^ 2) * (t * y n) ^ d) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    have : ((q + 2 : ℕ) : ℝ) * (max Ce 0 ^ 2 * ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) ρ +
        (c0 ^ 2 + v P.iβ ^ 2) * ((2 + Cβ) * (1 + Real.log 3 + Real.log (t * y n))) ^ 2 * bSqP d 0 ρ) ≤
        NN * (Ce2 * ((∑ b, |bSqP d (γ b) ρ / bSqP d (γ b) (t * y n)|) * Q) +
          V0 * (2 + Cβ) ^ 2 * |(2 * ρ) ^ d * (1 + Real.log 3 + Real.log (t * y n)) ^ 2 / (t * y n) ^ d| * Q) :=
      mul_le_mul_of_nonneg_left (add_le_add e1 e2) (Nat.cast_nonneg _)
    refine this.trans (le_of_eq ?_)
    simp only [o, NN]; ring
  -- Step D: split the annulus
  have hint : IntegrableOn (fun ω => P.symb L n v ω ^ 2) (closedAnnulus 1 (t * y n) : Set E) :=
    ((P.symb_continuous hsc L n v).pow 2).continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have hsplit := setIntegral_closedAnnulus_split_le (μ := (volume : Measure E)) (fun ω => sq_nonneg
    (P.symb L n v ω)) hint hρ1 hρKn
  have hQ0 : 0 ≤ Q := by positivity
  have hoQ : o n * Q ≤ lam * cmin / 2 * Q := mul_le_mul_of_nonneg_right hon hQ0
  have hBQ : lam * (cmin * Q) ≤ lam * ∑ b, Function.update v P.iτ c0 b ^ 2 *
      ∫ ω in (closedAnnulus 1 (t * y n) : Set E), P.sigK (t * y n) b ω ^ 2 :=
    mul_le_mul_of_nonneg_left hB hlam.le
  have e : 2 * (lam * cmin / 4) * Q = lam * (cmin * Q) - lam * cmin / 2 * Q := by ring
  rw [e]
  linarith

end NlBetaFamily

end MLEJets.NlBeta
