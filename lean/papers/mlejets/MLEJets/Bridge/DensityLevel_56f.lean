import MLEJets.Bridge.WhittleRho_56f

/-!
# the noisy Whittle information at a level `ϱ` (`eq:Jrho`) and its order

Paper: `supp/part2.tex`, `eq:Jrho` and the *Conclusion* of the proof of `prop:density`(a).

* `sv_56f v = ∑_a v_a s_a`; `whittleLevel_56f D ϱ n = Ĩ^{(ϱ)}_n`; `quad_level_56f`: `vᵀĨ^{(ϱ)}_nv = |D|/(2(2π)^d)∫s_v²φ_ϱ²`;
  `whittleRho_const_56f`: `Ĩ^ρ_n = Ĩ^{(ϱ)}_n` for `ρ ≡ ϱ`.
* **`level_low_56f`**: `∫s_v²φ_ϱ² ≥ c∑_a v_a²∫_{1≤|ω|≤R_n}w_{γ_a}²`, `R_n = κN_n-1` (`ass:nlnondeg`).
* `annW_ge_56f`: `∫_{1≤|ω|≤R_n}w_γ² ≥ cN_n^{d-2γ}`; `annW_tendsto_56f`: it tends to `∞` for `γ ≤ d/2`.
* **`sumsq_small_56f`** (`|v|² = o(vᵀĨv)`) and **`sumN_le_56f`** (`∑v_a²N_n^{d-2γ_a} ≤ C vᵀĨv`), uniformly in `v`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `s_v = ∑_a v_a s_a`. -/
def sv_56f (v : Fin q → ℝ) (ω : E) : ℝ := ∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)

/-- **`eq:Jrho`**: `(Ĩ^{(ϱ)}_n)_{ab} = |D|(2(2π)^d)⁻¹∫ s_a s_b φ_ϱ² dω`. -/
def whittleLevel_56f (D : Set E) (ϱ : ℝ) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => (volume D).toReal / (2 * (2 * Real.pi) ^ d) * ∫ ω : E,
    P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n ϱ ω ^ 2

/-- `Ĩ^ρ_n = Ĩ^{(ϱ)}_n` for `ρ ≡ ϱ` on `D`. -/
lemma whittleRho_const_56f (D : Set E) (hD : MeasurableSet D) {ρ : E → ℝ} {ϱ : ℝ} (hρ : ∀ x ∈ D, ρ x = ϱ) (n : ℕ) :
    P.whittleRho_56f σ0sq D ρ n = P.whittleLevel_56f σ0sq D ϱ n := by
  ext a b
  simp only [whittleRho_56f, whittleLevel_56f, Matrix.of_apply]
  rw [setIntegral_congr_fun hD (g := fun _ => ∫ ω : E, P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) *
    P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n ϱ ω ^ 2) fun x hx => by simp only [hρ x hx],
    setIntegral_const, smul_eq_mul, Measure.real]
  ring

lemma measurable_sv_56f (v : Fin q → ℝ) : Measurable (P.sv_56f v) :=
  Finset.measurable_sum _ fun a _ => (P.measD P.θ0 P.θ0_mem P.η0 P.η0_mem a).const_mul _

/-- `s_v² ≤ qC_ℓ²∑_a v_a²(1+|ω|)^{-2γ_a}`. -/
lemma sv_sq_le_56f (v : Fin q → ℝ) (ω : E) :
    P.sv_56f v ω ^ 2 ≤ q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a)) := by
  unfold sv_56f
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem a ω
  have hw : 0 < 1 + ‖ω‖ := by positivity
  have h2 : P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤ P.Cℓ ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a)) := by
    have e : (P.Cℓ * wN (P.γ a) ‖ω‖) ^ 2 = P.Cℓ ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a)) := by
      unfold wN
      rw [abs_of_nonneg (norm_nonneg ω), mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-P.γ a)) 2, ← Real.rpow_mul hw.le]
      congr 2; push_cast; ring
    rw [← e, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow]
  calc v a ^ 2 * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤ v a ^ 2 * (P.Cℓ ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

lemma sv_sq_le_const_56f (v : Fin q → ℝ) (ω : E) : P.sv_56f v ω ^ 2 ≤ q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 := by
  refine (P.sv_sq_le_56f v ω).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity))
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
    (by linarith [P.γ_nonneg a]))

lemma abs_sv_le_56f (v : Fin q → ℝ) (ω : E) : |P.sv_56f v ω| ≤ Real.sqrt (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (P.sv_sq_le_const_56f v ω)

lemma sv_sq_frac_eq_56f (v : Fin q → ℝ) (n : ℕ) (ϱ : ℝ) (ω : E) : P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 =
    ∑ a, ∑ b, v a * v b * (P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) *
      P.locFrac_56f σ0sq n ϱ ω ^ 2) := by
  unfold sv_56f
  rw [sq (∑ a, _), Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma integrable_sv_frac_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ} (hϱ : 0 < ϱ) (v : Fin q → ℝ) :
    Integrable fun ω : E => P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  simp_rw [P.sv_sq_frac_eq_56f σ0sq]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (P.integrable_whittle_56f σ0sq hσ hd hn hϱ a b).const_mul _

/-- `vᵀĨ^{(ϱ)}_nv = |D|(2(2π)^d)⁻¹∫ s_v²φ_ϱ²`. -/
lemma quad_level_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (D : Set E) {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ} (hϱ : 0 < ϱ) (v : Fin q → ℝ) :
    v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ n *ᵥ v) =
      (volume D).toReal / (2 * (2 * Real.pi) ^ d) * ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  simp_rw [P.sv_sq_frac_eq_56f σ0sq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (P.integrable_whittle_56f σ0sq hσ hd hn hϱ a b).const_mul _, Finset.mul_sum]
  simp only [dotProduct, mulVec, whittleLevel_56f, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (P.integrable_whittle_56f σ0sq hσ hd hn hϱ a b).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]; ring

lemma quad_level_nonneg_56f (D : Set E) (ϱ : ℝ) (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) (hϱ : 0 < ϱ)
    (v : Fin q → ℝ) : 0 ≤ v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ n *ᵥ v) := by
  rw [P.quad_level_56f σ0sq hσ hd D hn hϱ]
  exact mul_nonneg (by positivity) (integral_nonneg fun ω => by positivity)

/-- The scale `κ_ϱ = (c₀(2π)^dϱ/σ²)^{1/s}`. -/
def kap_56f (ϱ : ℝ) : ℝ := (P.c0 * (2 * Real.pi) ^ d * ϱ / σ0sq) ^ P.s⁻¹

lemma s_pos_56f (hd : 1 ≤ d) : 0 < P.s := (by exact_mod_cast hd : (0 : ℝ) < d).trans P.s_gt

lemma kap_pos_56f (hσ : 0 < σ0sq) {ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < P.kap_56f σ0sq ϱ := by
  have := P.c0_pos; unfold kap_56f; positivity

/-- `φ_ϱ ≥ 1/2` on `1+|ω| ≤ κ_ϱN_n`. -/
lemma locFrac_ge_half_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ} (hϱ : 0 < ϱ) {ω : E}
    (h1 : 1 + ‖ω‖ ≤ P.kap_56f σ0sq ϱ * (n : ℝ) ^ P.s⁻¹) : 1 / 2 ≤ P.locFrac_56f σ0sq n ϱ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := P.s_pos_56f hd
  have hc0 := P.c0_pos
  have hw : 0 < 1 + ‖ω‖ := by positivity
  have hκ0 := P.kap_pos_56f σ0sq hσ hϱ
  have h2 : (1 + ‖ω‖) ^ P.s ≤ P.c0 * (2 * Real.pi) ^ d * ϱ / σ0sq * n := by
    calc (1 + ‖ω‖) ^ P.s ≤ (P.kap_56f σ0sq ϱ * (n : ℝ) ^ P.s⁻¹) ^ P.s := Real.rpow_le_rpow hw.le h1 hs.le
      _ = _ := by
        rw [Real.mul_rpow hκ0.le (by positivity), kap_56f, Real.rpow_inv_rpow (by positivity) hs.ne',
          Real.rpow_inv_rpow hn'.le hs.ne']
  have h3 : σ0sq / ((2 * Real.pi) ^ d * n * ϱ) ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    refine le_trans ?_ (P.lo ω)
    rw [Real.rpow_neg hw.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc σ0sq * (1 + ‖ω‖) ^ P.s ≤ σ0sq * (P.c0 * (2 * Real.pi) ^ d * ϱ / σ0sq * n) := mul_le_mul_of_nonneg_left h2 hσ.le
      _ = P.c0 * ((2 * Real.pi) ^ d * n * ϱ) := by field_simp
  have hf := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  have hτ : 0 ≤ σ0sq / ((2 * Real.pi) ^ d * n * ϱ) := by positivity
  unfold locFrac_56f
  rw [div_le_div_iff₀ two_pos (by linarith)]; linarith

/-- `∫_{1≤|ω|≤R}(1+|ω|)^{-2γ}`. -/
def _root_.MLEJets.DensityR56f.annW_56f (d : ℕ) (γ R : ℝ) : ℝ :=
  ∫ ω in (closedAnnulus 1 R : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * γ))

open MLEJets.DensityR56f

/-- The radius `R_n = κ_ϱN_n - 1`. -/
def Rn_56f (ϱ : ℝ) (n : ℕ) : ℝ := P.kap_56f σ0sq ϱ * (n : ℝ) ^ P.s⁻¹ - 1

lemma Rn_tendsto_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {ϱ : ℝ} (hϱ : 0 < ϱ) : Tendsto (P.Rn_56f σ0sq ϱ) atTop atTop :=
  tendsto_atTop_add_const_right _ (-1) ((((tendsto_rpow_atTop (inv_pos.2 (P.s_pos_56f hd))).comp
    tendsto_natCast_atTop_atTop)).const_mul_atTop (P.kap_pos_56f σ0sq hσ hϱ))

lemma ann_meas_56f (R : ℝ) : volume (closedAnnulus 1 R : Set E) < ⊤ :=
  (measure_mono (show (closedAnnulus 1 R : Set E) ⊆ closedBall 0 R from fun ω hω => mem_closedBall_zero_iff.2 hω.2)).trans_lt measure_closedBall_lt_top

/-- **`∫ s_v²φ_ϱ² ≥ c∑_a v_a²∫_{1≤|ω|≤R_n}w_{γ_a}²`** for large `n`, uniformly in `v`. -/
theorem level_low_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hnd : P.NlNondegAt_53x) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) ≤
        ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  obtain ⟨-, -, -, ⟨cb, hcb, hb⟩, lam, hlam, hl⟩ := hnd
  refine ⟨1 / 4 * (lam * cb), by positivity, ?_⟩
  have hR := P.Rn_tendsto_56f σ0sq hσ hd hϱ
  filter_upwards [hR.eventually hb, hR.eventually hl, eventually_ge_atTop 1] with n hbn hln hn1 v
  set R := P.Rn_56f σ0sq ϱ n
  set Ann : Set E := closedAnnulus 1 R
  have hAm : MeasurableSet Ann := closedAnnulus_measurableSet 1 R
  have hAfin : volume Ann < ⊤ := ann_meas_56f R
  have hFi := P.integrable_sv_frac_56f σ0sq hσ hd hn1 hϱ v
  have hsi : IntegrableOn (fun ω => P.sv_56f v ω ^ 2) Ann :=
    IntegrableOn.of_bound hAfin ((P.measurable_sv_56f v).pow_const 2).aestronglyMeasurable
      (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.sv_sq_le_const_56f v ω)
  have hstep : 1 / 4 * ∫ ω in Ann, P.sv_56f v ω ^ 2 ≤ ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hsi.const_mul _) hFi.integrableOn hAm fun ω hω => ?_).trans
      (setIntegral_le_integral hFi (Eventually.of_forall fun ω => by positivity))
    have h1 := P.locFrac_ge_half_56f σ0sq hσ hd hn1 hϱ (ω := ω) (by have := hω.2; simp only [R, Rn_56f] at this; linarith)
    have h2 : 1 / 4 ≤ P.locFrac_56f σ0sq n ϱ ω ^ 2 := by nlinarith
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  refine le_trans ?_ hstep
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hln v)) (by norm_num)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  calc cb * (v a ^ 2 * annW_56f d (P.γ a) R) = v a ^ 2 * (cb * annW_56f d (P.γ a) R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbn a) (sq_nonneg _)

lemma w_integrable_ann_56f (γ R : ℝ) : IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ))) (closedAnnulus 1 R) := by
  have hc : Continuous fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
    fun ω hω => mem_closedBall_zero_iff.2 hω.2

/-- `∫_{1≤|ω|≤X-1}w_γ² ≥ 2^{-d-1}|B₁|X^{d-2γ}` for `X ≥ 4`. -/
theorem _root_.MLEJets.DensityR56f.annW_ge_56f (hd : 1 ≤ d) {γ X : ℝ} (hγ : 0 ≤ γ) (hX : 4 ≤ X) :
    volume.real (ball (0 : E) 1) / 2 ^ (d + 1) * X ^ ((d : ℝ) - 2 * γ) ≤ annW_56f d γ (X - 1) := by
  have hX0 : 0 < X := by linarith
  set R := X - 1 with hR
  set vB := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB := vB_pos_56f d
  set Ann : Set E := closedAnnulus 1 R
  have hAm : MeasurableSet Ann := closedAnnulus_measurableSet 1 R
  have hAfin : volume Ann < ⊤ := ann_meas_56f R
  have hlow : X ^ (-(2 * γ)) * volume.real Ann ≤ annW_56f d γ R := by
    unfold annW_56f
    have := setIntegral_mono_on (f := fun _ : E => X ^ (-(2 * γ))) (integrableOn_const hAfin.ne)
      (w_integrable_ann_56f γ R) hAm fun ω hω =>
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hω.2] : 1 + ‖ω‖ ≤ X) (by linarith)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have hR0 : 0 ≤ R := by linarith
  have hcov : closedBall (0 : E) R ⊆ Ann ∪ ball 0 1 := fun ω hω => by
    by_cases h : ‖ω‖ < 1
    · exact Or.inr (mem_ball_zero_iff.2 h)
    · exact Or.inl ⟨not_lt.1 h, mem_closedBall_zero_iff.1 hω⟩
  have hsub : volume.real (closedBall (0 : E) R) ≤ volume.real Ann + vB :=
    (measureReal_mono hcov (measure_union_lt_top hAfin measure_ball_lt_top).ne).trans (measureReal_union_le _ _)
  have hbR : volume.real (closedBall (0 : E) R) = R ^ d * vB := by
    rw [Measure.real, Measure.addHaar_closedBall _ _ hR0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]; rfl
  rw [hbR] at hsub
  have hpow : (X / 2) ^ d + 1 ≤ R ^ d := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have h1 : (X / 2) ^ k ≤ R ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : (1 : ℝ) ≤ (X / 2) ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ, pow_succ]
    calc (X / 2) ^ k * (X / 2) + 1 ≤ (X / 2) ^ k * (X / 2) + (X / 2) ^ k := by linarith
      _ = (X / 2) ^ k * (X / 2 + 1) := by ring
      _ ≤ R ^ k * R := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have hv : vB * (X / 2) ^ d ≤ volume.real Ann := by nlinarith
  refine le_trans ?_ hlow
  have hp : 0 < X ^ (-(2 * γ)) := Real.rpow_pos_of_pos hX0 _
  calc vB / 2 ^ (d + 1) * X ^ ((d : ℝ) - 2 * γ) = X ^ (-(2 * γ)) * (vB * (X / 2) ^ d) / 2 := by
        rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_natCast, div_pow, pow_succ]; field_simp
    _ ≤ X ^ (-(2 * γ)) * (vB * (X / 2) ^ d) := by
        have : 0 ≤ X ^ (-(2 * γ)) * (vB * (X / 2) ^ d) := by positivity
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hp.le

/-- `∫_{1≤|ω|≤R}w_γ² → ∞` for `γ ≤ d/2`. -/
theorem _root_.MLEJets.DensityR56f.annW_tendsto_56f (hd : 1 ≤ d) {γ : ℝ} (hγ : 2 * γ ≤ d) :
    Tendsto (annW_56f d γ) atTop atTop := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hvB := vB_pos_56f d
  set c := (d : ℝ) * volume.real (ball (0 : E) 1) / 2 ^ d
  have hc : 0 < c := div_pos (mul_pos (by exact_mod_cast hd) hvB) (by positivity)
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_log_atTop.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h := GaussianLean.log_le_integral_annulus_wpow (volume : Measure E) hR
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans ?_
  have hsub : (annulus 1 R : Set E) ⊆ closedAnnulus 1 R := fun ω hω => ⟨hω.1, le_of_lt hω.2⟩
  have hi := w_integrable_ann_56f (d := d) γ R
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) (hi.mono_set hsub)
    (Eventually.of_forall fun ω => ?_)).trans
    (setIntegral_mono_set hi (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall fun ω hω => hsub hω))
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)

/-- **`|v|² = o(vᵀĨ^{(ϱ)}_nv)`**, in the form `|v|² ≤ η∫s_v²φ_ϱ²` for large `n`, uniformly in `v`. -/
theorem sumsq_small_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) {ϱ : ℝ}
    (hϱ : 0 < ϱ) : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      ∑ a, v a ^ 2 ≤ η * ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  intro η hη
  obtain ⟨c, hc, hlow⟩ := P.level_low_56f σ0sq hσ hd hnd hϱ
  have hev : ∀ᶠ n : ℕ in atTop, ∀ a, 1 / (η * c) ≤ annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) :=
    eventually_all.2 fun a => ((annW_tendsto_56f hd (hγd a)).comp (P.Rn_tendsto_56f σ0sq hσ hd hϱ)).eventually_ge_atTop _
  filter_upwards [hlow, hev] with n hn ha v
  have h1 : 1 / (η * c) * ∑ a, v a ^ 2 ≤ ∑ a, v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ha a) (sq_nonneg _)
  calc ∑ a, v a ^ 2 = η * (c * (1 / (η * c) * ∑ a, v a ^ 2)) := by field_simp
    _ ≤ η * (c * ∑ a, v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (hn v) hη.le

/-- **`∑_a v_a²N_n^{d-2γ_a} ≤ C∫s_v²φ_ϱ²`** for large `n`, uniformly in `v`. -/
theorem sumN_le_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hnd : P.NlNondegAt_53x) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      ∑ a, v a ^ 2 * ((n : ℝ) ^ P.s⁻¹) ^ ((d : ℝ) - 2 * P.γ a) ≤
        C * ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := P.level_low_56f σ0sq hσ hd hnd hϱ
  have hκ := P.kap_pos_56f σ0sq hσ hϱ
  have hvB := vB_pos_56f d
  set c1 : Fin q → ℝ := fun a => volume.real (ball (0 : E) 1) / 2 ^ (d + 1) * P.kap_56f σ0sq ϱ ^ ((d : ℝ) - 2 * P.γ a)
  have hc1 : ∀ a, 0 < c1 a := fun a => by simp only [c1]; positivity
  set S := ∑ a, (c1 a)⁻¹ + 1
  have hS : 0 < S := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ => (inv_pos.2 (hc1 a)).le) one_pos
  have hSa : ∀ a, (c1 a)⁻¹ ≤ S := fun a =>
    (Finset.single_le_sum (f := fun a => (c1 a)⁻¹) (fun a _ => (inv_pos.2 (hc1 a)).le) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨S * c⁻¹, by positivity, ?_⟩
  filter_upwards [hlow, (P.Rn_tendsto_56f σ0sq hσ hd hϱ).eventually_ge_atTop 3] with n hn hR v
  have hX : 4 ≤ P.kap_56f σ0sq ϱ * (n : ℝ) ^ P.s⁻¹ := by unfold Rn_56f at hR; linarith
  have hN0 : 0 ≤ (n : ℝ) ^ P.s⁻¹ := by positivity
  have hterm : ∀ a, v a ^ 2 * ((n : ℝ) ^ P.s⁻¹) ^ ((d : ℝ) - 2 * P.γ a) ≤
      S * (v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n)) := fun a => by
    have h1 := annW_ge_56f (d := d) hd (P.γ_nonneg a) hX
    rw [Real.mul_rpow hκ.le hN0, ← mul_assoc] at h1
    change c1 a * _ ≤ annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) at h1
    have h0 : 0 ≤ annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) := le_trans (mul_nonneg (hc1 a).le (by positivity)) h1
    have h2 : ((n : ℝ) ^ P.s⁻¹) ^ ((d : ℝ) - 2 * P.γ a) ≤ (c1 a)⁻¹ * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) := by
      rw [inv_mul_eq_div, le_div_iff₀ (hc1 a), mul_comm]; exact h1
    calc _ ≤ v a ^ 2 * (S * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (hSa a) h0)) (sq_nonneg _)
      _ = _ := by ring
  calc _ ≤ ∑ a, S * (v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n)) := Finset.sum_le_sum fun a _ => hterm a
    _ = S * c⁻¹ * (c * ∑ a, v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n)) := by
        rw [← Finset.mul_sum]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hn v) (by positivity)

end MLEJets.Bridge.P1ScoreLocal'
