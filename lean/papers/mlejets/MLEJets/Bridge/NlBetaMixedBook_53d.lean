import MLEJets.NlBetaLogBook

/-!
# `prop:nlbeta`(a): `E_lat`, `E_diag` for mixed power/logarithmic envelope systems

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*: "with
`B(v) = (v'^2_τ + v_β²)K'^d + Σ_a v_a²b_a(K')²`, `E_diag ≤ (Cτ_R² + o(1))B(v) + CR²|v|²`, `E_lat = o(B(v)) + C_ρ|v|²`".

The logarithmic bookkeeping of `NlBetaLogBook` treats every non-`τ` coordinate with the envelope `Λ_{K'}`; a
coordinate with a power envelope `w_{γ_a} = (1+|ω|)^{-γ_a}` (the Matérn range in `d ≥ 4`) has the weight
`b_a(K)² = ∫_{|ω|≤K}w_{γ_a}²` (`powW_53d`) instead of `K^d`.

* `powW_53d`, `powW_nonneg_53d`, `powW_mono_53d`, **`powW_lower_53d`** (`(1+K)^{-2γ}V K^d ≤ b_γ(K)²`),
  **`powW_two_le_53d`** (`b_γ(2K)² ≤ (1+2^d)b_γ(K)²`).
* **`elat_mixed_le_53d`**, **`ediag_mixed_le_53d`**: `E_lat`, `E_diag` for `m ≤ AΛ_K + Σ_bA_bw_{γ_b}`,
  `o ≤ (AΛ_K + Σ_bA_bw_{γ_b})(1+|ω|)^{-1}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 Module

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `b_γ(K)² = ∫_{|ω|≤K}(1+|ω|)^{-2γ}` (the paper's `b_a(K)²` for a coordinate with power envelope `w_γ`). -/
def powW_53d (d : ℕ) (γ K : ℝ) : ℝ :=
  ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) K, (1 + ‖ω‖) ^ (-(2 * γ))

lemma continuous_wpow_53d (s : ℝ) : Continuous fun ω : E => (1 + ‖ω‖) ^ s :=
  (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'

lemma integrableOn_wpow_53d (s : ℝ) {A : Set E} (hA : IsCompact A) :
    IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ s) A :=
  (continuous_wpow_53d s).continuousOn.integrableOn_compact hA

lemma powW_nonneg_53d (γ K : ℝ) : 0 ≤ powW_53d d γ K :=
  setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity

lemma setIntegral_wpow_le_powW_53d (γ : ℝ) {A : Set E} {R : ℝ} (hA : A ⊆ closedBall 0 R) :
    ∫ ω in A, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ powW_53d d γ R :=
  setIntegral_mono_set (integrableOn_wpow_53d _ (isCompact_closedBall 0 R))
    (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall hA)

lemma powW_mono_53d (γ : ℝ) {K R : ℝ} (h : K ≤ R) : powW_53d d γ K ≤ powW_53d d γ R :=
  setIntegral_wpow_le_powW_53d γ (closedBall_subset_closedBall h)

lemma vol_closedBall_53d {K : ℝ} (hK : 0 ≤ K) :
    (volume : Measure E).real (closedBall (0 : E) K) = K ^ d * (volume : Measure E).real (ball (0 : E) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall _ _ hK, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma wpow_le_of_le_53d {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + y) ^ (-(2 * γ)) ≤ (1 + x) ^ (-(2 * γ)) :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- **Lower bound**: `(1+K)^{-2γ}|B_1|K^d ≤ b_γ(K)²`. -/
theorem powW_lower_53d {γ : ℝ} (hγ : 0 ≤ γ) {K : ℝ} (hK : 0 ≤ K) :
    (1 + K) ^ (-(2 * γ)) * (K ^ d * (volume : Measure E).real (ball (0 : E) 1)) ≤ powW_53d d γ K := by
  rw [← vol_closedBall_53d hK]
  have e : ∫ ω in closedBall (0 : E) K, (1 + K) ^ (-(2 * γ)) =
      (1 + K) ^ (-(2 * γ)) * (volume : Measure E).real (closedBall (0 : E) K) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← e]
  refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
    (integrableOn_wpow_53d _ (isCompact_closedBall 0 K)) measurableSet_closedBall fun ω hω => ?_
  exact wpow_le_of_le_53d hγ (norm_nonneg ω) (mem_closedBall_zero_iff.1 hω)

lemma powW_pos_53d {γ : ℝ} (hγ : 0 ≤ γ) {K : ℝ} (hK : 0 < K) (hd : 1 ≤ d) : 0 < powW_53d d γ K := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hV : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  exact lt_of_lt_of_le (by positivity) (powW_lower_53d (d := d) hγ hK.le)

/-- **Doubling**: `b_γ(2K)² ≤ (1+2^d)b_γ(K)²`. -/
theorem powW_two_le_53d {γ : ℝ} (hγ : 0 ≤ γ) {K : ℝ} (hK : 0 ≤ K) :
    powW_53d d γ (2 * K) ≤ (1 + 2 ^ d) * powW_53d d γ K := by
  set f : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-(2 * γ))
  set V := (volume : Measure E).real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsub : closedBall (0 : E) K ⊆ closedBall 0 (2 * K) := closedBall_subset_closedBall (by linarith)
  have hsplit : closedBall (0 : E) (2 * K) = closedBall 0 K ∪ (closedBall 0 (2 * K) \ closedBall 0 K) :=
    (union_sdiff_cancel hsub).symm
  have hi : IntegrableOn f (closedBall (0 : E) (2 * K)) := integrableOn_wpow_53d _ (isCompact_closedBall 0 _)
  have hdiff : ∫ ω in closedBall (0 : E) (2 * K) \ closedBall 0 K, f ω ≤ (1 + K) ^ (-(2 * γ)) * ((2 * K) ^ d * V) := by
    have hfin : volume (closedBall (0 : E) (2 * K) \ closedBall 0 K) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
    calc ∫ ω in closedBall (0 : E) (2 * K) \ closedBall 0 K, f ω
        ≤ ∫ ω in closedBall (0 : E) (2 * K) \ closedBall 0 K, (1 + K) ^ (-(2 * γ)) :=
          setIntegral_mono_on (hi.mono_set sdiff_subset) (integrableOn_const hfin.ne)
            (measurableSet_closedBall.diff measurableSet_closedBall) fun ω hω => by
              have : K ≤ ‖ω‖ := by
                have := hω.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this.le
              exact wpow_le_of_le_53d hγ hK this
      _ = (1 + K) ^ (-(2 * γ)) * (volume : Measure E).real (closedBall (0 : E) (2 * K) \ closedBall 0 K) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (1 + K) ^ (-(2 * γ)) * (volume : Measure E).real (closedBall (0 : E) (2 * K)) :=
          mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset measure_closedBall_lt_top.ne) (by positivity)
      _ = _ := by rw [vol_closedBall_53d (by linarith)]
  have hlow : (1 + K) ^ (-(2 * γ)) * (K ^ d * V) ≤ powW_53d d γ K := powW_lower_53d (d := d) hγ hK
  have e : powW_53d d γ (2 * K) = powW_53d d γ K + ∫ ω in closedBall (0 : E) (2 * K) \ closedBall 0 K, f ω := by
    unfold powW_53d
    conv_lhs => rw [hsplit]
    exact setIntegral_union disjoint_sdiff_right (measurableSet_closedBall.diff measurableSet_closedBall)
      (hi.mono_set hsub) (hi.mono_set sdiff_subset)
  rw [e]
  have h2 : (1 + K) ^ (-(2 * γ)) * ((2 * K) ^ d * V) = 2 ^ d * ((1 + K) ^ (-(2 * γ)) * (K ^ d * V)) := by
    rw [mul_pow]; ring
  have h3 : 2 ^ d * ((1 + K) ^ (-(2 * γ)) * (K ^ d * V)) ≤ 2 ^ d * powW_53d d γ K :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have h4 : (1 + 2 ^ d) * powW_53d d γ K = powW_53d d γ K + 2 ^ d * powW_53d d γ K := by ring
  rw [h4]
  linarith

/-- `P(ω)² ≤ |ι|Σ_bA_b²w_{γ_b}(ω)²` for `P = Σ_bA_bw_{γ_b}`. -/
lemma powSum_sq_le_53d {ι : Type*} [Fintype ι] (γ : ι → ℝ) (Ab : ι → ℝ) (ω : E) :
    (∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b)) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ b, Ab b ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ b)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => Ab b * (1 + ‖ω‖) ^ (-γ b))
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (0 : ℝ) ≤ 1 + ‖ω‖ := by positivity
  rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-γ b)), ← Real.rpow_mul h1]
  norm_num
  left; ring_nf

lemma powSum_nonneg_53d {ι : Type*} [Fintype ι] (γ : ι → ℝ) (Ab : ι → ℝ) (hAb : ∀ b, 0 ≤ Ab b) (ω : E) :
    0 ≤ ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b) :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hAb b) (by positivity)

/-- The power part of the `E_lat` bracket: `(1+ρ/2)^{-1}b_γ(2K)² + ∫_N w_γ²`. -/
def powLat_53d (d : ℕ) (γ r ρ K : ℝ) : ℝ :=
  (1 + ρ / 2)⁻¹ * powW_53d d γ (2 * K) + ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ))

/-- **`E_lat` for the mixed envelope**: if `0 ≤ m ≤ AΛ_K + P`, `0 ≤ o ≤ (AΛ_K + P)(1+|ω|)^{-1}` on `|ω| ≤ 2K`,
`P = Σ_bA_bw_{γ_b}` (`A, A_b ≥ 0`), then `E_lat ≤ 2·[logarithmic bracket of elat_log_le] + 2C_c|ι|Σ_bA_b²
powLat_b`. -/
theorem elat_mixed_le_53d (hd : 1 ≤ d) {Cc r ρ K A c : ℝ} (hCc : 0 ≤ Cc) (hr : 0 ≤ r) (hrρ : r < ρ) (hρK : ρ ≤ K)
    (hrK : r ≤ K) (hK : 1 ≤ K) (hA : 0 ≤ A) {ι : Type*} [Fintype ι] (γ : ι → ℝ) (Ab : ι → ℝ)
    (hAb : ∀ b, 0 ≤ Ab b) {m o : E → ℝ} (hm : Measurable m) (ho : Measurable o)
    (hm0 : ∀ ω, 0 ≤ m ω) (ho0 : ∀ ω, 0 ≤ o ω)
    (hmA : ∀ ω : E, ‖ω‖ ≤ 2 * K → m ω ≤ A * lamE K⁻¹ ω + ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b))
    (hoA : ∀ ω : E, ‖ω‖ ≤ 2 * K →
      o ω ≤ (A * lamE K⁻¹ ω + ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b)) * (1 + ‖ω‖)⁻¹) :
    ElatC d Cc r ρ K c m o ≤ 2 * (Cc * (c ^ 2 + A ^ 2) *
      (2 * (∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
        (1 + Real.log 3 + Real.log K) ^ 2 *
          (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0))))) +
      2 * Cc * (Fintype.card ι : ℝ) * ∑ b, Ab b ^ 2 * powLat_53d d (γ b) r ρ K := by
  have hK0 : 0 < K := by linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr hrρ
  set ℓ := 1 + Real.log 3 + Real.log K
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have := Real.log_nonneg hK
    simp only [ℓ]; linarith
  set Q : ℝ := (Fintype.card ι : ℝ)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  set An : Set E := closedAnnulus (ρ / 2) (2 * K)
  set S : Set E := closedBall (0 : E) (2 * K)
  set N : Set E := latN d ρ K r
  have hAS : An ⊆ S := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hNS : ∀ ω ∈ N, ‖ω‖ ≤ 2 * K := fun ω hω => by
    rcases hω with h | h
    · have := (abs_le.1 h).2; linarith
    · have := (abs_le.1 h).2; linarith
  have hNm : MeasurableSet N := (Part1Lower.latN_isCompact ρ K r).isClosed.measurableSet
  have hNc : IsCompact N := Part1Lower.latN_isCompact ρ K r
  have hlamc : Continuous fun ω : E => lamE K⁻¹ ω ^ 2 := continuous_lamE_sq (inv_pos.2 hK0)
  have hiF : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
    exact (hlamc.mul (Continuous.inv₀ (by fun_prop) fun ω => by positivity)).continuousOn
  have hcA : 0 ≤ c ^ 2 + A ^ 2 := by positivity
  set w : ι → E → ℝ := fun b ω => (1 + ‖ω‖) ^ (-(2 * γ b))
  have hw0 : ∀ b ω, 0 ≤ w b ω := fun b ω => by positivity
  have hwi : ∀ b (T : Set E), IsCompact T → IntegrableOn (w b) T := fun b T hT => integrableOn_wpow_53d _ hT
  set Pw : E → ℝ := fun ω => ∑ b, Ab b ^ 2 * w b ω
  have hPw0 : ∀ ω, 0 ≤ Pw ω := fun ω => Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (hw0 b ω)
  have hPwi : ∀ T : Set E, IsCompact T → IntegrableOn Pw T := fun T hT =>
    integrable_finsetSum _ fun b _ => (hwi b T hT).const_mul _
  have hPwint : ∀ T : Set E, IsCompact T → ∫ ω in T, Pw ω = ∑ b, Ab b ^ 2 * ∫ ω in T, w b ω := fun T hT => by
    simp only [Pw]
    rw [integral_finsetSum _ fun b _ => (hwi b T hT).const_mul _]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  -- pointwise
  have hpt0 : ∀ ω : E, ‖ω‖ ≤ 2 * K → (|c| + (A * lamE K⁻¹ ω + ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b))) ^ 2 ≤
      4 * (c ^ 2 + A ^ 2) * lamE K⁻¹ ω ^ 2 + 2 * Q * Pw ω ∧
      m ω ^ 2 ≤ 2 * A ^ 2 * lamE K⁻¹ ω ^ 2 + 2 * Q * Pw ω := by
    intro ω hω
    have hl1 := one_le_lamE K⁻¹ ω
    set Λ := lamE K⁻¹ ω
    set P := ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b)
    have hP0 : 0 ≤ P := powSum_nonneg_53d γ Ab hAb ω
    have hP2 : P ^ 2 ≤ Q * Pw ω := powSum_sq_le_53d γ Ab ω
    have hm' := hmA ω hω
    have hm2 : m ω ^ 2 ≤ (A * Λ + P) ^ 2 := pow_le_pow_left₀ (hm0 ω) hm' 2
    have hcΛ : c ^ 2 ≤ c ^ 2 * Λ ^ 2 := le_mul_of_one_le_right (sq_nonneg c) (by nlinarith)
    have hx : 0 ≤ A * Λ := by positivity
    constructor
    · have h1 : (|c| + (A * Λ + P)) ^ 2 = (|c| + A * Λ + P) ^ 2 := by ring
      have h2 : (|c| + A * Λ + P) ^ 2 ≤ 2 * (|c| + A * Λ) ^ 2 + 2 * P ^ 2 := by
        nlinarith [sq_nonneg (|c| + A * Λ - P)]
      have h3 : (|c| + A * Λ) ^ 2 ≤ 2 * c ^ 2 + 2 * A ^ 2 * Λ ^ 2 := by
        nlinarith [sq_nonneg (|c| - A * Λ), sq_abs c]
      nlinarith
    · nlinarith [sq_nonneg (A * Λ - P)]
  -- the annulus
  have hpt1 : ∀ ω ∈ An, o ω * (|c| + m ω) ≤
      4 * (c ^ 2 + A ^ 2) * (lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + 2 * Q * (1 + ρ / 2)⁻¹ * Pw ω := by
    intro ω hω
    have hω' : ‖ω‖ ≤ 2 * K := hω.2
    have hωρ : ρ / 2 ≤ ‖ω‖ := hω.1
    have hl1 := one_le_lamE K⁻¹ ω
    set Λ := lamE K⁻¹ ω
    set P := ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b)
    have hP0 : 0 ≤ P := powSum_nonneg_53d γ Ab hAb ω
    set w1 := (1 + ‖ω‖)⁻¹
    have hw10 : 0 < w1 := by positivity
    have hw1ρ : w1 ≤ (1 + ρ / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have ho' := hoA ω hω'
    have hm' := hmA ω hω'
    have hy0 : 0 ≤ |c| + m ω := by positivity [hm0 ω]
    have e1 : o ω * (|c| + m ω) ≤ (|c| + (A * Λ + P)) ^ 2 * w1 := by
      have h1 : o ω ≤ (|c| + (A * Λ + P)) * w1 := by
        refine ho'.trans (mul_le_mul_of_nonneg_right ?_ hw10.le)
        linarith [abs_nonneg c]
      have h2 : |c| + m ω ≤ |c| + (A * Λ + P) := by linarith
      have h3 : 0 ≤ (|c| + (A * Λ + P)) * w1 := (ho0 ω).trans h1
      calc o ω * (|c| + m ω) ≤ (|c| + (A * Λ + P)) * w1 * (|c| + (A * Λ + P)) :=
            mul_le_mul h1 h2 hy0 h3
        _ = _ := by ring
    obtain ⟨h0, -⟩ := hpt0 ω hω'
    have e2 := mul_le_mul_of_nonneg_right h0 hw10.le
    have e3 : 2 * Q * Pw ω * w1 ≤ 2 * Q * (1 + ρ / 2)⁻¹ * Pw ω := by
      have := mul_le_mul_of_nonneg_left hw1ρ (by positivity [hPw0 ω] : (0 : ℝ) ≤ 2 * Q * Pw ω)
      linarith
    have e4 : (4 * (c ^ 2 + A ^ 2) * Λ ^ 2 + 2 * Q * Pw ω) * w1 =
        4 * (c ^ 2 + A ^ 2) * (Λ ^ 2 * w1) + 2 * Q * Pw ω * w1 := by ring
    linarith [e1, e2, e3, e4]
  set G1 : E → ℝ := fun ω => 4 * (c ^ 2 + A ^ 2) * (lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + 2 * Q * (1 + ρ / 2)⁻¹ * Pw ω
  have hiG1 : IntegrableOn G1 S := (hiF.const_mul _).add ((hPwi S (isCompact_closedBall 0 _)).const_mul _)
  have hG10 : ∀ ω, 0 ≤ G1 ω := fun ω => by simp only [G1]; positivity [hPw0 ω]
  have hiE1 : IntegrableOn (fun ω => o ω * (|c| + m ω)) An := by
    refine (hiG1.mono_set hAS).mono' (ho.mul (measurable_const.add hm)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ho0 ω) (by positivity [hm0 ω]))]
    exact hpt1 ω hω
  have I1 : ∫ ω in An, o ω * (|c| + m ω) ≤
      4 * (c ^ 2 + A ^ 2) * (∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
        2 * Q * (1 + ρ / 2)⁻¹ * ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K) := by
    calc ∫ ω in An, o ω * (|c| + m ω) ≤ ∫ ω in An, G1 ω :=
          setIntegral_mono_on hiE1 (hiG1.mono_set hAS) (closedAnnulus_measurableSet _ _) hpt1
      _ ≤ ∫ ω in S, G1 ω :=
          setIntegral_mono_set hiG1 (Eventually.of_forall hG10) (Eventually.of_forall hAS)
      _ = _ := by
          simp only [G1]
          rw [integral_add (hiF.const_mul _) ((hPwi S (isCompact_closedBall 0 _)).const_mul _),
            integral_const_mul, integral_const_mul, hPwint S (isCompact_closedBall 0 _)]
          rfl
  -- the shells
  have hpt2 : ∀ ω ∈ N, c ^ 2 + m ω ^ 2 ≤ 2 * (c ^ 2 + A ^ 2) * ℓ ^ 2 + 2 * Q * Pw ω := by
    intro ω hω
    have hω' := hNS ω hω
    have hle := lamE_inv_le hK hω'
    have hl1 := one_le_lamE K⁻¹ ω
    obtain ⟨-, h0⟩ := hpt0 ω hω'
    have hΛ2 : lamE K⁻¹ ω ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
    have h3 : c ^ 2 ≤ c ^ 2 * ℓ ^ 2 := le_mul_of_one_le_right (sq_nonneg c) (by nlinarith)
    have h4 : A ^ 2 * lamE K⁻¹ ω ^ 2 ≤ A ^ 2 * ℓ ^ 2 := mul_le_mul_of_nonneg_left hΛ2 (sq_nonneg _)
    nlinarith
  have hNfin : volume N < ⊤ := hNc.measure_lt_top
  set G2 : E → ℝ := fun ω => 2 * (c ^ 2 + A ^ 2) * ℓ ^ 2 + 2 * Q * Pw ω
  have hiG2 : IntegrableOn G2 N := (integrableOn_const hNfin.ne).add ((hPwi N hNc).const_mul _)
  have hiE2 : IntegrableOn (fun ω => c ^ 2 + m ω ^ 2) N := by
    refine hiG2.mono' (measurable_const.add (hm.pow_const 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hNm).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt2 ω hω
  have hvol : (volume : Measure E).real N ≤
      2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)) := by
    have h := Part1Lower.latN_wpow_le (d := d) (by omega) 0 hr hrρ hρK
    simp only [neg_zero, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one] at h
    exact h
  have I2 : ∫ ω in N, (c ^ 2 + m ω ^ 2) ≤
      2 * (c ^ 2 + A ^ 2) * (ℓ ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)))) +
        2 * Q * ∑ b, Ab b ^ 2 * ∫ ω in N, w b ω := by
    calc ∫ ω in N, (c ^ 2 + m ω ^ 2) ≤ ∫ ω in N, G2 ω := setIntegral_mono_on hiE2 hiG2 hNm hpt2
      _ = 2 * (c ^ 2 + A ^ 2) * ℓ ^ 2 * (volume : Measure E).real N + 2 * Q * ∑ b, Ab b ^ 2 * ∫ ω in N, w b ω := by
          simp only [G2]
          rw [integral_add (integrableOn_const hNfin.ne) ((hPwi N hNc).const_mul _), integral_const_mul,
            integral_const_mul, hPwint N hNc, setIntegral_const, smul_eq_mul]
          ring
      _ ≤ _ := by
          have : 2 * (c ^ 2 + A ^ 2) * ℓ ^ 2 * (volume : Measure E).real N ≤ 2 * (c ^ 2 + A ^ 2) *
              (ℓ ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)))) := by
            rw [mul_assoc (2 * (c ^ 2 + A ^ 2))]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)) (by positivity)
          linarith
  have hsumPL : (1 + ρ / 2)⁻¹ * ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K) + ∑ b, Ab b ^ 2 * ∫ ω in N, w b ω =
      ∑ b, Ab b ^ 2 * powLat_53d d (γ b) r ρ K := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [powLat_53d, w, N]; ring
  unfold ElatC
  have hint0 : 0 ≤ ∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
    setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  calc Cc * (∫ ω in An, o ω * (|c| + m ω)) + Cc * ∫ ω in N, (c ^ 2 + m ω ^ 2)
      ≤ Cc * (4 * (c ^ 2 + A ^ 2) * (∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
            2 * Q * (1 + ρ / 2)⁻¹ * ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K)) +
        Cc * (2 * (c ^ 2 + A ^ 2) * (ℓ ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^
            max ((d : ℝ) - 1 - 0) 0)))) + 2 * Q * ∑ b, Ab b ^ 2 * ∫ ω in N, w b ω) :=
        add_le_add (mul_le_mul_of_nonneg_left I1 hCc) (mul_le_mul_of_nonneg_left I2 hCc)
    _ = 2 * (Cc * (c ^ 2 + A ^ 2) * (2 * (∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
          ℓ ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0))))) +
        2 * Cc * Q * ((1 + ρ / 2)⁻¹ * ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K) +
          ∑ b, Ab b ^ 2 * ∫ ω in N, w b ω) := by ring
    _ = _ := by rw [hsumPL]

/-- **`E_diag` for the mixed envelope**: if `0 ≤ m ≤ AΛ_K + P`, `0 ≤ o ≤ (AΛ_K + P)(1+|ω|)^{-1}` on
`ρ/2 ≤ |ω| ≤ 2K`, `P = Σ_bA_bw_{γ_b}`, then `E_diag ≤ 2·[bound of ediag_log_le] +
2C_b|ι|(R²(1+ρ/2)^{-1} + τ² + ε'²)Σ_bA_b²b_{γ_b}(2K)²`. -/
theorem ediag_mixed_le_53d (hd : 1 ≤ d) {Cb R τ ε' ρ K A : ℝ} (hCb : 0 ≤ Cb) (hρ : 0 ≤ ρ) (hK : 1 ≤ K)
    (hA : 0 ≤ A) {ι : Type*} [Fintype ι] (γ : ι → ℝ) (Ab : ι → ℝ) (hAb : ∀ b, 0 ≤ Ab b)
    {m o : E → ℝ} (hm : Measurable m) (ho : Measurable o)
    (hm0 : ∀ ω, 0 ≤ m ω) (ho0 : ∀ ω, 0 ≤ o ω)
    (hmA : ∀ ω ∈ (closedAnnulus (ρ / 2) (2 * K) : Set E), m ω ≤ A * lamE K⁻¹ ω + ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b))
    (hoA : ∀ ω ∈ (closedAnnulus (ρ / 2) (2 * K) : Set E),
      o ω ≤ (A * lamE K⁻¹ ω + ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b)) * (1 + ‖ω‖)⁻¹) :
    EdiagC d Cb R τ ε' ρ K m o ≤
      2 * (Cb * A ^ 2 * (R ^ 2 * ∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) +
        Cb * A ^ 2 * ((τ ^ 2 + ε' ^ 2) * (intSConst (volume : Measure E) 2 * K ^ d))) +
      2 * Cb * (Fintype.card ι : ℝ) * (R ^ 2 * (1 + ρ / 2)⁻¹ + (τ ^ 2 + ε' ^ 2)) *
        ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K) := by
  have hK0 : 0 < K := by linarith
  set Q : ℝ := (Fintype.card ι : ℝ)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  set An : Set E := closedAnnulus (ρ / 2) (2 * K)
  set S : Set E := closedBall (0 : E) (2 * K)
  have hAS : An ⊆ S := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hlamc : Continuous fun ω : E => lamE K⁻¹ ω ^ 2 := continuous_lamE_sq (inv_pos.2 hK0)
  have hiF : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
    exact (hlamc.mul (Continuous.inv₀ (by fun_prop) fun ω => by positivity)).continuousOn
  have hiL : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2) S :=
    integrableOn_lamE_sq (volume : Measure E) (inv_pos.2 hK0) (2 * K)
  set w : ι → E → ℝ := fun b ω => (1 + ‖ω‖) ^ (-(2 * γ b))
  have hw0 : ∀ b ω, 0 ≤ w b ω := fun b ω => by positivity
  set Pw : E → ℝ := fun ω => ∑ b, Ab b ^ 2 * w b ω
  have hPw0 : ∀ ω, 0 ≤ Pw ω := fun ω => Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (hw0 b ω)
  have hPwi : IntegrableOn Pw S :=
    integrable_finsetSum _ fun b _ => (integrableOn_wpow_53d _ (isCompact_closedBall 0 _)).const_mul _
  set Tε := τ ^ 2 + ε' ^ 2
  have hTε : 0 ≤ Tε := by positivity
  set G : E → ℝ := fun ω => 2 * (A ^ 2 * (R ^ 2 * (lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹))) +
    2 * (A ^ 2 * (Tε * lamE K⁻¹ ω ^ 2)) + 2 * Q * (R ^ 2 * (1 + ρ / 2)⁻¹ + Tε) * Pw ω
  have hiG : IntegrableOn G S :=
    ((((hiF.const_mul (R ^ 2)).const_mul _).const_mul _).add (((hiL.const_mul _).const_mul _).const_mul _)).add
      (hPwi.const_mul _)
  have hpt : ∀ ω ∈ An, R ^ 2 * o ω ^ 2 + Tε * m ω ^ 2 ≤ G ω := by
    intro ω hω
    have hωρ : ρ / 2 ≤ ‖ω‖ := hω.1
    set Λ := lamE K⁻¹ ω
    set P := ∑ b, Ab b * (1 + ‖ω‖) ^ (-γ b)
    have hP0 : 0 ≤ P := powSum_nonneg_53d γ Ab hAb ω
    have hP2 : P ^ 2 ≤ Q * Pw ω := powSum_sq_le_53d γ Ab ω
    have hl1 := one_le_lamE K⁻¹ ω
    set w1 := (1 + ‖ω‖)⁻¹
    have hw10 : 0 < w1 := by positivity
    have hw1ρ : w1 ≤ (1 + ρ / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hw11 : w1 ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ω])
    have hw12 : w1 ^ 2 ≤ (1 + ρ / 2)⁻¹ := by nlinarith
    have hw2 : ((1 + ‖ω‖) ^ 2)⁻¹ = w1 ^ 2 := by rw [inv_pow]
    have hx : 0 ≤ A * Λ := by positivity
    have hm2 : m ω ^ 2 ≤ 2 * A ^ 2 * Λ ^ 2 + 2 * Q * Pw ω := by
      have := pow_le_pow_left₀ (hm0 ω) (hmA ω hω) 2
      nlinarith [sq_nonneg (A * Λ - P)]
    have ho2 : o ω ^ 2 ≤ (2 * A ^ 2 * Λ ^ 2 + 2 * Q * Pw ω) * w1 ^ 2 := by
      have := pow_le_pow_left₀ (ho0 ω) (hoA ω hω) 2
      rw [mul_pow] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      nlinarith [sq_nonneg (A * Λ - P)]
    have e1 : R ^ 2 * o ω ^ 2 ≤ 2 * (A ^ 2 * (R ^ 2 * (Λ ^ 2 * w1 ^ 2))) + 2 * Q * (R ^ 2 * (1 + ρ / 2)⁻¹) * Pw ω := by
      have h1 := mul_le_mul_of_nonneg_left ho2 (sq_nonneg R)
      have h2 : R ^ 2 * (2 * Q * Pw ω * w1 ^ 2) ≤ R ^ 2 * (2 * Q * Pw ω * (1 + ρ / 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw12 (by positivity [hPw0 ω])) (sq_nonneg R)
      nlinarith
    have e2 := mul_le_mul_of_nonneg_left hm2 hTε
    simp only [G, hw2]
    nlinarith
  have hiE : IntegrableOn (fun ω => R ^ 2 * o ω ^ 2 + Tε * m ω ^ 2) An := by
    refine (hiG.mono_set hAS).mono' ?_ ?_
    · exact ((((ho.pow_const 2).const_mul _).add ((hm.pow_const 2).const_mul _))).aestronglyMeasurable
    · refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt ω hω
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by simp only [G]; positivity [hPw0 ω]
  have hPwint : ∫ ω in S, Pw ω = ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K) := by
    simp only [Pw]
    rw [integral_finsetSum _ fun b _ => (integrableOn_wpow_53d _ (isCompact_closedBall 0 _)).const_mul _]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  unfold EdiagC
  calc Cb * ∫ ω in An, (R ^ 2 * o ω ^ 2 + Tε * m ω ^ 2)
      ≤ Cb * ∫ ω in S, G ω :=
        mul_le_mul_of_nonneg_left ((setIntegral_mono_on hiE (hiG.mono_set hAS)
          (closedAnnulus_measurableSet _ _) hpt).trans (setIntegral_mono_set hiG (Eventually.of_forall hG0)
          (Eventually.of_forall hAS))) hCb
    _ = 2 * (Cb * A ^ 2 * (R ^ 2 * ∫ ω in S, lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) +
          Cb * A ^ 2 * (Tε * ∫ ω in S, lamE K⁻¹ ω ^ 2)) +
        2 * Cb * Q * (R ^ 2 * (1 + ρ / 2)⁻¹ + Tε) * ∑ b, Ab b ^ 2 * powW_53d d (γ b) (2 * K) := by
        have hI1 : IntegrableOn (fun ω => 2 * (A ^ 2 * (R ^ 2 * (lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹)))) S :=
          ((hiF.const_mul (R ^ 2)).const_mul _).const_mul _
        have hI2 : IntegrableOn (fun ω => 2 * (A ^ 2 * (Tε * lamE K⁻¹ ω ^ 2))) S :=
          ((hiL.const_mul _).const_mul _).const_mul _
        have hI12 : IntegrableOn (fun ω => 2 * (A ^ 2 * (R ^ 2 * (lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹))) +
            2 * (A ^ 2 * (Tε * lamE K⁻¹ ω ^ 2))) S := hI1.add hI2
        have hI3 : IntegrableOn (fun ω => 2 * Q * (R ^ 2 * (1 + ρ / 2)⁻¹ + Tε) * Pw ω) S := hPwi.const_mul _
        simp only [G]
        rw [integral_add hI12 hI3, integral_add hI1 hI2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul (2 * Q * (R ^ 2 * (1 + ρ / 2)⁻¹ + Tε)), hPwint, integral_const_mul Tε]
        ring
    _ ≤ _ := by
        have := intLam_ball_le (d := d) hd hK
        have h0 : 0 ≤ Cb * A ^ 2 * Tε := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h0]

end MLEJets.NlBeta
