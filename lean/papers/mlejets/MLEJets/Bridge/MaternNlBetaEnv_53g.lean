import MLEJets.NlBetaMaternEnv
import MLEJets.NlBetaQuEnv

/-!
# the envelope system of a power score `v·(−c/(a + |ω|²))` (`d ≥ 4`)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a): the envelope system of `s_v − c_v` with the power envelope
`w_2 = (1+|ω|)^{-2}` for the Matérn range score `s_a = −β₀/(a₀ + |ω|²)` (Assumption F(iii)).

* **`powScore_envSys_53g`**: `EnvSys` for `g' = v·(−c/(a+|ω|²))`, `m = C_p|v|(1+|ω|)^{-2}`,
  `o = C_p|v|(1+|ω|)^{-3}`, `C_* = 8`. (S1b) uses `(1+|ω|)^{-2} ≤ (1+|k|)^{-2}(1+|ω−k|)^2` and `2 ≤ d/2`;
  (S2) uses `|(a+|ω|²)^{-1} − (a+|k|²)^{-1}| ≤ 10 m₀^{-2}|ω−k|(1+|k|)^{-3}` on `|ω−k| ≤ |k|/2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The constant of the power envelope system: `10c/m₀² + 4c/m₀`, `m₀ = min(a, 1/4)`. -/
def powCp_53g (a c : ℝ) : ℝ := 10 * c / (min a (1 / 4)) ^ 2 + 4 * c / min a (1 / 4)

lemma inv_pow_comp_53g {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2 * x) (k : ℕ) :
    (x ^ k)⁻¹ ≤ 2 ^ k * (y ^ k)⁻¹ := by
  have h1 : y ^ k ≤ 2 ^ k * x ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ hy.le h k
  calc (x ^ k)⁻¹ = 2 ^ k * (2 ^ k * x ^ k)⁻¹ := by field_simp
    _ ≤ 2 ^ k * (y ^ k)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by positivity)

lemma m0_le_53g {a : ℝ} (ha : 0 < a) {r : ℝ} :
    min a (1 / 4) * (1 + r) ^ 2 ≤ 2 * (a + r ^ 2 / 4) := by
  have h1 : min a (1 / 4) ≤ a := min_le_left _ _
  have h2 : min a (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have h0 : 0 < min a (1 / 4) := lt_min ha (by norm_num)
  have hq : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (1 - r)]
  have := mul_le_mul_of_nonneg_left hq h0.le
  nlinarith [sq_nonneg r]

/-- `c/(a + r²) ≤ (2c/m₀)(1+r)^{-2}`. -/
lemma div_le_wtwo_53g {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {r : ℝ} (hr : 0 ≤ r) :
    c / (a + r ^ 2) ≤ 2 * c / min a (1 / 4) * ((1 + r) ^ 2)⁻¹ := by
  have h0 : 0 < min a (1 / 4) := lt_min ha (by norm_num)
  have hm := m0_le_53g (r := r) ha
  have hm' : min a (1 / 4) * (1 + r) ^ 2 ≤ 2 * (a + r ^ 2) := by nlinarith [sq_nonneg r]
  rw [div_le_iff₀ (by positivity)]
  have e : 2 * c / min a (1 / 4) * ((1 + r) ^ 2)⁻¹ * (a + r ^ 2) =
      c * (2 * (a + r ^ 2)) / (min a (1 / 4) * (1 + r) ^ 2) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hm' hc

/-- **The envelope system of a power score** `g' = v·(−c/(a+|ω|²))` (`d ≥ 4`). -/
theorem powScore_envSys_53g (hd : 4 ≤ d) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (v : ℝ) (S : Set E) :
    EnvSys S (fun ω => v * (-(c / (a + ‖ω‖ ^ 2)))) (fun ω => powCp_53g a c * |v| * ((1 + ‖ω‖) ^ 2)⁻¹)
      (fun ω => powCp_53g a c * |v| * ((1 + ‖ω‖) ^ 2)⁻¹ * (1 + ‖ω‖)⁻¹) 8 := by
  set m0 := min a (1 / 4)
  have hm0 : 0 < m0 := lt_min ha (by norm_num)
  have hCp : 0 ≤ powCp_53g a c := by unfold powCp_53g; positivity
  have hCq : 2 * (2 * c / m0) ≤ powCp_53g a c := by
    unfold powCp_53g
    have : 0 ≤ 10 * c / m0 ^ 2 := by positivity
    have e : 2 * (2 * c / m0) = 4 * c / m0 := by ring
    rw [e]; linarith
  have hCo : 10 * c / m0 ^ 2 ≤ powCp_53g a c := by
    unfold powCp_53g
    have : 0 ≤ 4 * c / m0 := by positivity
    linarith
  have hA : 0 ≤ powCp_53g a c * |v| := mul_nonneg hCp (abs_nonneg v)
  have hcomp : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → 1 + ‖ω‖ ≤ 2 * (1 + ‖k‖) ∧ 1 + ‖k‖ ≤ 2 * (1 + ‖ω‖) :=
    fun ω k h => by
      obtain ⟨c1, c2⟩ := norm_comp_half h
      constructor <;> linarith [norm_nonneg k]
  have hG : ∀ ω : E, |c / (a + ‖ω‖ ^ 2)| ≤ 2 * c / m0 * ((1 + ‖ω‖) ^ 2)⁻¹ := fun ω => by
    rw [abs_of_nonneg (by positivity)]; exact div_le_wtwo_53g ha hc (norm_nonneg ω)
  refine ⟨fun ω => by positivity, fun ω => by positivity, fun ω k h => ?_, fun ω k h => ?_, fun ω hω => ?_,
    fun k _ ω => ?_, fun k _ ω h => ?_⟩
  · -- `m` comparable
    obtain ⟨c1, c2⟩ := hcomp ω k h
    have i1 := inv_pow_comp_53g (by positivity : (0 : ℝ) < 1 + ‖ω‖) (by positivity) c2 2
    have i2 := inv_pow_comp_53g (by positivity : (0 : ℝ) < 1 + ‖k‖) (by positivity) c1 2
    have p1 : 0 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
    have p2 : 0 ≤ ((1 + ‖k‖) ^ 2)⁻¹ := by positivity
    constructor
    · have := mul_le_mul_of_nonneg_left i2 hA
      have e : (8 : ℝ)⁻¹ * (powCp_53g a c * |v| * ((1 + ‖k‖) ^ 2)⁻¹) =
          powCp_53g a c * |v| * ((1 + ‖k‖) ^ 2)⁻¹ / 8 := by ring
      rw [e]
      have : 0 ≤ powCp_53g a c * |v| * ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
      nlinarith
    · have := mul_le_mul_of_nonneg_left i1 hA
      have : 0 ≤ powCp_53g a c * |v| * ((1 + ‖k‖) ^ 2)⁻¹ := by positivity
      nlinarith
  · -- `o` comparable
    obtain ⟨c1, c2⟩ := hcomp ω k h
    have i1 := inv_pow_comp_53g (by positivity : (0 : ℝ) < 1 + ‖ω‖) (by positivity) c2 3
    have i2 := inv_pow_comp_53g (by positivity : (0 : ℝ) < 1 + ‖k‖) (by positivity) c1 3
    have e : ∀ x : ℝ, 0 < x → (x ^ 2)⁻¹ * x⁻¹ = (x ^ 3)⁻¹ := fun x hx => by
      rw [← mul_inv, ← pow_succ]
    rw [mul_assoc (powCp_53g a c * |v|), mul_assoc (powCp_53g a c * |v|), e _ (by positivity),
      e _ (by positivity)]
    constructor
    · have := mul_le_mul_of_nonneg_left i2 hA
      have : 0 ≤ powCp_53g a c * |v| * ((1 + ‖ω‖) ^ 3)⁻¹ := by positivity
      have : 0 ≤ powCp_53g a c * |v| * ((1 + ‖k‖) ^ 3)⁻¹ := by positivity
      norm_num at *
      nlinarith
    · have := mul_le_mul_of_nonneg_left i1 hA
      norm_num at *
      nlinarith
  · -- (S1a)
    rw [abs_mul, abs_neg]
    calc |v| * |c / (a + ‖ω‖ ^ 2)| ≤ |v| * (2 * c / m0 * ((1 + ‖ω‖) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hG ω) (abs_nonneg v)
      _ ≤ |v| * (powCp_53g a c * ((1 + ‖ω‖) ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (abs_nonneg v)
          have : 0 ≤ 2 * c / m0 := by positivity
          linarith
      _ = _ := by ring
  · -- (S1b)
    have hfr : ((finrank ℝ E : ℕ) : ℝ) / 2 = (d : ℝ) / 2 := by rw [finrank_euclideanSpace_fin]
    rw [hfr]
    set z := 1 + ‖ω - k‖
    have hz1 : 1 ≤ z := by simp only [z]; linarith [norm_nonneg (ω - k)]
    have hz2 : z ^ 2 ≤ z ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hz1 ?_
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      push_cast; linarith
    have hyz : 1 + ‖k‖ ≤ (1 + ‖ω‖) * z := by
      have h1 := norm_le_insert' k ω
      rw [norm_sub_rev] at h1
      simp only [z]; nlinarith [norm_nonneg ω, norm_nonneg (ω - k)]
    have hx : 0 < 1 + ‖ω‖ := by positivity
    have hy : 0 < 1 + ‖k‖ := by positivity
    have hwx : ((1 + ‖ω‖) ^ 2)⁻¹ ≤ z ^ 2 * ((1 + ‖k‖) ^ 2)⁻¹ := by
      have h1 : (1 + ‖k‖) ^ 2 ≤ (1 + ‖ω‖) ^ 2 * z ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hy.le hyz 2
      calc ((1 + ‖ω‖) ^ 2)⁻¹ = z ^ 2 * ((1 + ‖ω‖) ^ 2 * z ^ 2)⁻¹ := by field_simp
        _ ≤ z ^ 2 * ((1 + ‖k‖) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by positivity)
    have hP1 : 1 ≤ z ^ ((d : ℝ) / 2) := Real.one_le_rpow hz1 (by positivity)
    set Q := z ^ ((d : ℝ) / 2)
    have hwy0 : 0 ≤ ((1 + ‖k‖) ^ 2)⁻¹ := by positivity
    have hdiff : |c / (a + ‖ω‖ ^ 2) - c / (a + ‖k‖ ^ 2)| ≤ 2 * c / m0 * (2 * Q * ((1 + ‖k‖) ^ 2)⁻¹) := by
      refine (abs_sub _ _).trans ?_
      have h1 := hG ω
      have h2 := hG k
      have hq : 0 ≤ 2 * c / m0 := by positivity
      have h3 : ((1 + ‖ω‖) ^ 2)⁻¹ ≤ Q * ((1 + ‖k‖) ^ 2)⁻¹ :=
        hwx.trans (mul_le_mul_of_nonneg_right hz2 hwy0)
      have h4 : ((1 + ‖k‖) ^ 2)⁻¹ ≤ Q * ((1 + ‖k‖) ^ 2)⁻¹ := le_mul_of_one_le_left hwy0 hP1
      have h5 := mul_le_mul_of_nonneg_left h3 hq
      have h6 := mul_le_mul_of_nonneg_left h4 hq
      nlinarith
    have e : v * -(c / (a + ‖ω‖ ^ 2)) - v * -(c / (a + ‖k‖ ^ 2)) =
        -(v * (c / (a + ‖ω‖ ^ 2) - c / (a + ‖k‖ ^ 2))) := by ring
    rw [e, abs_neg, abs_mul]
    calc |v| * |c / (a + ‖ω‖ ^ 2) - c / (a + ‖k‖ ^ 2)| ≤ |v| * (2 * c / m0 * (2 * Q * ((1 + ‖k‖) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg v)
      _ = Q * (2 * (2 * c / m0) * |v| * ((1 + ‖k‖) ^ 2)⁻¹) := by ring
      _ ≤ Q * (powCp_53g a c * |v| * ((1 + ‖k‖) ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq (abs_nonneg v)) hwy0
  · -- (S2)
    obtain ⟨c1, c2⟩ := norm_comp_half h
    set r := ‖ω‖
    set s := ‖k‖
    set δ := ‖ω - k‖
    have hs0 : 0 ≤ s := norm_nonneg k
    have hr0 : 0 ≤ r := norm_nonneg ω
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hrs : |r - s| ≤ δ := abs_norm_sub_norm_le ω k
    have hDa : 0 < a + r ^ 2 := by positivity
    have hDb : 0 < a + s ^ 2 := by positivity
    have e : c / (a + r ^ 2) - c / (a + s ^ 2) = c * (s ^ 2 - r ^ 2) / ((a + r ^ 2) * (a + s ^ 2)) := by
      field_simp; ring
    have hnum : |s ^ 2 - r ^ 2| ≤ δ * (5 / 2 * (1 + s)) := by
      have e2 : s ^ 2 - r ^ 2 = (s - r) * (s + r) := by ring
      rw [e2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s + r), abs_sub_comm]
      exact mul_le_mul hrs (by linarith) (by positivity) hδ0
    have hden : m0 ^ 2 * (1 + s) ^ 4 ≤ 4 * ((a + r ^ 2) * (a + s ^ 2)) := by
      have hq1 := m0_le_53g (r := s) ha
      have hr2 : s ^ 2 / 4 ≤ r ^ 2 := by nlinarith
      have hA1 : m0 * (1 + s) ^ 2 ≤ 2 * (a + r ^ 2) := by nlinarith
      have hA2 : m0 * (1 + s) ^ 2 ≤ 2 * (a + s ^ 2) := by nlinarith [sq_nonneg s]
      have := mul_le_mul hA1 hA2 (by positivity) (by positivity)
      nlinarith
    have hkey : c * |s ^ 2 - r ^ 2| / ((a + r ^ 2) * (a + s ^ 2)) ≤
        δ * (10 * c / m0 ^ 2 * ((1 + s) ^ 2)⁻¹ * (1 + s)⁻¹) := by
      rw [div_le_iff₀ (by positivity)]
      have e3 : δ * (10 * c / m0 ^ 2 * ((1 + s) ^ 2)⁻¹ * (1 + s)⁻¹) * ((a + r ^ 2) * (a + s ^ 2)) =
          δ * (10 * c) * ((a + r ^ 2) * (a + s ^ 2)) / (m0 ^ 2 * (1 + s) ^ 3) := by
        field_simp
      rw [e3, le_div_iff₀ (by positivity)]
      have h1 : c * |s ^ 2 - r ^ 2| * (m0 ^ 2 * (1 + s) ^ 3) ≤
          c * (δ * (5 / 2 * (1 + s))) * (m0 ^ 2 * (1 + s) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hc) (by positivity)
      have h2 : c * (δ * (5 / 2 * (1 + s))) * (m0 ^ 2 * (1 + s) ^ 3) = 5 / 2 * (c * δ) * (m0 ^ 2 * (1 + s) ^ 4) := by
        ring
      have h3 : 5 / 2 * (c * δ) * (m0 ^ 2 * (1 + s) ^ 4) ≤ 5 / 2 * (c * δ) * (4 * ((a + r ^ 2) * (a + s ^ 2))) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      nlinarith
    have hv : v * -(c / (a + r ^ 2)) - v * -(c / (a + s ^ 2)) = -(v * (c / (a + r ^ 2) - c / (a + s ^ 2))) := by
      ring
    rw [hv, abs_neg, abs_mul, e, abs_div, abs_mul, abs_of_nonneg hc,
      abs_of_pos (show (0 : ℝ) < (a + r ^ 2) * (a + s ^ 2) by positivity)]
    calc |v| * (c * |s ^ 2 - r ^ 2| / ((a + r ^ 2) * (a + s ^ 2)))
        ≤ |v| * (δ * (10 * c / m0 ^ 2 * ((1 + s) ^ 2)⁻¹ * (1 + s)⁻¹)) :=
          mul_le_mul_of_nonneg_left hkey (abs_nonneg v)
      _ = δ * (10 * c / m0 ^ 2 * |v| * ((1 + s) ^ 2)⁻¹ * (1 + s)⁻¹) := by ring
      _ ≤ δ * (powCp_53g a c * |v| * ((1 + s) ^ 2)⁻¹ * (1 + s)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ hδ0
          have : 0 ≤ ((1 + s) ^ 2)⁻¹ * (1 + s)⁻¹ := by positivity
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCo (abs_nonneg v)) this
          simpa only [mul_assoc] using h

end MLEJets.NlBeta
