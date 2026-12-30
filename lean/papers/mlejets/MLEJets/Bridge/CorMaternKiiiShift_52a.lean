import MLEJets.Bridge.CumulantExp

/-!
# Range and smoothness shifts of power series (, toward `ass:K`(iii) for the `(τ, a, β)` jet)

Scalar and series inequalities for `S_β(a) = ∑_q (a + r_q)^{-β}` used in `ex:globalmatern` (iii) with the range
`a` free:

* `abs_log_le_div`, `abs_log_sub_sub_one_le`: `|log u| ≤ |u-1|/κ`, `|log u - (u-1)| ≤ (u-1)²/κ` for `u ≥ κ`, `0<κ≤1`.
* `abs_log_one_add_sub_le`: `|log(1+y) - y| ≤ y²/κ` for `1 + y ≥ κ > 0`.
* **`rpow_shift_quad`**: `|u^{-β} - 1 + β(u-1)| ≤ C(u-1)²` uniformly for `u ∈ [κ, U]`, `β ∈ [0, B]`.
* **`range_shift_series`**: the range shift, `|log(∑(x_q+δ)^{-β}/∑x_q^{-β}) + βδμ₁(β)| ≤ C(δ/X)²`,
  `μ₁(β) = ∑x^{-(β+1)}/∑x^{-β}` (`X ≤ x_q`, `1 + δ/x_q ∈ [κ, U]`, `|δ| ≤ DX`).
* **`smooth_shift_mu`**: the smoothness shift of the mean `μ₁`:
  `|(b+δ)μ₁(b+δ) - bμ₁(b)| ≤ C|δ|/x_{i₀}` (two cumulant bounds `rpow_cumulant_bound`, at `b` and `b+1`).
* `mu_lower`: `μ₁(b) ≥ 1/(K x_{i₀})` under the weighted log-moment bound `K`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.Cumulant

set_option linter.unusedVariables false

open Real

/-- `|log u| ≤ |u - 1|/κ` for `0 < κ ≤ 1`, `κ ≤ u`. -/
lemma abs_log_le_div {κ u : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hu : κ ≤ u) : |Real.log u| ≤ |u - 1| / κ := by
  have hu0 : 0 < u := hκ.trans_le hu
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have h2 : 1 - u⁻¹ ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu0
  rw [le_div_iff₀ hκ]
  rcases le_or_gt 1 u with h | h
  · have hl : 0 ≤ Real.log u := Real.log_nonneg h
    rw [abs_of_nonneg hl, abs_of_nonneg (by linarith)]
    nlinarith
  · have hl : Real.log u ≤ 0 := Real.log_nonpos hu0.le h.le
    rw [abs_of_nonpos hl, abs_of_neg (by linarith)]
    have : 1 - u⁻¹ = -((1 - u) / u) := by field_simp; ring
    rw [this] at h2
    have h3 : (1 - u) / u * κ ≤ 1 - u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hu0]; nlinarith
    nlinarith

/-- `|log u - (u - 1)| ≤ (u - 1)²/κ` for `0 < κ ≤ u`. -/
lemma abs_log_sub_sub_one_le {κ u : ℝ} (hκ : 0 < κ) (hu : κ ≤ u) : |Real.log u - (u - 1)| ≤ (u - 1) ^ 2 / κ := by
  have hu0 : 0 < u := hκ.trans_le hu
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have h2 : 1 - u⁻¹ ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu0
  rw [abs_of_nonpos (by linarith), neg_sub]
  have e : u - 1 - (1 - u⁻¹) = (u - 1) ^ 2 / u := by field_simp
  have h3 : (u - 1) ^ 2 / u ≤ (u - 1) ^ 2 / κ := div_le_div_of_nonneg_left (sq_nonneg _) hκ hu
  linarith

/-- `|log(1+y) - y| ≤ y²/κ` for `0 < κ ≤ 1 + y`. -/
lemma abs_log_one_add_sub_le {κ y : ℝ} (hκ : 0 < κ) (hy : κ ≤ 1 + y) :
    |Real.log (1 + y) - y| ≤ y ^ 2 / κ := by
  have := abs_log_sub_sub_one_le hκ hy
  simpa using this

/-- `|e^z - 1 - z| ≤ z²e^{|z|}`. -/
lemma abs_exp_sub_one_sub_le' (z : ℝ) : |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  have h1 := exp_sub_one_sub_le z
  have h2 : z + 1 ≤ Real.exp z := Real.add_one_le_exp z
  rw [abs_of_nonneg (by linarith)]; exact h1

/-- `|e^z - 1| ≤ |z|e^{|z|}`. -/
lemma abs_exp_sub_one_le' (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  have h1 := exp_mul_one_sub_le z
  have h2 : z + 1 ≤ Real.exp z := Real.add_one_le_exp z
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz, abs_of_nonneg (by linarith)]
    nlinarith [Real.exp_pos z]
  · have hez : Real.exp z ≤ 1 := Real.exp_le_one_iff.2 hz.le
    rw [abs_of_neg hz, abs_of_nonpos (by linarith)]
    have : 1 ≤ Real.exp (-z) := Real.one_le_exp (by linarith)
    nlinarith

/-- **Second-order expansion of `u^{-β}` at `u = 1`**, uniform for `u ∈ [κ, U]`, `β ∈ [0, B]`. -/
theorem rpow_shift_quad {κ U B : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hU : 1 ≤ U) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u β : ℝ, κ ≤ u → u ≤ U → 0 ≤ β → β ≤ B →
      |u ^ (-β) - 1 + β * (u - 1)| ≤ C * (u - 1) ^ 2 := by
  set Z := B * (|Real.log κ| + |Real.log U|)
  refine ⟨B ^ 2 / κ ^ 2 * Real.exp Z + B / κ, by positivity, fun u β hu huU hβ hβB => ?_⟩
  have hu0 : 0 < u := hκ.trans_le hu
  set l := Real.log u
  have hl : |l| ≤ |u - 1| / κ := abs_log_le_div hκ hκ1 hu
  have hl2 : |l - (u - 1)| ≤ (u - 1) ^ 2 / κ := abs_log_sub_sub_one_le hκ hu
  have hlb : |l| ≤ |Real.log κ| + |Real.log U| := by
    have a1 : Real.log κ ≤ l := Real.log_le_log hκ hu
    have a2 : l ≤ Real.log U := Real.log_le_log hu0 huU
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log κ), abs_nonneg (Real.log U)]
    · linarith [le_abs_self (Real.log U), abs_nonneg (Real.log κ)]
  set z := -(β * l)
  have hz : |z| ≤ Z := by
    rw [abs_neg, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul hβB hlb (abs_nonneg _) hB
  have hrp : u ^ (-β) = Real.exp z := by
    rw [Real.rpow_def_of_pos hu0]; congr 1; simp only [z, l]; ring
  have e : u ^ (-β) - 1 + β * (u - 1) = (Real.exp z - 1 - z) - β * (l - (u - 1)) := by
    rw [hrp]; simp only [z]; ring
  rw [e]
  have t1 : |Real.exp z - 1 - z| ≤ B ^ 2 / κ ^ 2 * Real.exp Z * (u - 1) ^ 2 := by
    refine (abs_exp_sub_one_sub_le' z).trans ?_
    have hz2 : z ^ 2 ≤ B ^ 2 / κ ^ 2 * (u - 1) ^ 2 := by
      have : z ^ 2 = β ^ 2 * l ^ 2 := by simp only [z]; ring
      rw [this]
      have hl' : l ^ 2 ≤ (u - 1) ^ 2 / κ ^ 2 := by
        rw [← sq_abs l, ← sq_abs (u - 1), ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hl 2
      have hb2 : β ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hβ hβB 2
      calc β ^ 2 * l ^ 2 ≤ B ^ 2 * ((u - 1) ^ 2 / κ ^ 2) :=
            mul_le_mul hb2 hl' (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have hez : Real.exp |z| ≤ Real.exp Z := Real.exp_le_exp.2 hz
    calc z ^ 2 * Real.exp |z| ≤ (B ^ 2 / κ ^ 2 * (u - 1) ^ 2) * Real.exp Z :=
          mul_le_mul hz2 hez (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have t2 : |β * (l - (u - 1))| ≤ B / κ * (u - 1) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hβ]
    calc β * |l - (u - 1)| ≤ B * ((u - 1) ^ 2 / κ) := mul_le_mul hβB hl2 (abs_nonneg _) hB
      _ = _ := by ring
  calc |Real.exp z - 1 - z - β * (l - (u - 1))| ≤ |Real.exp z - 1 - z| + |β * (l - (u - 1))| := abs_sub _ _
    _ ≤ _ := by nlinarith

variable {ι : Type*}

/-- **The range shift of a power series.** For `x_q ≥ X > 0`, `1 + δ/x_q ∈ [κ, U]` (`0 < κ ≤ 1 ≤ U`),
`|δ| ≤ DX`, `β ∈ [0, B]`, `∑x^{-β}` summable and positive:
`|log(∑(x_q+δ)^{-β}/∑x_q^{-β}) + βδ·∑x^{-(β+1)}/∑x^{-β}| ≤ C(δ/X)²`, with `C` depending on `κ, U, B, D` only. -/
theorem range_shift_series {κ U B D : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hU : 1 ≤ U) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ι → ℝ) (X δ β : ℝ), 0 < X → (∀ q, X ≤ x q) → (∀ q, κ ≤ 1 + δ / x q) →
      (∀ q, 1 + δ / x q ≤ U) → |δ| ≤ D * X → 0 ≤ β → β ≤ B → Summable (fun q => x q ^ (-β)) →
      0 < ∑' q, x q ^ (-β) →
      Summable (fun q => (x q + δ) ^ (-β)) ∧ Summable (fun q => x q ^ (-(β + 1))) ∧
      0 < ∑' q, (x q + δ) ^ (-β) ∧
      |Real.log ((∑' q, (x q + δ) ^ (-β)) / ∑' q, x q ^ (-β)) +
        β * δ * ((∑' q, x q ^ (-(β + 1))) / ∑' q, x q ^ (-β))| ≤ C * (δ / X) ^ 2 := by
  obtain ⟨Cr, hCr0, hCr⟩ := rpow_shift_quad hκ hκ1 hU hB
  refine ⟨(B + Cr * D) ^ 2 * U ^ B + Cr, by positivity, ?_⟩
  intro x X δ β hX hxX hκu hUu hδD hβ hβB hs hS
  have hx : ∀ q, 0 < x q := fun q => hX.trans_le (hxX q)
  set u := fun q => 1 + δ / x q with hudef
  have hu0 : ∀ q, 0 < u q := fun q => hκ.trans_le (hκu q)
  have hxu : ∀ q, x q + δ = x q * u q := fun q => by have := (hx q).ne'; simp only [u]; field_simp
  have hpow : ∀ q, (x q + δ) ^ (-β) = x q ^ (-β) * u q ^ (-β) := fun q => by
    rw [hxu q, Real.mul_rpow (hx q).le (hu0 q).le]
  have hpow1 : ∀ q, x q ^ (-(β + 1)) = x q ^ (-β) * (x q)⁻¹ := fun q => by
    rw [neg_add, Real.rpow_add (hx q), Real.rpow_neg_one]
  -- bounds on `u^{-β}`
  have hub : ∀ q, u q ^ (-β) ≤ κ ^ (-B) := fun q => by
    calc u q ^ (-β) ≤ κ ^ (-β) := Real.rpow_le_rpow_of_nonpos hκ (hκu q) (by linarith)
      _ ≤ κ ^ (-B) := Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by linarith)
  have hlb : ∀ q, U ^ (-B) ≤ u q ^ (-β) := fun q => by
    calc U ^ (-B) ≤ U ^ (-β) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
      _ ≤ u q ^ (-β) := Real.rpow_le_rpow_of_nonpos (hu0 q) (hUu q) (by linarith)
  have hxb : ∀ q, 0 ≤ x q ^ (-β) := fun q => Real.rpow_nonneg (hx q).le _
  have s1 : Summable fun q => (x q + δ) ^ (-β) := by
    have hnn : ∀ q, 0 ≤ (x q + δ) ^ (-β) := fun q => by
      rw [hpow q]; exact mul_nonneg (hxb q) (Real.rpow_nonneg (hu0 q).le _)
    refine Summable.of_nonneg_of_le hnn (fun q => by
        rw [hpow q]; exact mul_le_mul_of_nonneg_left (hub q) (hxb q)) (hs.mul_right (κ ^ (-B)))
  have hinv : ∀ q, (x q)⁻¹ ≤ X⁻¹ := fun q => inv_anti₀ hX (hxX q)
  have s2 : Summable fun q => x q ^ (-(β + 1)) := by
    refine Summable.of_nonneg_of_le (fun q => Real.rpow_nonneg (hx q).le _) (fun q => by
      rw [hpow1 q]; exact mul_le_mul_of_nonneg_left (hinv q) (hxb q)) (hs.mul_right X⁻¹)
  set S := ∑' q, x q ^ (-β)
  set Sd := ∑' q, (x q + δ) ^ (-β)
  set S1 := ∑' q, x q ^ (-(β + 1))
  have hSd : U ^ (-B) * S ≤ Sd := by
    rw [← tsum_mul_left]
    refine (hs.mul_left _).tsum_le_tsum (fun q => by
      rw [hpow q, mul_comm (x q ^ (-β))]; exact mul_le_mul_of_nonneg_right (hlb q) (hxb q)) s1
  have hUB : 0 < U ^ (-B) := Real.rpow_pos_of_pos (by linarith) _
  have hSd0 : 0 < Sd := lt_of_lt_of_le (mul_pos hUB hS) hSd
  refine ⟨s1, s2, hSd0, ?_⟩
  set t := δ / X
  -- `y = Sd/S - 1`, `|y + βδμ₁| ≤ Cr t²`
  set y := Sd / S - 1 with hy
  set μ := S1 / S
  have hR : Sd - S + β * δ * S1 = ∑' q, x q ^ (-β) * (u q ^ (-β) - 1 + β * (u q - 1)) := by
    have e : ∀ q, x q ^ (-β) * (u q ^ (-β) - 1 + β * (u q - 1)) =
        (x q + δ) ^ (-β) - x q ^ (-β) + β * δ * x q ^ (-(β + 1)) := fun q => by
      rw [hpow q, hpow1 q]; simp only [u]; field_simp; ring
    simp_rw [e]
    rw [Summable.tsum_add (s1.sub hs) (s2.mul_left _), Summable.tsum_sub s1 hs, tsum_mul_left]
  have hRb : |Sd - S + β * δ * S1| ≤ Cr * t ^ 2 * S := by
    rw [hR]
    have hb : ∀ q, |x q ^ (-β) * (u q ^ (-β) - 1 + β * (u q - 1))| ≤ x q ^ (-β) * (Cr * t ^ 2) := fun q => by
      rw [abs_mul, abs_of_nonneg (hxb q)]
      refine mul_le_mul_of_nonneg_left ((hCr (u q) β (hκu q) (hUu q) hβ hβB).trans ?_) (hxb q)
      refine mul_le_mul_of_nonneg_left ?_ hCr0
      have : u q - 1 = δ / x q := by simp only [u]; ring
      rw [this, div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hX.le (hxX q) 2)
    have hsb : Summable fun q => x q ^ (-β) * (Cr * t ^ 2) := hs.mul_right _
    have hsf : Summable fun q => x q ^ (-β) * (u q ^ (-β) - 1 + β * (u q - 1)) := by
      have e : ∀ q, x q ^ (-β) * (u q ^ (-β) - 1 + β * (u q - 1)) =
          (x q + δ) ^ (-β) - x q ^ (-β) + β * δ * x q ^ (-(β + 1)) := fun q => by
        rw [hpow q, hpow1 q]; simp only [u]; field_simp; ring
      simp_rw [e]; exact (s1.sub hs).add (s2.mul_left _)
    have h1 := norm_tsum_le_tsum_norm hsf.norm
    have h2 := hsf.norm.tsum_le_tsum (fun q => by rw [Real.norm_eq_abs]; exact hb q) hsb
    rw [Real.norm_eq_abs] at h1
    rw [tsum_mul_right] at h2
    linarith
  have hyμ : |y + β * δ * μ| ≤ Cr * t ^ 2 := by
    have : y + β * δ * μ = (Sd - S + β * δ * S1) / S := by simp only [y, μ]; field_simp
    rw [this, abs_div, abs_of_pos hS, div_le_iff₀ hS]; exact hRb
  -- `0 ≤ μ ≤ 1/X`
  have hμ0 : 0 ≤ μ := div_nonneg (tsum_nonneg fun q => Real.rpow_nonneg (hx q).le _) hS.le
  have hμX : μ ≤ X⁻¹ := by
    rw [div_le_iff₀ hS]
    have e : X⁻¹ * S = ∑' q, x q ^ (-β) * X⁻¹ := by rw [tsum_mul_right, mul_comm]
    rw [e]
    refine s2.tsum_le_tsum (fun q => by
      rw [hpow1 q]; exact mul_le_mul_of_nonneg_left (hinv q) (hxb q)) (hs.mul_right _)
  have ht : |t| ≤ D := by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; exact hδD
  have hβδμ : |β * δ * μ| ≤ B * |t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg hμ0]
    have : |δ| * μ ≤ |t| := by
      rw [show |t| = |δ| * X⁻¹ by simp only [t]; rw [abs_div, abs_of_pos hX, div_eq_mul_inv]]
      exact mul_le_mul_of_nonneg_left hμX (abs_nonneg _)
    nlinarith [abs_nonneg δ, abs_nonneg t]
  have hyb : |y| ≤ (B + Cr * D) * |t| := by
    have h1 : |y| ≤ |y + β * δ * μ| + |β * δ * μ| := by
      have := abs_sub (y + β * δ * μ) (β * δ * μ); simp only [add_sub_cancel_right] at this; exact this
    have h2 : Cr * t ^ 2 ≤ Cr * D * |t| := by
      rw [← sq_abs, sq, ← mul_assoc]
      have := mul_le_mul_of_nonneg_left ht hCr0
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _) |>.trans (by nlinarith [abs_nonneg t])
    nlinarith
  have hy1 : U ^ (-B) ≤ 1 + y := by
    simp only [y]; rw [add_sub_cancel, le_div_iff₀ hS]; exact hSd
  have hlog := abs_log_one_add_sub_le hUB hy1
  have hratio : Sd / S = 1 + y := by simp only [y]; ring
  rw [hratio]
  have hy2 : y ^ 2 ≤ (B + Cr * D) ^ 2 * t ^ 2 := by
    rw [← sq_abs y, ← sq_abs t, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hyb 2
  have hy2' : y ^ 2 / U ^ (-B) = y ^ 2 * U ^ B := by
    rw [Real.rpow_neg (by linarith), div_inv_eq_mul]
  have hUB' : 0 ≤ U ^ B := Real.rpow_nonneg (by linarith) _
  calc |Real.log (1 + y) + β * δ * μ| ≤ |Real.log (1 + y) - y| + |y + β * δ * μ| := by
        have := abs_add_le (Real.log (1 + y) - y) (y + β * δ * μ); ring_nf at this ⊢; linarith
    _ ≤ y ^ 2 * U ^ B + Cr * t ^ 2 := by rw [← hy2']; linarith
    _ ≤ (B + Cr * D) ^ 2 * t ^ 2 * U ^ B + Cr * t ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hy2 hUB']
    _ = ((B + Cr * D) ^ 2 * U ^ B + Cr) * t ^ 2 := by ring

/-- `μ₁(b) = ∑x^{-(b+1)}/∑x^{-b} ≤ 1/X` for `x ≥ X > 0`. -/
lemma mu_le_inv {x : ι → ℝ} {X b : ℝ} (hX : 0 < X) (hxX : ∀ q, X ≤ x q)
    (hs : Summable fun q => x q ^ (-b)) (hs1 : Summable fun q => x q ^ (-(b + 1))) (hS : 0 < ∑' q, x q ^ (-b)) :
    (∑' q, x q ^ (-(b + 1))) / (∑' q, x q ^ (-b)) ≤ X⁻¹ := by
  have hx : ∀ q, 0 < x q := fun q => hX.trans_le (hxX q)
  rw [div_le_iff₀ hS]
  have e : X⁻¹ * ∑' q, x q ^ (-b) = ∑' q, x q ^ (-b) * X⁻¹ := by rw [tsum_mul_right, mul_comm]
  rw [e]
  refine hs1.tsum_le_tsum (fun q => ?_) (hs.mul_right _)
  rw [neg_add, Real.rpow_add (hx q), Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hX (hxX q)) (Real.rpow_nonneg (hx q).le _)

/-- **Smoothness shift of the mean `μ₁`**: under the weighted log-moment bound `K` (exponent `s ≤ b - |δ|`),
`|(b+δ)μ₁(b+δ) - bμ₁(b)| ≤ (1 + 2bK(1+D)e^{2K(1+D)D})|δ|/x_{i₀}` for `|δ| ≤ D`. -/
theorem smooth_shift_mu {x : ι → ℝ} (hx : ∀ q, 0 < x q) {i0 : ι} (hmin : ∀ q, x i0 ≤ x q)
    {b s δ K D : ℝ} (hs : 0 ≤ s) (hδ : |δ| ≤ b - s) (hδD : |δ| ≤ D) (hb : 0 ≤ b)
    (hF : Summable fun q => Real.exp (-(s * Real.log (x q / x i0))) * (1 + Real.log (x q / x i0) ^ 2))
    (hK : ∑' q, Real.exp (-(s * Real.log (x q / x i0))) * (1 + Real.log (x q / x i0) ^ 2) ≤ K) :
    Summable (fun q => x q ^ (-(b + δ))) ∧ 0 < ∑' q, x q ^ (-(b + δ)) ∧
      Summable (fun q => x q ^ (-(b + 1 + δ))) ∧
      |(b + δ) * ((∑' q, x q ^ (-(b + 1 + δ))) / ∑' q, x q ^ (-(b + δ))) -
        b * ((∑' q, x q ^ (-(b + 1))) / ∑' q, x q ^ (-b))| ≤
        (1 + b * (2 * K * (1 + D) * Real.exp (2 * K * (1 + D) * D))) * |δ| / x i0 := by
  set X := x i0
  have hX : 0 < X := hx i0
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := rpow_cumulant_bound hx hmin hs hδ hF hK
  have hδ1 : |δ| ≤ b + 1 - s := by linarith
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := rpow_cumulant_bound hx hmin hs hδ1 hF hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans a5
  have pos : ∀ c : ℝ, Summable (fun q => x q ^ (-c)) → 0 < ∑' q, x q ^ (-c) := fun c hc =>
    hc.tsum_pos (fun q => Real.rpow_nonneg (hx q).le _) i0 (Real.rpow_pos_of_pos hX _)
  have hSd := pos _ a2
  have hS1d := pos _ b2
  refine ⟨a2, hSd, b2, ?_⟩
  set S := ∑' q, x q ^ (-b)
  set Sd := ∑' q, x q ^ (-(b + δ))
  set S1 := ∑' q, x q ^ (-(b + 1))
  set S1d := ∑' q, x q ^ (-(b + 1 + δ))
  set m0 := (∑' q, x q ^ (-b) * (-Real.log (x q))) / S
  set m1 := (∑' q, x q ^ (-(b + 1)) * (-Real.log (x q))) / S1
  set μ := S1 / S
  set μd := S1d / Sd
  have hXle : ∀ q, X ≤ x q := hmin
  have hμ : μ ≤ X⁻¹ := mu_le_inv hX hXle a1 b1 a4
  have hμd : μd ≤ X⁻¹ := by
    have e : ∀ q, x q ^ (-(b + 1 + δ)) = x q ^ (-((b + δ) + 1)) := fun q => by ring_nf
    have := mu_le_inv hX hXle a2 (by simp_rw [← e]; exact b2) hSd
    simp_rw [← e] at this; exact this
  have hμ0 : 0 ≤ μ := div_nonneg (tsum_nonneg fun q => Real.rpow_nonneg (hx q).le _) a4.le
  -- `μd = μ e^z`
  set z := Real.log (S1d / S1) - Real.log (Sd / S) with hz
  have hμz : μd = μ * Real.exp z := by
    rw [hz, Real.exp_sub, Real.exp_log (div_pos hS1d b4), Real.exp_log (div_pos hSd a4)]
    simp only [μd, μ]; field_simp
  have hmd : |m1 - m0| ≤ 2 * K := by
    have e : m1 - m0 = (m1 + Real.log (x i0)) - (m0 + Real.log (x i0)) := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have hzb : |z| ≤ 2 * K * (1 + D) * |δ| := by
    have e : z = (Real.log (S1d / S1) - δ * m1) - (Real.log (Sd / S) - δ * m0) + δ * (m1 - m0) := by ring
    rw [e]
    have h1 := abs_add_le ((Real.log (S1d / S1) - δ * m1) - (Real.log (Sd / S) - δ * m0)) (δ * (m1 - m0))
    have h2 := abs_sub (Real.log (S1d / S1) - δ * m1) (Real.log (Sd / S) - δ * m0)
    have h3 : |δ * (m1 - m0)| ≤ |δ| * (2 * K) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmd (abs_nonneg _)
    have h4 : δ ^ 2 ≤ D * |δ| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hδD (abs_nonneg _)
    nlinarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hδD
  have hc0 : 0 ≤ 2 * K * (1 + D) := mul_nonneg (mul_nonneg (by norm_num) hK0) (by linarith)
  have hzD : |z| ≤ 2 * K * (1 + D) * D := hzb.trans (mul_le_mul_of_nonneg_left hδD hc0)
  have hdiff : |μd - μ| ≤ X⁻¹ * (2 * K * (1 + D) * Real.exp (2 * K * (1 + D) * D)) * |δ| := by
    rw [hμz, show μ * Real.exp z - μ = μ * (Real.exp z - 1) by ring, abs_mul, abs_of_nonneg hμ0]
    have h1 := abs_exp_sub_one_le' z
    have h2 : |z| * Real.exp |z| ≤ 2 * K * (1 + D) * |δ| * Real.exp (2 * K * (1 + D) * D) :=
      mul_le_mul hzb (Real.exp_le_exp.2 hzD) (Real.exp_pos _).le (mul_nonneg hc0 (abs_nonneg _))
    calc μ * |Real.exp z - 1| ≤ X⁻¹ * (2 * K * (1 + D) * |δ| * Real.exp (2 * K * (1 + D) * D)) :=
          mul_le_mul hμ (h1.trans h2) (abs_nonneg _) (inv_pos.2 hX).le
      _ = _ := by ring
  have e : (b + δ) * μd - b * μ = δ * μd + b * (μd - μ) := by ring
  rw [e]
  have hμd0 : 0 ≤ μd := div_nonneg (tsum_nonneg fun q => Real.rpow_nonneg (hx q).le _) hSd.le
  have t1 : |δ * μd| ≤ |δ| * X⁻¹ := by
    rw [abs_mul, abs_of_nonneg hμd0]; exact mul_le_mul_of_nonneg_left hμd (abs_nonneg _)
  have t2 : |b * (μd - μ)| ≤ b * (X⁻¹ * (2 * K * (1 + D) * Real.exp (2 * K * (1 + D) * D)) * |δ|) := by
    rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_left hdiff hb
  have : (1 + b * (2 * K * (1 + D) * Real.exp (2 * K * (1 + D) * D))) * |δ| / X =
      |δ| * X⁻¹ + b * (X⁻¹ * (2 * K * (1 + D) * Real.exp (2 * K * (1 + D) * D)) * |δ|) := by
    field_simp
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- **Lower bound for the mean `μ₁`**: under the weighted log-moment bound `K` with `s ≤ b`,
`∑x^{-b} ≤ K x_{i₀}^{-b}` and `μ₁(b) ≥ 1/(K x_{i₀})`. -/
theorem mu_lower {x : ι → ℝ} (hx : ∀ q, 0 < x q) {i0 : ι} (hmin : ∀ q, x i0 ≤ x q)
    {b s K : ℝ} (hsb : s ≤ b)
    (hF : Summable fun q => Real.exp (-(s * Real.log (x q / x i0))) * (1 + Real.log (x q / x i0) ^ 2))
    (hK : ∑' q, Real.exp (-(s * Real.log (x q / x i0))) * (1 + Real.log (x q / x i0) ^ 2) ≤ K)
    (hs1 : Summable fun q => x q ^ (-(b + 1))) (hSpos : 0 < ∑' q, x q ^ (-b)) :
    0 < K ∧ ∑' q, x q ^ (-b) ≤ K * x i0 ^ (-b) ∧
      (K * x i0)⁻¹ ≤ (∑' q, x q ^ (-(b + 1))) / (∑' q, x q ^ (-b)) := by
  set X := x i0
  have hX : 0 < X := hx i0
  have hpt : ∀ q, x q ^ (-b) ≤
      X ^ (-b) * (Real.exp (-(s * Real.log (x q / X))) * (1 + Real.log (x q / X) ^ 2)) := by
    intro q
    have hr : 1 ≤ x q / X := by rw [le_div_iff₀ hX]; simpa using hmin q
    have e1 : x q ^ (-b) = X ^ (-b) * (x q / X) ^ (-b) := by
      conv_lhs => rw [show x q = X * (x q / X) by field_simp]
      rw [Real.mul_rpow hX.le (div_nonneg (hx q).le hX.le)]
    have e2 : (x q / X) ^ (-s) = Real.exp (-(s * Real.log (x q / X))) := by
      rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX.le _)
    calc (x q / X) ^ (-b) ≤ (x q / X) ^ (-s) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      _ = Real.exp (-(s * Real.log (x q / X))) * 1 := by rw [e2, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.log (x q / X))]) (Real.exp_pos _).le
  have hsb' : Summable fun q => x q ^ (-b) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hSpos; exact lt_irrefl _ hSpos
  have hSle : ∑' q, x q ^ (-b) ≤ K * X ^ (-b) := by
    have := hsb'.tsum_le_tsum hpt (hF.mul_left _)
    rw [tsum_mul_left] at this
    have h2 := mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hX.le (-b))
    linarith
  have hXb : 0 < X ^ (-b) := Real.rpow_pos_of_pos hX _
  have hK0 : 0 < K := by
    by_contra h
    have : K * X ^ (-b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hXb.le
    linarith
  refine ⟨hK0, hSle, ?_⟩
  have h1 : X ^ (-(b + 1)) ≤ ∑' q, x q ^ (-(b + 1)) :=
    hs1.le_tsum i0 (fun q _ => Real.rpow_nonneg (hx q).le _)
  rw [le_div_iff₀ hSpos]
  calc (K * X)⁻¹ * ∑' q, x q ^ (-b) ≤ (K * X)⁻¹ * (K * X ^ (-b)) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ = X ^ (-(b + 1)) := by
        rw [neg_add, Real.rpow_add hX, Real.rpow_neg_one]; field_simp
    _ ≤ _ := h1

end MLEJets.Bridge.Cumulant
