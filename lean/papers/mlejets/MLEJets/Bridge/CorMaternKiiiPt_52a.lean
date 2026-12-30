import MLEJets.Bridge.CorMaternKiiiRed_51z
import MLEJets.Bridge.CorMaternKiiiShift_52a

/-!
# `ass:K`(iii) for the Matérn `(τ, a, β)` jet: the pointwise linearisation

`ex:globalmatern` (iii) with the range free. With `x_q = a₀ + |ω + 2πq/h|²`, `X = x_0` and the centred
displacement `δ = (v_τ - τ₀, δ_a, δ_β)`, the log spectral ratio `ℓ = log(f_{ϑ,h}/f_{ϑ₀,h})` satisfies on `C_h`

`|ℓ - (δ_τ s_τ + δ_a s_a + δ_β s_β)| ≤ K₁δ_β² + K₂(δ_a/X)²`

(`matKiii_pointwise`), with constants uniform in `h ∈ (0,1]`, `ω ∈ C_h` and `ϑ` in the box; it splits as
`ℓ = (τ-τ₀) + log(S_{a₀,β}/S_{a₀,β₀}) + log(S_{a,β}/S_{a₀,β})` (cumulant bound in `β` at `a₀`,
`range_shift_series` in `a` at `β`, and `smooth_shift_mu` for the mixed term `δ_a(βμ₁(β) - β₀μ₁(β₀))`).
Also `X^{-2} ≤ (K/β₀)² s_a²` (`matKiii_sa_lower`, from `mu_lower`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b MLEJets.Bridge MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.Cumulant

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

/-- `(a + r)/(a₀ + r) ∈ [min(a_l/a₀, 1), max(a_u/a₀, 1)]` for `a ∈ (a_l, a_u)`, `r ≥ 0`. -/
lemma shift_ratio_bounds {a₀ a al au r : ℝ} (ha : 0 < a₀) (hal : 0 < al) (h1 : al < a) (h2 : a < au)
    (hr : 0 ≤ r) :
    min (al / a₀) 1 ≤ 1 + (a - a₀) / (a₀ + r) ∧ 1 + (a - a₀) / (a₀ + r) ≤ max (au / a₀) 1 := by
  have hx : 0 < a₀ + r := by linarith
  have e : 1 + (a - a₀) / (a₀ + r) = (a + r) / (a₀ + r) := by field_simp; ring
  rw [e]
  rcases le_total a a₀ with h | h
  · refine ⟨(min_le_left _ _).trans ?_, (?_ : (a + r) / (a₀ + r) ≤ 1).trans (le_max_right _ _)⟩
    · rw [div_le_div_iff₀ ha hx]; nlinarith
    · rw [div_le_one hx]; linarith
  · refine ⟨(min_le_right _ _).trans ?_, ?_⟩
    · rw [le_div_iff₀ hx]; linarith
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_div_iff₀ hx ha]; nlinarith

lemma sSymb_one_eq {a₀ β₀ h : ℝ} (ω : Fin d → ℝ) :
    sSymb a₀ β₀ h ω 1 = -β₀ * ((∑' q, (a₀ + rhoH h ω q) ^ (-(β₀ + 1))) / ∑' q, (a₀ + rhoH h ω q) ^ (-β₀)) := by
  simp only [sSymb, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [tsum_mul_left, mul_div_assoc]
  congr 3; ext q; congr 1; ring

lemma sSymb_two_eq {a₀ β₀ h : ℝ} (ω : Fin d → ℝ) :
    sSymb a₀ β₀ h ω 2 = (∑' q, (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q))) /
      (∑' q, (a₀ + rhoH h ω q) ^ (-β₀)) + 2 * Real.log (1 / h) := by
  simp [sSymb]

/-- **`X^{-2} ≤ (K/β₀)² s_a²`** on `C_h` (`X = a₀ + |ω|²`), under the weighted log-moment bound `K` (`s ≤ β₀`). -/
theorem matKiii_sa_lower (hd : 4 ≤ d) {τ₀ a₀ β₀ s K : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) (hsβ : s ≤ β₀)
    {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hmin : ∀ q, rhoH h ω 0 ≤ rhoH h ω q)
    (hF : Summable (fun q : Fin d → ℤ => Real.exp (-(s * Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)))) *
        (1 + Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)) ^ 2)))
    (hK : ∑' q : Fin d → ℤ, Real.exp (-(s * Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)))) *
        (1 + Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)) ^ 2) ≤ K) :
    ((a₀ + rhoH h ω 0) ^ 2)⁻¹ ≤ (K / β₀) ^ 2 * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h 1 ω ^ 2 := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < β₀ := by linarith
  set x : (Fin d → ℤ) → ℝ := fun q => a₀ + rhoH h ω q
  have hx : ∀ q, 0 < x q := fun q => by have := rhoH_nonneg h ω q; simp only [x]; linarith
  have hmin' : ∀ q, x 0 ≤ x q := fun q => by simp only [x]; linarith [hmin q]
  have hβ1 : (d : ℝ) < 2 * (β₀ + 1) := by linarith
  have hs1 : Summable fun q => x q ^ (-(β₀ + 1)) := summable_rpow_rhoH ha hβ1 hh ω
  have hS := tsum_rpow_rhoH_pos ha hβ hh ω
  obtain ⟨hK0, -, hμ⟩ := mu_lower hx hmin' hsβ hF hK hs1 hS
  rw [centSym_matL hd ha hβ hh, sSymb_one_eq]
  set μ := (∑' q, x q ^ (-(β₀ + 1))) / ∑' q, x q ^ (-β₀)
  have hX := hx 0
  have hμ0 : 0 < (K * x 0)⁻¹ := by positivity
  have h2 : ((K * x 0)⁻¹) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hμ0.le hμ 2
  have e : ((a₀ + rhoH h ω 0) ^ 2)⁻¹ = (K / β₀) ^ 2 * (β₀ ^ 2 * ((K * x 0)⁻¹) ^ 2) := by
    simp only [x]; field_simp
  rw [e, show (-β₀ * μ) ^ 2 = β₀ ^ 2 * μ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

set_option maxHeartbeats 1600000 in
/-- **Pointwise linearisation of the log spectral ratio of the `(τ, a, β)` jet** (`ex:globalmatern` (iii)).
For `0 ≤ s`, a weighted log-moment bound `K` (exponent `s`) at `ω`, `|δ_β| ≤ β₀ - s`, `a ∈ (a_l, a_u)`:
`f_{ϑ,h}/f_{ϑ₀,h} = e^ℓ` with `|ℓ - (δ_τ s_τ + δ_a s_a + δ_β s_β)| ≤ K₁δ_β² + K₂(δ_a/X)²` and
`|ℓ - (τ - τ₀)| ≤ |δ_β|(|log X| + K) + δ_β²K + M_a`, `X = a₀ + |ω|²`. -/
theorem matKiii_pointwise (hd : 4 ≤ d) {τ₀ a₀ β₀ s K al au : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (hs : 0 ≤ s) (hal : 0 < al) (halu : al < au) (hK0 : 0 ≤ K) :
    ∃ K1 K2 Ma : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ Ma ∧ ∀ h : ℝ, 0 < h → ∀ ω : Fin d → ℝ,
      (∀ q, rhoH h ω 0 ≤ rhoH h ω q) →
      Summable (fun q : Fin d → ℤ => Real.exp (-(s * Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)))) *
        (1 + Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)) ^ 2)) →
      ∑' q : Fin d → ℤ, Real.exp (-(s * Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)))) *
        (1 + Real.log ((a₀ + rhoH h ω q) / (a₀ + rhoH h ω 0)) ^ 2) ≤ K →
      ∀ v : P3Vec (1 + 2), |v 2 - β₀| ≤ β₀ - s → al < v 1 → v 1 < au →
      ∃ ℓ : ℝ, foldSum h (fun ξ => Real.exp (matL (d := d) (cent β₀ h v) ξ)) ω /
          foldSum h (fun ξ => Real.exp (matL (d := d) (matX0 τ₀ a₀ β₀) ξ)) ω = Real.exp ℓ ∧
        |ℓ - ((v 0 - τ₀) * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h 0 ω +
          (v 1 - a₀) * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h 1 ω +
          (v 2 - β₀) * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h 2 ω)| ≤
            K1 * (v 2 - β₀) ^ 2 + K2 * ((v 1 - a₀) / (a₀ + rhoH h ω 0)) ^ 2 ∧
        |ℓ - ((cent β₀ h v).1 - τ₀)| ≤
          |v 2 - β₀| * (|Real.log (a₀ + rhoH h ω 0)| + K) + (v 2 - β₀) ^ 2 * K + Ma := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < β₀ := by linarith
  set κ := min (al / a₀) 1
  set U := max (au / a₀) 1
  set D := (au + a₀) / a₀
  have hκ : 0 < κ := lt_min (by positivity) one_pos
  have hD0 : 0 ≤ D := div_nonneg (by linarith) ha.le
  obtain ⟨Ca, hCa0, hCa⟩ := range_shift_series (ι := Fin d → ℤ) hκ (min_le_right _ _) (le_max_right (au / a₀) 1)
    (by linarith : (0 : ℝ) ≤ 2 * β₀) hD0
  set Cc := 1 + β₀ * (2 * K * (1 + β₀) * Real.exp (2 * K * (1 + β₀) * β₀))
  have hCc : 0 ≤ Cc := add_nonneg zero_le_one (mul_nonneg hβ0.le (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_two hK0) (by linarith)) (Real.exp_pos _).le))
  refine ⟨K + Cc / 2, Ca + Cc / 2, 2 * β₀ * D + Ca * D ^ 2, by linarith, by linarith,
    add_nonneg (mul_nonneg (by linarith) hD0) (mul_nonneg hCa0 (sq_nonneg _)), ?_⟩
  intro h hh ω hmin hF hK v hδ ha1 ha2
  set x : (Fin d → ℤ) → ℝ := fun q => a₀ + rhoH h ω q with hxdef
  have hx : ∀ q, 0 < x q := fun q => by have := rhoH_nonneg h ω q; simp only [x]; linarith
  have hmin' : ∀ q, x 0 ≤ x q := fun q => by simp only [x]; linarith [hmin q]
  set X := x 0 with hXdef
  have hX : 0 < X := hx 0
  have hXa : a₀ ≤ X := by have := rhoH_nonneg h ω 0; simp only [X, x]; linarith
  set δb := v 2 - β₀ with hδbdef
  set δa := v 1 - a₀ with hδadef
  have hδbβ : |δb| ≤ β₀ := hδ.trans (by linarith)
  -- the cumulant bound in `β` at `a₀`
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := rpow_cumulant_bound hx hmin' hs hδ hF hK
  -- the smoothness shift of `μ₁`
  obtain ⟨d1, d2, d3, d4⟩ := smooth_shift_mu hx hmin' hs hδ hδbβ hβ0.le hF hK
  have hbeq : β₀ + δb = v 2 := by rw [hδbdef]; ring
  have hbeq1 : β₀ + 1 + δb = v 2 + 1 := by rw [hδbdef]; ring
  rw [hbeq] at c2 c6 d1 d2
  rw [hbeq1] at d3
  rw [hbeq1, hbeq] at d4
  -- the range shift at `β = v 2`
  have hβv0 : 0 ≤ v 2 := by have := (abs_le.1 hδ).1; linarith
  have hβvB : v 2 ≤ 2 * β₀ := by have := (abs_le.1 hδ).2; linarith
  have hδaD : |δa| ≤ D * X := by
    have h1 : |δa| ≤ au + a₀ := by rw [abs_le]; constructor <;> linarith
    calc |δa| ≤ au + a₀ := h1
      _ = D * a₀ := by simp only [D]; field_simp
      _ ≤ D * X := mul_le_mul_of_nonneg_left hXa (by positivity)
  have hratio := fun q => shift_ratio_bounds (r := rhoH h ω q) ha hal ha1 ha2 (rhoH_nonneg h ω q)
  obtain ⟨e1, e2, e3, e4⟩ := hCa x X δa (v 2) hX hmin' (fun q => (hratio q).1) (fun q => (hratio q).2)
    hδaD hβv0 hβvB d1 d2
  -- the spectral ratio
  set S00 := ∑' q, x q ^ (-β₀)
  set S0b := ∑' q, x q ^ (-v 2)
  set Sab := ∑' q, (x q + δa) ^ (-v 2)
  have hSab : Sab = ∑' q, (v 1 + rhoH h ω q) ^ (-v 2) := by
    refine tsum_congr fun q => ?_; simp only [x, δa]; ring_nf
  set τc := (cent β₀ h v).1
  have hτc : τc = v 0 + 2 * δb * Real.log (1 / h) := rfl
  set m := (∑' q, x q ^ (-β₀) * (-Real.log (x q))) / S00
  set μ0 := (∑' q, x q ^ (-(β₀ + 1))) / S00
  set μb := (∑' q, x q ^ (-(v 2 + 1))) / S0b
  refine ⟨(τc - τ₀) + Real.log (S0b / S00) + Real.log (Sab / S0b), ?_, ?_, ?_⟩
  · rw [foldRatio_matL (x := cent β₀ h v) (x₀ := matX0 τ₀ a₀ β₀) (lt_trans hal ha1) ha h ω]
    show Real.exp (τc - τ₀) * ((∑' q, (v 1 + rhoH h ω q) ^ (-v 2)) / S00) = _
    rw [← hSab, Real.exp_add, Real.exp_add, Real.exp_log (div_pos d2 c4), Real.exp_log (div_pos e3 d2)]
    field_simp
  · rw [centSym_matL hd ha hβ hh, centSym_matL hd ha hβ hh, centSym_matL hd ha hβ hh, sSymb_one_eq, sSymb_two_eq]
    have h0 : sSymb a₀ β₀ h ω 0 = 1 := by simp [sSymb]
    rw [h0]
    show |τc - τ₀ + Real.log (S0b / S00) + Real.log (Sab / S0b) -
      ((v 0 - τ₀) * 1 + δa * (-β₀ * μ0) + δb * (m + 2 * Real.log (1 / h)))| ≤ _
    have ee : τc - τ₀ + Real.log (S0b / S00) + Real.log (Sab / S0b) -
        ((v 0 - τ₀) * 1 + δa * (-β₀ * μ0) + δb * (m + 2 * Real.log (1 / h))) =
        (Real.log (S0b / S00) - δb * m) + (Real.log (Sab / S0b) + v 2 * δa * μb) -
          δa * (v 2 * μb - β₀ * μ0) := by rw [hτc]; ring
    rw [ee]
    have t3 : |δa * (v 2 * μb - β₀ * μ0)| ≤ Cc / 2 * δb ^ 2 + Cc / 2 * (δa / X) ^ 2 := by
      rw [abs_mul]
      have hb : |v 2 * μb - β₀ * μ0| ≤ Cc * |δb| / X := d4
      have hb' : |δa| * |v 2 * μb - β₀ * μ0| ≤ Cc * (|δb| * (|δa| / X)) := by
        calc |δa| * |v 2 * μb - β₀ * μ0| ≤ |δa| * (Cc * |δb| / X) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          _ = _ := by field_simp
      have hsq : |δb| * (|δa| / X) ≤ δb ^ 2 / 2 + (δa / X) ^ 2 / 2 := by
        have : (|δa| / X) ^ 2 = (δa / X) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        nlinarith [sq_nonneg (|δb| - |δa| / X), sq_abs δb]
      nlinarith
    have t1 := c6
    have t2 := e4
    have := abs_sub ((Real.log (S0b / S00) - δb * m) + (Real.log (Sab / S0b) + v 2 * δa * μb))
      (δa * (v 2 * μb - β₀ * μ0))
    have := abs_add_le (Real.log (S0b / S00) - δb * m) (Real.log (Sab / S0b) + v 2 * δa * μb)
    linarith
  · rw [add_assoc, add_sub_cancel_left]
    have hm : |m| ≤ |Real.log (a₀ + rhoH h ω 0)| + K := by
      have := abs_sub_abs_le_abs_sub m (-Real.log (x 0))
      rw [sub_neg_eq_add, abs_neg] at this; simp only [x] at this c5 ⊢; linarith
    have h1 : |Real.log (S0b / S00)| ≤ |δb * m| + δb ^ 2 * K := by
      have := abs_sub_abs_le_abs_sub (Real.log (S0b / S00)) (δb * m); linarith
    rw [abs_mul] at h1
    have h2 : |δb| * |m| ≤ |δb| * (|Real.log (a₀ + rhoH h ω 0)| + K) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    have hμb0 : 0 ≤ μb := div_nonneg (tsum_nonneg fun q => Real.rpow_nonneg (hx q).le _) d2.le
    have hμbX : μb ≤ X⁻¹ := mu_le_inv hX hmin' d1 d3 d2
    have ht : |δa / X| ≤ D := by rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; exact hδaD
    have h3 : |v 2 * δa * μb| ≤ 2 * β₀ * D := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβv0, abs_of_nonneg hμb0]
      have : |δa| * μb ≤ D := by
        calc |δa| * μb ≤ |δa| * X⁻¹ := mul_le_mul_of_nonneg_left hμbX (abs_nonneg _)
          _ = |δa / X| := by rw [abs_div, abs_of_pos hX, div_eq_mul_inv]
          _ ≤ D := ht
      calc v 2 * |δa| * μb = v 2 * (|δa| * μb) := by ring
        _ ≤ 2 * β₀ * D := mul_le_mul hβvB this (by positivity) (by linarith)
    have h4 : Ca * (δa / X) ^ 2 ≤ Ca * D ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hCa0
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h5 : |Real.log (Sab / S0b)| ≤ 2 * β₀ * D + Ca * D ^ 2 := by
      have := abs_sub_abs_le_abs_sub (Real.log (Sab / S0b)) (-(v 2 * δa * μb))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    have := abs_add_le (Real.log (S0b / S00)) (Real.log (Sab / S0b))
    linarith

end MLEJets.Bridge.MaternD4U
