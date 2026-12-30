import Mathlib
/-!
# A second-order cumulant bound for exponentially weighted series

General (paper-independent) input for `ass:K`(iii) of the Matérn family (`supp/part3.tex`, `ex:globalmatern`):
for weights `p_q ∝ e^{-bY_q}` with `Y ≥ 0`, `Y_{i₀} = 0`, the cumulant generating function
`log E_p e^{-δY}` is `-δE_pY + O(δ²)` with an explicit constant:

* `exp_sub_one_sub_le`: `e^t - 1 - t ≤ t²e^{|t|}`;
* `cumulant_exp_bound`: `0 ≤ log(A_{b+δ}/A_b) + δM ≤ δ²K`, `0 ≤ M ≤ K`, `1 ≤ A_b`, where
  `A_c = ∑e^{-cY}`, `M = ∑e^{-bY}Y / A_b` and `K = ∑e^{-sY}(1+Y²)`, for `|δ| ≤ b - s`, `s ≥ 0`;
* `rpow_cumulant_bound`: the same for `x_q = x_{i₀}e^{Y_q}` (`x_{i₀}` minimal), in the form used for
  `S_b = ∑x^{-b}`: `|log(S_{b+δ}/S_b) - δm| ≤ δ²K`, `|m + log x_{i₀}| ≤ K`, `m = ∑x^{-b}(-log x)/S_b`.

No `sorry`, no `axiom`.
-/

noncomputable section

open Real

namespace MLEJets.Bridge.Cumulant

/-- `e^t(1-t) ≤ 1`. -/
lemma exp_mul_one_sub_le (t : ℝ) : Real.exp t * (1 - t) ≤ 1 := by
  have h1 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos t]

/-- `e^t - 1 - t ≤ t²e^{|t|}`. -/
lemma exp_sub_one_sub_le (t : ℝ) : Real.exp t - 1 - t ≤ t ^ 2 * Real.exp |t| := by
  have h0 := exp_mul_one_sub_le t
  have h1 : Real.exp t - 1 - t ≤ t * (Real.exp t - 1) := by nlinarith
  refine h1.trans ?_
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have : Real.exp t - 1 ≤ t * Real.exp t := by nlinarith
    nlinarith
  · have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h3 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    have h4 : t * (Real.exp t - 1) ≤ t ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]

variable {ι : Type*}

/-- **Cumulant bound.** With `A_c = ∑e^{-cY}`, `M = ∑e^{-bY}Y/A_b`, `K = ∑e^{-sY}(1+Y²)`, `Y ≥ 0`, `Y_{i₀} = 0`,
`0 ≤ s`, `|δ| ≤ b - s`: the three series converge, `1 ≤ A_b`, `0 ≤ M ≤ K`, and
`0 ≤ log(A_{b+δ}/A_b) + δM ≤ δ²K`. -/
theorem cumulant_exp_bound {Y : ι → ℝ} (hY : ∀ q, 0 ≤ Y q) {i0 : ι} (hY0 : Y i0 = 0)
    {b s δ : ℝ} (hs : 0 ≤ s) (hδ : |δ| ≤ b - s)
    (hF : Summable fun q => Real.exp (-(s * Y q)) * (1 + Y q ^ 2)) :
    Summable (fun q => Real.exp (-(b * Y q))) ∧ Summable (fun q => Real.exp (-(b * Y q)) * Y q) ∧
    Summable (fun q => Real.exp (-((b + δ) * Y q))) ∧
    1 ≤ ∑' q, Real.exp (-(b * Y q)) ∧
    0 ≤ (∑' q, Real.exp (-(b * Y q)) * Y q) / ∑' q, Real.exp (-(b * Y q)) ∧
    (∑' q, Real.exp (-(b * Y q)) * Y q) / ∑' q, Real.exp (-(b * Y q)) ≤
      ∑' q, Real.exp (-(s * Y q)) * (1 + Y q ^ 2) ∧
    0 ≤ Real.log ((∑' q, Real.exp (-((b + δ) * Y q))) / ∑' q, Real.exp (-(b * Y q))) +
      δ * ((∑' q, Real.exp (-(b * Y q)) * Y q) / ∑' q, Real.exp (-(b * Y q))) ∧
    Real.log ((∑' q, Real.exp (-((b + δ) * Y q))) / ∑' q, Real.exp (-(b * Y q))) +
      δ * ((∑' q, Real.exp (-(b * Y q)) * Y q) / ∑' q, Real.exp (-(b * Y q))) ≤
      δ ^ 2 * ∑' q, Real.exp (-(s * Y q)) * (1 + Y q ^ 2) := by
  set F := fun q => Real.exp (-(s * Y q)) * (1 + Y q ^ 2) with hFdef
  have hbs : s ≤ b := by linarith [abs_nonneg δ]
  have hes : ∀ q (c : ℝ), s ≤ c → Real.exp (-(c * Y q)) ≤ Real.exp (-(s * Y q)) := fun q c hc =>
    Real.exp_le_exp.2 (by nlinarith [hY q])
  have hF1 : ∀ q, Real.exp (-(s * Y q)) ≤ F q := fun q => by
    simp only [F]; nlinarith [Real.exp_pos (-(s * Y q)), sq_nonneg (Y q)]
  have hY1 : ∀ q, Y q ≤ 1 + Y q ^ 2 := fun q => by nlinarith [sq_nonneg (Y q - 1)]
  -- summabilities
  have sb : Summable (fun q => Real.exp (-(b * Y q))) :=
    hF.of_nonneg_of_le (fun q => (Real.exp_pos _).le) fun q => (hes q b hbs).trans (hF1 q)
  have sbY : Summable (fun q => Real.exp (-(b * Y q)) * Y q) :=
    hF.of_nonneg_of_le (fun q => mul_nonneg (Real.exp_pos _).le (hY q)) fun q =>
      mul_le_mul (hes q b hbs) (hY1 q) (hY q) (Real.exp_pos _).le
  have hbδ : s ≤ b + δ := by linarith [neg_abs_le δ]
  have sbd : Summable (fun q => Real.exp (-((b + δ) * Y q))) :=
    hF.of_nonneg_of_le (fun q => (Real.exp_pos _).le) fun q => (hes q _ hbδ).trans (hF1 q)
  set A := ∑' q, Real.exp (-(b * Y q)) with hA
  set B := ∑' q, Real.exp (-(b * Y q)) * Y q with hB
  set Ad := ∑' q, Real.exp (-((b + δ) * Y q)) with hAd
  set K := ∑' q, F q with hK
  have hA1 : 1 ≤ A := by
    have := sb.le_tsum i0 fun q _ => (Real.exp_pos _).le
    rwa [hY0, mul_zero, neg_zero, Real.exp_zero] at this
  have hA0 : 0 < A := by linarith
  have hAd1 : 1 ≤ Ad := by
    have := sbd.le_tsum i0 fun q _ => (Real.exp_pos _).le
    rwa [hY0, mul_zero, neg_zero, Real.exp_zero] at this
  have hB0 : 0 ≤ B := tsum_nonneg fun q => mul_nonneg (Real.exp_pos _).le (hY q)
  have hBK : B ≤ K := sbY.tsum_le_tsum (fun q =>
    mul_le_mul (hes q b hbs) (hY1 q) (hY q) (Real.exp_pos _).le) hF
  have hK0 : 0 ≤ K := tsum_nonneg fun q => mul_nonneg (Real.exp_pos _).le (by positivity)
  set M := B / A with hM
  have hM0 : 0 ≤ M := div_nonneg hB0 hA0.le
  have hMK : M ≤ K := by
    rw [hM, div_le_iff₀ hA0]; nlinarith
  have hAM : A * M = B := by rw [hM]; field_simp
  refine ⟨sb, sbY, sbd, hA1, hM0, hMK, ?_, ?_⟩
  · -- lower bound: `e^{-δY} ≥ e^{-δM}(1 - δ(Y - M))`
    have hpt : ∀ q, Real.exp (-(δ * M)) * (Real.exp (-(b * Y q)) - δ * (Real.exp (-(b * Y q)) * Y q) +
        δ * M * Real.exp (-(b * Y q))) ≤ Real.exp (-((b + δ) * Y q)) := fun q => by
      have h1 : -(δ * (Y q - M)) + 1 ≤ Real.exp (-(δ * (Y q - M))) := Real.add_one_le_exp _
      have h2 : Real.exp (-(δ * M)) * Real.exp (-(δ * (Y q - M))) = Real.exp (-(δ * Y q)) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-(b * Y q)) * Real.exp (-(δ * Y q)) = Real.exp (-((b + δ) * Y q)) := by
        rw [← Real.exp_add]; ring_nf
      have he := Real.exp_pos (-(δ * M))
      have hb := Real.exp_pos (-(b * Y q))
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg he.le hb.le)
      nlinarith
    have hs1 : Summable fun q => Real.exp (-(δ * M)) * (Real.exp (-(b * Y q)) -
        δ * (Real.exp (-(b * Y q)) * Y q) + δ * M * Real.exp (-(b * Y q))) :=
      ((sb.sub (sbY.mul_left δ)).add (sb.mul_left (δ * M))).mul_left _
    have hsum := hs1.tsum_le_tsum hpt sbd
    rw [tsum_mul_left, Summable.tsum_add (sb.sub (sbY.mul_left δ)) (sb.mul_left (δ * M)),
      Summable.tsum_sub sb (sbY.mul_left δ), tsum_mul_left, tsum_mul_left, ← hA, ← hB, ← hAd] at hsum
    have e : A - δ * B + δ * M * A = A := by rw [← hAM]; ring
    rw [e] at hsum
    have hq : Real.exp (-(δ * M)) ≤ Ad / A := by rw [le_div_iff₀ hA0]; linarith
    have := Real.log_le_log (Real.exp_pos _) hq
    rw [Real.log_exp] at this
    linarith
  · -- upper bound: `log x ≤ x - 1` and `e^{-δY} - 1 + δY ≤ δ²Y²e^{|δ|Y}`
    have hpt : ∀ q, Real.exp (-((b + δ) * Y q)) - Real.exp (-(b * Y q)) + δ * (Real.exp (-(b * Y q)) * Y q) ≤
        δ ^ 2 * F q := fun q => by
      have h1 := exp_sub_one_sub_le (-(δ * Y q))
      have h3 : Real.exp (-(b * Y q)) * Real.exp (-(δ * Y q)) = Real.exp (-((b + δ) * Y q)) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : Real.exp (-(b * Y q)) * Real.exp |-(δ * Y q)| ≤ Real.exp (-(s * Y q)) := by
        rw [← Real.exp_add, abs_neg, abs_mul, abs_of_nonneg (hY q)]
        exact Real.exp_le_exp.2 (by nlinarith [hY q])
      have hb := Real.exp_pos (-(b * Y q))
      have h5 := mul_le_mul_of_nonneg_left h1 hb.le
      have h6 : Real.exp (-(b * Y q)) * ((-(δ * Y q)) ^ 2 * Real.exp |-(δ * Y q)|) ≤
          δ ^ 2 * (Y q ^ 2 * Real.exp (-(s * Y q))) := by
        have : 0 ≤ δ ^ 2 * Y q ^ 2 := by positivity
        nlinarith
      have h7 : δ ^ 2 * (Y q ^ 2 * Real.exp (-(s * Y q))) ≤ δ ^ 2 * F q := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
        simp only [F]; nlinarith [Real.exp_pos (-(s * Y q))]
      nlinarith
    have hs1 : Summable fun q => Real.exp (-((b + δ) * Y q)) - Real.exp (-(b * Y q)) +
        δ * (Real.exp (-(b * Y q)) * Y q) := (sbd.sub sb).add (sbY.mul_left δ)
    have hsum := hs1.tsum_le_tsum hpt (hF.mul_left _)
    rw [Summable.tsum_add (sbd.sub sb) (sbY.mul_left δ), Summable.tsum_sub sbd sb, tsum_mul_left,
      tsum_mul_left, ← hA, ← hB, ← hAd] at hsum
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < Ad) hA0)
    have h2 : Ad / A - 1 + δ * M ≤ δ ^ 2 * K := by
      have e : Ad / A - 1 + δ * M = (Ad - A + δ * B) / A := by rw [hM]; field_simp
      rw [e, div_le_iff₀ hA0]
      have : 0 ≤ δ ^ 2 * K := mul_nonneg (sq_nonneg δ) hK0
      nlinarith
    linarith

/-- **Cumulant bound for power series.** For `x > 0` with minimum at `i₀`, `Y_q = log(x_q/x_{i₀})`,
`S_c = ∑x^{-c}`, `m = ∑x^{-b}(-log x)/S_b`, `0 ≤ s`, `|δ| ≤ b - s`, and `∑e^{-sY}(1+Y²) ≤ K` (summable):
`S_b > 0`, `|log(S_{b+δ}/S_b) - δm| ≤ δ²K` and `|m + log x_{i₀}| ≤ K`; the series of `x^{-b}`, `x^{-(b+δ)}`
and `x^{-b}log x` converge. -/
theorem rpow_cumulant_bound {x : ι → ℝ} (hx : ∀ q, 0 < x q) {i0 : ι} (hmin : ∀ q, x i0 ≤ x q)
    {b s δ K : ℝ} (hs : 0 ≤ s) (hδ : |δ| ≤ b - s)
    (hF : Summable fun q => Real.exp (-(s * Real.log (x q / x i0))) * (1 + Real.log (x q / x i0) ^ 2))
    (hK : ∑' q, Real.exp (-(s * Real.log (x q / x i0))) * (1 + Real.log (x q / x i0) ^ 2) ≤ K) :
    Summable (fun q => x q ^ (-b)) ∧ Summable (fun q => x q ^ (-(b + δ))) ∧
    Summable (fun q => x q ^ (-b) * (-Real.log (x q))) ∧
    0 < ∑' q, x q ^ (-b) ∧
    |(∑' q, x q ^ (-b) * (-Real.log (x q))) / (∑' q, x q ^ (-b)) + Real.log (x i0)| ≤ K ∧
    |Real.log ((∑' q, x q ^ (-(b + δ))) / ∑' q, x q ^ (-b)) -
      δ * ((∑' q, x q ^ (-b) * (-Real.log (x q))) / ∑' q, x q ^ (-b))| ≤ δ ^ 2 * K := by
  set x0 := x i0
  have hx0 : 0 < x0 := hx i0
  set Y := fun q => Real.log (x q / x0) with hYdef
  have hY : ∀ q, 0 ≤ Y q := fun q => Real.log_nonneg (by rw [le_div_iff₀ hx0]; simpa using hmin q)
  have hY0 : Y i0 = 0 := by simp [Y, x0, div_self hx0.ne']
  obtain ⟨sb, sbY, sbd, hA1, hM0, hMK, hlo, hup⟩ := cumulant_exp_bound hY hY0 hs hδ hF
  have hxY : ∀ q, x q = x0 * Real.exp (Y q) := fun q => by
    simp only [Y]; rw [Real.exp_log (div_pos (hx q) hx0)]; field_simp
  have hpow : ∀ q (c : ℝ), x q ^ (-c) = x0 ^ (-c) * Real.exp (-(c * Y q)) := fun q c => by
    rw [hxY q, Real.mul_rpow hx0.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  have hlogx : ∀ q, Real.log (x q) = Real.log x0 + Y q := fun q => by
    rw [hxY q, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  set A := ∑' q, Real.exp (-(b * Y q))
  set B := ∑' q, Real.exp (-(b * Y q)) * Y q
  set Ad := ∑' q, Real.exp (-((b + δ) * Y q))
  have hA0 : 0 < A := by linarith
  have hAd0 : 0 < Ad := by
    have := sbd.le_tsum i0 fun q _ => (Real.exp_pos _).le
    rw [hY0, mul_zero, neg_zero, Real.exp_zero] at this
    linarith
  have hc0 : ∀ c : ℝ, 0 < x0 ^ (-c) := fun c => Real.rpow_pos_of_pos hx0 _
  have eS : ∀ c : ℝ, ∑' q, x q ^ (-c) = x0 ^ (-c) * ∑' q, Real.exp (-(c * Y q)) := fun c => by
    rw [← tsum_mul_left]; exact tsum_congr fun q => hpow q c
  have s1 : Summable fun q => x q ^ (-b) := by
    simp_rw [hpow _ b]; exact sb.mul_left _
  have s2 : Summable fun q => x q ^ (-(b + δ)) := by
    simp_rw [hpow _ (b + δ)]; exact sbd.mul_left _
  have e3 : ∀ q, x q ^ (-b) * (-Real.log (x q)) =
      (-(x0 ^ (-b) * Real.log x0)) * Real.exp (-(b * Y q)) + (-(x0 ^ (-b))) * (Real.exp (-(b * Y q)) * Y q) :=
    fun q => by rw [hpow q b, hlogx q]; ring
  have s3 : Summable fun q => x q ^ (-b) * (-Real.log (x q)) := by
    simp_rw [e3]; exact (sb.mul_left _).add (sbY.mul_left _)
  have eN : ∑' q, x q ^ (-b) * (-Real.log (x q)) = x0 ^ (-b) * (-(Real.log x0) * A - B) := by
    simp_rw [e3]
    rw [Summable.tsum_add (sb.mul_left _) (sbY.mul_left _), tsum_mul_left, tsum_mul_left]; ring
  have hm : (∑' q, x q ^ (-b) * (-Real.log (x q))) / (∑' q, x q ^ (-b)) = -Real.log x0 - B / A := by
    have eSb : ∑' q, x q ^ (-b) = x0 ^ (-b) * A := eS b
    rw [eN, eSb]; field_simp [(hc0 b).ne']
  have hR : (∑' q, x q ^ (-(b + δ))) / ∑' q, x q ^ (-b) = x0 ^ (-δ) * (Ad / A) := by
    have eSb : ∑' q, x q ^ (-b) = x0 ^ (-b) * A := eS b
    have eSd : ∑' q, x q ^ (-(b + δ)) = x0 ^ (-(b + δ)) * Ad := eS (b + δ)
    rw [eSd, eSb, Real.rpow_neg hx0.le, Real.rpow_neg hx0.le, Real.rpow_neg hx0.le,
      Real.rpow_add hx0]
    field_simp
  refine ⟨s1, s2, s3, by rw [eS b]; exact mul_pos (hc0 b) hA0, ?_, ?_⟩
  · rw [hm, show -Real.log x0 - B / A + Real.log x0 = -(B / A) by ring, abs_neg, abs_of_nonneg hM0]
    exact hMK.trans hK
  · rw [hR, hm, Real.log_mul (hc0 δ).ne' (div_pos hAd0 hA0).ne', Real.log_rpow hx0]
    rw [show -δ * Real.log x0 + Real.log (Ad / A) - δ * (-Real.log x0 - B / A) =
      Real.log (Ad / A) + δ * (B / A) by ring, abs_of_nonneg hlo]
    exact hup.trans (mul_le_mul_of_nonneg_left hK (sq_nonneg δ))

end MLEJets.Bridge.Cumulant
