import MLEJets.Bridge.CorMaternC5bD4Link_52k

/-!
# `cor:matern`(b), `d = 4`, `ν` unknown, 5(b) pilot: the norming rates and the concrete link

* **`centDelta_matL_d4_ge_52k`**: for the Matérn `(τ, a, β)` jet in `d = 4`,
  `Δ_τ, Δ_β ≥ (Ch^{-4})^{-1/2}` (the `(τ, β)` block of `J_h` is that of the `(τ, β)` jet at range `a₀`, so
  `centDelta_nL_ge` applies) and `Δ_a ≥ (C log(1/h))^{-1/2}` (`gammaS_b_d4_full`: `J_{h,aa} ∼ |D|β₀²log(1/h)/(16π²)`).
* **`linkOK5b_matern_d4_52k`**: `LinkOK5b` for the link `linkD4_52k a_r` with the `d = 4` norming, the
  companion information of the `J = 1` basis (`aE_diag_lower_J1_ev_52k`) and the rates `rₙ = hₙ²`,
  `sₙ = log(1/hₙ)^{-1/2}`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternC5bD4R52k

open MaternC5b MaternC5bD4 MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3

/-- `(CX)^{-1/2} ≤ (cX)^{-1/2}` for `0 < c ≤ C`, `X > 0`. -/
lemma rpow_half_anti {c C X : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hX : 0 < X) :
    (C * X) ^ (-(1 : ℝ) / 2) ≤ (c * X) ^ (-(1 : ℝ) / 2) :=
  Real.rpow_le_rpow_of_nonpos (mul_pos hc hX) (mul_le_mul_of_nonneg_right hcC hX.le) (by norm_num)

/-- `centDelta` of the Matérn `(τ, a, β)` jet is `J_{h,aa}^{-1/2}`. -/
lemma centDelta_matL_eq {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (n : ℕ) (a : Fin (1 + 2)) :
    centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h n a =
      (Jh 4 (volume (closure Dd)).toReal a₀ β₀ (h n) a a) ^ (-(1 : ℝ) / 2) := by
  have hJ := p3JmatS_matL (d := 4) le_rfl (τ₀ := τ₀) ha hβ hh (volume (closure Dd)).toReal n a a
  simp only [p3JmatS, Matrix.of_apply] at hJ
  unfold centDelta
  exact congrArg (· ^ (-(1 : ℝ) / 2)) hJ

/-- `centDelta` of the `(τ, β)` jet at range `a₀` is `J_{h,emb a, emb a}^{-1/2}`. -/
lemma centDelta_nL_eq {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (n : ℕ) (a : Fin (0 + 2)) :
    centDelta Dd (nL (d := 4) e) (nX0 τ₀ β₀) h n a =
      (Jh 4 (volume (closure Dd)).toReal (e.ofLp 0) β₀ (h n) (emb a) (emb a)) ^ (-(1 : ℝ) / 2) := by
  unfold centDelta
  rw [centJ_nL ha hβ (hh n)]

/-- **The `d = 4` norming of the Matérn `(τ, a, β)` jet is at least `(Ch^{-4})^{-1/2}` (`τ`, `β`) and
`(C log(1/h))^{-1/2}` (`a`).** -/
theorem centDelta_matL_d4_ge_52k {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n in atTop,
      (C * h n ^ (-((4 : ℕ) : ℝ))) ^ (-(1 : ℝ) / 2) ≤ centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h n 0 ∧
      (C * Real.log (1 / h n)) ^ (-(1 : ℝ) / 2) ≤ centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h n 1 ∧
      (C * h n ^ (-((4 : ℕ) : ℝ))) ^ (-(1 : ℝ) / 2) ≤ centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h n 2 := by
  set V := (volume (closure Dd)).toReal
  set e : P3Vec 1 := WithLp.toLp 2 (fun _ => a₀)
  have he : e.ofLp 0 = a₀ := rfl
  obtain ⟨C1, hC1, H1⟩ := centDelta_nL_ge (d := 4) (by norm_num) (e := e) ha (τ₀ := τ₀) hβ hDd0 hh hh1 htend
  have hβ' : (4 : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  obtain ⟨-, -, -, -, -, -, -, hsharp⟩ := gammaS_b_d4_full (Dv := V) (τ₀ := τ₀) hDd0 hβ' ha
  have htend' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have hs := hsharp h hh htend'
  set κ := V * β₀ ^ 2 / (16 * π ^ 2)
  have hκ : 0 < κ := by have := pi_pos; have : 0 < β₀ := by linarith
                        positivity
  have hlt1 : ∀ᶠ n in atTop, h n < 1 := htend.eventually (gt_mem_nhds one_pos)
  have hr := hs.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
  refine ⟨max C1 (2 * κ), lt_max_of_lt_left hC1, ?_⟩
  filter_upwards [H1, hr, hlt1] with n hn hrn hn1
  have hX : 0 < h n ^ (-((4 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (hh n) _
  have hL : 0 < Real.log (1 / h n) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn1)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hn 0
    rw [centDelta_nL_eq (by rw [he]; exact ha) hβ hh n 0, he] at h0
    rw [centDelta_matL_eq ha hβ hh n 0]
    exact (rpow_half_anti hC1 (le_max_left _ _) hX).trans h0
  · rw [centDelta_matL_eq ha hβ hh n 1]
    obtain ⟨hr1, hr2⟩ := hrn
    set J := Jh 4 V a₀ β₀ (h n) 1 1
    have hden : 0 < V * β₀ ^ 2 * Real.log (1 / h n) / (16 * π ^ 2) := by
      have := pi_pos; have : 0 < β₀ := by linarith
      positivity
    have e1 : V * β₀ ^ 2 * Real.log (1 / h n) / (16 * π ^ 2) = κ * Real.log (1 / h n) := by
      simp only [κ]; ring
    rw [e1] at hr1 hr2 hden
    have hJpos : 0 < J := by
      have := (lt_div_iff₀ hden).1 hr1
      nlinarith
    have hJle : J ≤ 2 * κ * Real.log (1 / h n) := by
      have := (div_lt_iff₀ hden).1 hr2
      nlinarith
    refine (rpow_half_anti (by positivity) (le_max_right _ _) hL).trans ?_
    exact Real.rpow_le_rpow_of_nonpos hJpos (by linarith) (by norm_num)
  · have h1 := hn 1
    rw [centDelta_nL_eq (by rw [he]; exact ha) hβ hh n 1, he] at h1
    rw [centDelta_matL_eq ha hβ hh n 2]
    exact (rpow_half_anti hC1 (le_max_left _ _) hX).trans h1

/-- `(C h^{-4})^{-1/2} = C^{-1/2} h²`. -/
lemma rpow_half_h4 {C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    (C * x ^ (-((4 : ℕ) : ℝ))) ^ (-(1 : ℝ) / 2) = C ^ (-(1 : ℝ) / 2) * x ^ 2 := by
  rw [Real.mul_rpow hC.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]
  congr 1
  rw [show -((4 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- `(C L)^{-1/2} = C^{-1/2} (√L)⁻¹`. -/
lemma rpow_half_log {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    (C * L) ^ (-(1 : ℝ) / 2) = C ^ (-(1 : ℝ) / 2) * (Real.sqrt L)⁻¹ := by
  rw [Real.mul_rpow hC.le hL.le]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le]
  congr 1; ring

/-- **`LinkOK5b` for the Matérn `(τ, a, β)` jet in `d = 4`** with the `J = 1` basis `mB1 a_r`, the link
`linkD4_52k a_r` and the paper's norming `Δ_h = diag(J_h)^{-1/2}`. -/
theorem linkOK5b_matern_d4_52k {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (N : ℕ → ℕ) {h : ℕ → ℝ} (m : ∀ n, Fin (N n) → (Fin 4 → ℤ))
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {Lc K₀ cc : ℝ} {χ : Freq 4 → ℝ} {lo hi : ℝ}
    (R : C5b.RegC2 (mB1 (d := 4) ar) mE1 (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)) (mB1 (d := 4) ar β₀))
      (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) (muD4_52k τ₀ a₀ β₀ ar) (mE1 β₀) β₀ mG1 4)
    (A : C5b.AssD (mB1 (d := 4) ar) mE1 mEll1 lo hi β₀ mG1 4) :
    LinkOK5b (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) (ofJet (matX0 τ₀ a₀ β₀))
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)) (mB1 (d := 4) ar) n (muD4_52k τ₀ a₀ β₀ ar) β₀))
      (C5b.snoc (muD4_52k τ₀ a₀ β₀ ar) β₀) (fun _ => linkD4_52k ar) := by
  have hβ0 : 0 < β₀ := by have : ((4 : ℕ) : ℝ) = 4 := by norm_num
                          linarith
  have hγ1 : mG1 1 = ((4 : ℕ) : ℝ) / 2 := by simp [mG1]; norm_num
  obtain ⟨cg, hcg, Hg⟩ := aE_diag_lower_J1_ev_52k R Mc A hγ1
  obtain ⟨CΔ, hCΔ, HΔ⟩ := centDelta_matL_d4_ge_52k (τ₀ := τ₀) ha hβ hDd0 hh hh1 htend
  have hlt1 : ∀ᶠ n in atTop, h n < 1 := htend.eventually (gt_mem_nhds one_pos)
  have hLpos : ∀ᶠ n in atTop, 0 < Real.log (1 / h n) := hlt1.mono fun n hn =>
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  -- `log(1/h) → ∞`, so `s → 0`
  have hlog : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    have htend' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
    have := (tendsto_inv_nhdsGT_zero.comp htend')
    exact Real.tendsto_log_atTop.comp (this.congr fun n => by simp [Function.comp, one_div])
  have hs0 : Tendsto (fun n => (Real.sqrt (Real.log (1 / h n)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)
  refine linkOK5b_linkD4_52k (μ := muD4_52k τ₀ a₀ β₀ ar) (by simp [muD4_52k]; exact Real.exp_pos _) hβ0
    (by simp [muD4_52k]) (range_eq_muD4_52k hβ0.ne') (fun n => h n ^ 2)
    (fun n => (Real.sqrt (Real.log (1 / h n)))⁻¹) hs0 (cΔ := CΔ ^ (-(1 : ℝ) / 2)) (cD := Real.sqrt cg)
    (Real.rpow_pos_of_pos hCΔ _) (Real.sqrt_pos.2 hcg) ?_ ?_ ?_
  · filter_upwards [hLpos] with n hL
    refine ⟨sq_nonneg _, ?_⟩
    have hh0 := hh n
    have hlog_le : Real.log (1 / h n) ≤ (1 / h n) ^ 2 := by
      have h1 : 1 ≤ 1 / h n := by rw [le_div_iff₀ hh0, one_mul]; exact hh1 n
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / h n)
      nlinarith
    have hsq : Real.sqrt (Real.log (1 / h n)) ≤ 1 / h n := by
      calc Real.sqrt (Real.log (1 / h n)) ≤ Real.sqrt ((1 / h n) ^ 2) := Real.sqrt_le_sqrt hlog_le
        _ = 1 / h n := Real.sqrt_sq (by positivity)
    have hinv : (1 / h n)⁻¹ ≤ (Real.sqrt (Real.log (1 / h n)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 hL) hsq
    have einv : (1 / h n)⁻¹ = h n := by rw [one_div, inv_inv]
    rw [einv] at hinv
    have : h n ^ 2 ≤ h n := by nlinarith [hh1 n]
    linarith
  · filter_upwards [HΔ, hLpos] with n ⟨h0, h1, h2⟩ hL
    rw [rpow_half_h4 hCΔ (hh n)] at h0 h2
    rw [rpow_half_log hCΔ hL] at h1
    exact ⟨h0, h1, h2⟩
  · filter_upwards [Hg, hLpos] with n ⟨g0, g1, g2⟩ hL
    have hh0 := hh n
    have e4 : h n ^ (-((4 : ℕ) : ℝ)) = ((h n ^ 2)⁻¹) ^ 2 := by
      rw [Real.rpow_neg hh0.le, Real.rpow_natCast]; ring
    have key : ∀ G : ℝ, cg * h n ^ (-((4 : ℕ) : ℝ)) ≤ G → Real.sqrt cg ≤ Real.sqrt G * h n ^ 2 := by
      intro G hG
      rw [e4] at hG
      have := Real.sqrt_le_sqrt hG
      rw [Real.sqrt_mul hcg.le, Real.sqrt_sq (by positivity)] at this
      have hp : 0 < h n ^ 2 := by positivity
      calc Real.sqrt cg = Real.sqrt cg * (h n ^ 2)⁻¹ * h n ^ 2 := by field_simp
        _ ≤ Real.sqrt G * h n ^ 2 := mul_le_mul_of_nonneg_right this hp.le
    refine ⟨key _ g0, ?_, key _ g2⟩
    have := Real.sqrt_le_sqrt g1
    rw [Real.sqrt_mul hcg.le] at this
    have hp : 0 < Real.sqrt (Real.log (1 / h n)) := Real.sqrt_pos.2 hL
    calc Real.sqrt cg = Real.sqrt cg * Real.sqrt (Real.log (1 / h n)) * (Real.sqrt (Real.log (1 / h n)))⁻¹ := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this (inv_nonneg.2 hp.le)

end MaternC5bD4R52k

end MLEJets.Bridge
