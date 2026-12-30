import MLEJets.Bridge.CorMaternRawPilot_52r

/-!
# `cor:matern`, `ν` unknown, one step from the paper's raw spectral-moment pilot: Matérn instances

* `rates_of_T_52r`, `tendsto_T_52r`: `r(1 + log(1/h))² → 0` gives `r|L| → 0`, `rL² ≤ C`, `r|L| ≤ C/√log(1/h)` for
  `L = log N_h = log(cπ) + log(1/h)`.
* **`linkOK5bR_nL_ev_52r`** (`d ≤ 3`) and **`linkOK5bR_matern_d4_52r`** (`d = 4`): the link condition for the raw
  links `rawLinkD3_52r`, `rawLinkD4_52r` with the paper's norming. This is the computation of supp l.863–869: the
  re-centring changes `τ` by `O(h^{d/2}) = O(Δ_ττ)` and, for `d = 4`, `α̃²` by `O(h² log(1/h)) = o(Δ_aa)`.
* **`MaternNuisD3R52r.matern_d3_companion5b_U_52r`**, **`MaternC5bD4R52r.matern_d4_companion5b_U_52r`**: the
  `cor:matern` clauses with the raw pilot (replacing the `_52p` clauses, review defect P1).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.RawPilotR52r

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Microergodic MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **Rates from `r(1 + ℓ)² → 0`** (`ℓ ≥ 0`): `r|ℓ_c + ℓ| → 0`, eventually `r(ℓ_c + ℓ)² ≤ (|ℓ_c| + 1)²` and
`r|ℓ_c + ℓ| ≤ (|ℓ_c| + 1)² (√ℓ)⁻¹` when `ℓ > 0`. -/
lemma rates_of_T_52r {r l : ℕ → ℝ} (lc : ℝ) (hr : ∀ n, 0 ≤ r n) (hl : ∀ n, 0 ≤ l n)
    (T : Tendsto (fun n => r n * (1 + l n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => r n * |lc + l n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, r n * (lc + l n) ^ 2 ≤ (|lc| + 1) ^ 2) ∧
      (∀ᶠ n in atTop, 0 < l n → r n * |lc + l n| ≤ (|lc| + 1) ^ 2 * (Real.sqrt (l n))⁻¹) := by
  have hc1 : (1 : ℝ) ≤ |lc| + 1 := by linarith [abs_nonneg lc]
  have kabs : ∀ n, |lc + l n| ≤ (|lc| + 1) * (1 + l n) := fun n => by
    have := abs_add_le lc (l n); rw [abs_of_nonneg (hl n)] at this
    nlinarith [hl n, abs_nonneg lc]
  have kone : ∀ n, (1 + l n) ≤ (1 + l n) ^ 2 := fun n => by nlinarith [hl n]
  refine ⟨?_, ?_, ?_⟩
  · have hT' : Tendsto (fun n => (|lc| + 1) * (r n * (1 + l n) ^ 2)) atTop (𝓝 0) := by
      simpa using T.const_mul (|lc| + 1)
    refine squeeze_zero (fun n => mul_nonneg (hr n) (abs_nonneg _)) (fun n => ?_) hT'
    calc r n * |lc + l n| ≤ r n * ((|lc| + 1) * (1 + l n)) := mul_le_mul_of_nonneg_left (kabs n) (hr n)
      _ ≤ r n * ((|lc| + 1) * (1 + l n) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kone n) (by positivity)) (hr n)
      _ = (|lc| + 1) * (r n * (1 + l n) ^ 2) := by ring
  · filter_upwards [T.eventually (ge_mem_nhds one_pos)] with n hn
    have h1 : (lc + l n) ^ 2 ≤ ((|lc| + 1) * (1 + l n)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (kabs n) 2
    calc r n * (lc + l n) ^ 2 ≤ r n * ((|lc| + 1) * (1 + l n)) ^ 2 := mul_le_mul_of_nonneg_left h1 (hr n)
      _ = (|lc| + 1) ^ 2 * (r n * (1 + l n) ^ 2) := by ring
      _ ≤ (|lc| + 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := mul_one _
  · filter_upwards [T.eventually (ge_mem_nhds one_pos)] with n hn hpos
    have hsq : 0 < Real.sqrt (l n) := Real.sqrt_pos.2 hpos
    have hsl : Real.sqrt (l n) ≤ 1 + l n := by
      have := Real.sqrt_le_sqrt (show l n ≤ (1 + l n) ^ 2 by nlinarith [hl n])
      rwa [Real.sqrt_sq (by linarith [hl n])] at this
    rw [le_mul_inv_iff₀ hsq]
    calc r n * |lc + l n| * Real.sqrt (l n) ≤ r n * ((|lc| + 1) * (1 + l n)) * (1 + l n) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (kabs n) (hr n)) hsl (Real.sqrt_nonneg _)
            (mul_nonneg (hr n) (mul_nonneg (by positivity) (by linarith [hl n])))
      _ = (|lc| + 1) * (r n * (1 + l n) ^ 2) := by ring
      _ ≤ (|lc| + 1) * 1 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ (|lc| + 1) ^ 2 := by nlinarith

/-- `C h^k (1 + log(1/h))² → 0` along `h → 0⁺`. -/
lemma tendsto_T_52r {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) {k : ℝ} (hk : 0 < k)
    (C : ℝ) : Tendsto (fun n => C * h n ^ k * (1 + Real.log (1 / h n)) ^ 2) atTop (𝓝 0) := by
  have hw : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
  have := (Microergodic.C5b.tendsto_rpow_mul_one_add_log_sq hk).comp hw
  simpa [mul_assoc] using this.const_mul C

/-- `log N_h = log(cπ) + log(1/h)`. -/
lemma log_Nh_52r {d J : ℕ} (D : GridDesign d J) {h : ℕ → ℝ} (hDh : ∀ n, D.h n = h n) (hc : 0 < D.c)
    (hh : ∀ n, 0 < h n) (n : ℕ) :
    Real.log (C5b.Nh D n) = Real.log (D.c * π) + Real.log (1 / h n) := by
  simp only [C5b.Nh, hDh]
  rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by have := hh n; positivity)]

lemma log_one_div_nonneg_52r {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 0 ≤ Real.log (1 / x) :=
  Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)

section maternLink

open MLEJets.Bridge.MaternNuisD3

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`LinkOK5bR_52r` for the `d ≤ 3` Matérn `(τ, β)` jet with the raw link** `rawLinkD3_52r` (paper's norming,
companion information of the `J = 0` basis, re-centring at `log N_h`). -/
theorem linkOK5bR_nL_ev_52r (hd : 1 ≤ d) {ηs : P3Vec 1} (ha : 0 < ηs.ofLp 0) {τ₀ β : ℝ} (hβ : (d : ℝ) < 2 * β)
    {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {D : GridDesign d 0} (hDh : ∀ n, D.h n = h n) (hDc : 0 < D.c) {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ}
    {f : Freq d → ℝ} {μ : Fin (0 + 1) → ℝ} {γ : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}
    (R : C5b.RegC2 bβ eβ f lo hi) (Mo : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : C5b.AssD bβ eβ ℓ lo hi β γ γR) (hμ : 0 < μ 0) (hτ : τ₀ = Real.log (μ 0)) :
    LinkOK5bR_52r (centDelta Dd (nL (d := d) ηs) (nX0 τ₀ β) h) (ofJet (nX0 τ₀ β))
      (fun n => gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β)
      (fun n => recC_52r (fun n => Real.log (C5b.Nh D n)) β n) (rawLinkD3_52r β h) := by
  obtain ⟨C, hC, hΔ⟩ := centDelta_nL_ge (τ₀ := τ₀) hd ha hβ hDd0 hh hh1 htend
  obtain ⟨c, hc, hD⟩ := aE_diag_lower_ev R Mo A
  set r : ℕ → ℝ := fun n => (C * h n ^ (-(d : ℝ))) ^ (-(1 : ℝ) / 2)
  have hr : ∀ n, r n = C ^ (-(1 : ℝ) / 2) * h n ^ ((d : ℝ) / 2) := by
    intro n
    simp only [r]
    rw [Real.mul_rpow hC.le (Real.rpow_pos_of_pos (hh n) _).le, ← Real.rpow_mul (hh n).le]
    congr 2; ring
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have t1 : Tendsto (fun n => h n ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr hd2.le)).tendsto).comp htend
      rwa [Real.zero_rpow hd2.ne'] at this
    have := t1.const_mul (C ^ (-(1 : ℝ) / 2))
    rw [mul_zero] at this
    exact this.congr fun n => (hr n).symm
  have hrpos : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (mul_pos hC (Real.rpow_pos_of_pos (hh n) _)).le _
  have hT : Tendsto (fun n => r n * (1 + Real.log (1 / h n)) ^ 2) atTop (𝓝 0) :=
    (tendsto_T_52r hh htend hd2 (C ^ (-(1 : ℝ) / 2))).congr fun n => by rw [hr n]
  obtain ⟨hu, hL2, -⟩ := rates_of_T_52r (Real.log (D.c * π)) hrpos
    (fun n => log_one_div_nonneg_52r (hh n) (hh1 n)) hT
  have hLg := log_Nh_52r D hDh hDc hh
  refine linkOK5bR_rawD3_52r hμ hτ r hr0 one_pos (Real.sqrt_pos.2 (div_pos hc hC))
    (hΔ.mono fun n hn a => by rw [one_mul]; exact hn a)
    (hD.mono fun n hn => ⟨hrpos n, fun j => by
      have := hn j
      rw [hDh] at this
      exact sqrt_div_le_sqrt_mul_rpow hc hC (Real.rpow_pos_of_pos (hh n) _) this⟩)
    h _ (Real.log (D.c * π)) hLg (hu.congr fun n => by rw [hLg n]) (sq_nonneg _)
    (hL2.mono fun n hn => by rw [hLg n]; exact hn)

end maternLink

section maternD4

open MaternC5b MaternC5bD4 MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.MaternC5bD4R52k

/-- **`LinkOK5bR_52r` for the Matérn `(τ, a, β)` jet in `d = 4` with the raw link** `rawLinkD4_52r a_r β₀ h`
(`J = 1` basis `mB1 a_r`, paper's norming `Δ_h = diag(J_h)^{-1/2}`, re-centring at `log N_h`, `N_h = cπ/h`). -/
theorem linkOK5bR_matern_d4_52r {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (N : ℕ → ℕ) {h : ℕ → ℝ} (m : ∀ n, Fin (N n) → (Fin 4 → ℤ))
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {Lc K₀ cc : ℝ} (hcc : 0 < cc) {χ : Freq 4 → ℝ} {lo hi : ℝ}
    (R : C5b.RegC2 (mB1 (d := 4) ar) mE1 (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)) (mB1 (d := 4) ar β₀))
      (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) (muD4_52k τ₀ a₀ β₀ ar) (mE1 β₀) β₀ mG1 4)
    (A : C5b.AssD (mB1 (d := 4) ar) mE1 mEll1 lo hi β₀ mG1 4) :
    LinkOK5bR_52r (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) (ofJet (matX0 τ₀ a₀ β₀))
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)) (mB1 (d := 4) ar) n (muD4_52k τ₀ a₀ β₀ ar) β₀))
      (C5b.snoc (muD4_52k τ₀ a₀ β₀ ar) β₀)
      (fun n => recC_52r (fun n => Real.log (C5b.Nh (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)) n)) β₀ n)
      (rawLinkD4_52r ar β₀ h) := by
  have hβ0 : 0 < β₀ := by have : ((4 : ℕ) : ℝ) = 4 := by norm_num
                          linarith
  have hγ1 : mG1 1 = ((4 : ℕ) : ℝ) / 2 := by simp [mG1]; norm_num
  obtain ⟨cg, hcg, Hg⟩ := aE_diag_lower_J1_ev_52k R Mc A hγ1
  obtain ⟨CΔ, hCΔ, HΔ⟩ := centDelta_matL_d4_ge_52k (τ₀ := τ₀) ha hβ hDd0 hh hh1 htend
  have hlt1 : ∀ᶠ n in atTop, h n < 1 := htend.eventually (gt_mem_nhds one_pos)
  have hLpos : ∀ᶠ n in atTop, 0 < Real.log (1 / h n) := hlt1.mono fun n hn =>
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  have hlog : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    have htend' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
    have := (tendsto_inv_nhdsGT_zero.comp htend')
    exact Real.tendsto_log_atTop.comp (this.congr fun n => by simp [Function.comp, one_div])
  have hs0 : Tendsto (fun n => (Real.sqrt (Real.log (1 / h n)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)
  -- the re-centring rates
  set D := gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar β₀)
  have hLg := log_Nh_52r D (h := h) (fun n => rfl) hcc hh
  have hT : Tendsto (fun n => h n ^ 2 * (1 + Real.log (1 / h n)) ^ 2) atTop (𝓝 0) :=
    (tendsto_T_52r hh htend two_pos 1).congr fun n => by
      rw [one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨hu, hL2, hLs⟩ := rates_of_T_52r (Real.log (D.c * π)) (fun n => sq_nonneg (h n))
    (fun n => log_one_div_nonneg_52r (hh n) (hh1 n)) hT
  refine linkOK5bR_rawD4_52r (μ := muD4_52k τ₀ a₀ β₀ ar) (by simp [muD4_52k]; exact Real.exp_pos _) hβ0
    (by simp [muD4_52k]) (range_eq_muD4_52k hβ0.ne') (fun n => h n ^ 2)
    (fun n => (Real.sqrt (Real.log (1 / h n)))⁻¹) hs0 (cΔ := CΔ ^ (-(1 : ℝ) / 2)) (cD := Real.sqrt cg)
    (Real.rpow_pos_of_pos hCΔ _) (Real.sqrt_pos.2 hcg) ?_ ?_ ?_ h _ (Real.log (D.c * π)) hLg
    (hu.congr fun n => by rw [hLg n]) (sq_nonneg _) (hL2.mono fun n hn => by rw [hLg n]; exact hn)
    ((hLs.and hLpos).mono fun n ⟨hn, hp⟩ => by rw [hLg n]; exact hn hp)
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

end maternD4

end MLEJets.Bridge.RawPilotR52r

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

open MLEJets.Bridge.MaternC5b GaussianLean.MaternKernel

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), `d ≤ 3`, `ν` unknown: one step from the paper's RAW spectral moment (companion Theorem 5(b))
pilot `uncent(log μ̃₀, β̃)` (no truth beyond the affine centring and the local scale), for every admissible taper** `χ` (smooth, compactly supported in a cube of side `Lc`, `tsupport χ ⊆ D`, `χ ≢ 0`), any
companion constants `K₀ > 0`, `0 < cc < 1`, and any fallback value `b₀ ∈ (d/2, hi)`. -/
theorem matern_d3_companion5b_U_52r (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo ((d : ℝ) / 2) hi) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2)))
    {χ : Freq d → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) :
      type_of% (RawPilotR52r.grid_paper_F_unknown_companion5bRaw_U_52r (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := b₀) hb₀ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (RawPilotR52r.linkOK5bR_nL_ev_52r hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) hc0 (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
          hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (by simp))
      (mB (η0.ofLp 0) b₀)) :=
  RawPilotR52r.grid_paper_F_unknown_companion5bRaw_U_52r (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := b₀) hb₀ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (RawPilotR52r.linkOK5bR_nL_ev_52r hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) hc0 (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc hK₀
          hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (by simp))
      (mB (η0.ofLp 0) b₀)

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge.MaternC5bD4R52r

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option maxHeartbeats 12800000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: the one-step estimator from the paper's RAW spectral moment estimator
(pilot `uncent(log μ̃₀, a_r − μ̃₁/(β̃μ̃₀), β̃)`, companion Theorem 5(b), `J = 1` basis about any reference range `a_r > 0`) attains the bound, for every admissible
taper** `χ` (smooth, compactly supported in a cube of side `Lc`, `tsupport χ ⊆ D`, `χ ≢ 0`) and any companion
constants `K₀ > 0`, `0 < cc < 1`. -/
theorem matern_d4_companion5b_U_52r {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi) {η : ℝ}
    (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) :
      type_of% (RawPilotR52r.grid_paper_F_unknown_companion5bRaw_U_52r (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi) hη1 hη2
      (RawPilotR52r.linkOK5bR_matern_d4_52r ha hβ hDd0 N m hh hh1 htend hc0 (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi)) (mB1 (d := 4) ar b₀)) :=
  RawPilotR52r.grid_paper_F_unknown_companion5bRaw_U_52r (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A hb₀ (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
      (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
      (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi) hη1 hη2
      (RawPilotR52r.linkOK5bR_matern_d4_52r ha hβ hDd0 N m hh hh1 htend hc0 (regC2_matern_d4 (d := 4) (τ₀ := τ₀) ha har _ _)
        (gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid hLc hK₀
        hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB1_52k (d := 4) (by norm_num) har hβ hhi)) (mB1 (d := 4) ar b₀)

end MLEJets.Bridge.MaternC5bD4R52r
