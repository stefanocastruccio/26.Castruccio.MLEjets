import Mathlib
import GaussianLean.Elementary.RateLimits
import MLEJets.PropFar

/-!
# `cor:far`: the budget asymptotics (class 1) and the assembly from `prop:far` (class 2)

Throughout, `k ∈ ℕ` indexes the sequence of designs (`h → 0` or `n → ∞`), `L = L_k → ∞`, `m = 2#𝒦`,
`κ = c_A c₀ m/L²` (`κ_n` of `prop:far`), and the budget of `prop:far` is
`¼nδ + c_A m δ' + C_A m ε̄² ≤ ½κ` together with `κ → ∞` and `log 𝒩 = o(κ)`.

* `budget_of_ratios`: the budget from `T₁ ≤ κ/4` and `T₂/κ, T₃/κ → 0`.
* `cor_far_budget_a`, `_b`, `_c`: the three settings of `cor:far`, with the paper's choices
  (a) `ρ = c_* L^{-2d-3}`, `δ = δ' = C'c_*L^{-2d-2}`, `m ≥ c_m n L^{-2d}`, `ε̄² ≤ C_εL^{-8}`, `𝒩 = C_N L^{(2d+3)q}`,
  `n ≥ c_n e^{L}`;
  (b) `n = e^{dL}`, `ρ = L^{-κ₃}`, `δ = C'ρ log n`, `δ' = C_δ ρ log n`, `m ≥ c_m n L^{-(κ₁+2)d}`, `ε̄² ≤ C_ε L^{-2-η}`,
  `𝒩 = C_N L^{κ₃q}`, `κ₃ > (κ₁+2)d + 3`;
  (c) `log n = 2β₀L`, `ρ = N_n^d n^{-1} L^{-κ₃}` (`N_n = e^L`), `δ = C'ρ log n`, `δ' = C_δρ log n`,
  `m ≥ c_m N_n^d L^{-(κ₁+2)d}`, `ε̄² ≤ C_ε L^{-2-η}`, `log 𝒩 ≤ C_N log n`, `d < 2β₀`, `κ₃ > (κ₁+2)d+3`.
* `cor_far`: **`cor:far`** assembled from `prop_far` along the sequence (class 2): the brackets (FR1) are fields of
  `FarData` (supplied by `lem:far-brackets` / `lem:nlbrackets`, see `R1AnalysisBrackets`), the affinity bound `hAff`
  (`lem:nlaffinity` with `lem:far-sparse` / `lem:nlsparse`, i.e. (FR2)) and the separation (FR3, from
  `lem:far-lattice` and the band condition) are fields too. Conclusion: eventually, for all `t`,
  `P(sup_far L_n ≥ -t) ≤ 𝒩 e^{t/2 - κ/2}`, and `P(sup_far L_n ≥ -κ/2) → 0`.

The deterministic limit lemmas (`budget_of_ratios`, `tendsto_*_rpow`, `tendsto_log_ratio`, `tendsto_lin_ratio`) are in
`GaussianLean.Elementary.RateLimits`.
-/

namespace GaussianLean

open Real Filter Topology MeasureTheory Matrix
open scoped ENNReal

/-! ## The three settings -/

/-- **`cor:far`(a), budget (grids)**: `L → ∞`, `n ≥ c_n e^{L}`, `m ≥ c_m n L^{-2d}`, `δ = δ' = C'c_*L^{-2d-2}`,
`ε̄² ≤ C_ε L^{-8}`, `𝒩 = C_N L^{(2d+3)q}`, and `C'c_* ≤ c_A c₀ c_m` ("`c_*` small"). Then eventually
`¼nδ + c_A mδ' + C_A mε̄² ≤ ½κ`, `κ → ∞` and `log 𝒩/κ → 0`. -/
theorem cor_far_budget_a {L n m δ δ' εb N : ℕ → ℝ} (hL : Tendsto L atTop atTop) {d q : ℕ} (hd : 1 ≤ d)
    {cn cm C' cs Cε CN cA CA c₀ : ℝ} (hcn : 0 < cn) (hcm : 0 < cm) (hC'cs : 0 ≤ C' * cs) (hCε : 0 ≤ Cε)
    (hCN : 1 ≤ CN) (hcA : 0 < cA) (hCA : 0 ≤ CA) (hc₀ : 0 < c₀)
    (hn : ∀ k, cn * exp (L k) ≤ n k) (hm : ∀ k, cm * n k * L k ^ (-(2 * d : ℝ)) ≤ m k)
    (hδ : ∀ k, δ k = C' * cs * L k ^ (-(2 * d + 2 : ℝ))) (hδ' : ∀ k, δ' k = C' * cs * L k ^ (-(2 * d + 2 : ℝ)))
    (hε : ∀ k, εb k ^ 2 ≤ Cε * L k ^ (-(8 : ℝ))) (hN : ∀ k, N k = CN * L k ^ ((2 * d + 3) * q : ℝ))
    (hsmall : C' * cs ≤ cA * c₀ * cm) :
    (∀ᶠ k in atTop, n k * δ k / 4 + cA * m k * δ' k + CA * m k * εb k ^ 2 ≤ cA * c₀ * m k / L k ^ 2 / 2) ∧
    Tendsto (fun k => cA * c₀ * m k / L k ^ 2) atTop atTop ∧
    Tendsto (fun k => Real.log (N k) / (cA * c₀ * m k / L k ^ 2)) atTop (𝓝 0) := by
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually_gt_atTop 0
  -- lower bound for `κ`
  have hκlo : ∀ᶠ k in atTop, cA * c₀ * cm * cn * exp (1 * L k) * L k ^ (-(2 * d + 2 : ℝ)) ≤
      cA * c₀ * m k / L k ^ 2 := by
    filter_upwards [hLpos] with k hk
    have e : L k ^ (-(2 * d + 2 : ℝ)) = L k ^ (-(2 * d : ℝ)) / L k ^ 2 := by
      rw [show -(2 * d + 2 : ℝ) = -(2 * d : ℝ) - (2 : ℕ) by push_cast; ring, rpow_sub hk, rpow_natCast]
    rw [e, one_mul]
    have := hm k
    have := hn k
    have h1 : cm * (cn * exp (L k)) * L k ^ (-(2 * d : ℝ)) ≤ m k :=
      le_trans (by gcongr) (hm k)
    have hL2 : 0 < L k ^ 2 := by positivity
    calc cA * c₀ * cm * cn * exp (L k) * (L k ^ (-(2 * d : ℝ)) / L k ^ 2)
        = cA * c₀ * (cm * (cn * exp (L k)) * L k ^ (-(2 * d : ℝ))) / L k ^ 2 := by ring
      _ ≤ cA * c₀ * m k / L k ^ 2 := by gcongr
  have hκ : Tendsto (fun k => cA * c₀ * m k / L k ^ 2) atTop atTop :=
    tendsto_atTop_mono' atTop hκlo (tendsto_exp_mul_rpow_atTop hL (by positivity) one_pos)
  have hκpos : ∀ᶠ k in atTop, 0 < cA * c₀ * m k / L k ^ 2 := hκ.eventually_gt_atTop 0
  have hmpos : ∀ᶠ k in atTop, 0 < m k := by
    filter_upwards [hκpos, hLpos] with k hk hl
    by_contra h; push Not at h
    have : cA * c₀ * m k / L k ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by positivity)
    linarith
  refine ⟨?_, hκ, ?_⟩
  · refine budget_of_ratios hκpos ?_ ?_ ?_
    · filter_upwards [hκlo, hLpos] with k hk hl
      rw [hδ k]
      have hnn : 0 ≤ n k := le_trans (by positivity) (hn k)
      have hκ' : cA * c₀ * cm * n k * L k ^ (-(2 * d + 2 : ℝ)) ≤ cA * c₀ * m k / L k ^ 2 := by
        have e : L k ^ (-(2 * d + 2 : ℝ)) = L k ^ (-(2 * d : ℝ)) / L k ^ 2 := by
          rw [show -(2 * d + 2 : ℝ) = -(2 * d : ℝ) - (2 : ℕ) by push_cast; ring, rpow_sub hl, rpow_natCast]
        rw [e]
        have hL2 : 0 < L k ^ 2 := by positivity
        calc cA * c₀ * cm * n k * (L k ^ (-(2 * d : ℝ)) / L k ^ 2)
            = cA * c₀ * (cm * n k * L k ^ (-(2 * d : ℝ))) / L k ^ 2 := by ring
          _ ≤ cA * c₀ * m k / L k ^ 2 := by gcongr; exact hm k
      have hp : 0 ≤ n k * L k ^ (-(2 * d + 2 : ℝ)) := by positivity
      calc n k * (C' * cs * L k ^ (-(2 * d + 2 : ℝ))) / 4 = C' * cs * (n k * L k ^ (-(2 * d + 2 : ℝ))) / 4 := by ring
        _ ≤ cA * c₀ * cm * (n k * L k ^ (-(2 * d + 2 : ℝ))) / 4 := by gcongr
        _ ≤ cA * c₀ * m k / L k ^ 2 / 4 := by nlinarith
    · refine tendsto_zero_of_le_rpow hL (b := 2 * d) (C := C' * cs / c₀) (by positivity) ?_ ?_
      · filter_upwards [hκpos, hmpos, hLpos] with k hk hm' hl
        rw [hδ' k]
        exact div_nonneg (mul_nonneg (mul_nonneg hcA.le hm'.le) (mul_nonneg hC'cs (rpow_nonneg hl.le _))) hk.le
      · filter_upwards [hLpos, hmpos] with k hl hm'
        rw [hδ' k]
        apply le_of_eq
        have e : L k ^ (-(2 * d + 2 : ℝ)) * L k ^ 2 = L k ^ (-(2 * d : ℝ)) := by
          rw [← rpow_natCast, ← rpow_add hl]; push_cast; ring_nf
        field_simp
        rw [← e]; ring
    · refine tendsto_zero_of_le_rpow hL (b := 6) (C := CA * Cε / (cA * c₀)) (by norm_num) ?_ ?_
      · filter_upwards [hκpos, hmpos] with k hk hm'
        exact div_nonneg (by positivity) hk.le
      · filter_upwards [hLpos, hmpos] with k hl hm'
        have e : L k ^ (-(8 : ℝ)) * L k ^ 2 = L k ^ (-(6 : ℝ)) := by
          rw [← rpow_natCast, ← rpow_add hl]; norm_num
        rw [div_le_iff₀ (by positivity)]
        calc CA * m k * εb k ^ 2 ≤ CA * m k * (Cε * L k ^ (-(8 : ℝ))) := by gcongr; exact hε k
          _ = CA * Cε / (cA * c₀) * L k ^ (-(8 : ℝ)) * L k ^ 2 * (cA * c₀ * m k / L k ^ 2) := by
              field_simp
          _ = CA * Cε / (cA * c₀) * L k ^ (-(6 : ℝ)) * (cA * c₀ * m k / L k ^ 2) := by
              rw [mul_assoc (CA * Cε / (cA * c₀)), e]
  · refine tendsto_log_ratio hL (A := Real.log CN) (B := (2 * d + 3) * q) (c := cA * c₀ * cm * cn) (e := 1)
      (a := 2 * d + 2) (Real.log_nonneg hCN) (by positivity) (by positivity) one_pos ?_ ?_
    · filter_upwards [hκpos, hLpos, hL.eventually_ge_atTop 1] with k hk hl hl1
      rw [hN k]
      exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hCN (one_le_rpow hl1 (by positivity : (0:ℝ) ≤ (2 * d + 3) * q)))) hk.le
    · filter_upwards [hκpos, hκlo, hLpos, hL.eventually_ge_atTop 1] with k hk hlo hl hl1
      rw [hN k, Real.log_mul (by linarith) (rpow_pos_of_pos hl _).ne', Real.log_rpow hl]
      have hnn : 0 ≤ Real.log CN + (2 * d + 3) * q * Real.log (L k) := by
        have := Real.log_nonneg hCN; have := Real.log_nonneg hl1; positivity
      exact div_le_div_of_nonneg_left hnn (by positivity) hlo


/-- **Generic budget for `cor:far`(b),(c)**: with `κ = c_A c₀ m/L² ≥ c₁ e^{eL} L^{-a}`,
`T₁ = ¼nδ ≤ C₁ e^{eL} L^{p₁}` (`p₁ + a < 0`), `δ' ≤ C₂ L^{p₂}` (`p₂ < -2`), `ε̄² ≤ C₃ L^{p₃}` (`p₃ < -2`) and
`0 ≤ log 𝒩 ≤ A + BL`: eventually `T₁ + c_A mδ' + C_A mε̄² ≤ κ/2`, `κ → ∞`, `log 𝒩/κ → 0`. -/
theorem cor_far_budget_generic {L m T₁ δ' εb N : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {cA CA c₀ c₁ e a C₁ p₁ C₂ p₂ C₃ p₃ A B : ℝ} (hcA : 0 < cA) (hCA : 0 ≤ CA) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (he : 0 < e) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp₁ : p₁ + a < 0) (hp₂ : p₂ + 2 < 0) (hp₃ : p₃ + 2 < 0)
    (hκ : ∀ᶠ k in atTop, c₁ * exp (e * L k) * L k ^ (-a) ≤ cA * c₀ * m k / L k ^ 2)
    (hT₁0 : ∀ᶠ k in atTop, 0 ≤ T₁ k) (hT₁ : ∀ᶠ k in atTop, T₁ k ≤ C₁ * exp (e * L k) * L k ^ p₁)
    (hδ'0 : ∀ᶠ k in atTop, 0 ≤ δ' k) (hδ' : ∀ᶠ k in atTop, δ' k ≤ C₂ * L k ^ p₂)
    (hε : ∀ᶠ k in atTop, εb k ^ 2 ≤ C₃ * L k ^ p₃)
    (hN0 : ∀ᶠ k in atTop, 0 ≤ Real.log (N k)) (hN : ∀ᶠ k in atTop, Real.log (N k) ≤ A + B * L k) :
    (∀ᶠ k in atTop, T₁ k + cA * m k * δ' k + CA * m k * εb k ^ 2 ≤ cA * c₀ * m k / L k ^ 2 / 2) ∧
    Tendsto (fun k => cA * c₀ * m k / L k ^ 2) atTop atTop ∧
    Tendsto (fun k => Real.log (N k) / (cA * c₀ * m k / L k ^ 2)) atTop (𝓝 0) := by
  set κ := fun k => cA * c₀ * m k / L k ^ 2
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually_gt_atTop 0
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono' atTop hκ (tendsto_exp_mul_rpow_atTop hL hc₁ he)
  have hκpos : ∀ᶠ k in atTop, 0 < κ k := hκt.eventually_gt_atTop 0
  have hmpos : ∀ᶠ k in atTop, 0 < m k := by
    filter_upwards [hκpos, hLpos] with k hk hl
    by_contra h; push Not at h
    have : κ k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by positivity)
    linarith
  -- `κ / L² = c_A c₀ m`: ratios with `m`
  have hratio : ∀ᶠ k in atTop, ∀ x : ℝ, (cA * m k * x) / κ k = x * L k ^ 2 / c₀ := by
    filter_upwards [hmpos, hLpos] with k hm hl x
    simp only [κ]; field_simp
  refine ⟨?_, hκt, ?_⟩
  · refine budget_of_ratios hκpos ?_ ?_ ?_
    · have hr : Tendsto (fun k => T₁ k / κ k) atTop (𝓝 0) := by
        refine tendsto_zero_of_le_rpow hL (b := -(p₁ + a)) (C := C₁ / c₁) (by linarith) ?_ ?_
        · filter_upwards [hT₁0, hκpos] with k h1 h2; positivity
        · filter_upwards [hT₁, hκ, hκpos, hLpos] with k h1 h2 h3 hl
          have hlow : 0 < c₁ * exp (e * L k) * L k ^ (-a) := by positivity
          calc T₁ k / κ k ≤ C₁ * exp (e * L k) * L k ^ p₁ / (c₁ * exp (e * L k) * L k ^ (-a)) := by
                have : 0 ≤ C₁ * exp (e * L k) * L k ^ p₁ := by positivity
                exact (div_le_div_of_nonneg_right h1 h3.le).trans (div_le_div_of_nonneg_left this hlow h2)
            _ = C₁ / c₁ * L k ^ (-(-(p₁ + a))) := by
                rw [neg_neg, show p₁ + a = p₁ - (-a) by ring, rpow_sub hl]; field_simp
      filter_upwards [hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 4)), hκpos] with k h hk
      rw [div_lt_iff₀ hk] at h; linarith
    · refine tendsto_zero_of_le_rpow hL (b := -(p₂ + 2)) (C := C₂ / c₀) (by linarith) ?_ ?_
      · filter_upwards [hratio, hδ'0, hLpos] with k hr h0 hl
        rw [hr]; positivity
      · filter_upwards [hratio, hδ', hLpos] with k hr h1 hl
        rw [hr, neg_neg, rpow_add hl, rpow_two]
        calc δ' k * L k ^ 2 / c₀ ≤ C₂ * L k ^ p₂ * L k ^ 2 / c₀ := by gcongr
          _ = C₂ / c₀ * (L k ^ p₂ * L k ^ 2) := by ring
    · refine tendsto_zero_of_le_rpow hL (b := -(p₃ + 2)) (C := CA * C₃ / (cA * c₀)) (by linarith) ?_ ?_
      · filter_upwards [hκpos, hmpos] with k hk hm
        exact div_nonneg (by positivity) hk.le
      · filter_upwards [hratio, hε, hLpos] with k hr h1 hl
        have e1 : CA * m k * εb k ^ 2 / κ k = (CA / cA) * (cA * m k * εb k ^ 2 / κ k) := by
          field_simp
        rw [e1, hr, neg_neg, rpow_add hl, rpow_two]
        calc CA / cA * (εb k ^ 2 * L k ^ 2 / c₀) ≤ CA / cA * (C₃ * L k ^ p₃ * L k ^ 2 / c₀) := by gcongr
          _ = CA * C₃ / (cA * c₀) * (L k ^ p₃ * L k ^ 2) := by field_simp
  · refine tendsto_lin_ratio hL hA hB hc₁ he (a := a) ?_ ?_
    · filter_upwards [hN0, hκpos] with k h1 h2; positivity
    · filter_upwards [hN, hN0, hκ, hκpos, hLpos] with k h1 h0 h2 h3 hl
      have hlow : 0 < c₁ * exp (e * L k) * L k ^ (-a) := by positivity
      exact (div_le_div_of_nonneg_right h1 h3.le).trans
        (div_le_div_of_nonneg_left (h0.trans h1) hlow h2)

/-- **`cor:far`(b), budget (quasi-uniform designs)**: `n = e^{dL}` (`L = (1/d) log n`), `ρ = L^{-κ₃}`,
`δ = C'ρ log n`, `δ' = C_δρ log n`, `m ≥ c_m n L^{-(κ₁+2)d}`, `ε̄² ≤ C_ε L^{-2-η}` (`ε̄ = o(L^{-1})`),
`𝒩 = C_N L^{κ₃q}`, and `κ₃ > (κ₁+2)d + 3`. -/
theorem cor_far_budget_b {L n m δ δ' εb N : ℕ → ℝ} (hL : Tendsto L atTop atTop) {d q : ℕ} (hd : 1 ≤ d)
    {κ₁ κ₃ η cm C' Cδ Cε CN cA CA c₀ : ℝ} (hcm : 0 < cm) (hC' : 0 ≤ C') (hCδ : 0 ≤ Cδ) (hCε : 0 ≤ Cε)
    (hCN : 1 ≤ CN) (hcA : 0 < cA) (hCA : 0 ≤ CA) (hc₀ : 0 < c₀) (hη : 0 < η) (hκ₁ : 0 ≤ κ₁)
    (hκ₃ : (κ₁ + 2) * d + 3 < κ₃)
    (hn : ∀ k, n k = exp (d * L k)) (hm : ∀ k, cm * n k * L k ^ (-((κ₁ + 2) * d)) ≤ m k)
    (hδ : ∀ k, δ k = C' * L k ^ (-κ₃) * Real.log (n k)) (hδ' : ∀ k, δ' k = Cδ * L k ^ (-κ₃) * Real.log (n k))
    (hε : ∀ k, εb k ^ 2 ≤ Cε * L k ^ (-2 - η)) (hN : ∀ k, N k = CN * L k ^ (κ₃ * q)) :
    (∀ᶠ k in atTop, n k * δ k / 4 + cA * m k * δ' k + CA * m k * εb k ^ 2 ≤ cA * c₀ * m k / L k ^ 2 / 2) ∧
    Tendsto (fun k => cA * c₀ * m k / L k ^ 2) atTop atTop ∧
    Tendsto (fun k => Real.log (N k) / (cA * c₀ * m k / L k ^ 2)) atTop (𝓝 0) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hκd : 2 ≤ (κ₁ + 2) * d := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hκ₃0 : 0 < κ₃ := by linarith
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually_gt_atTop 0
  have hlogn : ∀ k, Real.log (n k) = d * L k := fun k => by rw [hn k, Real.log_exp]
  refine cor_far_budget_generic (T₁ := fun k => n k * δ k / 4) hL (c₁ := cA * c₀ * cm) (e := d)
    (a := (κ₁ + 2) * d + 2) (C₁ := C' * d / 4) (p₁ := 1 - κ₃) (C₂ := Cδ * d) (p₂ := 1 - κ₃) (C₃ := Cε)
    (p₃ := -2 - η) (A := Real.log CN) (B := κ₃ * q / 1) hcA hCA hc₀ (by positivity) hd0 (by positivity)
    (by positivity) hCε (Real.log_nonneg hCN) ?_ (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · positivity
  · filter_upwards [hLpos] with k hl
    have e1 : L k ^ (-((κ₁ + 2) * d + 2)) = L k ^ (-((κ₁ + 2) * d)) / L k ^ 2 := by
      rw [show -((κ₁ + 2) * d + 2) = -((κ₁ + 2) * d) - 2 by ring, rpow_sub hl, rpow_two]
    rw [e1, ← hn k]
    have := hm k
    calc cA * c₀ * cm * n k * (L k ^ (-((κ₁ + 2) * d)) / L k ^ 2)
        = cA * c₀ * (cm * n k * L k ^ (-((κ₁ + 2) * d))) / L k ^ 2 := by ring
      _ ≤ cA * c₀ * m k / L k ^ 2 := by gcongr
  · filter_upwards [hLpos] with k hl
    rw [hδ k, hlogn k, hn k]; positivity
  · filter_upwards [hLpos] with k hl
    rw [hδ k, hlogn k, ← hn k, show (1 - κ₃) = -κ₃ + 1 by ring, rpow_add hl, rpow_one]
    apply le_of_eq; ring
  · filter_upwards [hLpos] with k hl
    rw [hδ' k, hlogn k]; positivity
  · filter_upwards [hLpos] with k hl
    rw [hδ' k, hlogn k, show (1 - κ₃) = -κ₃ + 1 by ring, rpow_add hl, rpow_one]
    apply le_of_eq; ring
  · exact Eventually.of_forall hε
  · filter_upwards [hL.eventually_ge_atTop 1] with k hl1
    rw [hN k]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hCN (one_le_rpow hl1 (by positivity)))
  · filter_upwards [hLpos] with k hl
    rw [hN k, Real.log_mul (by linarith) (rpow_pos_of_pos hl _).ne', Real.log_rpow hl, div_one]
    have := (Real.log_le_sub_one_of_pos hl)
    have : 0 ≤ κ₃ * q := by positivity
    nlinarith

/-- **`cor:far`(c), budget (measurement error)**: `log n = 2β₀L` (`N_n = e^L`), `ρ = N_n^d n^{-1}L^{-κ₃}`,
`δ = C'ρ log n`, `δ' = C_δρ log n`, `m ≥ c_m N_n^d L^{-(κ₁+2)d}`, `ε̄² ≤ C_ε L^{-2-η}`, `0 ≤ log 𝒩 ≤ C_N log n`
(`𝒩 = n^C`), `d < 2β₀`, `κ₃ > (κ₁+2)d + 3`. -/
theorem cor_far_budget_c {L n m δ δ' εb N ρ : ℕ → ℝ} (hL : Tendsto L atTop atTop) {d : ℕ} (hd : 1 ≤ d)
    {β₀ κ₁ κ₃ η cm C' Cδ Cε CN cA CA c₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (hcm : 0 < cm) (hC' : 0 ≤ C')
    (hCδ : 0 ≤ Cδ) (hCε : 0 ≤ Cε) (hCN : 0 ≤ CN) (hcA : 0 < cA) (hCA : 0 ≤ CA) (hc₀ : 0 < c₀) (hη : 0 < η)
    (hκ₁ : 0 ≤ κ₁) (hκ₃ : (κ₁ + 2) * d + 3 < κ₃)
    (hn : ∀ k, n k = exp (2 * β₀ * L k)) (hρ : ∀ k, ρ k = exp (d * L k) / n k * L k ^ (-κ₃))
    (hm : ∀ k, cm * exp (d * L k) * L k ^ (-((κ₁ + 2) * d)) ≤ m k)
    (hδ : ∀ k, δ k = C' * ρ k * Real.log (n k)) (hδ' : ∀ k, δ' k = Cδ * ρ k * Real.log (n k))
    (hε : ∀ k, εb k ^ 2 ≤ Cε * L k ^ (-2 - η))
    (hN0 : ∀ k, 0 ≤ Real.log (N k)) (hN : ∀ k, Real.log (N k) ≤ CN * Real.log (n k)) :
    (∀ᶠ k in atTop, n k * δ k / 4 + cA * m k * δ' k + CA * m k * εb k ^ 2 ≤ cA * c₀ * m k / L k ^ 2 / 2) ∧
    Tendsto (fun k => cA * c₀ * m k / L k ^ 2) atTop atTop ∧
    Tendsto (fun k => Real.log (N k) / (cA * c₀ * m k / L k ^ 2)) atTop (𝓝 0) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β₀ := by linarith
  have hκd : 2 ≤ (κ₁ + 2) * d := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hκ₃0 : 0 < κ₃ := by linarith
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually_gt_atTop 0
  have hlogn : ∀ k, Real.log (n k) = 2 * β₀ * L k := fun k => by rw [hn k, Real.log_exp]
  have hnpos : ∀ k, 0 < n k := fun k => by rw [hn k]; positivity
  have hratio1 : ∀ k, 0 < L k → exp (d * L k) / n k ≤ 1 := by
    intro k hl
    rw [div_le_one (hnpos k), hn k]; exact exp_le_exp.2 (by nlinarith)
  refine cor_far_budget_generic (T₁ := fun k => n k * δ k / 4) hL (c₁ := cA * c₀ * cm) (e := d)
    (a := (κ₁ + 2) * d + 2) (C₁ := C' * (2 * β₀) / 4) (p₁ := 1 - κ₃) (C₂ := Cδ * (2 * β₀)) (p₂ := 1 - κ₃)
    (C₃ := Cε) (p₃ := -2 - η) (A := 0) (B := CN * (2 * β₀)) hcA hCA hc₀ (by positivity) hd0 (by positivity)
    (by positivity) hCε le_rfl (by positivity) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    (Eventually.of_forall hN0) ?_
  · filter_upwards [hLpos] with k hl
    have e1 : L k ^ (-((κ₁ + 2) * d + 2)) = L k ^ (-((κ₁ + 2) * d)) / L k ^ 2 := by
      rw [show -((κ₁ + 2) * d + 2) = -((κ₁ + 2) * d) - 2 by ring, rpow_sub hl, rpow_two]
    rw [e1]
    have := hm k
    calc cA * c₀ * cm * exp (d * L k) * (L k ^ (-((κ₁ + 2) * d)) / L k ^ 2)
        = cA * c₀ * (cm * exp (d * L k) * L k ^ (-((κ₁ + 2) * d))) / L k ^ 2 := by ring
      _ ≤ cA * c₀ * m k / L k ^ 2 := by gcongr
  · filter_upwards [hLpos] with k hl
    rw [hδ k, hρ k, hlogn k]; have := hnpos k; positivity
  · filter_upwards [hLpos] with k hl
    rw [hδ k, hρ k, hlogn k, show (1 - κ₃) = -κ₃ + 1 by ring, rpow_add hl, rpow_one]
    have := hnpos k
    apply le_of_eq; field_simp
  · filter_upwards [hLpos] with k hl
    rw [hδ' k, hρ k, hlogn k]; have := hnpos k; positivity
  · filter_upwards [hLpos] with k hl
    rw [hδ' k, hρ k, hlogn k, show (1 - κ₃) = -κ₃ + 1 by ring, rpow_add hl, rpow_one]
    have h1 := hratio1 k hl
    have h0 : 0 ≤ exp (d * L k) / n k := by have := hnpos k; positivity
    have : 0 ≤ Cδ * L k ^ (-κ₃) * (2 * β₀ * L k) := by positivity
    calc Cδ * (exp (d * L k) / n k * L k ^ (-κ₃)) * (2 * β₀ * L k)
        = (exp (d * L k) / n k) * (Cδ * L k ^ (-κ₃) * (2 * β₀ * L k)) := by ring
      _ ≤ 1 * (Cδ * L k ^ (-κ₃) * (2 * β₀ * L k)) := by gcongr
      _ = Cδ * (2 * β₀) * (L k ^ (-κ₃) * L k) := by ring
  · exact Eventually.of_forall hε
  · exact Eventually.of_forall fun k => by
      have := hN k; rw [hlogn k] at this; linarith


/-! ## Assembly of `cor:far` from `prop:far` (class 2) -/

/-- The data of `prop:far` at one sample size: the cover, the brackets (FR1), the separation (FR3) and the
affinity bound `hAff` (named hypothesis of `prop_far`: `lem:nlaffinity` with the statistic of `lem:far-sparse` /
`lem:nlsparse`, i.e. (FR2)). In the settings of `cor:far` the bracket fields are provided by `lem:far-brackets` /
`lem:nlbrackets` (`far_brackets_i_matrix`, `far_brackets_iii` in `R1AnalysisBrackets`; on grids, `far_brackets_ii` and
`far_brackets_ii_matrix` in `FarBracketsGrid`; with noise `nlbrackets_FR1`), and `hsep` by `far_lattice` and the band condition. -/
structure FarData (Θ ι κ' : Type*) (cA CA c₀ : ℝ) where
  n : ℕ
  s : Finset ι
  hs : s.Nonempty
  Θfar : Set Θ
  cube : ι → Set Θ
  hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q
  S₀ : Matrix (Fin n) (Fin n) ℝ
  Sig : Θ → Matrix (Fin n) (Fin n) ℝ
  Sm : ι → Matrix (Fin n) (Fin n) ℝ
  Sp : ι → Matrix (Fin n) (Fin n) ℝ
  hSig : ∀ θ, (Sig θ).PosDef
  hSm : ∀ Q, (Sm Q).PosDef
  hSp : ∀ Q, (Sp Q).PosDef
  δ : ℝ
  δ' : ℝ
  εbar : ℝ
  L : ℝ
  hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef
  hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sp Q - Sig θ).PosSemidef
  hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - Sp Q).PosSemidef
  K : Finset κ'
  xp : ι → κ' → ℝ
  xc : ι → κ' → ℝ
  hδ' : ∀ Q ∈ s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ'
  hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1
  hAff : ∀ Q ∈ s, ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Sp Q) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-(cA * ∑ k ∈ K, min (xp Q k ^ 2) 1 - CA * (2 * K.card) * εbar ^ 2)))

namespace FarData

variable {Θ ι κ' : Type*} {cA CA c₀ : ℝ}

/-- `P_{p₀}(sup_{far} L_n ≥ -t)`, written with densities. -/
noncomputable def prob (F : FarData Θ ι κ' cA CA c₀) (t : ℝ) : ℝ≥0∞ :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussDens F.S₀ x))
    {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens F.S₀ x) ≤
      ⨆ θ ∈ F.Θfar, ENNReal.ofReal (gaussDens (F.Sig θ) x)}

/-- `κₙ = c_A c₀ m/L²`, `m = 2#𝒦`. -/
noncomputable def kap (F : FarData Θ ι κ' cA CA c₀) : ℝ := cA * c₀ * (2 * F.K.card) / F.L ^ 2

/-- The budget of `prop:far`. -/
def budget (F : FarData Θ ι κ' cA CA c₀) : Prop :=
  F.n * F.δ / 4 + cA * (2 * F.K.card) * F.δ' + CA * (2 * F.K.card) * F.εbar ^ 2 ≤ F.kap / 2

end FarData

/-- **`cor:far`** (class 2: from `prop_far`, whose named hypothesis is the affinity bound `hAff`, and the bracket and
separation fields of `FarData`): along a sequence of `FarData` satisfying the budget eventually, with `κ → ∞` and
`log 𝒩 = o(κ)` (`𝒩 = #s`; these three are `cor_far_budget_a/_b/_c`), eventually
`P(sup_far L_n ≥ -t) ≤ 𝒩 e^{t/2 - κ/2}` for every `t`, and `P(sup_far L_n ≥ -κ/2) → 0`. With `κ ≍` the paper's `κ`,
this is the bound `𝒩e^{t/2-cκ}` of `cor:far` (`c = c_A c₀ c_m/2`, `c_m` the constant of `m ≳ ...`). -/
theorem cor_far {Θ ι κ' : Type*} {cA CA c₀ : ℝ} (hcA : 0 ≤ cA) (F : ℕ → FarData Θ ι κ' cA CA c₀)
    (hbud : ∀ᶠ k in atTop, (F k).budget) (hκ : Tendsto (fun k => (F k).kap) atTop atTop)
    (hlog : Tendsto (fun k => Real.log ((F k).s.card) / (F k).kap) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, ∀ t : ℝ, (F k).prob t ≤ ENNReal.ofReal ((F k).s.card * exp (t / 2 - (F k).kap / 2))) ∧
    Tendsto (fun k => (F k).prob ((F k).kap / 2)) atTop (𝓝 0) := by
  have hmain : ∀ k, (F k).budget → ∀ t : ℝ,
      (F k).prob t ≤ ENNReal.ofReal ((F k).s.card * exp (t / 2 - (F k).kap / 2)) := by
    intro k hb t
    set G := F k
    have h := prop_far G.s G.hs G.Θfar G.cube G.hcover G.S₀ G.Sig G.Sm G.Sp G.hSig G.hSm G.hSp G.δ G.δ' cA CA
      G.εbar c₀ G.L t hcA G.hbr1 G.hbr2 G.hbrδ G.K G.xp G.xc G.hδ' G.hsep G.hAff
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have := (far_rhs_le (G.s.card) G.n G.δ G.δ' cA CA G.εbar c₀ G.L (2 * G.K.card) t (by positivity)
      (by simpa [FarData.budget, FarData.kap] using hb)).1
    simpa [FarData.kap, mul_div_assoc] using this
  refine ⟨hbud.mono fun k hb => hmain k hb, ?_⟩
  have hN1 : ∀ k, (1 : ℝ) ≤ (F k).s.card := fun k => by exact_mod_cast (F k).hs.card_pos
  have hlim := far_tendsto_zero (fun k => ((F k).s.card : ℝ)) (fun k => (F k).kap) hN1 hκ hlog
  have hlim' : Tendsto (fun k => ENNReal.ofReal ((F k).s.card * exp (-(F k).kap / 4))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hbud] with k hb
  refine (hmain k hb _).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (le_of_eq (by ring))) (by positivity)

end GaussianLean
