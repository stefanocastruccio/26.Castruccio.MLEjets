import Mathlib
import GaussianLean.Elementary.BandTransfer

/-!
# Exponent and rate bookkeeping of the unknown-smoothness far/near split with noise and on grids
(paper: Supplement `cor:far`, `prop:nlbeta`, `lem:nlsparse`, `ass:nlregular`; risk item H2)

Audit of the rate computations in `cor:far`(a),(c) (`supp/tool_far.tex` l.227–262), the remark after it
(nuisance on grids), `lem:nlsparse`(a) and the proof of `prop:nlbeta` (`supp/part2.tex` l.566 ff.).
Throughout `L = log N_n`, `N_n = n^{1/(2β₀)}`, so `log n = 2β₀L`; on grids `L = log(1/h)`.

* `lowfreq_exponent_iff`: the low-frequency term of `gd-lem:close` in `prop:nlbeta`(a),
  `(hΩ)^{2m+2}λ^dK'^{2d} ≤ n^{-(2m+2)δ₀+cd+d/β₀}` with `λ = n^c`, `δ₀ = 1/d - 1/(2β₀) - c`, is a negative power
  of `n` for some `c ∈ (0, 1/d - 1/(2β₀))` **iff** `(m+1)(1/d - 1/(2β₀)) > d/(2β₀)`: the condition of
  `lem:nlsparse`(a) is exactly sharp.
* `nlregular_m_condition`, `nlregular_K_rate`: `ass:nlregular`'s `2d/(m+1+d) < 1 - d/(2β)` is equivalent to
  `(m+1)(1/d - 1/(2β)) > 1 + d/(2β)` (as claimed in the proof of `prop:nlbeta`(a)) and gives
  `1/(2β) < (1-a)/d`, `a = 2d/(m+1+d)`, i.e. `K' = N_n/M ≤ r_n^{-1+a}` (proof of `prop:nlregular`).
* `noise_ratio_identity`: the noise cut-off `n^{-1}K^{2β₀} = M^{-2β₀}` for `K = N_n/M`, used with `M` fixed
  (`K' ≍ N_n/M`, `ε_W² ≤ CM^{-2β₀}`) and with `M = M_n = L^{κ₁}` (`ε'_n = CM_n^{-2β₀}` in `cor:far`(c)).
* `logK_ge_half`, `sep_threshold`: in `cor:far`(b),(c), `log K = L - κ₁ log L ≥ L/2` eventually, so
  `|β - β₀| ≥ C₀/L` with `C₀ ≥ 2` implies `|β - β₀| ≥ 1/log K` (the band condition applies at scale `K`).
* `v3_rate_four`, `v3_rate_sup`, `noise_decouple_rate`: (V3) of the near region,
  `N_n^{-d}(log n)^4 → 0`, `N_n^{-d/2} log n → 0` (hence `Δ_{ββ}L → 0`), and the noise/signal decoupling
  `N_n^d/n → 0` exactly when `d < 2β₀`.
* `log_one_add_sq_le`, `log_one_add_sq_le_two_log`, `near_ratio_bounded`: the spectral-ratio paragraph:
  on `|β-β₀| < 2C₀/L`, `|ω| ≤ n^{C_A}`, `|β - β₀| log(1+|ω|²) ≤ 2C₀(log 2 + 4β₀C_A)`, and
  `log(1+|ω|²) ≤ 2 log(1+|ω|)` (so `f_p/f₀ ≤ C(1+|ω|)^{κ_n}`, `κ_n = 4C₀/L`).
* `tail_rate`: the truncation tail `n·A^{d-2β₀+2κ_n} → 0`, `A = n^{C_A}`, `κ_n = 4C₀/L`, whenever
  `C_A(2β₀ - d) > 1`.
* `grid_Rh_rate`: `cor:far`(a), `Rh ≤ L^{-8}` for `R = ⌈L²⌉ ≤ L² + 1`, `h = e^{-L}`.
* `grid_nuisance_transfer`: the remark after `cor:far` (nuisance on grids): with
  `|log f_{ϑ,η,h} - log f_{ϑ,η₀,h}| ≤ Ch^{γ'}`, the band condition at `(ϑ, η₀)` with constant `c` gives it at
  `(ϑ, η)` with constant `c/2` for all `|β - β₀| ≥ 1/L`, for small `h` (from `GaussianLean.band_transfer`).

No error was found: every rate holds with the stated orders; the condition on `m` in `lem:nlsparse`(a) is
necessary and sufficient for the low-frequency term, and `ass:nlregular`'s condition implies it with room.
-/

open Real Filter Topology MeasureTheory

namespace MLEJets.NlBetaExp

/-! ### The low-frequency exponent (`lem:nlsparse`(a), `prop:nlbeta`(a)) -/

/-- The low-frequency exponent `cd + d/β₀ - (2m+2)δ₀`, `δ₀ = 1/d - 1/(2β₀) - c`, is negative for some
admissible `c` iff `(m+1)(1/d - 1/(2β₀)) > d/(2β₀)` (with `1/d > 1/(2β₀)`). -/
theorem lowfreq_exponent_iff {d β₀ m : ℝ} (hd : 0 < d) (hβ : 0 < β₀) (hm : 0 ≤ m + 1) :
    (∃ c, 0 < c ∧ c < 1 / d - 1 / (2 * β₀) ∧
        c * d + d / β₀ - (2 * m + 2) * (1 / d - 1 / (2 * β₀) - c) < 0) ↔
      (0 < 1 / d - 1 / (2 * β₀) ∧ d / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) := by
  set a := 1 / d - 1 / (2 * β₀) with ha
  have hdb : d / β₀ = 2 * (d / (2 * β₀)) := by field_simp
  constructor
  · rintro ⟨c, hc, hca, hneg⟩
    refine ⟨hc.trans hca, ?_⟩
    have h1 : 0 ≤ (2 * m + 2) * c := mul_nonneg (by linarith) hc.le
    have h2 : 0 < c * d := mul_pos hc hd
    nlinarith
  · rintro ⟨ha0, hgap⟩
    set g := (2 * m + 2) * a - d / β₀ with hg
    have hg0 : 0 < g := by rw [hg, hdb]; nlinarith
    have hD : 0 < 2 * m + 2 + d := by linarith
    refine ⟨min (a / 2) (g / (2 * (2 * m + 2 + d))), lt_min (by linarith) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have hc2 : min (a / 2) (g / (2 * (2 * m + 2 + d))) * (2 * m + 2 + d) ≤ g / 2 := by
      calc _ ≤ g / (2 * (2 * m + 2 + d)) * (2 * m + 2 + d) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
        _ = g / 2 := by field_simp
    nlinarith

/-- `ass:nlregular`: `2d/(m+1+d) < 1 - d/(2β)` gives `(m+1)(1/d - 1/(2β)) > 1 + d/(2β)`. -/
theorem nlregular_m_condition {d β m : ℝ} (hd : 0 < d) (hβ : 0 < β) (hmd : 0 < m + 1 + d)
    (h : 2 * d / (m + 1 + d) < 1 - d / (2 * β)) :
    1 + d / (2 * β) < (m + 1) * (1 / d - 1 / (2 * β)) := by
  rw [div_lt_iff₀ hmd] at h
  have hda : d * (1 / d - 1 / (2 * β)) = 1 - d / (2 * β) := by field_simp
  have h' : d * 2 < d * ((1 / d - 1 / (2 * β)) * (m + 1 + d)) := by
    rw [← hda] at h; linarith [h, show d * (1 / d - 1 / (2 * β)) * (m + 1 + d)
      = d * ((1 / d - 1 / (2 * β)) * (m + 1 + d)) by ring]
  have h2 := lt_of_mul_lt_mul_left h' hd.le
  nlinarith [hda]

/-- `ass:nlregular` gives `1/(2β) < (1 - a)/d`, `a = 2d/(m+1+d)`: `K' = N_n/M ≤ r_n^{-1+a}`. -/
theorem nlregular_K_rate {d β m : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (h : 2 * d / (m + 1 + d) < 1 - d / (2 * β)) :
    1 / (2 * β) < (1 - 2 * d / (m + 1 + d)) / d := by
  rw [lt_div_iff₀ hd]
  have : 1 / (2 * β) * d = d / (2 * β) := by ring
  linarith

/-! ### The noise cut-off -/

/-- `n^{-1}(N_n/M)^{2β₀} = M^{-2β₀}` for `N_n = n^{1/(2β₀)}`. -/
theorem noise_ratio_identity {n M β₀ : ℝ} (hn : 0 < n) (hM : 0 < M) (hβ : 0 < β₀) :
    n⁻¹ * (n ^ (1 / (2 * β₀)) / M) ^ (2 * β₀) = M ^ (-(2 * β₀)) := by
  rw [div_rpow (rpow_nonneg hn.le _) hM.le, ← rpow_mul hn.le,
    show 1 / (2 * β₀) * (2 * β₀) = 1 by field_simp, rpow_one, rpow_neg hM.le]
  field_simp

/-! ### The band scale in `cor:far`(b),(c) -/

/-- `log K = L - κ₁ log L ≥ L/2` eventually. -/
theorem logK_ge_half {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : Tendsto L l atTop) (κ₁ : ℝ) :
    ∀ᶠ k in l, L k / 2 ≤ L k - κ₁ * Real.log (L k) := by
  have ho := Real.isLittleO_log_id_atTop
  have hc : (0 : ℝ) < 1 / (2 * (|κ₁| + 1)) := by positivity
  have hev := (ho.def hc).and (eventually_ge_atTop (0 : ℝ))
  filter_upwards [hL.eventually hev] with k ⟨hk, hk0⟩
  simp only [Real.norm_eq_abs, id] at hk
  rw [abs_of_nonneg hk0] at hk
  have h1 : κ₁ * Real.log (L k) ≤ |κ₁| * |Real.log (L k)| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |κ₁| * |Real.log (L k)| ≤ |κ₁| * (1 / (2 * (|κ₁| + 1)) * L k) :=
    mul_le_mul_of_nonneg_left hk (abs_nonneg _)
  have h3 : |κ₁| * (1 / (2 * (|κ₁| + 1)) * L k) ≤ L k / 2 := by
    have : |κ₁| / (|κ₁| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |κ₁| * (1 / (2 * (|κ₁| + 1)) * L k) = (|κ₁| / (|κ₁| + 1)) * (L k / 2) := by
          field_simp
      _ ≤ 1 * (L k / 2) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = L k / 2 := one_mul _
  linarith

/-- With `log K ≥ L/2` and `C₀ ≥ 2`: `1/log K ≤ C₀/L`, so `|β-β₀| ≥ C₀/L` gives `|β-β₀| ≥ 1/log K`. -/
theorem sep_threshold {L lK C₀ : ℝ} (hL : 0 < L) (hK : L / 2 ≤ lK) (hC : 2 ≤ C₀) :
    1 / lK ≤ C₀ / L := by
  have hlK : 0 < lK := by linarith
  calc 1 / lK ≤ 1 / (L / 2) := one_div_le_one_div_of_le (by linarith) hK
    _ = 2 / L := by field_simp
    _ ≤ C₀ / L := div_le_div_of_nonneg_right hC hL.le

/-! ### (V3) rates and decoupling in the near region -/

/-- `N_n^{-d}(log n)^4 = e^{-dL}(2β₀L)^4 → 0`. -/
theorem v3_rate_four {d β₀ : ℝ} (hd : 0 < d) :
    Tendsto (fun L : ℝ => exp (-(d * L)) * (2 * β₀ * L) ^ 4) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 d hd).const_mul ((2 * β₀) ^ 4)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, neg_mul]
  ring

/-- `N_n^{-d/2} log n = e^{-dL/2}·2β₀L → 0` (so also `Δ_{ββ}L → 0` with `Δ_{ββ} ≍ N_n^{-d/2}`). -/
theorem v3_rate_sup {d β₀ : ℝ} (hd : 0 < d) :
    Tendsto (fun L : ℝ => exp (-(d / 2 * L)) * (2 * β₀ * L)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (d / 2) (by linarith)).const_mul
    (2 * β₀)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with L
  rw [rpow_one, neg_mul]
  ring

/-- Decoupling of the noise variance: `N_n^d/n = e^{(d-2β₀)L} → 0` when `d < 2β₀`. -/
theorem noise_decouple_rate {d β₀ : ℝ} (h : d < 2 * β₀) :
    Tendsto (fun L : ℝ => exp (d * L) / exp (2 * β₀ * L)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun L : ℝ => (d - 2 * β₀) * L) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  refine (tendsto_exp_atBot.comp hlin).congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp]
  rw [← exp_sub]; ring_nf

/-! ### The spectral ratio on the near region -/

/-- `log(1+r²) ≤ log 2 + 2C_A log n` for `0 ≤ r ≤ n^{C_A}`, `n ≥ 1`, `C_A ≥ 0`. -/
theorem log_one_add_sq_le {r n CA : ℝ} (hr : 0 ≤ r) (hn : 1 ≤ n) (hCA : 0 ≤ CA) (hrA : r ≤ n ^ CA) :
    Real.log (1 + r ^ 2) ≤ Real.log 2 + 2 * CA * Real.log n := by
  have hA1 : 1 ≤ n ^ CA := one_le_rpow hn hCA
  have hle : 1 + r ^ 2 ≤ 2 * (n ^ CA) ^ 2 := by nlinarith
  have hApos : 0 < n ^ CA := by linarith
  calc Real.log (1 + r ^ 2) ≤ Real.log (2 * (n ^ CA) ^ 2) := Real.log_le_log (by positivity) hle
    _ = Real.log 2 + 2 * CA * Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow (by linarith)]
      push_cast; ring

/-- `log(1+r²) ≤ 2 log(1+r)` for `r ≥ 0`. -/
theorem log_one_add_sq_le_two_log {r : ℝ} (hr : 0 ≤ r) :
    Real.log (1 + r ^ 2) ≤ 2 * Real.log (1 + r) := by
  have h := Real.log_pow (1 + r) 2
  push_cast at h
  rw [← h]
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- The spectral-ratio paragraph of `prop:nlbeta`: on `|β-β₀| < 2C₀/L` with `log n = 2β₀L`, `L ≥ 1`,
and `|ω| ≤ n^{C_A}`, `|β-β₀| log(1+|ω|²) ≤ 2C₀(log 2 + 4β₀C_A)`. -/
theorem near_ratio_bounded {b L C₀ β₀ r n CA : ℝ} (hL : 1 ≤ L) (hb : |b| < 2 * C₀ / L)
    (hlogn : Real.log n = 2 * β₀ * L) (hr : 0 ≤ r) (hn : 1 ≤ n) (hCA : 0 ≤ CA) (hrA : r ≤ n ^ CA) :
    |b| * Real.log (1 + r ^ 2) ≤ 2 * C₀ * (Real.log 2 + 4 * β₀ * CA) := by
  have hL0 : 0 < L := by linarith
  have hC : 0 < C₀ := by
    have : 0 < 2 * C₀ / L := lt_of_le_of_lt (abs_nonneg b) hb
    have := (div_pos_iff.mp this)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  have hlog0 : 0 ≤ Real.log (1 + r ^ 2) := Real.log_nonneg (by nlinarith)
  have hlog := log_one_add_sq_le hr hn hCA hrA
  rw [hlogn] at hlog
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc |b| * Real.log (1 + r ^ 2) ≤ 2 * C₀ / L * (Real.log 2 + 2 * CA * (2 * β₀ * L)) :=
        mul_le_mul hb.le hlog hlog0 (by positivity)
    _ = 2 * C₀ * Real.log 2 / L + 2 * C₀ * (4 * β₀ * CA) := by field_simp; ring
    _ ≤ 2 * C₀ * Real.log 2 + 2 * C₀ * (4 * β₀ * CA) := by
        gcongr
        exact div_le_self (by positivity) hL
    _ = 2 * C₀ * (Real.log 2 + 4 * β₀ * CA) := by ring

/-- The truncation tail of (K): `n·A^{d-2β₀+2κ_n} = exp(2β₀L(1 + C_A(d - 2β₀ + 8C₀/L))) → 0` for
`A = n^{C_A}`, `κ_n = 4C₀/L`, whenever `C_A(2β₀ - d) > 1`. -/
theorem tail_rate {d β₀ C₀ CA : ℝ} (hβ : 0 < β₀) (hCA : 1 < CA * (2 * β₀ - d)) :
    Tendsto (fun L : ℝ => exp (2 * β₀ * L * (1 + CA * (d - 2 * β₀ + 8 * C₀ / L)))) atTop (𝓝 0) := by
  have hneg : 2 * β₀ * (1 + CA * (d - 2 * β₀)) < 0 := by
    have : 1 + CA * (d - 2 * β₀) < 0 := by nlinarith
    nlinarith
  have hlin : Tendsto (fun L : ℝ => 2 * β₀ * (1 + CA * (d - 2 * β₀)) * L + 16 * β₀ * C₀ * CA)
      atTop atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg hneg)
  refine (tendsto_exp_atBot.comp hlin).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp]
  congr 1
  field_simp
  ring

/-! ### Grids -/

/-- `cor:far`(a): `Rh ≤ L^{-8}` eventually, for `R ≤ L² + 1`, `h = e^{-L}`. -/
theorem grid_Rh_rate : ∀ᶠ L : ℝ in atTop, (L ^ 2 + 1) * exp (-L) ≤ L ^ (-(8 : ℝ)) := by
  have h10 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 1 one_pos
  have h8 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 1 one_pos
  have hs := h10.add h8
  rw [add_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with L hL hL0
  have hL8 : 0 < L ^ (8 : ℝ) := rpow_pos_of_pos hL0 _
  have e10 : L ^ (10 : ℝ) = L ^ (8 : ℝ) * L ^ 2 := by
    rw [show (10 : ℝ) = 8 + ((2 : ℕ) : ℝ) by norm_num, rpow_add hL0, rpow_natCast]
  simp only [neg_mul, one_mul] at hL
  rw [rpow_neg hL0.le, ← one_div, le_div_iff₀ hL8]
  rw [e10] at hL
  nlinarith [exp_pos (-L)]

/-- The remark after `cor:far` (nuisance on grids): if the band condition holds at `(ϑ, η₀)`,
`inf_a ∫_{B_h} min{(y - a)², 1} ≥ c·min{(β-β₀)², 1}`, and `|x - y| ≤ C h^{γ'} = C e^{-γ'L}` on the band
(`x`, `y` the log-ratios at `η` and `η₀`, `μ` the normalised band measure), then for `L = log(1/h)` large
the band condition holds at `(ϑ, η)` with constant `c/2`, for every `|β - β₀| ≥ 1/L`. -/
theorem grid_nuisance_transfer {X : Type*} [MeasurableSpace X] {c C γ μX : ℝ} (hc : 0 < c)
    (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ (μ : Measure X) [IsFiniteMeasure μ] (x y : X → ℝ), Measurable x → Measurable y →
      μ.real Set.univ ≤ μX → (∀ w, |x w - y w| ≤ C * exp (-(γ * L))) → ∀ b : ℝ, 1 / L ≤ |b| →
      c * min (b ^ 2) 1 ≤ (⨅ a : ℝ, ∫ w, min ((y w - a) ^ 2) 1 ∂μ) →
      c / 2 * min (b ^ 2) 1 ≤ ⨅ a : ℝ, ∫ w, min ((x w - a) ^ 2) 1 ∂μ := by
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 γ hγ
  have hK : 0 < c / (4 * (|C| + 1) * (|μX| + 1)) := by positivity
  filter_upwards [h2.eventually (gt_mem_nhds hK), eventually_ge_atTop (1 : ℝ)] with L hL hL1
  intro μ _ x y hx hy hμ hxy b hb hband
  have hL0 : 0 < L := by linarith
  have hE : 0 < exp (-(γ * L)) := exp_pos _
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, neg_mul] at hL
  -- `min(b², 1) ≥ 1/L²`
  have hb2 : 1 / L ^ 2 ≤ min (b ^ 2) 1 := by
    refine le_min ?_ ?_
    · have h0 : 0 ≤ 1 / L := by positivity
      have : (1 / L) ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ h0 hb 2
      rw [sq_abs] at this; simpa [div_pow] using this
    · rw [div_le_one (by positivity)]; nlinarith
  have hμ0 : 0 ≤ μ.real Set.univ := measureReal_nonneg
  -- the smallness condition of `band_transfer`
  have hsmall : 2 * (C * exp (-(γ * L))) * μ.real Set.univ ≤ c / 2 * min (b ^ 2) 1 := by
    have hA : 2 * (C * exp (-(γ * L))) * μ.real Set.univ
        ≤ 2 * (|C| + 1) * (|μX| + 1) * exp (-(γ * L)) := by
      have h1 : C * exp (-(γ * L)) ≤ (|C| + 1) * exp (-(γ * L)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hE.le
      have h3 : μ.real Set.univ ≤ |μX| + 1 := by linarith [le_abs_self μX]
      have h4 : 0 ≤ (|C| + 1) * exp (-(γ * L)) := by positivity
      calc 2 * (C * exp (-(γ * L))) * μ.real Set.univ
          ≤ 2 * ((|C| + 1) * exp (-(γ * L))) * μ.real Set.univ := by gcongr
        _ ≤ 2 * ((|C| + 1) * exp (-(γ * L))) * (|μX| + 1) := by gcongr
        _ = _ := by ring
    have hB : 2 * (|C| + 1) * (|μX| + 1) * exp (-(γ * L)) ≤ c / 2 * (1 / L ^ 2) := by
      have hL2 : 0 < L ^ 2 := by positivity
      have hlt : L ^ 2 * exp (-(γ * L)) * (4 * (|C| + 1) * (|μX| + 1)) ≤ c := by
        have hpos : 0 < 4 * (|C| + 1) * (|μX| + 1) := by positivity
        have := (lt_div_iff₀ hpos).mp hL
        linarith
      rw [mul_one_div, le_div_iff₀ hL2]
      nlinarith
    calc _ ≤ _ := hA
      _ ≤ c / 2 * (1 / L ^ 2) := hB
      _ ≤ c / 2 * min (b ^ 2) 1 := by gcongr
  exact GaussianLean.band_transfer hx hy hxy hband hsmall

end MLEJets.NlBetaExp
