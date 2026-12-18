import Mathlib
import GaussianLean.Lattice.RadialRates

/-!
# Exponent and constant bookkeeping of the nugget verification (paper: Supplement `thm:nugget`, `sec:nuggetlan`)

Audit of the measurement-error rate computations in the proof of `thm:nugget` (`supp/part2.tex` l.22–44) and
of the general-design verification of `sec:nuggetlan`. The noise frequency is `N` with `h^d N^{2β} ≍ 1` on grids
(`N_h ≍ h^{-d/(2β)}`), resp. `n N^{-2β} = 1` for general designs; the signal fraction is
`φ_h = min{1, (N/|ω|)^{2β}}` and the jet envelopes are `m_a = |ω|^{-γ_a}`, `0 ≤ γ_a ≤ d/2 < β`.

* `e4_identity`, `e4_le`, `e4_chain`: clause (e4) of the envelope system. The paper's chain
  `m_aφ_h ≤ Ch^{γ_a}(N_hh)^{2β} ≤ Ch^{d/2}Δ_{aa}^{-1}` is the exact identity
  `h^γ (Nh)^{2β} N^{γ-d/2} = h^{d/2} (Nh)^{γ+2β-d/2}`, so (e4) holds as soon as `Nh ≤ 1` (a consequence of `2β > d`),
  for every `γ ∈ [0, d/2]` (boundary order included, with `J_aa ≥ c`), with a constant independent of `δ`.
* `noiseFreq_mul_h_tendsto`: `N_h h = K h^{1-d/(2β)} → 0` exactly when `2β > d`.
* `tail_int`: `∫_N^∞ r^{a-1}(N/r)^p dr = N^a/(p-a)` for `a < p`; this gives the tail estimates
  `∫_{C_h}m_a^2φ_h ≍ ∫_{|ω|≤N}m_a^2` (`2β+2γ > d`), the part of `(a)` above `N`, the part of the decoupling integral
  above `N` (`2β+γ > d`), the general-design tail `∫_{|ω|>N_n}w_γ^2 nf ≤ CN_n^{d-2γ}` (`n = N_n^{2β}`), and the
  `O(1)` boundary-order tail (`a = 0`, value `1/(2β)`).
* `decouple_low`, `decouple_ratio_identity`, `decouple_ratio_le`: the decoupling `(b)`:
  `∫|s_εs_a| ≤ CN^{d-γ}` and the ratio to `(J_εε J_aa)^{1/2}` is at most `C(Nh)^{d/2}`.
* `matern_d4_const`, `matern_d4_noise_ratio`: the Matérn `d = 4` constants `|D|β² log N/(16π²)` and the factor `β/2`.
* `ou_noise_constant`: the Ornstein–Uhlenbeck constant `2^{5/2}σ_εφ^{3/2}` of the main text from the Whittle integral.

No error was found: every inequality holds for all `γ_a ∈ [0, d/2]`, `2β > d`, with the stated orders.
-/

open Real Filter Topology MeasureTheory Set

namespace MLEJets.NuggetExp

/-! ### Clause (e4) -/

/-- The exact identity behind (e4): `h^γ (Nh)^{2β} N^{γ-d/2} = h^{d/2} (Nh)^{γ+2β-d/2}`. -/
theorem e4_identity {h N γ β d : ℝ} (hh : 0 < h) (hN : 0 < N) :
    h ^ γ * (N * h) ^ (2 * β) * N ^ (γ - d / 2) = h ^ (d / 2) * (N * h) ^ (γ + 2 * β - d / 2) := by
  simp only [rpow_def_of_pos hh, rpow_def_of_pos hN, rpow_def_of_pos (mul_pos hN hh),
    Real.log_mul hN.ne' hh.ne', ← exp_add]
  congr 1; ring

/-- (e4), power form: if `Nh ≤ 1` and `γ + 2β ≥ d/2`, then `h^γ (Nh)^{2β} N^{γ-d/2} ≤ h^{d/2}`. -/
theorem e4_le {h N γ β d : ℝ} (hh : 0 < h) (hN : 0 < N) (hNh : N * h ≤ 1)
    (hexp : d / 2 ≤ γ + 2 * β) :
    h ^ γ * (N * h) ^ (2 * β) * N ^ (γ - d / 2) ≤ h ^ (d / 2) := by
  rw [e4_identity hh hN]
  have h1 : (N * h) ^ (γ + 2 * β - d / 2) ≤ 1 :=
    rpow_le_one (mul_pos hN hh).le hNh (by linarith)
  have h2 : 0 ≤ h ^ (d / 2) := rpow_nonneg hh.le _
  nlinarith

/-- (e4), the full chain of the proof of `thm:nugget`: on the outer region `|ω| ≥ c₀/h` an envelope value
`e ≤ |ω|^{-γ}(N/|ω|)^{2β}` (that is `m_aφ_h`), normalised by `Δ_aa = J_aa^{-1/2}` with `J_aa ≥ cN^{d-2γ}`,
is at most `C h^{d/2}` with `C = c^{-1/2} c₀^{-(γ+2β)}` independent of `h` (and of `δ`). For `γ = d/2`
(boundary order) the hypothesis on `J_aa` reads `J_aa ≥ c`. -/
theorem e4_chain {h N γ β d c c₀ J r e : ℝ} (hh : 0 < h) (hN : 0 < N) (hNh : N * h ≤ 1)
    (hγ : 0 ≤ γ) (_hβ : 0 ≤ β) (hγd : γ ≤ d / 2) (hdβ : d < 2 * β) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hr : c₀ / h ≤ r) (hJ : c * N ^ (d - 2 * γ) ≤ J) (he0 : 0 ≤ e)
    (he : e ≤ r ^ (-γ) * (N / r) ^ (2 * β)) :
    J ^ (-(1 / 2 : ℝ)) * e ≤ c ^ (-(1 / 2 : ℝ)) * c₀ ^ (-(γ + 2 * β)) * h ^ (d / 2) := by
  have hc₀h : 0 < c₀ / h := div_pos hc₀ hh
  have hr0 : 0 < r := lt_of_lt_of_le hc₀h hr
  have hJ0 : 0 < J := lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos hN _)) hJ
  -- envelope on the outer region
  have hrγ : r ^ (-γ) ≤ (c₀ / h) ^ (-γ) := rpow_le_rpow_of_nonpos hc₀h hr (by linarith)
  have hNr : (N / r) ^ (2 * β) ≤ (N / (c₀ / h)) ^ (2 * β) := by
    apply rpow_le_rpow (div_pos hN hr0).le _ (by linarith)
    exact div_le_div_of_nonneg_left hN.le hc₀h hr
  have henv : e ≤ (c₀ / h) ^ (-γ) * (N / (c₀ / h)) ^ (2 * β) :=
    he.trans (mul_le_mul hrγ hNr (rpow_nonneg (div_pos hN hr0).le _) (rpow_nonneg hc₀h.le _))
  have hform : (c₀ / h) ^ (-γ) * (N / (c₀ / h)) ^ (2 * β)
      = c₀ ^ (-(γ + 2 * β)) * (h ^ γ * (N * h) ^ (2 * β)) := by
    rw [rpow_def_of_pos hc₀h, rpow_def_of_pos (div_pos hN hc₀h), rpow_def_of_pos hc₀,
      rpow_def_of_pos hh, rpow_def_of_pos (mul_pos hN hh), Real.log_div hN.ne' hc₀h.ne',
      Real.log_div hc₀.ne' hh.ne', Real.log_mul hN.ne' hh.ne', ← exp_add, ← exp_add, ← exp_add]
    congr 1; ring
  -- the norming
  have hΔ : J ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * N ^ (γ - d / 2) := by
    have := rpow_le_rpow_of_nonpos (mul_pos hc (rpow_pos_of_pos hN _)) hJ
      (show (-(1 / 2 : ℝ)) ≤ 0 by norm_num)
    refine this.trans (le_of_eq ?_)
    rw [mul_rpow hc.le (rpow_nonneg hN.le _), ← rpow_mul hN.le]
    congr 2; ring
  have hcore := e4_le (γ := γ) (β := β) (d := d) hh hN hNh (by linarith)
  have hA : 0 ≤ c ^ (-(1 / 2 : ℝ)) := rpow_nonneg hc.le _
  have hB : 0 ≤ c₀ ^ (-(γ + 2 * β)) := rpow_nonneg hc₀.le _
  have hP : 0 ≤ h ^ γ * (N * h) ^ (2 * β) :=
    mul_nonneg (rpow_nonneg hh.le _) (rpow_nonneg (mul_pos hN hh).le _)
  have hNp : 0 ≤ N ^ (γ - d / 2) := rpow_nonneg hN.le _
  calc J ^ (-(1 / 2 : ℝ)) * e
      ≤ (c ^ (-(1 / 2 : ℝ)) * N ^ (γ - d / 2)) * (c₀ ^ (-(γ + 2 * β)) * (h ^ γ * (N * h) ^ (2 * β))) := by
        rw [← hform]
        exact mul_le_mul hΔ henv he0 (mul_nonneg hA hNp)
    _ = c ^ (-(1 / 2 : ℝ)) * c₀ ^ (-(γ + 2 * β)) * (h ^ γ * (N * h) ^ (2 * β) * N ^ (γ - d / 2)) := by ring
    _ ≤ c ^ (-(1 / 2 : ℝ)) * c₀ ^ (-(γ + 2 * β)) * h ^ (d / 2) :=
        mul_le_mul_of_nonneg_left hcore (mul_nonneg hA hB)

/-- (e4) for the noise variance: the constant envelope with `J_εε ≥ c h^{-d}` gives `Δ_εε ≤ c^{-1/2} h^{d/2}`. -/
theorem e4_noise {h d c J : ℝ} (hh : 0 < h) (hc : 0 < c) (hJ : c * h ^ (-d) ≤ J) :
    J ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * h ^ (d / 2) := by
  have := rpow_le_rpow_of_nonpos (mul_pos hc (rpow_pos_of_pos hh _)) hJ
    (show (-(1 / 2 : ℝ)) ≤ 0 by norm_num)
  refine this.trans (le_of_eq ?_)
  rw [mul_rpow hc.le (rpow_nonneg hh.le _), ← rpow_mul hh.le]
  congr 2; ring

/-- The noise frequency on grids, `N_h = K h^{-d/(2β)}`, satisfies `N_h h → 0` as `h → 0⁺` when `2β > d`. -/
theorem noiseFreq_mul_h_tendsto {K β d : ℝ} (hβ : 0 < β) (hd : d < 2 * β) :
    Tendsto (fun h : ℝ => K * h ^ (-(d / (2 * β))) * h) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 1 - d / (2 * β) := by
    have : d / (2 * β) < 1 := (div_lt_one (by linarith)).2 hd
    linarith
  have hlim : Tendsto (fun h : ℝ => h ^ (1 - d / (2 * β))) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 (1 - d / (2 * β)) (Or.inr hp.le)).tendsto
    rw [zero_rpow hp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ h : ℝ in 𝓝[>] 0, K * h ^ (1 - d / (2 * β)) = K * h ^ (-(d / (2 * β))) * h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [mul_assoc, sub_eq_add_neg, add_comm, rpow_add hh, rpow_one]
  have := hlim.const_mul K
  rw [mul_zero] at this
  exact this.congr' heq

/-- `h^d N_h^{2β} = K^{2β}` for `N_h = K h^{-d/(2β)}`: the defining relation of the noise frequency. -/
theorem noiseFreq_balance {h K β d : ℝ} (hh : 0 < h) (hK : 0 < K) (hβ : 0 < β) :
    h ^ d * (K * h ^ (-(d / (2 * β)))) ^ (2 * β) = K ^ (2 * β) := by
  rw [mul_rpow hK.le (rpow_nonneg hh.le _), ← rpow_mul hh.le]
  have : -(d / (2 * β)) * (2 * β) = -d := by field_simp
  rw [this, mul_left_comm, ← rpow_add hh, add_neg_cancel, rpow_zero, mul_one]

/-! ### Radial tail integrals -/

/-- `∫_N^∞ r^{a-1} (N/r)^p dr = N^a/(p-a)` for `a < p`, `N > 0`. -/
theorem tail_int {N a p : ℝ} (hN : 0 < N) (hap : a < p) :
    ∫ r in Ioi N, r ^ (a - 1) * (N / r) ^ p = N ^ a / (p - a) := by
  have hcongr : ∀ r ∈ Ioi N, r ^ (a - 1) * (N / r) ^ p = N ^ p * r ^ (a - 1 - p) := by
    intro r hr
    have hr0 : 0 < r := lt_trans hN hr
    rw [div_rpow hN.le hr0.le, sub_eq_add_neg (a - 1) p, rpow_add hr0, rpow_neg hr0.le]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hN]
  have : a - 1 - p + 1 = a - p := by ring
  rw [this]
  have hpa : p - a ≠ 0 := by linarith
  have hap' : a - p ≠ 0 := by linarith
  rw [show N ^ (a - p) = N ^ a * (N ^ p)⁻¹ by
    rw [sub_eq_add_neg, rpow_add hN, rpow_neg hN.le]]
  have hNp : N ^ p ≠ 0 := (rpow_pos_of_pos hN _).ne'
  field_simp
  ring

/-- Tail of `∫ m_a^2 φ_h` above `N` (`a = d - 2γ`, `p = 2β`): `N^{d-2γ}/(2β+2γ-d)`, finite iff `2β+2γ > d`. -/
theorem tail_envelope_sq {N d γ β : ℝ} (hN : 0 < N) (h : d < 2 * β + 2 * γ) :
    ∫ r in Ioi N, r ^ (d - 2 * γ - 1) * (N / r) ^ (2 * β) = N ^ (d - 2 * γ) / (2 * β + 2 * γ - d) := by
  rw [tail_int hN (by linarith)]; congr 1; ring

/-- Tail of the decoupling integral above `N` (`a = d - γ`): `N^{d-γ}/(2β+γ-d)`, finite iff `2β+γ > d`. -/
theorem tail_decouple {N d γ β : ℝ} (hN : 0 < N) (h : d < 2 * β + γ) :
    ∫ r in Ioi N, r ^ (d - γ - 1) * (N / r) ^ (2 * β) = N ^ (d - γ) / (2 * β + γ - d) := by
  rw [tail_int hN (by linarith)]; congr 1; ring

/-- General designs: with `n = N^{2β}` (that is `nN^{-2β} = 1`), `n r^{-2β} = (N/r)^{2β}`, so the part of
`∫ w_γ^2 nf` above `N` is the tail of `tail_envelope_sq`, `N^{d-2γ}/(2β+2γ-d)`. -/
theorem general_design_tail {N d γ β n : ℝ} (hN : 0 < N) (hn : n = N ^ (2 * β))
    (h : d < 2 * β + 2 * γ) :
    ∫ r in Ioi N, r ^ (d - 2 * γ - 1) * (n * r ^ (-(2 * β))) = N ^ (d - 2 * γ) / (2 * β + 2 * γ - d) := by
  rw [← tail_envelope_sq hN h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : 0 < r := lt_trans hN hr
  rw [hn, div_rpow hN.le hr0.le, rpow_neg hr0.le, div_eq_mul_inv]

/-- Boundary order (`γ = d/2`): the tail above `N` is `1/(2β)`, bounded. -/
theorem tail_boundary {N β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    ∫ r in Ioi N, r ^ ((0 : ℝ) - 1) * (N / r) ^ (2 * β) = 1 / (2 * β) := by
  rw [tail_int hN (by linarith), rpow_zero, sub_zero]

/-! ### The decoupling (b) -/

/-- The part of the decoupling integral below `N`: `∫_1^N r^{d-1-γ} r^{2β}h^d dr ≤ K N^{d-γ}/(d+2β-γ)` when
`h^d N^{2β} ≤ K`. -/
theorem decouple_low {N d γ β h K : ℝ} (hN : 1 ≤ N) (hh : 0 < h) (hpos : 0 < d + 2 * β - γ)
    (hK : h ^ d * N ^ (2 * β) ≤ K) :
    ∫ r in (1 : ℝ)..N, r ^ (d - γ - 1) * (r ^ (2 * β) * h ^ d) ≤ K * N ^ (d - γ) / (d + 2 * β - γ) := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have hcongr : ∀ r ∈ uIcc (1 : ℝ) N,
      r ^ (d - γ - 1) * (r ^ (2 * β) * h ^ d) = h ^ d * r ^ ((d + 2 * β - γ) - 1) := by
    intro r hr
    rw [uIcc_of_le hN] at hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
    rw [show (d + 2 * β - γ) - 1 = (d - γ - 1) + 2 * β by ring, rpow_add hr0]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hrad := GaussianLean.radialInt_eq (K₀ := 1) (a := d + 2 * β - γ) (N := N) one_pos hN hpos.ne'
  unfold GaussianLean.radialInt at hrad
  rw [hrad, one_rpow]
  have hsplit : N ^ (d + 2 * β - γ) = N ^ (2 * β) * N ^ (d - γ) := by
    rw [← rpow_add hN0]; congr 1; ring
  have hhd : 0 ≤ h ^ d := rpow_nonneg hh.le _
  have hNdg : 0 ≤ N ^ (d - γ) := rpow_nonneg hN0.le _
  rw [hsplit, mul_div_assoc', div_le_div_iff_of_pos_right hpos]
  nlinarith [mul_le_mul_of_nonneg_right hK hNdg]

/-- The decoupling ratio identity: `N^{d-γ} (h^{-d}N^{d-2γ})^{-1/2} = (Nh)^{d/2}`. -/
theorem decouple_ratio_identity {N h d γ : ℝ} (hN : 0 < N) (hh : 0 < h) :
    N ^ (d - γ) * (h ^ (-d) * N ^ (d - 2 * γ)) ^ (-(1 / 2 : ℝ)) = (N * h) ^ (d / 2) := by
  have hpos : 0 < h ^ (-d) * N ^ (d - 2 * γ) := mul_pos (rpow_pos_of_pos hh _) (rpow_pos_of_pos hN _)
  rw [rpow_def_of_pos hpos, Real.log_mul (rpow_pos_of_pos hh _).ne' (rpow_pos_of_pos hN _).ne',
    Real.log_rpow hh, Real.log_rpow hN, rpow_def_of_pos hN, rpow_def_of_pos (mul_pos hN hh),
    Real.log_mul hN.ne' hh.ne', ← exp_add]
  congr 1; ring

/-- The decoupling (b) of `thm:nugget`: if `|J_εa| ≤ A N^{d-γ}`, `J_εε ≥ c h^{-d}` and `J_aa ≥ c N^{d-2γ}`, then
`|J_εa| (J_εε J_aa)^{-1/2} ≤ (A/c) (Nh)^{d/2}` (`→ 0` by `noiseFreq_mul_h_tendsto`). -/
theorem decouple_ratio_le {N h d γ A c X Je Ja : ℝ} (hN : 0 < N) (hh : 0 < h) (hc : 0 < c)
    (hX0 : 0 ≤ X) (hX : X ≤ A * N ^ (d - γ)) (hJe : c * h ^ (-d) ≤ Je) (hJa : c * N ^ (d - 2 * γ) ≤ Ja) :
    X * (Je * Ja) ^ (-(1 / 2 : ℝ)) ≤ (A / c) * (N * h) ^ (d / 2) := by
  have hP : 0 < h ^ (-d) * N ^ (d - 2 * γ) := mul_pos (rpow_pos_of_pos hh _) (rpow_pos_of_pos hN _)
  have hprod : c ^ 2 * (h ^ (-d) * N ^ (d - 2 * γ)) ≤ Je * Ja := by
    have := mul_le_mul hJe hJa (mul_pos hc (rpow_pos_of_pos hN _)).le
      ((mul_pos hc (rpow_pos_of_pos hh _)).le.trans hJe)
    nlinarith [this]
  have hneg : (Je * Ja) ^ (-(1 / 2 : ℝ)) ≤ (c ^ 2 * (h ^ (-d) * N ^ (d - 2 * γ))) ^ (-(1 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos (mul_pos (pow_pos hc 2) hP) hprod (by norm_num)
  have hc2 : (c ^ 2 * (h ^ (-d) * N ^ (d - 2 * γ))) ^ (-(1 / 2 : ℝ))
      = c⁻¹ * (h ^ (-d) * N ^ (d - 2 * γ)) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_rpow (pow_pos hc 2).le hP.le]
    congr 1
    rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num [rpow_neg_one]
  have hJe0 : 0 < Je := lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos hh _)) hJe
  have hJa0 : 0 < Ja := lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos hN _)) hJa
  have hA : 0 ≤ A := by
    by_contra hneg'
    push Not at hneg'
    nlinarith [rpow_pos_of_pos hN (d - γ)]
  calc X * (Je * Ja) ^ (-(1 / 2 : ℝ))
      ≤ (A * N ^ (d - γ)) * (c⁻¹ * (h ^ (-d) * N ^ (d - 2 * γ)) ^ (-(1 / 2 : ℝ))) := by
        rw [← hc2]
        exact mul_le_mul hX hneg (rpow_nonneg (mul_pos hJe0 hJa0).le _) (mul_nonneg hA (rpow_nonneg hN.le _))
    _ = (A / c) * (N ^ (d - γ) * (h ^ (-d) * N ^ (d - 2 * γ)) ^ (-(1 / 2 : ℝ))) := by ring
    _ = (A / c) * (N * h) ^ (d / 2) := by rw [decouple_ratio_identity hN hh]

/-! ### Constants -/

/-- Matérn, `d = 4`, range coordinate `a = α²` (score `≈ -β|ω|^{-2}`, `∫_{1≤|ω|≤N} s² ≈ 2π²β² log N`):
`|D|/(2(2π)^4) · 2π²β² log N = |D|β² log N/(16π²)`. -/
theorem matern_d4_const (D β L : ℝ) :
    D / (2 * (2 * π) ^ 4) * (2 * π ^ 2 * β ^ 2 * L) = D * β ^ 2 * L / (16 * π ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Matérn, `d = 4`: with noise (`log N_h = log n/(2β)`) the best variance `32π²/(|D|β log n)` is `β/2` times the
noise-free one (`log(1/h) = log n/4`), `64π²/(|D|β² log n)`. -/
theorem matern_d4_noise_ratio {D β L : ℝ} (hD : 0 < D) (hβ : 0 < β) (hL : 0 < L) :
    (D * β ^ 2 * (L / (2 * β)) / (16 * π ^ 2))⁻¹ = 32 * π ^ 2 / (D * β * L) ∧
    (D * β ^ 2 * (L / 4) / (16 * π ^ 2))⁻¹ = 64 * π ^ 2 / (D * β ^ 2 * L) ∧
    32 * π ^ 2 / (D * β * L) = β / 2 * (64 * π ^ 2 / (D * β ^ 2 * L)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Ornstein–Uhlenbeck on `[0,1]` with noise (main text, after `thm:gridnoise`): with `f ≈ φ/(πω²)`,
`s_φ = φ^{-1}/(1+kω²)`, `k = σ_ε²h/(2φ)`, and `∫_ℝ(1+kω²)^{-2}dω = π/(2√k)`, the Whittle information is
`J = (1/(4π)) φ^{-2} π/(2√k)`, and `1/(J√h)` (the asymptotic variance of `n^{1/4}(φ̂-φ)`, `h = 1/n`) is
`2^{5/2}σ_εφ^{3/2}`. -/
theorem ou_noise_constant {φ σ h : ℝ} (hφ : 0 < φ) (hσ : 0 < σ) (hh : 0 < h) :
    let k := σ ^ 2 * h / (2 * φ)
    let J := 1 / (4 * π) * (φ ^ 2)⁻¹ * (π / (2 * Real.sqrt k))
    (J * Real.sqrt h)⁻¹ = 2 ^ (5 / 2 : ℝ) * σ * φ ^ (3 / 2 : ℝ) := by
  intro k J
  have hπ : 0 < π := Real.pi_pos
  have hk : Real.sqrt k = σ * Real.sqrt h / Real.sqrt (2 * φ) := by
    simp only [k]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ hh.le, Real.sqrt_sq hσ.le]
  have h2φ : Real.sqrt (2 * φ) = Real.sqrt 2 * Real.sqrt φ := Real.sqrt_mul (by norm_num) φ
  have h52 : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, rpow_add (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have h32 : φ ^ (3 / 2 : ℝ) = φ * Real.sqrt φ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hφ, rpow_one, Real.sqrt_eq_rpow]
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsφ : 0 < Real.sqrt φ := Real.sqrt_pos.2 hφ
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [J]
  rw [hk, h2φ, h52, h32]
  have hφs : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt hφ.le
  have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  rw [hφs, h2s]; ring

end MLEJets.NuggetExp
