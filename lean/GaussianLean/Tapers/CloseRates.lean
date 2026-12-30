import GaussianLean.Tapers.CloseCoefficients
import GaussianLean.Lattice.Peetre

/-!
# `gd-lem:close` in the paper's form: one `ε²` for all claims, and its rate

`close_ratio_power_tv`, `close_ratio_log` (`Tapers/CloseRatio.lean`) and `close_b_tv` (`Tapers/CloseCoefficients.lean`)
give the three bounds of `gd-lem:close` with explicit constants, which contain a decay constant `C_G` of `χ̌` and,
for (b), a ratio constant of `f`. Here:

* `densityRatio_of_power`: `c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}` (`β ≥ 0`, `f` measurable) gives
  `DensityRatio f (C/c) (2β)` (Peetre);
* `comb_le`: the bookkeeping `c₁(PX + QY)Z ≤ C(X+Y)Z` for `c₁P, c₁Q ≤ C`;
* `gd_lem_close`: **`gd-lem:close`** as stated: for a real taper `χ` with `|χ| ≤ 1`, supported in a cube of side `L`
  and in `K₁`, constants `c, C > 0` of `f`, `d < 2β < 2m + 2 + d` and the weight constant `C_W`, there is `C'`
  (depending only on these) such that for every family of weights with (W1)–(W4), every `K ≥ 1`, `λ ≥ 2`,
  `Ω = λK ≤ 1/h`, and every such `f`, with `ε² = C'{(hK)^{2m+2}λ^{2m+2+d}K^{2d} + λ^{-2β}}`:
  (a) `∫ w_γ² f|p_k - q_k|² ≤ ε² w_γ(k)² f(k)` for `0 ≤ γ ≤ d/2`, `|k| ≤ K`, and
  `∫ log²(2+|ω|) f|p_k - q_k|² ≤ log²(2+Ω) ε² f(k)`; (b) `‖∑_k c_k(p_k - q_k)/‖q_k‖‖² ≤ ε²|c|²` for lattice
  frequencies `|k| ≤ K` (in the form `‖𝓜g - 𝓕g‖²_{L²(f)}`, `g = χ∑c_ke^{-i⟨k,·⟩}/‖q_k‖`, `lprM_sub_angFT_tvComb`);
* `close_exponent_identity`, `close_eps_tendsto`: the last claim: if `m ≥ d`, `K = h^{-1+a}`, `a = 2d/(m+1+d)`,
  `λ = log(1/h)`, then `(hK)^{2m+2}K^{2d} = h^{2d}`, eventually `K ≥ 1`, `λ ≥ 2`, `λK ≤ 1/h`, and
  `ε² = C'{λ^{2m+2+d}h^{2d} + λ^{-2β}} → 0` as `h → 0⁺`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace GaussianLean.Taper

open MeasureTheory Filter Topology GaussianLean.TaperGrid
open scoped ENNReal

/-- **Ratio bound from two-sided power bounds** (Peetre): `DensityRatio f (C/c) (2β)`. -/
theorem densityRatio_of_power {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {f : E → ℝ} {c C β : ℝ}
    (hc : 0 < c) (hβ : 0 ≤ β) (hfm : Measurable f) (hlo : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))) : DensityRatio f (C / c) (2 * β) where
  pos ω := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hlo ω)
  meas := hfm
  Mf_nonneg := by linarith
  ratio ω η := by
    have h := GaussianLean.peetre_upper_abs hc hlo hup ω η
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * β)] at h

/-- Bookkeeping: `c₁(PX + QY)Z ≤ C(X+Y)Z` when `c₁P ≤ C`, `c₁Q ≤ C` and `X, Y, Z ≥ 0`. -/
theorem comb_le {c1 P Q X Y Z C : ℝ} (hP : c1 * P ≤ C) (hQ : c1 * Q ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) : c1 * (P * X + Q * Y) * Z ≤ C * (X + Y) * Z := by
  have e : c1 * (P * X + Q * Y) = (c1 * P) * X + (c1 * Q) * Y := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hZ
  nlinarith [mul_le_mul_of_nonneg_right hP hX, mul_le_mul_of_nonneg_right hQ hY]

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The `ε²` of `gd-lem:close`: `C{(hK)^{2m+2}λ^{2m+2+d}K^{2d} + λ^{-2β}}`. -/
def closeEpsSq (d : ℕ) (C β h K lam : ℝ) (m : ℕ) : ℝ :=
  C * ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) + lam ^ (-(2 * β)))

set_option maxHeartbeats 1000000 in
/-- **`gd-lem:close`**, all claims with one `ε²` (`closeEpsSq`), the constant depending only on `χ` (and its cube),
`c`, `C`, `β`, `d`, `m` and the weight constant `C_W`. -/
theorem gd_lem_close {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (h1 : ∀ x, |χ x| ≤ 1)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {β cf Cf CW : ℝ} {m : ℕ} (hcf : 0 < cf) (hCf : 0 < Cf) (hd : 1 ≤ d) (hβ : (d : ℝ) < 2 * β)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {K lam : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) →
        (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      (∀ γ : ℝ, 0 ≤ γ → 2 * γ ≤ d → ∀ k : E, ‖k‖ ≤ K →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (modul k (cplx χ)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (closeEpsSq d C β h K lam m * ((1 + ‖k‖) ^ (-(2 * γ)) * f k))) ∧
      (∀ k : E, ‖k‖ ≤ K →
        ∫⁻ ω, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (modul k (cplx χ)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * closeEpsSq d C β h K lam m * f k)) ∧
      (∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ c : (Fin d → ℤ) → ℂ,
        ∫⁻ ω, ENNReal.ofReal (f ω) *
            ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (closeEpsSq d C β h K lam m * ∑ n ∈ S, ‖c n‖ ^ 2)) := by
  have hdE : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd1 : 1 ≤ Module.finrank ℝ E := by rw [hdE]; exact hd
  have hβ0 : 0 ≤ β := by have : (0 : ℝ) ≤ d := by positivity
                         linarith
  set N : ℝ := (d : ℝ) + 2 * β + 2
  have hN1 : (d : ℝ) + 2 * β ≤ N := by simp only [N]; linarith
  have hN2 : 2 + 2 * β ≤ N := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [N]; linarith
  obtain ⟨CG, hCG0, hCG⟩ := hχ.cplx.decay N
  obtain ⟨C₁, hC₁, Hpow⟩ := close_ratio_power_tv.{u} (V := E)
  obtain ⟨C₂, hC₂, Hlog⟩ := close_ratio_log.{u} (V := E)
  have hCr : 0 < Cf / cf := div_pos hCf hcf
  obtain ⟨C₃, c₃, hC₃, hc₃, Hb⟩ := close_b_tv.{u} hχ hne hCr (Mr := 2 * β)
  -- the six coefficients
  set a1 : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * β) / cf *
    (Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, |χ x|) ^ 2 *
      ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β))
  set b1 : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * β) / cf *
    (2 * 3 ^ d * dyadicSum d β * Cf * (C₁ * CW * ∫ x, χ x ^ 2) + 2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N)
  set a2 : ℝ := (2 : ℝ) ^ (2 * β) / cf *
    (Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, |χ x|) ^ 2 *
      ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β))
  set b2 : ℝ := (2 : ℝ) ^ (2 * β) / cf *
    (4 * (2 * 3 ^ d * dyadicSum d β * Cf * (C₂ * CW * ∫ x, χ x ^ 2)) +
      2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N)
  set a3 : ℝ := (2 : ℝ) ^ (2 * β) / (c₃ * cf) *
    (Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
      ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β))
  set b3 : ℝ := (2 : ℝ) ^ (2 * β) / (c₃ * cf) *
    (2 * 3 ^ d * dyadicSum d β * Cf * C₃ * CW * L ^ d +
      (L / Real.pi + 1) ^ d * (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N))
  set C := max (max (max a1 b1) (max a2 b2)) (max a3 b3)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ a1 := by
      have := ballRpowConst_nonneg (V := E) (2 * (m : ℝ) + 2 - 2 * β)
      positivity
    exact le_trans this (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have ha1 : a1 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hb1 : b1 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have ha2 : a2 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hb2 : b2 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have ha3 : a3 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb3 : b3 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hC0, fun t u K₁ h κ hW hK₁ K lam hK hlam hΩh f hfm hflo hfup => ?_⟩
  have hh := hW.h_nonneg
  have hX : 0 ≤ (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) := by positivity
  have hY : 0 ≤ lam ^ (-(2 * β)) := by positivity
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (by positivity : 0 ≤ cf * (1 + ‖ω‖) ^ (-(2 * β))).trans (hflo ω)
  have hdR : (Module.finrank ℝ E : ℝ) = d := by rw [hdE]
  refine ⟨fun γ hγ hγd k hk => ?_, fun k hk => ?_, fun S hS c => ?_⟩
  · have H := Hpow t u K₁ h CW κ m hW hχ hK₁ hd1 hK hlam hΩh hγ (by rw [hdR]; exact hγd)
      (by rw [hdR]; exact hβ) (by rw [hdR]; exact hβm) (by rw [hdR]; exact hN1) hcf hCG hfm hflo hfup k hk
    simp only [hdE] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold closeEpsSq
    exact comb_le ha1 hb1 hX hY (by have := hf0 k; positivity)
  · -- the logarithmic weight: `close_ratio_log` for `g = χ e^{-i⟨k,·⟩}`
    have hg := hχ.cplx.modul k
    have hgc : Continuous (modul k (cplx χ)) := hg.smooth.continuous
    have e1 : ∫ x, ‖modul k (cplx χ) x‖ = ∫ x, |χ x| := by
      congr 1; ext x; rw [norm_modul]; simp [cplx]
    have e2 : ∫ x, ‖modul k (cplx χ) x‖ ^ 2 = ∫ x, χ x ^ 2 := by
      congr 1; ext x; rw [norm_modul]; simp [cplx]
    have H := Hlog t u K₁ h CW κ m hW (modul k (cplx χ)) (hgc.memLp_of_hasCompactSupport hg.compact)
      (hgc.integrable_of_hasCompactSupport hg.compact) (fun x hx => by simp [modul, cplx, hK₁ x hx])
      hg.continuous_angFT.measurable hd1 hK hlam hΩh (by rw [hdR]; exact hβ) (by rw [hdR]; exact hβm) hN2 hcf hk
      (fun ω => angFT_modul _ k ω) hCG hfm hflo hfup
    rw [e1, e2] at H
    simp only [hdE] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold closeEpsSq
    have hL2 : 0 ≤ Real.log (2 + lam * K) ^ 2 := sq_nonneg _
    have := comb_le ha2 hb2 hX hY (hf0 k)
    calc _ = Real.log (2 + lam * K) ^ 2 *
          ((2 : ℝ) ^ (2 * β) / cf * (_ * ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) *
            K ^ (2 * (d : ℝ))) + _ * lam ^ (-(2 * β))) * f k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hL2
      _ = _ := by ring
  · have hfr := densityRatio_of_power hcf hβ0 hfm hflo hfup
    have H := Hb t u K₁ h CW κ m hW hd a0 hL h1 hsupp hK₁ hK hlam hΩh hβ hβm hN1 hCG S hS c hfr hcf hflo hfup
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold closeEpsSq
    exact comb_le ha3 hb3 hX hY (Finset.sum_nonneg fun n _ => sq_nonneg _)

/-- The exponent of `gd-lem:close` for `m ≥ d`: `a = 2d/(m+1+d)`. -/
def closeExp (d m : ℕ) : ℝ := 2 * d / ((m : ℝ) + 1 + d)

/-- **Last claim of `gd-lem:close`, exponent identity**: with `K = h^{-1+a}`, `(hK)^{2m+2} K^{2d} = h^{2d}`. -/
theorem close_exponent_identity (d m : ℕ) {h : ℝ} (hh : 0 < h) :
    (h * h ^ (-1 + closeExp d m)) ^ (2 * m + 2) * (h ^ (-1 + closeExp d m)) ^ (2 * (d : ℝ)) =
      h ^ (2 * (d : ℝ)) := by
  set a := closeExp d m with ha
  have hpos : (0 : ℝ) < (m : ℝ) + 1 + d := by positivity
  have hK : h * h ^ (-1 + a) = h ^ a := by
    have : h ^ a = h ^ (1 : ℝ) * h ^ (-1 + a) := by rw [← Real.rpow_add hh]; ring_nf
    rw [this, Real.rpow_one]
  rw [hK, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  congr 1
  simp only [a, closeExp]
  push_cast
  field_simp
  ring

/-- **Last claim of `gd-lem:close`, rate**: for `m ≥ d ≥ 1`, `β > 0`, `K = h^{-1+a}`, `λ = log(1/h)`: as `h → 0⁺`,
eventually `K ≥ 1`, `λ ≥ 2` and `λKh ≤ 1` (so `gd_lem_close` applies), and `ε² → 0`. -/
theorem close_eps_tendsto {d m : ℕ} (hd : 1 ≤ d) (hmd : d ≤ m) {β C : ℝ} (hβ : 0 < β) :
    (∀ᶠ h in 𝓝[>] (0 : ℝ), 1 ≤ h ^ (-1 + closeExp d m) ∧ 2 ≤ Real.log (1 / h) ∧
      Real.log (1 / h) * h ^ (-1 + closeExp d m) * h ≤ 1) ∧
    Tendsto (fun h => closeEpsSq d C β h (h ^ (-1 + closeExp d m)) (Real.log (1 / h)) m) (𝓝[>] 0) (𝓝 0) := by
  set a := closeExp d m with ha
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmd' : (d : ℝ) ≤ m := by exact_mod_cast hmd
  have hpos : (0 : ℝ) < (m : ℝ) + 1 + d := by positivity
  have ha0 : 0 < a := by simp only [a, closeExp]; positivity
  have ha1 : a < 1 := by
    simp only [a, closeExp]; rw [div_lt_one hpos]; linarith
  have hinv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have hlog : Tendsto (fun h : ℝ => Real.log (1 / h)) (𝓝[>] 0) atTop := by
    refine (Real.tendsto_log_atTop.comp hinv).congr' (Eventually.of_forall fun h => ?_)
    simp [one_div]
  have hpos_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hle1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh using hh.2.le
  -- `log(1/h) h^a → 0`
  have hla : Tendsto (fun h : ℝ => Real.log (1 / h) * h ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 1 ha0).tendsto_div_nhds_zero
    have h2 := h1.comp hinv
    refine h2.congr' ?_
    filter_upwards [hpos_ev] with h hh
    simp only [Function.comp, Real.rpow_one, one_div, Real.inv_rpow hh.le, div_inv_eq_mul]
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos_ev, hle1, hlog.eventually_ge_atTop 2, hla.eventually (ge_mem_nhds one_pos)]
      with h hh hh1 hl hla'
    refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by linarith), hl, ?_⟩
    have : Real.log (1 / h) * h ^ (-1 + a) * h = Real.log (1 / h) * h ^ a := by
      rw [mul_assoc]; congr 1
      have : h ^ a = h ^ (-1 + a) * h ^ (1 : ℝ) := by rw [← Real.rpow_add hh]; ring_nf
      rw [this, Real.rpow_one]
    rw [this]; exact hla'
  · -- `λ^{2m+2+d} h^{2d} → 0` and `λ^{-2β} → 0`
    have hp : Tendsto (fun h : ℝ => Real.log (1 / h) ^ (2 * (m : ℝ) + 2 + d) * h ^ (2 * (d : ℝ))) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (2 * (m : ℝ) + 2 + d)
        (by positivity : (0 : ℝ) < 2 * (d : ℝ))).tendsto_div_nhds_zero
      refine (h1.comp hinv).congr' ?_
      filter_upwards [hpos_ev] with h hh
      simp only [Function.comp, one_div, Real.inv_rpow hh.le, div_inv_eq_mul]
    have hq : Tendsto (fun h : ℝ => Real.log (1 / h) ^ (-(2 * β))) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp hlog
    have hsum := (hp.add hq).const_mul C
    rw [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hpos_ev] with h hh
    unfold closeEpsSq
    rw [show (h * h ^ (-1 + a)) ^ (2 * m + 2) * Real.log (1 / h) ^ (2 * (m : ℝ) + 2 + d) *
        (h ^ (-1 + a)) ^ (2 * (d : ℝ)) = Real.log (1 / h) ^ (2 * (m : ℝ) + 2 + d) *
        ((h * h ^ (-1 + a)) ^ (2 * m + 2) * (h ^ (-1 + a)) ^ (2 * (d : ℝ))) by ring,
      close_exponent_identity d m hh]

end GaussianLean.Taper
