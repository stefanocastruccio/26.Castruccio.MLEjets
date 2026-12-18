import GaussianLean.Tapers.QuClose
import GaussianLean.Traces.ModelCloseness

/-!
# `lem:quclose` (test vectors up to a fraction of the sampling rate), `supp/tool_test.tex`

`p_k = 𝓜g`, `q_k = 𝓕g = G(· - k)` for a test function `g` (the paper's `g = χ e^{-i⟨k,·⟩}`, `G = χ̌`),
`Ω₀ = 1/h`, `|k| ≤ ε/h`, `h ≤ ε ≤ 1/2`.

* `lem_quclose_a_power`: part (a) for `W = (1+|ω|)^{-2γ}`, `γ ≥ 0`:
  `∫ W f |p_k - q_k|² ≤ K ε^{2b} W(k) f(k)` (no logarithmic factor is needed for power weights),
  under `c(1+|ω|)^{-2b} ≤ f ≤ C(1+|ω|)^{-2b}`, `d < 2b`, `2b + 2γ < 2m+2`.
* `lem_quclose_a_log`: part (a) for `W = W_k` (`logW`): `∫ W_k f |p_k - q_k|² ≤ K ε^{2b} log²(e/ε) f(k)`.
* `lem_quclose_b`: part (b) for `g̃ = χ∑c_k e^{-i⟨k,·⟩}/‖q_k‖`, from the two properties of `g̃` used by the
  paper (`‖g̃‖₂² ≤ Λ(εΩ₀)^{2b}|c|²`, `|𝓕g̃(ω)| ≤ Γ|c|(εΩ₀)^{b+d/2}|ω|^{-M}` for `|ω| ≥ Ω₀`), taken as hypotheses.
* `lem_quclose_c_epsU`: the `ε_U` claim of part (c), via `epsU_le` (`lem:tv-close`).

Uniformity over `b ∈ [b_-, b_+]` (round 23b): `lem_quclose_a_power_unif`, `lem_quclose_a_log_unif`, `lem_quclose_b_unif`
(constants depending only on `b_±`, `γ` and the constants of the density); the fixed-`b` theorems are their special
cases (`geomRatio_mono`, `dyadicSum_anti`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace MLEJets.QuClose

open MeasureTheory GaussianLean.Taper
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
/-- **`lem:quclose`(a), power weights, uniformly in `b ∈ [b_-, b_+]`**. The constant `K` depends on `C_W, m, γ, b_±`,
the constants `c, C` of the density, a bound `N_g ≥ ‖g‖₂²` and the decay `|G(ζ)| ≤ C_G(1+|ζ|)^{-M}`,
`M ≥ 2b_+ + 2γ`, `M > d`. -/
theorem lem_quclose_a_power_unif (CW : ℝ) (m : ℕ) {γ bm bp cf Cf Ng CG M : ℝ} (hγ : 0 ≤ γ)
    (hbl : (Module.finrank ℝ V : ℝ) < 2 * bm) (hbm : 2 * bp + 2 * γ < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hNg : 0 ≤ Ng) (hMs : 2 * bp + 2 * γ ≤ M) (hMd : (Module.finrank ℝ V : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp →
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 →
      ∀ {k : V}, ‖k‖ ≤ ε / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∫ x, ‖g x‖ ^ 2 ≤ Ng →
      ∀ {G : V → ℂ}, (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-M)) → (∀ ω, angFT g ω = G (ω - k)) →
      ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k)) := by
  obtain ⟨C, C₀, hC, hC₀, hsplit⟩ := close_shell_split.{u} (V := V) CW m
  set d := Module.finrank ℝ V
  set sp := 2 * bp + 2 * γ with hspdef
  have hspe : (2 : ℝ) ^ sp < 2 ^ (2 * m + 2) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  set I : ℝ := (∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-M))).toReal
  have hI : ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-M)) = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal (lintegral_one_add_norm_lt_top hMd).ne).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set A1p : ℝ := 2 ^ sp / (1 - 2 ^ sp / 2 ^ (2 * m + 2))
  have hA1p : 0 ≤ A1p := by
    have : (2 : ℝ) ^ sp / 2 ^ (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; exact hspe
    simp only [A1p]; exact div_nonneg (by positivity) (by linarith)
  set Sm := dyadicSum d bm
  have hSm : 0 ≤ Sm := dyadicSum_nonneg d bm
  set K0 : ℝ := A1p * Cf * C * Ng + 2 * (3 ^ d * Sm * Cf * (C₀ * |CW| * Ng)) +
    2 * (Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I)
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨K0 * 2 ^ (2 * bp) / cf, by positivity, fun b hbl' hbu => ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ hh ε hhε hε k hk g hg2 hg hgs hQ hgN G hG hFG f hfm hfl hfu
  have hb : (d : ℝ) < 2 * b := by linarith
  set s := 2 * b + 2 * γ with hsdef
  have hs : 0 ≤ s := by have : (0 : ℝ) ≤ d := by positivity
                        rw [hsdef]; linarith
  have hM0 : 0 ≤ M := by linarith
  have hssp : s ≤ sp := by rw [hsdef, hspdef]; linarith
  have hse : (2 : ℝ) ^ s < 2 ^ (2 * m + 2) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) hssp) hspe
  set A1 : ℝ := 2 ^ s / (1 - 2 ^ s / 2 ^ (2 * m + 2))
  have hA1le : A1 ≤ A1p := geomRatio_mono hssp hspe
  have hA1 : 0 ≤ A1 := by
    have : (2 : ℝ) ^ s / 2 ^ (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; exact hse
    simp only [A1]; exact div_nonneg (by positivity) (by linarith)
  set S := dyadicSum d b
  have hS : 0 ≤ S := dyadicSum_nonneg d b
  have hSle : S ≤ Sm := dyadicSum_anti hbl hbl'
  have hCW : 0 ≤ CW := hW.CW_nonneg
  have hgI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hε0 : 0 < ε := hh.trans_le hhε
  set Ω₀ := 1 / h with hΩdef
  have hΩpos : 0 < Ω₀ := by positivity
  have hΩ₀1 : 1 ≤ Ω₀ := by rw [hΩdef, le_div_iff₀ hh]; linarith
  have hhΩ : h * Ω₀ = 1 := by rw [hΩdef]; field_simp
  have hεΩ : 1 ≤ ε * Ω₀ := by rw [hΩdef, mul_one_div, le_div_iff₀ hh]; linarith
  have hk2 : ‖k‖ ≤ Ω₀ / 2 := hk.trans (by rw [hΩdef]; rw [div_div, mul_comm, ← div_div]; gcongr)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfl ω)
  have hWf : ∀ ω : V, (1 + ‖ω‖) ^ (-(2 * γ)) * f ω ≤ Cf * (1 + ‖ω‖) ^ (-s) := by
    intro ω
    have h1 : 0 < 1 + ‖ω‖ := by positivity
    calc (1 + ‖ω‖) ^ (-(2 * γ)) * f ω ≤ (1 + ‖ω‖) ^ (-(2 * γ)) * (Cf * (1 + ‖ω‖) ^ (-(2 * b))) := by
          gcongr; exact hfu ω
      _ = Cf * (1 + ‖ω‖) ^ (-s) := by
          rw [mul_left_comm, ← Real.rpow_add h1]; congr 2; simp only [s]; ring
  have hW1 : ∀ ω : V, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hfC : ∀ ω : V, f ω ≤ Cf := fun ω => (hfu ω).trans
    (mul_le_of_le_one_right hCf (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (by linarith)))
  have main := hsplit t u K₁ h κ hW hK₁ hh hΩ₀1 le_rfl g hg2 hg hgs hQ
    (W := fun ω => (1 + ‖ω‖) ^ (-(2 * γ))) (f := f) (Ψ := Cf * Ω₀ ^ (-s)) (s := s) (β := b) (Cf := Cf)
    (Wst := (1 + Ω₀) ^ (-(2 * γ))) (Ct := Cf) (by fun_prop) hfm (fun ω => by positivity) hf0
    (by positivity) hs hse
    (fun ω _ => (hWf ω).trans (weight_le_of_power hCf hs hΩpos ω)) hCf (by positivity) hb hfu
    (fun i ω hi _ => by
      have h2i : Ω₀ ≤ ‖ω‖ := le_trans (le_mul_of_one_le_left hΩpos.le (one_le_pow₀ (by norm_num))) hi
      calc (1 + ‖ω‖) ^ (-(2 * γ)) ≤ (1 + Ω₀) ^ (-(2 * γ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ ≤ ((i : ℝ) + 1) ^ 2 * (1 + Ω₀) ^ (-(2 * γ)) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])))
    (fun ω => (mul_le_of_le_one_left (hf0 ω) (hW1 ω)).trans (hfC ω)) hM0 hG hk2 hFG
  refine main.trans ?_
  rw [hI, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hhΩ, one_pow, mul_one]
  -- every term is `≤ const · Ω₀^{-s}`
  have hX0 : 0 ≤ Ω₀ ^ (-s) := by positivity
  have t2 : (1 + Ω₀) ^ (-(2 * γ)) * Ω₀ ^ (-(2 * b)) ≤ Ω₀ ^ (-s) := by
    calc (1 + Ω₀) ^ (-(2 * γ)) * Ω₀ ^ (-(2 * b)) ≤ Ω₀ ^ (-(2 * γ)) * Ω₀ ^ (-(2 * b)) := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hΩpos (le_add_of_nonneg_left zero_le_one) (by linarith))
            (by positivity)
      _ = Ω₀ ^ (-s) := by rw [← Real.rpow_add hΩpos]; congr 1; simp only [s]; ring
  have t3 : (1 + Ω₀) ^ (-M) ≤ Ω₀ ^ (-s) :=
    (Real.rpow_le_rpow_of_nonpos hΩpos (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hΩ₀1 (by linarith))
  have hsum : A1 * (Cf * Ω₀ ^ (-s)) * (C * ∫ x, ‖g x‖ ^ 2) +
      2 * (3 ^ d * S * ((1 + Ω₀) ^ (-(2 * γ)) * Cf) * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) +
      2 * (Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I) ≤ K0 * Ω₀ ^ (-s) := by
    have e1 : A1 * (Cf * Ω₀ ^ (-s)) * (C * ∫ x, ‖g x‖ ^ 2) ≤ A1p * Cf * C * Ng * Ω₀ ^ (-s) := by
      have := mul_le_mul_of_nonneg_left hgN (by positivity : 0 ≤ A1 * Cf * C * Ω₀ ^ (-s))
      have h2 : A1 * Cf * C * Ng * Ω₀ ^ (-s) ≤ A1p * Cf * C * Ng * Ω₀ ^ (-s) := by gcongr
      nlinarith
    have e2 : 3 ^ d * S * ((1 + Ω₀) ^ (-(2 * γ)) * Cf) * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) ≤
        3 ^ d * Sm * Cf * (C₀ * |CW| * Ng) * Ω₀ ^ (-s) := by
      rw [abs_of_nonneg hCW]
      calc 3 ^ d * S * ((1 + Ω₀) ^ (-(2 * γ)) * Cf) * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)
          = 3 ^ d * S * Cf * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) *
            ((1 + Ω₀) ^ (-(2 * γ)) * Ω₀ ^ (-(2 * b))) := by ring
        _ ≤ 3 ^ d * Sm * Cf * (C₀ * CW * Ng) * Ω₀ ^ (-s) := by gcongr
    have e3 : Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I ≤
        Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * Ω₀ ^ (-s) := by
      calc Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I =
          Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * (1 + Ω₀) ^ (-M) := by ring
        _ ≤ _ := by gcongr
    simp only [K0]; nlinarith
  refine hsum.trans ?_
  -- `Ω₀^{-s} ≤ 2^{2b} ε^{2b} W(k) f(k) / c`
  have hk1 : 0 < 1 + ‖k‖ := by positivity
  have hkΩ : 1 + ‖k‖ ≤ 2 * ε * Ω₀ := by
    have : ‖k‖ ≤ ε * Ω₀ := by rw [hΩdef, mul_one_div]; exact hk
    linarith
  have h2ε : 2 * ε ≤ 1 := by linarith
  have hlow : cf * (1 + ‖k‖) ^ (-s) ≤ (1 + ‖k‖) ^ (-(2 * γ)) * f k := by
    calc cf * (1 + ‖k‖) ^ (-s) = (1 + ‖k‖) ^ (-(2 * γ)) * (cf * (1 + ‖k‖) ^ (-(2 * b))) := by
          rw [mul_left_comm, ← Real.rpow_add hk1]; congr 2; simp only [s]; ring
      _ ≤ _ := by gcongr; exact hfl k
  have hX : Ω₀ ^ (-s) ≤ (2 * ε) ^ s * (1 + ‖k‖) ^ (-s) := by
    have : (2 * ε * Ω₀) ^ (-s) ≤ (1 + ‖k‖) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hk1 hkΩ (by linarith)
    rw [Real.mul_rpow (by positivity) hΩpos.le, Real.rpow_neg (by positivity)] at this
    have h2 : 0 < (2 * ε) ^ s := by positivity
    rw [inv_mul_le_iff₀ h2] at this
    exact this
  have hs2 : (2 * ε) ^ s ≤ 2 ^ (2 * b) * ε ^ (2 * b) := by
    rw [← Real.mul_rpow (by norm_num) hε0.le]
    calc (2 * ε) ^ s = (2 * ε) ^ (2 * b) * (2 * ε) ^ (2 * γ) := by
          rw [← Real.rpow_add (by positivity)]
      _ ≤ (2 * ε) ^ (2 * b) * 1 := by
          gcongr; exact Real.rpow_le_one (by positivity) h2ε (by linarith)
      _ = _ := mul_one _
  have hfin : Ω₀ ^ (-s) ≤ 2 ^ (2 * b) * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k) / cf := by
    rw [le_div_iff₀ hcf]
    calc Ω₀ ^ (-s) * cf ≤ (2 * ε) ^ s * (1 + ‖k‖) ^ (-s) * cf := by gcongr
      _ = (2 * ε) ^ s * (cf * (1 + ‖k‖) ^ (-s)) := by ring
      _ ≤ 2 ^ (2 * b) * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k) := by
          gcongr
  have h2b : (2 : ℝ) ^ (2 * b) ≤ 2 ^ (2 * bp) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hWfk : 0 ≤ (1 + ‖k‖) ^ (-(2 * γ)) * f k := by have := hf0 k; positivity
  calc K0 * Ω₀ ^ (-s) ≤ K0 * (2 ^ (2 * b) * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k) / cf) := by
        gcongr
    _ ≤ K0 * (2 ^ (2 * bp) * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k) / cf) := by gcongr
    _ = _ := by ring

/-- **`lem:quclose`(a), power weights `W = (1+|ω|)^{-2γ}`** (fixed `b`; the case `b_- = b_+ = b` of
`lem_quclose_a_power_unif`). -/
theorem lem_quclose_a_power (CW : ℝ) (m : ℕ) {γ b cf Cf Ng CG M : ℝ} (hγ : 0 ≤ γ)
    (hb : (Module.finrank ℝ V : ℝ) < 2 * b) (hbm : 2 * b + 2 * γ < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hNg : 0 ≤ Ng) (hMs : 2 * b + 2 * γ ≤ M) (hMd : (Module.finrank ℝ V : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 →
      ∀ {k : V}, ‖k‖ ≤ ε / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∫ x, ‖g x‖ ^ 2 ≤ Ng →
      ∀ {G : V → ℂ}, (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-M)) → (∀ ω, angFT g ω = G (ω - k)) →
      ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k)) := by
  obtain ⟨K, hK, hU⟩ := lem_quclose_a_power_unif.{u} (V := V) CW m (bm := b) (bp := b) (CG := CG) hγ hb hbm hcf hCf
    hNg hMs hMd
  exact ⟨K, hK, fun t u K₁ h κ hW hK₁ hh ε hhε hε k hk => hU b le_rfl le_rfl t u K₁ h κ hW hK₁ hh hhε hε hk⟩

/-- The logarithmic weight `W_k(ω) = (1 + |log((1+|ω|)/(1+|k|))|)²`. -/
def logW (k ω : V) : ℝ := (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) ^ 2

set_option maxHeartbeats 1000000 in
/-- **`lem:quclose`(a), logarithmic weight `W = W_k`, uniformly in `b ∈ [b_-, b_+]`**: `∫ W_k f |p_k - q_k|² ≤ K ε^{2b} log²(e/ε) f(k)`
(`W_k(k) = 1`, `log(e/ε) = 1 + log(1/ε)`), under `c(1+|ω|)^{-2b} ≤ f ≤ C(1+|ω|)^{-2b}`, `d < 2b < 2m+2`,
`|G(ζ)| ≤ C_G(1+|ζ|)^{-M}`, `M ≥ 2b+1`, `M > d`. -/
theorem lem_quclose_a_log_unif (CW : ℝ) (m : ℕ) {bm bp cf Cf Ng CG M : ℝ}
    (hbl : (Module.finrank ℝ V : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hNg : 0 ≤ Ng) (hMs : 2 * bp + 1 ≤ M) (hMd : (Module.finrank ℝ V : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp →
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 →
      ∀ {k : V}, ‖k‖ ≤ ε / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∫ x, ‖g x‖ ^ 2 ≤ Ng →
      ∀ {G : V → ℂ}, (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-M)) → (∀ ω, angFT g ω = G (ω - k)) →
      ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (logW k ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k) := by
  obtain ⟨C, C₀, hC, hC₀, hsplit⟩ := close_shell_split.{u} (V := V) CW m
  set d := Module.finrank ℝ V
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hbm0 : 0 < bm := by linarith
  set η := (2 * (m : ℝ) + 2 - 2 * bp) / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  set sp := 2 * bp + 2 * η with hspdef
  have hspe : (2 : ℝ) ^ sp < 2 ^ (2 * m + 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; rw [hspdef, hηdef]; linarith)
  set I : ℝ := (∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-M))).toReal
  have hI : ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-M)) = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal (lintegral_one_add_norm_lt_top hMd).ne).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set A1p : ℝ := 2 ^ sp / (1 - 2 ^ sp / 2 ^ (2 * m + 2))
  have hA1p : 0 ≤ A1p := by
    have : (2 : ℝ) ^ sp / 2 ^ (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; exact hspe
    simp only [A1p]; exact div_nonneg (by positivity) (by linarith)
  set Sm := dyadicSum d bm
  have hSm : 0 ≤ Sm := dyadicSum_nonneg d bm
  set Bη : ℝ := (1 + 1 / η) ^ 2 * 2 ^ (2 * η)
  set Bbm : ℝ := (1 + 1 / bm) ^ 2
  set K0 : ℝ := A1p * (Cf * Bη) * C * Ng + 2 * (3 ^ d * Sm * (4 * Cf) * (C₀ * |CW| * Ng)) +
    2 * (Cf * Bbm * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * 9)
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨K0 * Bbm * 2 ^ (2 * bp) / cf, by positivity, fun b hbl' hbu => ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ hh ε hhε hε k hk g hg2 hg hgs hQ hgN G hG hFG f hfm hfl hfu
  have hb : (d : ℝ) < 2 * b := by linarith
  have hb0 : 0 < b := by linarith
  set s := 2 * b + 2 * η with hsdef
  have hs : 0 ≤ s := by rw [hsdef]; linarith
  have hM0 : 0 ≤ M := by linarith
  have hssp : s ≤ sp := by rw [hsdef, hspdef]; linarith
  have hse : (2 : ℝ) ^ s < 2 ^ (2 * m + 2) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) hssp) hspe
  set A1 : ℝ := 2 ^ s / (1 - 2 ^ s / 2 ^ (2 * m + 2))
  have hA1le : A1 ≤ A1p := geomRatio_mono hssp hspe
  have hA1 : 0 ≤ A1 := by
    have : (2 : ℝ) ^ s / 2 ^ (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; exact hse
    simp only [A1]; exact div_nonneg (by positivity) (by linarith)
  set S := dyadicSum d b
  have hS : 0 ≤ S := dyadicSum_nonneg d b
  have hSle : S ≤ Sm := dyadicSum_anti hbl hbl'
  set Bb : ℝ := (1 + 1 / b) ^ 2
  have hBble : Bb ≤ Bbm := by
    have : 1 / b ≤ 1 / bm := one_div_le_one_div_of_le hbm0 hbl'
    have : 0 ≤ 1 / b := by positivity
    simp only [Bb, Bbm]; gcongr
  have hCW : 0 ≤ CW := hW.CW_nonneg
  have hgI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hε0 : 0 < ε := hh.trans_le hhε
  set Ω₀ := 1 / h with hΩdef
  have hΩpos : 0 < Ω₀ := by positivity
  have hΩ₀1 : 1 ≤ Ω₀ := by rw [hΩdef, le_div_iff₀ hh]; linarith
  have hhΩ : h * Ω₀ = 1 := by rw [hΩdef]; field_simp
  have hkε : ‖k‖ ≤ ε * Ω₀ := by rw [hΩdef, mul_one_div]; exact hk
  have hεΩ : 1 ≤ ε * Ω₀ := by rw [hΩdef, mul_one_div, le_div_iff₀ hh]; linarith
  have hk2 : ‖k‖ ≤ Ω₀ / 2 := by nlinarith
  have hkΩ : ‖k‖ ≤ Ω₀ := by linarith
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfl ω)
  set L0 : ℝ := (1 + |Real.log ((1 + Ω₀) / (1 + ‖k‖))|) ^ 2
  have hL01 : 1 ≤ L0 := by
    simp only [L0]; nlinarith [abs_nonneg (Real.log ((1 + Ω₀) / (1 + ‖k‖)))]
  -- low frequencies
  have hlowW : ∀ ω : V, ‖ω‖ < Ω₀ → logW k ω * f ω ≤ (Cf * L0 * Ω₀ ^ (-(2 * b)) * Bη) *
      (Ω₀ / max 1 ‖ω‖) ^ s := by
    intro ω hω
    set x := Ω₀ / max 1 ‖ω‖
    have hρ : 0 < max 1 ‖ω‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hx1 : 1 ≤ x := by
      rw [le_div_iff₀ hρ, one_mul]; exact max_le hΩ₀1 hω.le
    have h1 := logWeight_le (b := ‖k‖) (norm_nonneg ω) (norm_nonneg k) hΩ₀1 hω.le
    have h2 := one_add_log_sq_le_rpow (x := 2 * x) (by linarith) hη
    have h3 := weight_le_of_power (B := 1) zero_le_one (by linarith : 0 ≤ 2 * b) hΩpos ω
    rw [one_mul, one_mul] at h3
    have hW0 : 0 ≤ logW k ω := by unfold logW; positivity
    calc logW k ω * f ω ≤ logW k ω * (Cf * (1 + ‖ω‖) ^ (-(2 * b))) := by gcongr; exact hfu ω
      _ ≤ ((1 + 1 / η) ^ 2 * (2 * x) ^ (2 * η) * L0) * (Cf * (Ω₀ ^ (-(2 * b)) * x ^ (2 * b))) := by
          gcongr
          · unfold logW; exact h1.trans (by gcongr)
      _ = (Cf * L0 * Ω₀ ^ (-(2 * b)) * Bη) * x ^ s := by
          simp only [Bη, s]
          rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_add (by linarith)]
          ring
  -- dyadic shells above `Ω₀`
  have hhighW : ∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω₀ ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω₀ →
      logW k ω ≤ ((i : ℝ) + 1) ^ 2 * (4 * L0) := fun i ω h1 h2 =>
    logWeight_le_high (norm_nonneg k) hΩpos.le i h1 h2
  -- global bound for the `q_k` tail
  set Ct : ℝ := Cf * Bb * (1 + Real.log (1 + Ω₀)) ^ 2
  have hCt : ∀ ω : V, logW k ω * f ω ≤ Ct := by
    intro ω
    have h1r : 0 < 1 + ‖ω‖ := by positivity
    have hg1 := logWeight_le_global (norm_nonneg ω) (norm_nonneg k)
    have hl : (1 + Real.log (1 + ‖k‖)) ^ 2 ≤ (1 + Real.log (1 + Ω₀)) ^ 2 := by
      have : Real.log (1 + ‖k‖) ≤ Real.log (1 + Ω₀) := Real.log_le_log (by positivity) (by linarith)
      have : 0 ≤ Real.log (1 + ‖k‖) := Real.log_nonneg (by linarith [norm_nonneg k])
      gcongr
    have hr := one_add_log_sq_le_rpow (x := 1 + ‖ω‖) (by linarith [norm_nonneg ω]) hb0
    have hW0 : 0 ≤ logW k ω := by unfold logW; positivity
    calc logW k ω * f ω ≤ ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + Real.log (1 + Ω₀)) ^ 2) *
          (Cf * (1 + ‖ω‖) ^ (-(2 * b))) := by
          have hg1' : logW k ω ≤ (1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + Real.log (1 + Ω₀)) ^ 2 := by
            unfold logW; exact hg1.trans (by gcongr)
          exact mul_le_mul hg1' (hfu ω) (hf0 ω) (by positivity)
      _ ≤ (Bb * (1 + ‖ω‖) ^ (2 * b) * (1 + Real.log (1 + Ω₀)) ^ 2) * (Cf * (1 + ‖ω‖) ^ (-(2 * b))) := by
          gcongr
      _ = Ct * ((1 + ‖ω‖) ^ (2 * b) * (1 + ‖ω‖) ^ (-(2 * b))) := by simp only [Ct]; ring
      _ = Ct := by rw [← Real.rpow_add h1r, add_neg_cancel, Real.rpow_zero, mul_one]
  have hWm : Measurable (logW k) := by unfold logW; fun_prop
  have main := hsplit t u K₁ h κ hW hK₁ hh hΩ₀1 le_rfl g hg2 hg hgs hQ
    (W := logW k) (f := f) (Ψ := Cf * L0 * Ω₀ ^ (-(2 * b)) * Bη) (s := s) (β := b) (Cf := Cf)
    (Wst := 4 * L0) (Ct := Ct) hWm hfm (fun ω => by unfold logW; positivity) hf0
    (by positivity) hs hse hlowW hCf (by positivity) hb hfu hhighW hCt hM0 hG hk2 hFG
  refine main.trans ?_
  rw [hI, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hhΩ, one_pow, mul_one]
  set X := L0 * Ω₀ ^ (-(2 * b))
  have hX0 : 0 ≤ X := by positivity
  -- the `q_k` tail is `≤ 9 Ω₀^{-2b} ≤ 9 X`
  have t3 : (1 + Real.log (1 + Ω₀)) ^ 2 * (1 + Ω₀) ^ (-M) ≤ 9 * X := by
    have h9 := one_add_log_sq_le_rpow (x := 1 + Ω₀) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    have hΩ1 : 0 < 1 + Ω₀ := by linarith
    calc (1 + Real.log (1 + Ω₀)) ^ 2 * (1 + Ω₀) ^ (-M)
        ≤ ((1 + 1 / (1 / 2)) ^ 2 * (1 + Ω₀) ^ (2 * (1 / 2 : ℝ))) * (1 + Ω₀) ^ (-M) := by gcongr
      _ = 9 * (1 + Ω₀) ^ (1 - M) := by
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_assoc, ← Real.rpow_add hΩ1]; norm_num; ring_nf
      _ ≤ 9 * Ω₀ ^ (-(2 * b)) := by
          gcongr
          exact (Real.rpow_le_rpow_of_nonpos hΩpos (by linarith) (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le hΩ₀1 (by linarith))
      _ ≤ 9 * X := by
          gcongr; exact le_mul_of_one_le_left (by positivity) hL01
  have hsum : A1 * (Cf * L0 * Ω₀ ^ (-(2 * b)) * Bη) * (C * ∫ x, ‖g x‖ ^ 2) +
      2 * (3 ^ d * S * (4 * L0 * Cf) * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) +
      2 * (Ct * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I) ≤ K0 * X := by
    have e1 : A1 * (Cf * L0 * Ω₀ ^ (-(2 * b)) * Bη) * (C * ∫ x, ‖g x‖ ^ 2) ≤
        A1p * (Cf * Bη) * C * Ng * X := by
      have := mul_le_mul_of_nonneg_left hgN (by positivity : 0 ≤ A1 * (Cf * Bη) * C * X)
      have h2 : A1 * (Cf * Bη) * C * Ng * X ≤ A1p * (Cf * Bη) * C * Ng * X := by gcongr
      simp only [X] at this h2 ⊢; nlinarith
    have e2 : 3 ^ d * S * (4 * L0 * Cf) * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) ≤
        3 ^ d * Sm * (4 * Cf) * (C₀ * |CW| * Ng) * X := by
      rw [abs_of_nonneg hCW]
      calc 3 ^ d * S * (4 * L0 * Cf) * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) =
          3 ^ d * S * (4 * Cf) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) * X := by simp only [X]; ring
        _ ≤ 3 ^ d * Sm * (4 * Cf) * (C₀ * CW * Ng) * X := by gcongr
    have e3 : Ct * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I ≤
        Cf * Bbm * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * 9 * X := by
      calc Ct * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I =
          Cf * Bb * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * ((1 + Real.log (1 + Ω₀)) ^ 2 * (1 + Ω₀) ^ (-M)) := by
            simp only [Ct]; ring
        _ ≤ Cf * Bb * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * (9 * X) := by gcongr
        _ ≤ Cf * Bbm * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * (9 * X) := by gcongr
        _ = _ := by ring
    simp only [K0]; nlinarith
  refine hsum.trans ?_
  -- `X = W_k(Ω₀) Ω₀^{-2b} ≤ (1+1/b)² 2^{2b} ε^{2b} log²(e/ε) f(k)/c`
  have hk1 : 0 < 1 + ‖k‖ := by positivity
  set x := (1 + ‖k‖) / Ω₀
  have hx0 : 0 < x := by positivity
  have hx2 : x ≤ 2 * ε := by rw [div_le_iff₀ hΩpos]; linarith
  have hL0 : L0 ≤ (1 + Real.log (2 / x)) ^ 2 := by
    have hq1 : 1 ≤ (1 + Ω₀) / (1 + ‖k‖) := by rw [le_div_iff₀ hk1]; linarith
    have hq2 : (1 + Ω₀) / (1 + ‖k‖) ≤ 2 / x := by
      simp only [x]; rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hk1]; linarith
    simp only [L0]
    rw [abs_of_nonneg (Real.log_nonneg hq1)]
    have := Real.log_le_log (by linarith) hq2
    have := Real.log_nonneg hq1
    gcongr
  have hΩx : Ω₀ ^ (-(2 * b)) = x ^ (2 * b) * (1 + ‖k‖) ^ (-(2 * b)) := by
    simp only [x]
    rw [Real.div_rpow hk1.le hΩpos.le, Real.rpow_neg hk1.le, Real.rpow_neg hΩpos.le]
    field_simp
  have hfk : cf * (1 + ‖k‖) ^ (-(2 * b)) ≤ f k := hfl k
  have hXb : X ≤ Bb * 2 ^ (2 * b) * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k / cf := by
    rw [le_div_iff₀ hcf]
    have hsup := rpow_mul_one_add_log_sq_le hx0 hx2 (by linarith) hb0
    rw [Real.mul_rpow (by norm_num) hε0.le] at hsup
    calc X * cf = L0 * x ^ (2 * b) * (cf * (1 + ‖k‖) ^ (-(2 * b))) := by simp only [X]; rw [hΩx]; ring
      _ ≤ (1 + Real.log (2 / x)) ^ 2 * x ^ (2 * b) * f k :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL0 (by positivity)) hfk (by positivity) (by positivity)
      _ = (x ^ (2 * b) * (1 + Real.log (2 / x)) ^ 2) * f k := by ring
      _ ≤ ((1 + 1 / b) ^ 2 * (2 ^ (2 * b) * ε ^ (2 * b)) * (1 + Real.log (1 / ε)) ^ 2) * f k :=
          mul_le_mul_of_nonneg_right hsup (hf0 k)
      _ = _ := by rw [show Bb = (1 + 1 / b) ^ 2 from rfl]; ring
  have h2b : (2 : ℝ) ^ (2 * b) ≤ 2 ^ (2 * bp) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hL1 : 0 ≤ (1 + Real.log (1 / ε)) ^ 2 * f k := by have := hf0 k; positivity
  calc K0 * X ≤ K0 * (Bb * 2 ^ (2 * b) * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k / cf) := by gcongr
    _ ≤ K0 * (Bbm * 2 ^ (2 * bp) * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k / cf) := by
        have := hf0 k
        gcongr
    _ = _ := by ring

/-- **`lem:quclose`(a), logarithmic weight** (fixed `b`; the case `b_- = b_+ = b` of `lem_quclose_a_log_unif`). -/
theorem lem_quclose_a_log (CW : ℝ) (m : ℕ) {b cf Cf Ng CG M : ℝ}
    (hb : (Module.finrank ℝ V : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hNg : 0 ≤ Ng) (hMs : 2 * b + 1 ≤ M) (hMd : (Module.finrank ℝ V : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 →
      ∀ {k : V}, ‖k‖ ≤ ε / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∫ x, ‖g x‖ ^ 2 ≤ Ng →
      ∀ {G : V → ℂ}, (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-M)) → (∀ ω, angFT g ω = G (ω - k)) →
      ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (logW k ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k) := by
  obtain ⟨K, hK, hU⟩ := lem_quclose_a_log_unif.{u} (V := V) CW m (bm := b) (bp := b) (CG := CG) hb hbm hcf hCf
    hNg hMs hMd
  exact ⟨K, hK, fun t u K₁ h κ hW hK₁ hh ε hhε hε k hk => hU b le_rfl le_rfl t u K₁ h κ hW hK₁ hh hhε hε hk⟩

set_option maxHeartbeats 1000000 in
/-- **`lem:quclose`(b), from the two properties of `g̃`, uniformly in `b ∈ [b_-, b_+]`**. Let `g̃ = χ∑_k c_k e^{-i⟨k,·⟩}/‖q_k‖_f`
(so `𝓜g̃ - 𝓕g̃ = ∑_k c_k(p_k - q_k)/‖q_k‖_f`) satisfy, with `|c| ≤ c_n`, `E = ε/h = εΩ₀`,
`‖g̃‖₂² ≤ Λ E^{2b} c_n²` (orthogonality on `Q_L` and `‖q_k‖² ≥ cf(k)`) and
`|𝓕g̃(ω)| ≤ Γ c_n E^{b+d/2} |ω|^{-M}` for `|ω| ≥ Ω₀`. Then `∫ f |𝓜g̃ - 𝓕g̃|² ≤ K ε^{2b} c_n²`. -/
theorem lem_quclose_b_unif (CW : ℝ) (m : ℕ) {bm bp Cf Λ Γ M : ℝ}
    (hbl : (Module.finrank ℝ V : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hCf : 0 ≤ Cf) (hΛ : 0 ≤ Λ)
    (hMs : 2 * bp + (Module.finrank ℝ V : ℝ) ≤ M) (hMd : (Module.finrank ℝ V : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp →
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∀ {cn : ℝ}, 0 ≤ cn → ∫ x, ‖g x‖ ^ 2 ≤ Λ * (ε / h) ^ (2 * b) * cn ^ 2 →
      (∀ ω : V, 1 / h ≤ ‖ω‖ →
        ‖angFT g ω‖ ≤ Γ * cn * (ε / h) ^ (b + (Module.finrank ℝ V : ℝ) / 2) * ‖ω‖ ^ (-M)) →
      ∀ {f : V → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * cn ^ 2) := by
  obtain ⟨C, C₀, hC, hC₀, hcore⟩ := close_shell_split_core.{u} (V := V) CW m
  set d := Module.finrank ℝ V
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hbm0 : 0 < bm := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hsep : (2 : ℝ) ^ (2 * bp) < 2 ^ (2 * m + 2) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  set I : ℝ := (∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-M))).toReal
  have hI : ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-M)) = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal (lintegral_one_add_norm_lt_top hMd).ne).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set A1p : ℝ := 2 ^ (2 * bp) / (1 - 2 ^ (2 * bp) / 2 ^ (2 * m + 2))
  have hA1p : 0 ≤ A1p := by
    have : (2 : ℝ) ^ (2 * bp) / 2 ^ (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; exact hsep
    simp only [A1p]; exact div_nonneg (by positivity) (by linarith)
  set Sm := dyadicSum d bm
  have hSm : 0 ≤ Sm := dyadicSum_nonneg d bm
  set K0 : ℝ := A1p * Cf * C * Λ + 2 * (3 ^ d * Sm * Cf * (C₀ * |CW| * Λ)) +
    2 * (Cf * (|Γ| * 2 ^ M) ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I)
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨K0, hK0, fun b hbl' hbu => ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ hh ε hhε hε g hg2 hg hgs hQ cn hcn hgN hFg f hfm hf0 hfu
  have hb : (d : ℝ) < 2 * b := by linarith
  have hb0 : 0 < b := by linarith
  have h2b : 2 * b ≤ 2 * bp := by linarith
  have hse : (2 : ℝ) ^ (2 * b) < 2 ^ (2 * m + 2) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2b) hsep
  set A1 : ℝ := 2 ^ (2 * b) / (1 - 2 ^ (2 * b) / 2 ^ (2 * m + 2))
  have hA1le : A1 ≤ A1p := geomRatio_mono h2b hsep
  have hA1 : 0 ≤ A1 := by
    have : (2 : ℝ) ^ (2 * b) / 2 ^ (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; exact hse
    simp only [A1]; exact div_nonneg (by positivity) (by linarith)
  set S := dyadicSum d b
  have hS : 0 ≤ S := dyadicSum_nonneg d b
  have hSle : S ≤ Sm := dyadicSum_anti hbl hbl'
  have hCW : 0 ≤ CW := hW.CW_nonneg
  have hgI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hε0 : 0 < ε := hh.trans_le hhε
  set Ω₀ := 1 / h with hΩdef
  have hΩpos : 0 < Ω₀ := by positivity
  have hΩ₀1 : 1 ≤ Ω₀ := by rw [hΩdef, le_div_iff₀ hh]; linarith
  have hhΩ : h * Ω₀ = 1 := by rw [hΩdef]; field_simp
  have hE : ε / h = ε * Ω₀ := by rw [hΩdef, mul_one_div]
  have hEpos : 0 < ε * Ω₀ := by positivity
  have hfC : ∀ ω : V, f ω ≤ Cf := fun ω => (hfu ω).trans
    (mul_le_of_le_one_right hCf (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (by linarith)))
  have main := hcore t u K₁ h κ hW hK₁ hh hΩ₀1 le_rfl g hg2 hg hgs hQ
    (W := fun _ => (1 : ℝ)) (f := f) (Ψ := Cf * Ω₀ ^ (-(2 * b))) (s := 2 * b) (β := b) (Cf := Cf)
    (Wst := 1) measurable_const hfm hf0 (by positivity) (by linarith) hse
    (fun ω _ => by rw [one_mul]; exact (hfu ω).trans (weight_le_of_power hCf (by linarith) hΩpos ω))
    hCf zero_le_one hb hfu
    (fun i _ _ _ => by rw [mul_one]; exact one_le_pow₀ (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]))
  simp only [one_mul] at main
  -- the `𝓕g̃` tail, via `tail_shift_le` applied to `1_{|ω| ≥ Ω₀} 𝓕g̃`
  set T : Set V := {ω : V | Ω₀ ≤ ‖ω‖}
  have hT : MeasurableSet T := measurableSet_le measurable_const measurable_norm
  set CG : ℝ := |Γ| * cn * (ε * Ω₀) ^ (b + (d : ℝ) / 2) * 2 ^ M
  have hGd : ∀ ζ : V, ‖T.indicator (angFT g) ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-M) := by
    intro ζ
    by_cases hζ : ζ ∈ T
    · rw [Set.indicator_of_mem hζ]
      have hζ1 : Ω₀ ≤ ‖ζ‖ := hζ
      have hz0 : 0 < ‖ζ‖ := by linarith
      have h1 := hFg ζ hζ1
      rw [hE] at h1
      have hpow : ‖ζ‖ ^ (-M) ≤ 2 ^ M * (1 + ‖ζ‖) ^ (-M) := by
        calc ‖ζ‖ ^ (-M) ≤ ((1 + ‖ζ‖) / 2) ^ (-M) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          _ = 2 ^ M * (1 + ‖ζ‖) ^ (-M) := by
              rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              field_simp
      calc ‖angFT g ζ‖ ≤ Γ * cn * (ε * Ω₀) ^ (b + (d : ℝ) / 2) * ‖ζ‖ ^ (-M) := h1
        _ ≤ |Γ| * cn * (ε * Ω₀) ^ (b + (d : ℝ) / 2) * ‖ζ‖ ^ (-M) := by
            gcongr; exact le_abs_self Γ
        _ ≤ |Γ| * cn * (ε * Ω₀) ^ (b + (d : ℝ) / 2) * (2 ^ M * (1 + ‖ζ‖) ^ (-M)) := by gcongr
        _ = CG * (1 + ‖ζ‖) ^ (-M) := by simp only [CG]; ring
    · rw [Set.indicator_of_notMem hζ, norm_zero]
      positivity
  have htail := tail_shift_le (W := fun _ => (1 : ℝ)) (f := f) (Cf := Cf) hM0 hGd (k := 0)
    (Ω := Ω₀) (by rw [norm_zero]; linarith) (fun _ => zero_le_one) (fun _ => le_rfl) hf0 hfC
  simp only [one_mul, sub_zero] at htail
  have htail' : ∫⁻ ω in T, ENNReal.ofReal (f ω) * ‖angFT g ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M)) * ENNReal.ofReal I := by
    rw [← hI]
    refine le_trans (le_of_eq ?_) htail
    refine setLIntegral_congr_fun hT fun ω hω => ?_
    rw [Set.indicator_of_mem hω]
  refine main.trans ((add_le_add le_rfl (mul_le_mul_right htail' 2)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hhΩ, one_pow, mul_one]
  have hgN' : ∫ x, ‖g x‖ ^ 2 ≤ Λ * (ε * Ω₀) ^ (2 * b) * cn ^ 2 := by rw [← hE]; exact hgN
  have hΩε : Ω₀ ^ (-(2 * b)) * (ε * Ω₀) ^ (2 * b) = ε ^ (2 * b) := by
    rw [Real.mul_rpow hε0.le hΩpos.le, Real.rpow_neg hΩpos.le]; field_simp
  have hg' : Ω₀ ^ (-(2 * b)) * ∫ x, ‖g x‖ ^ 2 ≤ Λ * ε ^ (2 * b) * cn ^ 2 := by
    calc Ω₀ ^ (-(2 * b)) * ∫ x, ‖g x‖ ^ 2 ≤ Ω₀ ^ (-(2 * b)) * (Λ * (ε * Ω₀) ^ (2 * b) * cn ^ 2) := by
          gcongr
      _ = Λ * (Ω₀ ^ (-(2 * b)) * (ε * Ω₀) ^ (2 * b)) * cn ^ 2 := by ring
      _ = _ := by rw [hΩε]
  have hCG : CG ^ 2 * (1 + Ω₀) ^ (-M) ≤ (|Γ| * 2 ^ M) ^ 2 * cn ^ 2 * ε ^ (2 * b) := by
    have hEp : ((ε * Ω₀) ^ (b + (d : ℝ) / 2)) ^ 2 = (ε * Ω₀) ^ (2 * b + d) := by
      rw [← Real.rpow_mul_natCast hEpos.le]; congr 1; push_cast; ring
    have h1 : (ε * Ω₀) ^ (2 * b + d) * (1 + Ω₀) ^ (-M) ≤ ε ^ (2 * b) := by
      rw [Real.mul_rpow hε0.le hΩpos.le]
      have hεd : ε ^ (2 * b + d) ≤ ε ^ (2 * b) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) (by linarith)
      have hΩM : Ω₀ ^ (2 * b + d) * (1 + Ω₀) ^ (-M) ≤ 1 := by
        calc Ω₀ ^ (2 * b + d) * (1 + Ω₀) ^ (-M) ≤ Ω₀ ^ (2 * b + d) * Ω₀ ^ (-(2 * b + d)) := by
              gcongr
              exact (Real.rpow_le_rpow_of_nonpos hΩpos (by linarith) (by linarith)).trans
                (Real.rpow_le_rpow_of_exponent_le hΩ₀1 (by linarith))
          _ = 1 := by rw [← Real.rpow_add hΩpos, add_neg_cancel, Real.rpow_zero]
      calc ε ^ (2 * b + d) * Ω₀ ^ (2 * b + d) * (1 + Ω₀) ^ (-M)
          = ε ^ (2 * b + d) * (Ω₀ ^ (2 * b + d) * (1 + Ω₀) ^ (-M)) := by ring
        _ ≤ ε ^ (2 * b) * 1 := mul_le_mul hεd hΩM (by positivity) (by positivity)
        _ = _ := mul_one _
    calc CG ^ 2 * (1 + Ω₀) ^ (-M) = (|Γ| * 2 ^ M) ^ 2 * cn ^ 2 *
          (((ε * Ω₀) ^ (b + (d : ℝ) / 2)) ^ 2 * (1 + Ω₀) ^ (-M)) := by simp only [CG]; ring
      _ = (|Γ| * 2 ^ M) ^ 2 * cn ^ 2 * ((ε * Ω₀) ^ (2 * b + d) * (1 + Ω₀) ^ (-M)) := by rw [hEp]
      _ ≤ _ := by gcongr
  have e1 : A1 * (Cf * Ω₀ ^ (-(2 * b))) * (C * ∫ x, ‖g x‖ ^ 2) ≤ A1p * Cf * C * Λ * ε ^ (2 * b) * cn ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ A1 * Cf * C)
    have h2 : A1 * Cf * C * Λ * ε ^ (2 * b) * cn ^ 2 ≤ A1p * Cf * C * Λ * ε ^ (2 * b) * cn ^ 2 := by gcongr
    nlinarith
  have e2 : 3 ^ d * S * Cf * Ω₀ ^ (-(2 * b)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) ≤
      3 ^ d * Sm * Cf * (C₀ * |CW| * Λ) * ε ^ (2 * b) * cn ^ 2 := by
    rw [abs_of_nonneg hCW]
    have := mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 3 ^ d * S * Cf * C₀ * CW)
    have h2 : 3 ^ d * S * Cf * (C₀ * CW * Λ) * ε ^ (2 * b) * cn ^ 2 ≤
        3 ^ d * Sm * Cf * (C₀ * CW * Λ) * ε ^ (2 * b) * cn ^ 2 := by gcongr
    nlinarith
  have e3 : Cf * CG ^ 2 * ((2 : ℝ) ^ M) ^ 2 * (1 + Ω₀) ^ (-M) * I ≤
      Cf * (|Γ| * 2 ^ M) ^ 2 * ((2 : ℝ) ^ M) ^ 2 * I * ε ^ (2 * b) * cn ^ 2 := by
    have := mul_le_mul_of_nonneg_left hCG (by positivity : 0 ≤ Cf * ((2 : ℝ) ^ M) ^ 2 * I)
    nlinarith
  simp only [K0]; nlinarith

/-- **`lem:quclose`(b), from the two properties of `g̃`** (fixed `b`; the case `b_- = b_+ = b` of
`lem_quclose_b_unif`). -/
theorem lem_quclose_b (CW : ℝ) (m : ℕ) {b Cf Λ Γ M : ℝ}
    (hb : (Module.finrank ℝ V : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hCf : 0 ≤ Cf) (hΛ : 0 ≤ Λ)
    (hMs : 2 * b + (Module.finrank ℝ V : ℝ) ≤ M) (hMd : (Module.finrank ℝ V : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∀ {cn : ℝ}, 0 ≤ cn → ∫ x, ‖g x‖ ^ 2 ≤ Λ * (ε / h) ^ (2 * b) * cn ^ 2 →
      (∀ ω : V, 1 / h ≤ ‖ω‖ →
        ‖angFT g ω‖ ≤ Γ * cn * (ε / h) ^ (b + (Module.finrank ℝ V : ℝ) / 2) * ‖ω‖ ^ (-M)) →
      ∀ {f : V → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * cn ^ 2) := by
  obtain ⟨K, hK, hU⟩ := lem_quclose_b_unif.{u} (V := V) CW m (bm := b) (bp := b) (Γ := Γ) hb hbm hCf hΛ hMs hMd
  exact ⟨K, hK, fun t u K₁ h κ hW hK₁ hh ε hhε hε => hU b le_rfl le_rfl t u K₁ h κ hW hK₁ hh hhε hε⟩

/-- **`lem:quclose`(c), the `ε_U` claim**, in any normed space `H` (the paper's `L²(f₀)`): if
`‖p_k - q_k‖² ≤ ϵ² c f(k)` (part (a) with `W = 1`, `ϵ² c = K ε^{2β₀} log²(e/ε)`), `‖q_k‖² ≥ c f(k)`
(`gd-lem:taperc`), the Gram condition `‖∑ c_k (p_k - q_k)/‖q_k‖‖ ≤ ϵ|c|` (part (b)) and `ϵ ≤ 1/4`, then
`u_k = p_k/‖p_k‖` satisfy `‖∑ c_k (u_k - ũ_k)‖ ≤ 2(1 + γ^{1/2}) ϵ |c|` (`lem:tv-close`, `epsU_le`). -/
theorem lem_quclose_c_epsU {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {K : Type*} [Fintype K] {P Q : K → H} {fk : K → ℝ} {cq ϵ γ : ℝ} (hQ : ∀ k, Q k ≠ 0)
    (hϵ0 : 0 ≤ ϵ) (hϵ : ϵ ≤ 1 / 4) (ha : ∀ k, ‖P k - Q k‖ ^ 2 ≤ ϵ ^ 2 * (cq * fk k))
    (hq : ∀ k, cq * fk k ≤ ‖Q k‖ ^ 2)
    (hgram : ∀ c : K → 𝕜, ‖∑ k, c k • (((‖Q k‖ : 𝕜))⁻¹ • (P k - Q k))‖ ≤ ϵ * GaussianLean.ModelClose.l2 c)
    (hγ : 0 ≤ γ)
    (hGt : ∀ c : K → 𝕜, ‖∑ k, c k • GaussianLean.ModelClose.nrmz 𝕜 (Q k)‖ ≤
      Real.sqrt γ * GaussianLean.ModelClose.l2 c) (c : K → 𝕜) :
    ‖∑ k, c k • (GaussianLean.ModelClose.nrmz 𝕜 (P k) - GaussianLean.ModelClose.nrmz 𝕜 (Q k))‖ ≤
      2 * (1 + Real.sqrt γ) * ϵ * GaussianLean.ModelClose.l2 c := by
  refine GaussianLean.ModelClose.epsU_le hQ hϵ0 hϵ (fun k => ?_) hgram hγ hGt c
  have h2 : ‖P k - Q k‖ ^ 2 ≤ (ϵ * ‖Q k‖) ^ 2 := by
    rw [mul_pow]; exact (ha k).trans (mul_le_mul_of_nonneg_left (hq k) (sq_nonneg ϵ))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

end MLEJets.QuClose
