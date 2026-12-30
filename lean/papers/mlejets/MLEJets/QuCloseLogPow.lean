import MLEJets.QuCloseCPaper
import MLEJets.Constr2QuadWLog

/-!
# `lem:quclose`(c) for symbols with a logarithmic oscillation and polynomial growth

Paper: `supp/part2.tex`, proof of `prop:nlkl` (field symbol `e^{s} − 1`, `s = v₀ + v₁L_a`). For `v₁ < 0` the symbol
grows like `|ω|^{2|v₁|}`, so its oscillation is only bounded by `2B W_k(ω)^{1/2}ρ_k(ω)^{2|v₁|}`, `ρ_k(ω) =
(1+|ω|)/(1+|k|)`. The weight used here is

  `Φ^α_k(ω) = W_k(ω)(1 + ρ_k(ω)^{2α})`  (`logWpow`), `W_k = logW k`,

which dominates `W_k ρ_k^{4α'}` for `0 ≤ 2α' ≤ α`. The closeness estimate for `Φ^α_k` is part (a) with the logarithmic
weight (`quclose_a_tv_log`) applied twice: to `f₀` (exponent `β₀`) and to the density `(1+|ω|)^{2α}f₀` (exponent
`β₀ − α`, which still exceeds `d/2`). The rate is `ϵ = C₁ε^{β₀−α}(1 + log(1/ε))`.

* `logWpow`, `one_le_logWpow`, `logWpow_self`, `logWpow_le`: `Φ^α_k(ω) ≤ (1+|ω−k|)^{2+2α}Φ^α_k(k)`.
* **`lem_quclose_c_logpow_paper`**: `|g(ω) − g(k)| ≤ 2B(Φ^α_k(ω))^{1/2}` gives `d_k(g) ≤ C₂Bϵ`.
* **`quad_pCoef_logpow_paper`**: the same in Rayleigh form (with `quad_pCoef_w`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace MLEJets.QuCloseC

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose
  MLEJets.TvClose
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The weight `Φ^α_k(ω) = W_k(ω)(1 + ((1+|ω|)/(1+|k|))^{2α})`. -/
def logWpow (α : ℝ) (k ω : E) : ℝ := logW k ω * (1 + ((1 + ‖ω‖) / (1 + ‖k‖)) ^ (2 * α))

lemma one_le_logWpow (α : ℝ) (k ω : E) : 1 ≤ logWpow α k ω := by
  unfold logWpow
  have h1 := one_le_logW k ω
  have h2 : 0 ≤ ((1 + ‖ω‖) / (1 + ‖k‖)) ^ (2 * α) := by positivity
  nlinarith

lemma measurable_logWpow (α : ℝ) (k : E) : Measurable (logWpow α k) := by
  unfold logWpow; exact (measurable_logW k).mul (by fun_prop)

lemma logWpow_self (α : ℝ) (k : E) : logWpow α k k = 2 := by
  unfold logWpow logW
  rw [div_self (by positivity : (1 + ‖k‖ : ℝ) ≠ 0)]
  simp; norm_num

/-- `ρ_k(ω) = (1+|ω|)/(1+|k|) ≤ 1 + |ω − k|`. -/
lemma ratio_le_one_add_norm_sub (ω k : E) : (1 + ‖ω‖) / (1 + ‖k‖) ≤ 1 + ‖ω - k‖ := by
  have hk : 0 < 1 + ‖k‖ := by positivity
  rw [div_le_iff₀ hk]
  have h1 := norm_nonneg k; have h2 := norm_nonneg (ω - k)
  have h3 : ‖ω‖ ≤ ‖k‖ + ‖ω - k‖ := by
    have := norm_add_le k (ω - k); simpa using this
  nlinarith

/-- **`Φ^α_k(ω) ≤ (1+|ω−k|)^{2+2α} Φ^α_k(k)`** (the input of `taper_weighted_lintegral_le`). -/
lemma logWpow_le {α : ℝ} (hα : 0 ≤ α) (k ω : E) :
    logWpow α k ω ≤ (1 + ‖ω - k‖) ^ (2 + 2 * α) * logWpow α k k := by
  rw [logWpow_self]
  have ht : 1 ≤ 1 + ‖ω - k‖ := by linarith [norm_nonneg (ω - k)]
  have ht0 : 0 < 1 + ‖ω - k‖ := by linarith
  have hW : logW k ω ≤ (1 + ‖ω - k‖) ^ (2 : ℝ) := by
    unfold logW
    rw [Real.rpow_two]
    have := abs_log_div_le_norm_sub ω k
    gcongr
  have hρ0 : 0 ≤ (1 + ‖ω‖) / (1 + ‖k‖) := by positivity
  have hρ : ((1 + ‖ω‖) / (1 + ‖k‖)) ^ (2 * α) ≤ (1 + ‖ω - k‖) ^ (2 * α) :=
    Real.rpow_le_rpow hρ0 (ratio_le_one_add_norm_sub ω k) (by linarith)
  have h1 : 1 ≤ (1 + ‖ω - k‖) ^ (2 * α) := Real.one_le_rpow ht (by linarith)
  have hsplit : (1 + ‖ω - k‖) ^ (2 + 2 * α) = (1 + ‖ω - k‖) ^ (2 : ℝ) * (1 + ‖ω - k‖) ^ (2 * α) :=
    Real.rpow_add ht0 _ _
  unfold logWpow
  rw [hsplit]
  have hW0 : 0 ≤ logW k ω := zero_le_one.trans (one_le_logW k ω)
  calc logW k ω * (1 + ((1 + ‖ω‖) / (1 + ‖k‖)) ^ (2 * α))
      ≤ (1 + ‖ω - k‖) ^ (2 : ℝ) * (2 * (1 + ‖ω - k‖) ^ (2 * α)) :=
        mul_le_mul hW (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- The pointwise splitting `Φ^α_k f = W_k f + (1+|k|)^{-2α} W_k ((1+|ω|)^{2α} f)`. -/
lemma logWpow_mul_eq (α : ℝ) (k ω : E) (f : ℝ) :
    logWpow α k ω * f = logW k ω * f + (1 + ‖k‖) ^ (-(2 * α)) * (logW k ω * ((1 + ‖ω‖) ^ (2 * α) * f)) := by
  unfold logWpow
  have hk : 0 < 1 + ‖k‖ := by positivity
  have hω : 0 ≤ 1 + ‖ω‖ := by positivity
  rw [Real.div_rpow hω hk.le, Real.rpow_neg hk.le]
  have : (1 + ‖k‖) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  field_simp

set_option maxHeartbeats 1000000 in
/-- **`lem:quclose`(c) for the weight `Φ^α_k`**: with `ϵ = C₁ε^{β₀−α}(1 + log(1/ε)) ≤ 1/4`, if
`|g(ω) − g(k)| ≤ 2B Φ^α_k(ω)^{1/2}` then `d_k(g) ≤ C₂Bϵ` for `|k| ≤ ε/h`. Needs `d < 2(β₀ − α)`. -/
theorem lem_quclose_c_logpow_paper (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {f₀ : E → ℝ} {Cr Mr : ℝ} (hf : DensityRatio f₀ Cr Mr) (hfi : Integrable f₀) {β₀ α cf Cf M : ℝ}
    (hα : 0 ≤ α) (hb : (d : ℝ) < 2 * (β₀ - α)) (hbm : 2 * β₀ < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * β₀ + 1 ≤ M) (hMd : (d : ℝ) < M) (hfl : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω)
    (hfu : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → C₁ * ε ^ (β₀ - α) * (1 + Real.log (1 / ε)) ≤ 1 / 4 → ∀ (k : E), ‖k‖ ≤ ε / h →
      ∀ {B : ℝ} {g : E → ℝ}, 0 ≤ B → Measurable g →
      (∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logWpow α k ω)) →
      let p : E → ℂ := lprM t u (modul k (cplx χ))
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f₀
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        C₂ * B * (C₁ * ε ^ (β₀ - α) * (1 + Real.log (1 / ε))) := by
  have hb0 : (d : ℝ) < 2 * β₀ := by linarith
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  obtain ⟨K0, hK0, hA0⟩ := quclose_a_tv_power.{u} CW m hχ (γ := 0) (b := β₀) (cf := cf) (Cf := Cf) (M := M)
    le_rfl hb0 (by linarith) hcf hCf (by linarith) hMd
  obtain ⟨KL, hKL, hAL⟩ := quclose_a_tv_log.{u} CW m hχ (b := β₀) (cf := cf) (Cf := Cf) (M := M) hb0 hbm hcf hCf
    hMs hMd
  obtain ⟨KP, hKP, hAP⟩ := quclose_a_tv_log.{u} CW m hχ (b := β₀ - α) (cf := cf) (Cf := Cf) (M := M) hb
    (by linarith) hcf hCf (by linarith) hMd
  obtain ⟨C4, hC4, h4⟩ := taper_weighted_lintegral_le hf hfi hχ hne (2 + 2 * α)
  set C2 := Real.sqrt (2 * C4) with hC2
  have hC20 : 0 ≤ C2 := Real.sqrt_nonneg _
  set C₁ := Real.sqrt (K0 / c + (KL / c + KP / c))
  have hC₁sq : C₁ ^ 2 = K0 / c + (KL / c + KP / c) := Real.sq_sqrt (by positivity)
  refine ⟨C₁, 2 * (4 / 3 * (1 + C2) + 6 + 3 * C2), Real.sqrt_nonneg _, by positivity,
    fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε hϵ k hk B g hB hg hgB => ?_⟩
  intro p q ν P Q
  have hε0 : 0 < ε := hh.trans_le hhε
  have hε1 : ε ≤ 1 := by linarith
  set ϵ := C₁ * ε ^ (β₀ - α) * (1 + Real.log (1 / ε))
  have hl0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hϵ0 : 0 ≤ ϵ := by positivity
  have hQ : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hfk := (hf.pos k).le
  have hfQ : f₀ k ≤ Q ^ 2 / c := by rw [le_div_iff₀ hc]; linarith [hlow k]
  have hp : MemLp p 2 ν := memLp_p hfi χ t u k
  have hq : MemLp q 2 ν := memLp_q hfi hχ k
  have hεb : ε ^ (2 * β₀) ≤ ε ^ (2 * (β₀ - α)) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have he : ε ^ (2 * (β₀ - α)) = (ε ^ (β₀ - α)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
  have hL1 : 1 ≤ (1 + Real.log (1 / ε)) ^ 2 := by nlinarith
  -- the comparison `K X f₀(k) ≤ (ϵQ)²` for `K/c ≤ C₁²`, `X ≤ ε^{2(β₀−α)}(1+log(1/ε))²`
  have hkey : ∀ {K' X : ℝ}, 0 ≤ K' → K' / c ≤ C₁ ^ 2 → 0 ≤ X →
      X ≤ ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2 → K' * X * f₀ k ≤ (ϵ * Q) ^ 2 := by
    intro K' X hK' hKc hX0 hX
    calc K' * X * f₀ k ≤ K' * X * (Q ^ 2 / c) := by gcongr
      _ = K' / c * X * Q ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2) * Q ^ 2 := by gcongr
      _ = (ϵ * Q) ^ 2 := by simp only [ϵ]; rw [he]; ring
  have hK0c : K0 / c ≤ C₁ ^ 2 := by
    rw [hC₁sq]; have : 0 ≤ KL / c := by positivity
    have : 0 ≤ KP / c := by positivity
    linarith
  have hKLc : (KL + KP) / c ≤ C₁ ^ 2 := by
    rw [hC₁sq, add_div]; have : 0 ≤ K0 / c := by positivity
    linarith
  -- (a) with `W = 1`
  have ha1 : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    have h0 := hA0 t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at h0
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    have := hkey (K' := K0) (X := ε ^ (2 * β₀)) hK0 hK0c (by positivity)
      (by nlinarith [Real.rpow_nonneg hε0.le (2 * (β₀ - α))])
    simpa only [mul_assoc] using this
  -- (a) with the weight `Φ^α_k`
  have hpqm : Measurable fun ω => ‖p ω - q ω‖ₑ ^ 2 :=
    (((continuous_lprM t u (modul k (cplx χ))).sub
      (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const))).measurable.eNorm).pow_const 2
  set f' : E → ℝ := fun ω => (1 + ‖ω‖) ^ (2 * α) * f₀ ω with hf'
  have hf'm : Measurable f' := by simp only [f']; exact (by fun_prop : Measurable fun ω : E => (1 + ‖ω‖) ^ (2 * α)).mul hf.meas
  have hf'l : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * (β₀ - α))) ≤ f' ω := fun ω => by
    have hp : 0 < 1 + ‖ω‖ := by positivity
    have e : (1 + ‖ω‖) ^ (-(2 * (β₀ - α))) = (1 + ‖ω‖) ^ (2 * α) * (1 + ‖ω‖) ^ (-(2 * β₀)) := by
      rw [← Real.rpow_add hp]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_left (hfl ω) (Real.rpow_nonneg hp.le (2 * α))
    simp only [f']; nlinarith
  have hf'u : ∀ ω, f' ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * (β₀ - α))) := fun ω => by
    have hp : 0 < 1 + ‖ω‖ := by positivity
    have e : (1 + ‖ω‖) ^ (-(2 * (β₀ - α))) = (1 + ‖ω‖) ^ (2 * α) * (1 + ‖ω‖) ^ (-(2 * β₀)) := by
      rw [← Real.rpow_add hp]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_left (hfu ω) (Real.rpow_nonneg hp.le (2 * α))
    simp only [f']; nlinarith
  have hL := hAL t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu
  have hP := hAP t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf'm hf'l hf'u
  have hk0 : 0 < 1 + ‖k‖ := by positivity
  have haW : ∫⁻ ω, ENNReal.ofReal (logWpow α k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    have hpt : ∀ ω, ENNReal.ofReal (logWpow α k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 =
        ENNReal.ofReal (logW k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 +
          ENNReal.ofReal ((1 + ‖k‖) ^ (-(2 * α))) *
            (ENNReal.ofReal (logW k ω * f' ω) * ‖p ω - q ω‖ₑ ^ 2) := fun ω => by
      have hW0 : 0 ≤ logW k ω := zero_le_one.trans (one_le_logW k ω)
      have hf0 := (hf.pos ω).le
      rw [logWpow_mul_eq, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := (1 + ‖k‖) ^ (-(2 * α))) (by positivity)]
      simp only [f']; ring
    simp_rw [hpt]
    rw [lintegral_add_left (f := fun ω => ENNReal.ofReal (logW k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2)
        (((measurable_logW k).mul hf.meas).ennreal_ofReal.mul hpqm),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add hL (mul_le_mul' le_rfl hP)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfk' : (1 + ‖k‖) ^ (-(2 * α)) * (KP * ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2 * f' k) =
        KP * ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2 * f₀ k := by
      simp only [f']
      have : (1 + ‖k‖) ^ (-(2 * α)) * (1 + ‖k‖) ^ (2 * α) = 1 := by
        rw [← Real.rpow_add hk0]; simp
      calc _ = KP * ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2 *
            ((1 + ‖k‖) ^ (-(2 * α)) * (1 + ‖k‖) ^ (2 * α)) * f₀ k := by ring
        _ = _ := by rw [this, mul_one]
    rw [hfk']
    have hX : KL * ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2 * f₀ k +
        KP * ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2 * f₀ k ≤
        (KL + KP) * (ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2) * f₀ k := by
      have hY : 0 ≤ (1 + Real.log (1 / ε)) ^ 2 * f₀ k := by positivity
      calc KL * ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2 * f₀ k +
            KP * ε ^ (2 * (β₀ - α)) * (1 + Real.log (1 / ε)) ^ 2 * f₀ k
          = KL * ε ^ (2 * β₀) * ((1 + Real.log (1 / ε)) ^ 2 * f₀ k) +
            KP * ε ^ (2 * (β₀ - α)) * ((1 + Real.log (1 / ε)) ^ 2 * f₀ k) := by ring
        _ ≤ KL * ε ^ (2 * (β₀ - α)) * ((1 + Real.log (1 / ε)) ^ 2 * f₀ k) +
            KP * ε ^ (2 * (β₀ - α)) * ((1 + Real.log (1 / ε)) ^ 2 * f₀ k) := by gcongr
        _ = _ := by ring
    exact hX.trans (hkey (by positivity) hKLc (by positivity) le_rfl)
  -- the taper side
  have h4k := h4 k (logWpow α k) (measurable_logWpow α k) (fun ω => (zero_le_one.trans (one_le_logWpow α k ω)))
    (fun ω => logWpow_le hα k ω)
  rw [logWpow_self] at h4k
  have h4' : ∫⁻ ω, ENNReal.ofReal (logWpow α k ω * f₀ ω) * ‖q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((C2 * Q) ^ 2) := by
    refine h4k.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [mul_pow, hC2, Real.sq_sqrt (by positivity)]; ring
  -- `√Φ p, √Φ q ∈ L²(f₀)`
  set Wt : E → ℝ := fun ω => Real.sqrt (logWpow α k ω) with hWt
  have hWt2 : ∀ ω, Wt ω ^ 2 = logWpow α k ω := fun ω =>
    Real.sq_sqrt (zero_le_one.trans (one_le_logWpow α k ω))
  have hWtm : Measurable Wt := (measurable_logWpow α k).sqrt
  have hconv : ∀ ψ : E → ℂ, ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖Wt ω • ψ ω‖ₑ ^ 2 =
      ∫⁻ ω, ENNReal.ofReal (logWpow α k ω * f₀ ω) * ‖ψ ω‖ₑ ^ 2 := fun ψ => by
    refine lintegral_congr fun ω => ?_
    have h0 : 0 ≤ Wt ω := Real.sqrt_nonneg _
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f₀ ω), hWt2]
  have hqm : AEStronglyMeasurable q volume :=
    (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hWq : MemLp (fun ω => Wt ω • q ω) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas ((hWtm.aestronglyMeasurable.smul hqm).mono_ac (wμ_ac f₀)) ?_
    rw [hconv]; exact lt_of_le_of_lt h4' ENNReal.ofReal_lt_top
  have hWpq : MemLp (fun ω => Wt ω • (p ω - q ω)) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas ((hWtm.aestronglyMeasurable.smul
      ((continuous_lprM t u (modul k (cplx χ))).aestronglyMeasurable.sub hqm)).mono_ac (wμ_ac f₀)) ?_
    rw [hconv]; exact lt_of_le_of_lt haW ENNReal.ofReal_lt_top
  have hWp : MemLp (fun ω => Wt ω • p ω) 2 ν := by
    have e : (fun ω => Wt ω • p ω) = (fun ω => Wt ω • (p ω - q ω)) + (fun ω => Wt ω • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWpq.add hWq
  have hf0 : ∀ ω, 0 ≤ f₀ ω := fun ω => (hf.pos ω).le
  have ha1' : (eLpNorm (p - q) 2 ν).toReal ≤ ϵ * Q := by
    have := eLpNorm_withDensity_weighted_le (μ := volume) hf.meas hf0 (fun _ => (1 : ℝ))
      (fun ω => p ω - q ω) (A := ϵ * Q) (by positivity)
      (((hp.sub hq).const_smul (1 : ℝ)).aestronglyMeasurable)
      (by simpa only [one_pow, one_mul] using ha1)
    simp only [one_smul] at this
    exact this
  have haW' := eLpNorm_withDensity_weighted_le (μ := volume) hf.meas hf0 Wt
    (fun ω => p ω - q ω) (A := ϵ * Q) (by positivity) hWpq.aestronglyMeasurable
    (by simpa only [hWt2] using haW)
  have h4'' := eLpNorm_withDensity_weighted_le (μ := volume) hf.meas hf0 Wt
    q (A := C2 * Q) (by positivity) hWq.aestronglyMeasurable (by simpa only [hWt2] using h4')
  have hres := dk_le_of_close (ν := ν) (fun ω => g ω - g k) Wt p q (by positivity : (0 : ℝ) ≤ 2 * B) zero_le_one
    hϵ0 hϵ hC20 (hg.sub measurable_const).aestronglyMeasurable hp hq hQ hWp hWq
    (Filter.Eventually.of_forall fun ω => ?_) ha1' (by rw [mul_one]; exact haW')
    (by rw [mul_one]; exact h4'')
  · refine hres.trans (le_of_eq ?_)
    simp only [ϵ]; ring
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have := hgB ω
    nlinarith

end MLEJets.QuCloseC
