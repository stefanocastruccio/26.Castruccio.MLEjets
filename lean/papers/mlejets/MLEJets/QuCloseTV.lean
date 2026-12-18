import MLEJets.QuClose
import GaussianLean.Tapers.CloseCoefficients

/-!
# `lem:quclose`(b) for the test vectors (`supp/tool_test.tex`)

`lem_quclose_b_tv`: part (b) with `g̃ = χ∑_k c_k e^{-i⟨k,·⟩}/‖q_k‖_f` built from the taper, in the paper's form
`∫ f |∑_k c_k (p_k - q_k)/‖q_k‖_f|² ≤ K ε^{2b} |c|²`, `p_k = 𝓜(χe^{-i⟨k,·⟩})`, `q_k = 𝓕(χe^{-i⟨k,·⟩})`.
The two hypotheses of `lem_quclose_b` are discharged here:
* linearity `∑_k c_k(p_k - q_k)/‖q_k‖ = 𝓜g̃ - 𝓕g̃` (`lprM_sub_angFT_tvComb`);
* `‖g̃‖₂² ≤ L^d∑|c_k|²/‖q_k‖² ≤ Λ (ε/h)^{2b}|c|²` (`tvComb_L2_le`, `sum_tvCoef_sq_le` from `qnorm_ge_unif`);
* `|𝓕g̃(ω)| ≤ Γ|c|(ε/h)^{b+d/2}|ω|^{-M}` for `|ω| ≥ 1/h` (`norm_angFT_tvComb_le`, `IsCTaper.decay`,
  Cauchy–Schwarz over `S` and the lattice count `card_lat_le_rpow`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace MLEJets.QuClose

open MeasureTheory GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **`lem:quclose`(b)** for the test vectors, uniformly in `b ∈ [b_-, b_+]`. `χ ≢ 0` a real taper with `|χ| ≤ 1`, supported in the cube
`a0 + [0,L]^d` and in `K₁`; `f` with the ratio bound (`DensityRatio f C_r M_r`, `ass:tr-density`(i)) and
`c_f(1+|ω|)^{-2b} ≤ f ≤ C_f(1+|ω|)^{-2b}`; `d < 2b < 2m+2`, `M ≥ 2b+d`; `h ≤ ε ≤ 1/2`; `S` the lattice points
with `|(2π/L)n| ≤ ε/h`; `c` arbitrary. Then
`∫ f |∑_{n∈S} c_n (p_n - q_n)/‖q_n‖_f|² ≤ K ε^{2b} ∑|c_n|²`. -/
theorem lem_quclose_b_tv_unif (CW : ℝ) (m : ℕ) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1)
    (hsupp : Function.support χ ⊆ cube a0 L) {Cr Mr bm bp cf Cf M : ℝ} (hCr : 0 < Cr)
    (hbl : (d : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * bp + d ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp →
    ∀ {ι : Type u} [Fintype ι] (t : ι → EuclideanSpace ℝ (Fin d)) (u : ι → EuclideanSpace ℝ (Fin d) → ℝ)
      (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 → ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) →
      ∀ (c : (Fin d → ℤ) → ℂ) {f : EuclideanSpace ℝ (Fin d) → ℝ}, DensityRatio f Cr Mr →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (f ω) * ‖∑ n ∈ S, tvCoef f χ L c n *
            (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨c₀, hc₀, hsum⟩ := sum_tvCoef_sq_le hχ hne hCr
  obtain ⟨CG, hCG0, hGb⟩ := hχ.cplx.decay M
  set A' : ℝ := (2 : ℝ) ^ (2 * bp) / (c₀ * cf) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set CS : ℝ := (L / Real.pi + 1) ^ d
  have hCS : 0 ≤ CS := by positivity
  set Λ : ℝ := L ^ d * A'
  set Γ : ℝ := Real.sqrt (CS * A') * CG * 2 ^ M
  obtain ⟨K, hK, hmain⟩ := lem_quclose_b_unif.{u} (V := EuclideanSpace ℝ (Fin d)) CW m (bm := bm) (bp := bp)
    (Cf := Cf) (Λ := Λ) (Γ := Γ) (M := M) (by rw [hfr]; exact hbl) hbm hCf (by positivity)
    (by rw [hfr]; exact hMs) (by rw [hfr]; exact hMd)
  refine ⟨K, hK, fun b hbl' hbu => ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ hχK hh ε hhε hε S hS c f hf hfl hfu
  have hb0 : 0 ≤ b := by linarith
  have hc := hχ.smooth.continuous
  have hcs := hχ.compact
  set a := tvCoef f χ L c
  set g := tvComb χ L S a with hgdef
  set E0 := ε / h with hE0
  have hE1 : 1 ≤ E0 := by rw [hE0, le_div_iff₀ hh]; linarith
  have hE0p : 0 < E0 := by linarith
  -- regularity of `g̃`
  have hgc : Continuous g := by
    simp only [hgdef]
    exact (Complex.continuous_ofReal.comp hc).mul
      (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_emi _))
  have hgcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_cube a0 L) fun x hx => by
    have : χ x = 0 := by by_contra hne; exact hx (hsupp hne)
    simp [hgdef, tvComb, this]
  have hg2 : MemLp g 2 := hgc.memLp_of_hasCompactSupport hgcs
  have hg : Integrable g := hgc.integrable_of_hasCompactSupport hgcs
  have hgs : ∀ x, x ∉ K₁ → g x = 0 := fun x hx => by simp [hgdef, tvComb, hχK x hx]
  have hgm : Measurable (angFT g) := by
    have : angFT g = fun ω => ∑ n ∈ S, a n * angFT (cplx χ) (ω - lat L n) :=
      funext (angFT_tvComb hc hcs L S a)
    rw [this]
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul
      (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const))).measurable
  -- the coefficient bound
  set cn := Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2)
  have hc2 : 0 ≤ ∑ n ∈ S, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcn2 : cn ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := Real.sq_sqrt hc2
  have hcn : 0 ≤ cn := Real.sqrt_nonneg _
  have hA : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ A' * cn ^ 2 * E0 ^ (2 * b) := by
    rw [hcn2]
    refine (hsum f hf hcf hb0 hfl hE1 S hS c).trans ?_
    have h2b : (2 : ℝ) ^ (2 * b) ≤ 2 ^ (2 * bp) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have : (2 : ℝ) ^ (2 * b) / (c₀ * cf) ≤ A' := by
      rw [hA']; exact div_le_div_of_nonneg_right h2b (by positivity)
    have : 0 ≤ (∑ n ∈ S, ‖c n‖ ^ 2) * E0 ^ (2 * b) := by positivity
    calc (2 : ℝ) ^ (2 * b) / (c₀ * cf) * (∑ n ∈ S, ‖c n‖ ^ 2) * E0 ^ (2 * b)
        = (2 : ℝ) ^ (2 * b) / (c₀ * cf) * ((∑ n ∈ S, ‖c n‖ ^ 2) * E0 ^ (2 * b)) := by ring
      _ ≤ A' * ((∑ n ∈ S, ‖c n‖ ^ 2) * E0 ^ (2 * b)) := by gcongr
      _ = _ := by ring
  -- the norm bound
  have hgN : ∫ x, ‖g x‖ ^ 2 ≤ Λ * (ε / h) ^ (2 * b) * cn ^ 2 := by
    refine (tvComb_L2_le a0 hL hc h1 hsupp S a).trans ?_
    calc L ^ d * ∑ n ∈ S, ‖a n‖ ^ 2 ≤ L ^ d * (A' * cn ^ 2 * E0 ^ (2 * b)) := by gcongr
      _ = _ := by simp only [Λ, ← hE0]; ring
  -- the decay bound
  have hsum1 : ∑ n ∈ S, ‖a n‖ ≤ Real.sqrt (CS * A') * cn * E0 ^ (b + (d : ℝ) / 2) := by
    have hcard := card_lat_le_rpow hL hE1 hS
    have hsq : (∑ n ∈ S, ‖a n‖) ^ 2 ≤ (Real.sqrt (CS * A') * cn * E0 ^ (b + (d : ℝ) / 2)) ^ 2 := by
      have hEp : (E0 ^ (b + (d : ℝ) / 2)) ^ 2 = E0 ^ (d : ℝ) * E0 ^ (2 * b) := by
        rw [← Real.rpow_mul_natCast hE0p.le, ← Real.rpow_add hE0p]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hEp]
      calc (∑ n ∈ S, ‖a n‖) ^ 2 ≤ S.card * ∑ n ∈ S, ‖a n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ (CS * E0 ^ (d : ℝ)) * (A' * cn ^ 2 * E0 ^ (2 * b)) :=
            mul_le_mul hcard hA (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      two_ne_zero).1 hsq
  have hFg : ∀ ω : EuclideanSpace ℝ (Fin d), 1 / h ≤ ‖ω‖ →
      ‖angFT g ω‖ ≤ Γ * cn * (ε / h) ^ (b + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        ‖ω‖ ^ (-M) := by
    rw [hfr]
    intro ω hω
    have hωp : 0 < ‖ω‖ := lt_of_lt_of_le (by positivity) hω
    have hpt : ∀ n ∈ S, ‖angFT (cplx χ) (ω - lat L n)‖ ≤ CG * 2 ^ M * ‖ω‖ ^ (-M) := by
      intro n hn
      have hk : ‖lat L n‖ ≤ ‖ω‖ / 2 := by
        refine (hS n hn).trans ?_
        have : ε / h ≤ (1 / 2) / h := div_le_div_of_nonneg_right hε hh.le
        have : (1 / 2) / h = (1 / h) / 2 := by ring
        linarith
      have hlow : ‖ω‖ / 2 ≤ 1 + ‖ω - lat L n‖ := by
        have := norm_sub_norm_le ω (lat L n); linarith
      calc ‖angFT (cplx χ) (ω - lat L n)‖ ≤ CG * (1 + ‖ω - lat L n‖) ^ (-M) := hGb _
        _ ≤ CG * (‖ω‖ / 2) ^ (-M) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hlow
              (by linarith)) hCG0
        _ = CG * 2 ^ M * ‖ω‖ ^ (-M) := by
            rw [Real.div_rpow hωp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg hωp.le]
            field_simp
    calc ‖angFT g ω‖ ≤ ∑ n ∈ S, ‖a n‖ * ‖angFT (cplx χ) (ω - lat L n)‖ := norm_angFT_tvComb_le hc hcs L S a ω
      _ ≤ ∑ n ∈ S, ‖a n‖ * (CG * 2 ^ M * ‖ω‖ ^ (-M)) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hpt n hn) (norm_nonneg _)
      _ = (∑ n ∈ S, ‖a n‖) * (CG * 2 ^ M * ‖ω‖ ^ (-M)) := by rw [Finset.sum_mul]
      _ ≤ (Real.sqrt (CS * A') * cn * E0 ^ (b + (d : ℝ) / 2)) * (CG * 2 ^ M * ‖ω‖ ^ (-M)) :=
          mul_le_mul_of_nonneg_right hsum1 (by positivity)
      _ = _ := by simp only [Γ, ← hE0]; ring
  have hres := hmain b hbl' hbu t u K₁ h κ hW hK₁ hh hhε hε g hg2 hg hgs hgm hcn hgN hFg hf.meas
    (fun ω => (hf.pos ω).le) hfu
  rw [hcn2] at hres
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) hres
  rw [lprM_sub_angFT_tvComb hW hc hcs hχK L S a ω]

/-- **`lem:quclose`(b)** for the test vectors (fixed `b`; the case `b_- = b_+ = b` of `lem_quclose_b_tv_unif`). -/
theorem lem_quclose_b_tv (CW : ℝ) (m : ℕ) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1)
    (hsupp : Function.support χ ⊆ cube a0 L) {Cr Mr b cf Cf M : ℝ} (hCr : 0 < Cr)
    (hb : (d : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * b + d ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → EuclideanSpace ℝ (Fin d)) (u : ι → EuclideanSpace ℝ (Fin d) → ℝ)
      (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 → ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) →
      ∀ (c : (Fin d → ℤ) → ℂ) {f : EuclideanSpace ℝ (Fin d) → ℝ}, DensityRatio f Cr Mr →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (f ω) * ‖∑ n ∈ S, tvCoef f χ L c n *
            (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  obtain ⟨K, hK, hU⟩ := lem_quclose_b_tv_unif.{u} CW m hχ hne a0 hL h1 hsupp (Mr := Mr) (bm := b) (bp := b) hCr hb hbm
    hcf hCf hMs hMd
  exact ⟨K, hK, fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε S hS c f hf hfl hfu =>
    hU b le_rfl le_rfl t u K₁ h κ hW hK₁ hχK hh hhε hε S hS c hf hfl hfu⟩
