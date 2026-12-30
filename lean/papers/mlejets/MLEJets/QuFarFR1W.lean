import MLEJets.QuFarFR1

/-!
# (FR1) on separated designs without noise, with a general bracket weight

`farFR1_sep` uses the bracket weight `X(ω) = 1 + log(1+|ω|)` of `eq:far-brackets`. It is not differentiable at the
origin, while `lem:nlsparse`(b) in the library (`LogGrad`) asks for differentiable densities; so (FR2) is applied to
the brackets with the smooth weight `X̃(ω) = 2 + ½log(1+|ω|²) ≥ X(ω)` (as in the proof of `cor:far`(c) for the
affine-link family, `NlBetaAffUpSmooth`). Here (FR1) is proved for any continuous weight `0 ≤ W ≤ 2 + log(1+|ω|)`.

* `brS`: `X̃`; `brW_le_brS`, `brS_le`, `continuous_brS`, `brS_nonneg`.
* `fminus_lowerW`, `fplus_upperW`: power bounds of `fe^{∓aW}`.
* **`far_brackets_iiiW`**: `Σ[fe^{aW}] ≤ e^{C'ρ log n}Σ[fe^{-aW}]` from the eigenvalue bound (`far_brackets_iii_form`,
  `far_brackets_iii_tail`).
* **`farFR1_sepW`**: `farFR1_sep` with the weight `W`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.QuFar

open MeasureTheory Matrix Real Finset GaussianLean MLEJets.Wendland MLEJets.FarBlocks
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The smooth bracket weight `X̃(ω) = 2 + ½log(1+|ω|²)`. -/
def brS (ω : E) : ℝ := 2 + Real.log (1 + ‖ω‖ ^ 2) / 2

lemma brS_nonneg (ω : E) : 0 ≤ brS ω := by
  have := Real.log_nonneg (by nlinarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖ ^ 2)
  unfold brS; linarith

lemma continuous_brS : Continuous (brS (d := d)) := by
  unfold brS
  refine continuous_const.add ((Continuous.log (continuous_const.add (continuous_norm.pow 2)) fun ω => ?_).div_const 2)
  exact (by positivity : (0 : ℝ) < 1 + ‖ω‖ ^ 2).ne'

/-- `X̃ ≤ 2 + log(1+|ω|)`. -/
lemma brS_le (ω : E) : brS ω ≤ 2 + Real.log (1 + ‖ω‖) := by
  have h : Real.log (1 + ‖ω‖ ^ 2) ≤ 2 * Real.log (1 + ‖ω‖) := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_cast; nlinarith [norm_nonneg ω])
  unfold brS; linarith

/-- `X ≤ X̃`. -/
lemma brW_le_brS (ω : E) : brW ω ≤ brS ω := by
  have h : 2 * Real.log (1 + ‖ω‖) ≤ Real.log 2 + Real.log (1 + ‖ω‖ ^ 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_cast; nlinarith [sq_nonneg (1 - ‖ω‖)])
  have := Real.log_two_lt_d9
  unfold brW brS; norm_num at this; linarith

/-- `fe^{-aW} ≥ c_ℓe^{-2}(1+|ω|)^{-(s₁+1)}` for `0 ≤ a ≤ 1`, `0 ≤ W ≤ 2 + log(1+|ω|)`. -/
lemma fminus_lowerW {f W : E → ℝ} {cl s₁ a : ℝ} (hcl : 0 ≤ cl) (hf : ∀ ω, cl * (1 + ‖ω‖) ^ (-s₁) ≤ f ω)
    (hW : ∀ ω, W ω ≤ 2 + Real.log (1 + ‖ω‖)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ω : E) :
    cl * exp (-2) * (1 + ‖ω‖) ^ (-(2 * ((s₁ + 1) / 2))) ≤ f ω * exp (-(a * W ω)) := by
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have h1' : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg h1'
  have hexp : exp (-2) * (1 + ‖ω‖) ^ (-1 : ℝ) ≤ exp (-(a * W ω)) := by
    rw [rpow_def_of_pos h1, ← exp_add]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hW ω) ha0
    nlinarith
  rw [show -(2 * ((s₁ + 1) / 2)) = -s₁ + -1 by ring, rpow_add h1]
  have hf0 : 0 ≤ cl * (1 + ‖ω‖) ^ (-s₁) := by positivity
  calc cl * exp (-2) * ((1 + ‖ω‖) ^ (-s₁) * (1 + ‖ω‖) ^ (-1 : ℝ))
      = (cl * (1 + ‖ω‖) ^ (-s₁)) * (exp (-2) * (1 + ‖ω‖) ^ (-1 : ℝ)) := by ring
    _ ≤ f ω * exp (-(a * W ω)) :=
        mul_le_mul (hf ω) hexp (by positivity) (hf0.trans (hf ω))

/-- `fe^{aW} ≤ C₀e²(1+|ω|)^{-s}` for `0 ≤ a ≤ 1`, `a ≤ s₀ - s`. -/
lemma fplus_upperW {f W : E → ℝ} {C₀ s₀ s a : ℝ} (hC₀ : 0 ≤ C₀) (hf : ∀ ω, f ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀))
    (hf0 : ∀ ω, 0 ≤ f ω) (hW : ∀ ω, W ω ≤ 2 + Real.log (1 + ‖ω‖)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (has : a ≤ s₀ - s) (ω : E) :
    f ω * exp (a * W ω) ≤ C₀ * exp 2 * (1 + ‖ω‖) ^ (-s) := by
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have h1' : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg h1'
  have hexp : exp (a * W ω) ≤ exp 2 * (1 + ‖ω‖) ^ a := by
    rw [rpow_def_of_pos h1, ← exp_add]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hW ω) ha0
    nlinarith
  calc f ω * exp (a * W ω) ≤ C₀ * (1 + ‖ω‖) ^ (-s₀) * (exp 2 * (1 + ‖ω‖) ^ a) :=
        mul_le_mul (hf ω) hexp (exp_pos _).le (by positivity)
    _ = C₀ * exp 2 * (1 + ‖ω‖) ^ (a - s₀) := by rw [sub_eq_add_neg, rpow_add h1]; ring
    _ ≤ C₀ * exp 2 * (1 + ‖ω‖) ^ (-s) := by
        gcongr
        · linarith

/-- **`lem:far-brackets`(iii) with a general weight**: `f⁺ = f⁻e^{2aW}`, `0 ≤ W ≤ 2 + log(1+|ω|)`,
`f⁺ ≤ C(1+|ω|)^{-s}`, `s > d`; `n^{-C_ρ} ≤ ρ`, `C' ≥ max(4(a/ρ)(C₂+3), 2)`, `C₂(s-d) ≥ 2 + C_ρ + C_λ`,
`n ≥ 2K/C'` and `λ_min(Σ[f⁻]) ≥ n^{-C_λ}`. Then `Σ[f⁺] ≤ e^{C'ρ log n}Σ[f⁻]`. -/
theorem far_brackets_iiiW [Nontrivial E] {ι : Type*} [Fintype ι] (t : ι → E) {fm fp W : E → ℝ} (hm : Integrable fm)
    (hp : Integrable fp) (hm0 : ∀ ω, 0 ≤ fm ω) (hW0 : ∀ ω, 0 ≤ W ω) (hW : ∀ ω, W ω ≤ 2 + Real.log (1 + ‖ω‖))
    {C s n C₂ a C' ρ Cρ Cl : ℝ}
    (hfp : ∀ ω, fp ω = fm ω * exp (2 * a * W ω)) (hfpC : ∀ ω, fp ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hs : (d : ℝ) < s) (hn : 3 ≤ (Fintype.card ι : ℝ)) (hnn : n = Fintype.card ι) (hC₂ : 0 ≤ C₂) (ha : 0 ≤ a)
    (hρ : 0 < ρ) (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 4 * (a / ρ) * (C₂ + 3) ≤ C') (hC'2 : 2 ≤ C')
    (hexp : 2 + Cρ + Cl ≤ C₂ * (s - d))
    (hnK : 2 * (C * d * volume.real (Metric.ball (0 : E) 1) / (s - d)) / C' ≤ n)
    (hmin : HypMinEig volume (innerSL ℝ) t fm n Cl) :
    (exp (C' * ρ * Real.log n) • covMat volume (innerSL ℝ) t fm - covMat volume (innerSL ℝ) t fp).PosSemidef := by
  have hfd : (Module.finrank ℝ E : ℝ) = d := by simp
  set δ := C' * ρ * Real.log n
  have hn3 : 3 ≤ n := hnn ▸ hn
  have hn0 : 0 < n := by linarith
  have hlogn : 1 ≤ Real.log n := by
    have : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn3
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := exp_one_lt_d9; norm_num at this ⊢; linarith
    linarith
  have hδ : 0 ≤ δ := by positivity
  have hp0 : ∀ ω, 0 ≤ fp ω := fun ω => by rw [hfp]; exact mul_nonneg (hm0 ω) (exp_pos _).le
  have hratio : ∀ ω, ‖ω‖ ≤ n ^ C₂ → fp ω ≤ exp (δ / 2) * fm ω := by
    intro ω hω
    rw [hfp, mul_comm (exp (δ / 2))]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hm0 ω)
    have h1 : Real.log (1 + ‖ω‖) ≤ Real.log (1 + n ^ C₂) := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (1 + n ^ C₂) ≤ Real.log 2 + C₂ * Real.log n := by
      have h1n : 1 ≤ n ^ C₂ := one_le_rpow (by linarith) hC₂
      calc Real.log (1 + n ^ C₂) ≤ Real.log (2 * n ^ C₂) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + C₂ * Real.log n := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0]
    have hl2 := Real.log_two_lt_d9
    have hWb : W ω ≤ (C₂ + 3) * Real.log n := by
      have := hW ω; norm_num at hl2; nlinarith
    have haρ : a = (a / ρ) * ρ := by field_simp
    have hC'0 : 0 ≤ a / ρ := div_nonneg ha hρ.le
    calc 2 * a * W ω ≤ 2 * a * ((C₂ + 3) * Real.log n) := by gcongr
      _ = 4 * (a / ρ) * (C₂ + 3) * ρ * Real.log n / 2 := by rw [haρ]; field_simp; ring
      _ ≤ C' * ρ * Real.log n / 2 := by
          have : 0 ≤ ρ * Real.log n := by positivity
          have := mul_le_mul_of_nonneg_right hC' this
          linarith
  set K := C * d * volume.real (Metric.ball (0 : E) 1) / (s - d)
  have htail0 := far_brackets_iii_tail volume hp hp0 hfpC (by rw [hfd]; exact hs) (by linarith : (1:ℝ) ≤ n)
    (C₂ := C₂)
  rw [hfd] at htail0
  rw [← hnn] at hn
  have hlam0 : 0 < n ^ (-Cl) := rpow_pos_of_pos hn0 _
  have hτ : K * n ^ (1 - C₂ * (s - d)) ≤ (exp δ - exp (δ / 2)) * n ^ (-Cl) := by
    have h1 : δ / 2 ≤ exp δ - exp (δ / 2) := exp_sub_exp_half_ge hδ
    have h2 : C' / 2 * n ^ (-Cρ) ≤ δ / 2 := by
      have : C' * n ^ (-Cρ) ≤ C' * ρ * Real.log n := by
        calc C' * n ^ (-Cρ) ≤ C' * ρ * 1 := by rw [mul_one]; gcongr
          _ ≤ C' * ρ * Real.log n := by gcongr
      linarith
    have h3 : n ^ (1 - C₂ * (s - d)) ≤ n ^ (-Cρ - Cl - 1) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hK0 : 0 ≤ K := by
      have hC : 0 ≤ C := by
        have := (hp0 0).trans (hfpC 0); simp at this; linarith
      have : 0 < s - d := by linarith
      positivity
    have h4 : K * n ^ (-Cρ - Cl - 1) ≤ C' / 2 * n ^ (-Cρ) * n ^ (-Cl) := by
      have e : n ^ (-Cρ - Cl - 1) = n ^ (-Cρ) * n ^ (-Cl) * n⁻¹ := by
        rw [show -Cρ - Cl - 1 = -Cρ + -Cl + -1 by ring, rpow_add hn0, rpow_add hn0, rpow_neg_one]
      rw [e]
      have hKn : K * n⁻¹ ≤ C' / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hn0]
        have : 2 * K / C' ≤ n := hnK
        rw [div_le_iff₀ (by linarith)] at this; linarith
      have : 0 < n ^ (-Cρ) * n ^ (-Cl) := by positivity
      nlinarith
    calc K * n ^ (1 - C₂ * (s - d)) ≤ K * n ^ (-Cρ - Cl - 1) := by gcongr
      _ ≤ C' / 2 * n ^ (-Cρ) * n ^ (-Cl) := h4
      _ ≤ δ / 2 * n ^ (-Cl) := by gcongr
      _ ≤ (exp δ - exp (δ / 2)) * n ^ (-Cl) := by gcongr
  have := far_brackets_iii_form volume (innerSL ℝ) t hm hp hm0 hp0 hratio (τ := K * n ^ (1 - C₂ * (s - d)))
    (by rw [← hnn]; exact htail0) hmin hτ hδ
  exact this.2

/-- **(FR1) with the cover on a separated design without noise, general weight `W`** (`farFR1_sep` with `X`
replaced by `W`, `0 ≤ W ≤ 2 + log(1+|ω|)` continuous). The eigenvalue condition is
`n^{-C_λ} ≤ c_Wc_ℓe^{-2}ϱ^{s₁+1-d}`. -/
theorem farFR1_sepW [Nontrivial E] {s₁ : ℝ} (hs₁ : 0 ≤ s₁ + 1) :
    ∃ cW > (0 : ℝ), ∀ {dim : ℕ} (x : Fin dim → E) (hx : Function.Injective x)
      {W : E → ℝ} (hWc : Continuous W) (hW0 : ∀ ω, 0 ≤ W ω) (hW : ∀ ω, W ω ≤ 2 + Real.log (1 + ‖ω‖))
      {q' : ℕ} {f : (Fin q' → ℝ) → E → ℝ} (hf : ∀ p ω, 0 < f p ω) (hfi : ∀ p, Integrable (f p))
      {S : Set (Fin q' → ℝ)} (hS0 : S.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hSR : ∀ p ∈ S, ∀ i, |p i| ≤ R)
      {ρ a : ℝ} (hρ : 0 < ρ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
      (hbr : ∀ p ∈ S, ∀ c ∈ S, ‖p - c‖ ≤ ρ / 2 → ∀ ω, |Real.log (f p ω) - Real.log (f c ω)| ≤ a * W ω)
      {cl C₀ s₀ s : ℝ} (hcl : 0 < cl) (hC₀ : 0 ≤ C₀)
      (hflo : ∀ c ∈ S, ∀ ω, cl * (1 + ‖ω‖) ^ (-s₁) ≤ f c ω)
      (hfhi : ∀ c ∈ S, ∀ ω, f c ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀))
      (has : a ≤ s₀ - s) (hs : (d : ℝ) < s)
      {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hsep : ∀ j k, j ≠ k → ϱ ≤ dist (x j) (x k))
      {n C₂ C' Cρ Cl : ℝ} (hn : 3 ≤ (dim : ℝ)) (hnn : n = dim) (hC₂ : 0 ≤ C₂)
      (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 4 * (a / ρ) * (C₂ + 3) ≤ C') (hC'2 : 2 ≤ C')
      (hexp : 2 + Cρ + Cl ≤ C₂ * (s - d))
      (hnK : 2 * (C₀ * exp 2 * d * volume.real (Metric.ball (0 : E) 1) / (s - d)) / C' ≤ n)
      (hCl : n ^ (-Cl) ≤ cW * (cl * exp (-2)) * ϱ ^ (2 * ((s₁ + 1) / 2) - d))
      {Θ : Type*} (φ : Θ → (Fin q' → ℝ)) (Θfar : Set Θ) (hφ : ∀ θ ∈ Θfar, φ θ ∈ S)
      (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ) (hSig : ∀ θ ∈ Θfar, Sig θ = specCov volume x (f (φ θ))),
    ∃ A : FarFR1 Θ (Fin q' → ℤ) Sig Θfar, A.δ = C' * ρ * Real.log n ∧
      (A.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ q' ∧
      ∃ c : (Fin q' → ℤ) → (Fin q' → ℝ), (∀ k, c k ∈ S) ∧
        (∀ k, A.Sm k = specCov volume x (fun ω => f (c k) ω * exp (-(a * W ω)))) ∧
        (∀ k, A.Sp k = specCov volume x (fun ω => f (c k) ω * exp (a * W ω))) := by
  obtain ⟨cW, hcW, hWd⟩ := hypMinEig_sep (d := d) (β := (s₁ + 1) / 2) (by linarith)
  refine ⟨cW, hcW, fun {dim} x hx {W} hWc hW0 hW {q'} {f} hf hfi {S} hS0 {R} hR hSR {ρ a} hρ ha0 ha1 hbr
    {cl C₀ s₀ s} hcl hC₀ hflo hfhi has hs {ϱ} hϱ hϱ1 hsep {n C₂ C' Cρ Cl} hn hnn hC₂ hρn hC' hC'2 hexp hnK hCl
    {Θ} φ Θfar hφ Sig hSig => ?_⟩
  obtain ⟨sc, c, hsc, hcS, hcov, hcard⟩ := box_cover_all S hS0 (half_pos hρ) hR hSR
  have hcard' : (sc.card : ℝ) ≤ (4 * R / ρ + 2) ^ q' := by
    have : 2 * R / (ρ / 2) = 4 * R / ρ := by field_simp; ring
    rwa [this] at hcard
  have hfd : (Module.finrank ℝ E : ℝ) = d := by simp
  set fm : (Fin q' → ℤ) → E → ℝ := fun k ω => f (c k) ω * exp (-(a * W ω)) with hfm
  set fp : (Fin q' → ℤ) → E → ℝ := fun k ω => f (c k) ω * exp (a * W ω) with hfp
  have hm0 : ∀ k ω, 0 ≤ fm k ω := fun k ω => (mul_pos (hf _ ω) (exp_pos _)).le
  have hp0 : ∀ k ω, 0 ≤ fp k ω := fun k ω => (mul_pos (hf _ ω) (exp_pos _)).le
  have hmint : ∀ k, Integrable (fm k) := by
    intro k
    refine (hfi (c k)).mul_bdd (c := 1) ((hWc.const_mul a).neg.rexp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (by have := mul_nonneg ha0 (hW0 ω); linarith)
  have hpC : ∀ k ω, fp k ω ≤ C₀ * exp 2 * (1 + ‖ω‖) ^ (-s) := fun k ω =>
    fplus_upperW hC₀ (hfhi (c k) (hcS k)) (fun ω => (hf _ ω).le) hW ha0 ha1 has ω
  have hpint : ∀ k, Integrable (fp k) := by
    intro k
    have hint : Integrable (fun ω : E => C₀ * exp 2 * (1 + ‖ω‖) ^ (-s)) :=
      (integrable_one_add_norm (by rw [hfd]; exact hs)).const_mul _
    refine hint.mono' ((hfi (c k)).aestronglyMeasurable.mul (hWc.const_mul a).rexp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 k ω)]
    exact hpC k ω
  have hpw : ∀ k, ∀ p ∈ S, ‖p - c k‖ ≤ ρ / 2 → ∀ ω, fm k ω ≤ f p ω ∧ f p ω ≤ fp k ω := by
    intro k p hp hpk ω
    have h := hbr p hp (c k) (hcS k) hpk ω
    have hl := (abs_le.1 h)
    constructor
    · have : Real.log (f (c k) ω) - a * W ω ≤ Real.log (f p ω) := by linarith [hl.1]
      calc fm k ω = exp (Real.log (f (c k) ω) - a * W ω) := by
            rw [hfm]; simp only; rw [sub_eq_add_neg, exp_add, exp_log (hf _ ω)]
        _ ≤ exp (Real.log (f p ω)) := exp_le_exp.2 this
        _ = f p ω := exp_log (hf p ω)
    · have : Real.log (f p ω) ≤ Real.log (f (c k) ω) + a * W ω := by linarith [hl.2]
      calc f p ω = exp (Real.log (f p ω)) := (exp_log (hf p ω)).symm
        _ ≤ exp (Real.log (f (c k) ω) + a * W ω) := exp_le_exp.2 this
        _ = fp k ω := by rw [hfp]; simp only; rw [exp_add, exp_log (hf _ ω)]
  have hδ : ∀ k, (exp (C' * ρ * Real.log n) • specCov volume x (fm k) - specCov volume x (fp k)).PosSemidef := by
    intro k
    rw [specCov_eq_covMat, specCov_eq_covMat]
    have hmin : HypMinEig volume (innerSL ℝ) x (fm k) n Cl := by
      intro b
      have hlo : ∀ ω, cl * exp (-2) * (1 + ‖ω‖) ^ (-(2 * ((s₁ + 1) / 2))) ≤ fm k ω := fun ω =>
        fminus_lowerW hcl.le (hflo (c k) (hcS k)) hW ha0 ha1 ω
      have h := hWd (fm k) (hmint k) (cl * exp (-2)) (by positivity) hlo ϱ hϱ hϱ1 dim x hsep b
      have hb : 0 ≤ ∑ j, b j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      calc n ^ (-Cl) * ∑ j, b j ^ 2 ≤ cW * (cl * exp (-2)) * ϱ ^ (2 * ((s₁ + 1) / 2) - d) * ∑ j, b j ^ 2 :=
            mul_le_mul_of_nonneg_right hCl hb
        _ ≤ _ := h
    refine far_brackets_iiiW x (hmint k) (hpint k) (hm0 k) hW0 hW (C := C₀ * exp 2) (s := s) (a := a)
      (Cρ := Cρ) (Cl := Cl) (fun ω => ?_) (hpC k) hs (by simpa using hn) (by simpa using hnn) hC₂ ha0 hρ hρn hC'
      hC'2 hexp hnK hmin
    rw [hfp, hfm]; simp only
    rw [mul_assoc, ← exp_add]; congr 2; ring
  refine ⟨{ s := sc
            hs := hsc
            cube := fun k => {θ | θ ∈ Θfar ∧ ‖φ θ - c k‖ ≤ ρ / 2}
            hcover := fun θ hθ => by
              obtain ⟨k, hk, hθk⟩ := hcov (φ θ) (hφ θ hθ)
              exact ⟨k, hk, hθ, hθk⟩
            Sm := fun k => specCov volume x (fm k)
            Sp := fun k => specCov volume x (fp k)
            hSm := fun k => specCov_posDef hx (hmint k) fun ω => mul_pos (hf _ ω) (exp_pos _)
            hSp := fun k => specCov_posDef hx (hpint k) fun ω => mul_pos (hf _ ω) (exp_pos _)
            δ := C' * ρ * Real.log n
            hδ0 := ?_
            hbr1 := fun k _ θ hθ => ?_
            hbr2 := fun k _ θ hθ => ?_
            hbrδ := fun k _ => hδ k },
    rfl, hcard', c, hcS, fun _ => rfl, fun _ => rfl⟩
  · have hn1 : (1 : ℝ) ≤ n := by rw [hnn]; linarith
    exact mul_nonneg (mul_nonneg (by linarith) hρ.le) (Real.log_nonneg hn1)
  · rw [hSig θ hθ.1, specCov_eq_covMat, specCov_eq_covMat]
    exact covMat_loewner_of_le volume (innerSL ℝ) x (hmint k) (hfi _)
      (fun ω => (hpw k (φ θ) (hφ θ hθ.1) hθ.2 ω).1)
  · rw [hSig θ hθ.1, specCov_eq_covMat, specCov_eq_covMat]
    exact covMat_loewner_of_le volume (innerSL ℝ) x (hfi _) (hpint k)
      (fun ω => (hpw k (φ θ) (hφ θ hθ.1) hθ.2 ω).2)

end MLEJets.QuFar
