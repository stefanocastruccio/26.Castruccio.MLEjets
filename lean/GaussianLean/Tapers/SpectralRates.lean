import GaussianLean.Tapers.SpectralAsymp

/-!
# `gd-lem:taperc`: explicit rates under the gradient bound

For `f` with Assumption `ass:tr-density`(i) (`DensityRatio f C_f M_f`) and the gradient bound `|∇ log f| ≤ C_g w₁`
(`LogGrad`), `q_k = G(· - k)` with `G` continuous and rapidly decaying (`G = 𝓕χ`), and
`τ_R = (∫_{|ζ|>R} (1+|ζ|)^a |G|²)^{1/2}` (`tauR G a R`; the paper takes `a = 2M_f + 2d`):

* `tail_le_tau`: `∫_{|ζ|>R} (1+|ζ|)^b |G|² ≤ τ_{-1} τ_R` for `b ≤ a` (`τ_{-1}` is the full weighted norm);
* `integral_mul_le_sqrt`: Cauchy–Schwarz for nonnegative real integrands;
* `LogGrad.local_ratio`: `|f(k+ζ) - f(k)| ≤ 2C_g e^{C_g} (|ζ|/|k|) f(k)` for `|ζ| ≤ |k|/2` (mean value theorem);
* `qnorm_rate`: **`gd-lem:taperc`(1) with rate**: `|‖q_k‖² - f(k)∫|G|²| ≤ f(k){2C_ge^{C_g}(R/|k|)∫|G|² + (C_f+1)τ_{-1}τ_R}`
  for `2R ≤ |k|`, i.e. the `o(1)` is at most `C(R/|k| + τ_R)`;
* `qinner_sub_le_tau`: the cross term with the Cauchy–Schwarz tail `(C_f+1) τ_R (∫|G|²)^{1/2}` (needs `2M_f ≤ a`);
* `qinner_norm_le`: `|⟨q_l,q_k⟩| ≤ ‖q_k‖‖q_l‖`;
* `qinner_rate`: **`gd-lem:taperc`(2), second claim with rate**: `|⟨ũ_l,ũ_k⟩ - ĉ(l-k)/ĉ(0)| ≤ C((R+|k-l|)/|k| + τ_R)` for
  `R + |k-l| ≤ |k|/2`, `C` depending only on `C_f`, `M_f`, `C_g`, `d`, `χ`;
* `ek_le`: the step of `lem:tv-sum`(a): `|∫ f (g - g(k)) |q_k|²| ≤ R o ‖q_k‖² + C_f f(k) m τ_{-1} τ_R` if
  `|g(ω) - g(k)| ≤ R o` on `|ω - k| ≤ R` and `≤ (1+|ω-k|)^A m` everywhere (`M_f + A ≤ a`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `τ_R = (∫_{|ζ|>R} (1+|ζ|)^a |G|²)^{1/2}`. -/
def tauR (G : V → ℂ) (a R : ℝ) : ℝ :=
  Real.sqrt (∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2)

lemma tauR_nonneg (G : V → ℂ) (a R : ℝ) : 0 ≤ tauR G a R := Real.sqrt_nonneg _

lemma measurableSet_tail (R : ℝ) : MeasurableSet {ζ : V | R < ‖ζ‖} :=
  measurableSet_lt measurable_const measurable_norm

/-- `∫_{|ζ|>R} (1+|ζ|)^b |G|² ≤ τ_{-1} τ_R` for `b ≤ a`. -/
theorem tail_le_tau {G : V → ℂ} (hG : RapidDecay G) (hc : Continuous G) {a b : ℝ} (hab : b ≤ a) (R : ℝ) :
    ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ b * ‖G ζ‖ ^ 2 ≤ tauR G a (-1) * tauR G a R := by
  have hw := hG.integrable_weight_sq hc a
  have hS := measurableSet_tail (V := V)
  have hle : ∀ ζ : V, (1 + ‖ζ‖) ^ b * ‖G ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 := fun ζ => by
    gcongr; exact one_le_one_add_norm ζ
  have hnn : ∀ ζ : V, 0 ≤ (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 := fun ζ => by have := one_add_norm_pos ζ; positivity
  have h1 : ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ b * ‖G ζ‖ ^ 2 ≤
      ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 :=
    setIntegral_mono_on ((hG.integrable_weight_sq hc b).integrableOn) hw.integrableOn (hS R)
      (fun ζ _ => hle ζ)
  have hI0 : 0 ≤ ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 :=
    setIntegral_nonneg (hS R) fun ζ _ => hnn ζ
  have h2 : tauR G a R ≤ tauR G a (-1) := by
    unfold tauR
    apply Real.sqrt_le_sqrt
    have hsub : {ζ : V | R < ‖ζ‖} ⊆ {ζ : V | (-1 : ℝ) < ‖ζ‖} := fun ζ _ => by
      show (-1 : ℝ) < ‖ζ‖; linarith [norm_nonneg ζ]
    exact setIntegral_mono_set hw.integrableOn (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall hsub)
  have h3 : ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 = tauR G a R * tauR G a R := by
    unfold tauR; rw [Real.mul_self_sqrt hI0]
  rw [h3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (tauR_nonneg _ _ _))

/-- Cauchy–Schwarz for nonnegative real integrands. -/
theorem integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hum : AEStronglyMeasurable u μ) (hvm : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun x => u x ^ 2) μ) (hv2 : Integrable (fun x => v x ^ 2) μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hu : MemLp u (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq hum).2 hu2
  have hv : MemLp v (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq hvm).2 hv2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hu0) (Filter.Eventually.of_forall hv0) hu hv
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  convert h using 3

/-- `|e^x - 1| ≤ |x| e^{|x|}`. -/
lemma abs_exp_sub_one_le' (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos x
    nlinarith
  · rw [abs_of_neg hx, abs_of_nonpos (by linarith [Real.exp_lt_one_iff.mpr hx])]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- The gradient bound `|∇ log f(ω)| ≤ C_g w₁(ω)`, `w₁(ω) = (1+|ω|)^{-1}`. -/
structure LogGrad (f : V → ℝ) (Cg : ℝ) : Prop where
  diff : Differentiable ℝ f
  grad : ∀ ω, ‖fderiv ℝ (fun x => Real.log (f x)) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹

lemma LogGrad.Cg_nonneg {f : V → ℝ} {Cg : ℝ} (hg : LogGrad f Cg) : 0 ≤ Cg := by
  have h := hg.grad 0
  have hpos : 0 < (1 + ‖(0 : V)‖)⁻¹ := by simp
  by_contra hneg
  push Not at hneg
  have : Cg * (1 + ‖(0 : V)‖)⁻¹ < 0 := mul_neg_of_neg_of_pos hneg hpos
  linarith [norm_nonneg (fderiv ℝ (fun x => Real.log (f x)) 0)]

/-- **Local ratio bound from the gradient bound**: `|f(ζ+k) - f(k)| ≤ 2C_g e^{C_g} (|ζ|/|k|) f(k)` for `|ζ| ≤ |k|/2`. -/
theorem LogGrad.local_ratio {f : V → ℝ} {Cg : ℝ} (hg : LogGrad f Cg) (hpos : ∀ ω, 0 < f ω) (k ζ : V)
    (hζ : 2 * ‖ζ‖ ≤ ‖k‖) :
    |f (ζ + k) - f k| ≤ 2 * Cg * Real.exp Cg * (‖ζ‖ / ‖k‖) * f k := by
  have hCg := hg.Cg_nonneg
  rcases (norm_nonneg k).eq_or_lt with hk0 | hk0
  · have : ζ = 0 := by
      have : ‖ζ‖ = 0 := le_antisymm (by linarith) (norm_nonneg ζ)
      exact norm_eq_zero.mp this
    subst this; simp
  set s := segment ℝ k (ζ + k)
  have hseg : ∀ x ∈ s, ‖k‖ / 2 ≤ ‖x‖ := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hx' : a • k + b • (ζ + k) = k + b • ζ := by
      have e : a • k + b • (ζ + k) = (a + b) • k + b • ζ := by rw [smul_add, add_smul]; abel
      rw [e, hab, one_smul]
    rw [hx']
    have hbz : ‖b • ζ‖ ≤ ‖ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb]
      have : b ≤ 1 := by linarith
      calc b * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr
        _ = ‖ζ‖ := one_mul _
    have : ‖k‖ - ‖b • ζ‖ ≤ ‖k + b • ζ‖ := by
      have := norm_sub_norm_le k (-(b • ζ)); simpa [sub_neg_eq_add, norm_neg] using this
    linarith
  have hdiff : ∀ x ∈ s, DifferentiableAt ℝ (fun y => Real.log (f y)) x :=
    fun x _ => (hg.diff x).log (hpos x).ne'
  have hbound : ∀ x ∈ s, ‖fderiv ℝ (fun y => Real.log (f y)) x‖ ≤ 2 * Cg / ‖k‖ := by
    intro x hx
    have hxk := hseg x hx
    refine (hg.grad x).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith [norm_nonneg x]) hk0]
    nlinarith
  have hmv := (convex_segment k (ζ + k)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ k (ζ + k)) (right_mem_segment ℝ k (ζ + k))
  simp only [add_sub_cancel_right, Real.norm_eq_abs] at hmv
  set Δ := Real.log (f (ζ + k)) - Real.log (f k)
  have hΔ : |Δ| ≤ 2 * Cg * (‖ζ‖ / ‖k‖) := by
    refine hmv.trans (le_of_eq ?_); ring
  have hΔC : |Δ| ≤ Cg := by
    refine hΔ.trans ?_
    have : ‖ζ‖ / ‖k‖ ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
    nlinarith
  have hfe : f (ζ + k) = f k * Real.exp Δ := by
    simp only [Δ]
    rw [Real.exp_sub, Real.exp_log (hpos _), Real.exp_log (hpos _)]
    field_simp [(hpos k).ne']
  have hfk := hpos k
  rw [hfe, show f k * Real.exp Δ - f k = f k * (Real.exp Δ - 1) by ring, abs_mul, abs_of_pos hfk]
  have h1 := abs_exp_sub_one_le' Δ
  have h2 : Real.exp |Δ| ≤ Real.exp Cg := Real.exp_le_exp.mpr hΔC
  have h3 : |Real.exp Δ - 1| ≤ 2 * Cg * (‖ζ‖ / ‖k‖) * Real.exp Cg :=
    h1.trans (mul_le_mul hΔ h2 (Real.exp_pos _).le (by positivity))
  nlinarith [abs_nonneg (Real.exp Δ - 1)]

/-- **`gd-lem:taperc`(1) with rate** (quantitative form): under the gradient bound, for `0 ≤ R`, `2R ≤ |k|` and
`M_f ≤ a`, `|‖q_k‖² - f(k)∫|G|²| ≤ f(k){2C_ge^{C_g}(R/|k|)∫|G|² + (C_f+1)τ_{-1}τ_R}`. -/
theorem qnorm_rate {f : V → ℝ} {Cf Mf Cg : ℝ} (hf : DensityRatio f Cf Mf) (hg : LogGrad f Cg)
    {G : V → ℂ} (hG : RapidDecay G) (hc : Continuous G) {a : ℝ} (ha : Mf ≤ a) (k : V) {R : ℝ} (hR : 0 ≤ R)
    (hRk : 2 * R ≤ ‖k‖) :
    |qnorm f G k - f k * ∫ ζ, ‖G ζ‖ ^ 2| ≤
      f k * (2 * Cg * Real.exp Cg * (R / ‖k‖) * (∫ ζ, ‖G ζ‖ ^ 2) + (Cf + 1) * (tauR G a (-1) * tauR G a R)) := by
  have hCg := hg.Cg_nonneg
  have hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ (2 * Cg * Real.exp Cg * (R / ‖k‖)) * f k := by
    intro ζ hζ
    refine (hg.local_ratio hf.pos k ζ (by linarith)).trans ?_
    have := (hf.pos k).le
    gcongr
  refine (qnorm_sub_le hf hG hc k R _ hR hε).trans ?_
  have := (hf.pos k).le
  have hCf := hf.one_le_Cf
  gcongr
  exact tail_le_tau hG hc ha R

/-- Cross term with the Cauchy–Schwarz tail: if `|f(ζ+k) - f(k)| ≤ ε f(k)` for `|ζ| ≤ R` and `2M_f ≤ a`, then
`|⟨q_l,q_k⟩ - f(k) ∫ conj(G) G(· + k - l)| ≤ f(k){ε∫|G|² + (C_f+1) τ_R (∫|G|²)^{1/2}}`. -/
theorem qinner_sub_le_tau {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {G : V → ℂ} (hG : RapidDecay G)
    (hc : Continuous G) {a : ℝ} (ha : 2 * Mf ≤ a) (k l : V) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ ε * f k) :
    ‖qinner f G k l - ((f k : ℝ) : ℂ) * ∫ ζ, (starRingEnd ℂ) (G ζ) * G (ζ + (k - l))‖ ≤
      f k * (ε * (∫ ζ, ‖G ζ‖ ^ 2) + (Cf + 1) * (tauR G a R * Real.sqrt (∫ ζ, ‖G ζ‖ ^ 2))) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  have hMf := hf.Mf_nonneg
  have hε0 : 0 ≤ ε := by
    have h0 := hε 0 (by rw [norm_zero]; exact hR)
    simp only [zero_add, sub_self, abs_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 hfk
  set m := k - l
  set N := ∫ ζ, ‖G ζ‖ ^ 2
  set S : Set V := {ζ : V | R < ‖ζ‖}
  have hS : MeasurableSet S := measurableSet_tail R
  set Ψ : V → ℂ := fun ζ => (starRingEnd ℂ) (G ζ) * G (ζ + m)
  have hcm : Continuous fun ζ => G (ζ + m) := hc.comp (continuous_id.add continuous_const)
  have hcΨ : Continuous Ψ := (Complex.continuous_conj.comp hc).mul hcm
  have hsq : Integrable (fun ζ => ‖G ζ‖ ^ 2) := hG.integrable_sq hc
  have hsqm : Integrable (fun ζ => ‖G (ζ + m)‖ ^ 2) := hsq.comp_add_right m
  have hNm : ∫ ζ, ‖G (ζ + m)‖ ^ 2 = N := integral_add_right_eq_self (fun ζ => ‖G ζ‖ ^ 2) m
  have hΨn : ∀ ζ, ‖Ψ ζ‖ = ‖G ζ‖ * ‖G (ζ + m)‖ := fun ζ => by simp [Ψ]
  have hΨi : Integrable Ψ :=
    ((hsq.add hsqm).div_const 2).mono' hcΨ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => by
        simp only [Pi.add_apply]; rw [hΨn]; nlinarith [sq_nonneg (‖G ζ‖ - ‖G (ζ + m)‖)])
  -- the tail weight
  set u : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖G ζ‖
  have hu0 : ∀ ζ, 0 ≤ u ζ := fun ζ => by have := one_add_norm_pos ζ; positivity
  have hcu : Continuous u :=
    ((continuous_const.add continuous_norm).rpow_const fun ζ => Or.inl (one_add_norm_pos ζ).ne').mul
      hc.norm
  have hu2 : ∀ ζ, u ζ ^ 2 = (1 + ‖ζ‖) ^ (2 * Mf) * ‖G ζ‖ ^ 2 := fun ζ => by
    simp only [u]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_norm_pos ζ).le]
    congr 2; push_cast; ring
  have hu2i : Integrable (fun ζ => u ζ ^ 2) := by
    simp_rw [hu2]; exact hG.integrable_weight_sq hc (2 * Mf)
  set Bd : V → ℝ := fun ζ => ε * f k * (‖G ζ‖ * ‖G (ζ + m)‖) + (Cf + 1) * f k * (S.indicator u ζ * ‖G (ζ + m)‖)
  have hi1 : Integrable (fun ζ => ‖G ζ‖ * ‖G (ζ + m)‖) :=
    ((hsq.add hsqm).div_const 2).mono' (hc.norm.mul hcm.norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => by
        simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg (‖G ζ‖ - ‖G (ζ + m)‖)])
  have hi2 : Integrable (fun ζ => S.indicator u ζ * ‖G (ζ + m)‖) := by
    refine ((hu2i.add hsqm).div_const 2).mono'
      (((hcu.measurable.indicator hS).mul hcm.norm.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ => ?_)
    have hi : 0 ≤ S.indicator u ζ := Set.indicator_nonneg (fun ζ _ => hu0 ζ) ζ
    have hi' : S.indicator u ζ ≤ u ζ := Set.indicator_le_self' (fun ζ _ => hu0 ζ) ζ
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    have : S.indicator u ζ ^ 2 ≤ u ζ ^ 2 := pow_le_pow_left₀ hi hi' 2
    nlinarith [sq_nonneg (S.indicator u ζ - ‖G (ζ + m)‖), hu0 ζ]
  have hBd : Integrable Bd := (hi1.const_mul _).add (hi2.const_mul _)
  set h : V → ℂ := fun ζ => ((f (ζ + k) - f k : ℝ) : ℂ) * Ψ ζ
  have hpt : ∀ ζ, ‖h ζ‖ ≤ Bd ζ := by
    intro ζ
    have hI : 0 ≤ S.indicator u ζ := Set.indicator_nonneg (fun ζ _ => hu0 ζ) ζ
    simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Bd]
    rw [hΨn]
    by_cases hζ : ‖ζ‖ ≤ R
    · have := hε ζ hζ
      have : 0 ≤ (Cf + 1) * f k * (S.indicator u ζ * ‖G (ζ + m)‖) := by positivity
      have : |f (ζ + k) - f k| * (‖G ζ‖ * ‖G (ζ + m)‖) ≤ ε * f k * (‖G ζ‖ * ‖G (ζ + m)‖) := by gcongr
      linarith
    · have hmem : ζ ∈ S := by simp only [S, Set.mem_ofPred_eq]; linarith
      rw [Set.indicator_of_mem hmem]
      have hr := hf.ratio (ζ + k) k
      simp only [add_sub_cancel_right] at hr
      have hone : 1 ≤ (1 + ‖ζ‖) ^ Mf := Real.one_le_rpow (one_le_one_add_norm ζ) hMf
      have hfz := (hf.pos (ζ + k)).le
      have habs : |f (ζ + k) - f k| ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k := by
        rw [abs_le]; constructor <;> nlinarith
      have : 0 ≤ ε * f k * (‖G ζ‖ * ‖G (ζ + m)‖) := by positivity
      have : |f (ζ + k) - f k| * (‖G ζ‖ * ‖G (ζ + m)‖) ≤
          (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k * (‖G ζ‖ * ‖G (ζ + m)‖) := by gcongr
      simp only [u]
      nlinarith
  have hhm : AEStronglyMeasurable h :=
    (Complex.measurable_ofReal.comp ((hf.meas.comp (measurable_add_const k)).sub
      measurable_const)).aestronglyMeasurable.mul hcΨ.aestronglyMeasurable
  have hhi : Integrable h := hBd.mono' hhm (Filter.Eventually.of_forall hpt)
  have hq : qinner f G k l = ∫ ζ, (((f (ζ + k) : ℝ) : ℂ) * Ψ ζ) := by
    unfold qinner
    rw [← integral_add_right_eq_self (μ := (volume : Measure V))
      (fun ω => ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (G (ω - k)) * G (ω - l))) k]
    congr 1; ext ζ
    simp only [Ψ, m, add_sub_cancel_right]
    congr 3; abel
  have hdiff : qinner f G k l - ((f k : ℝ) : ℂ) * ∫ ζ, Ψ ζ = ∫ ζ, h ζ := by
    rw [hq, ← integral_const_mul]
    have hsplit : (fun ζ => ((f (ζ + k) : ℝ) : ℂ) * Ψ ζ) = fun ζ => h ζ + ((f k : ℝ) : ℂ) * Ψ ζ := by
      ext ζ; simp only [h]; push_cast; ring
    rw [hsplit, integral_add hhi (hΨi.const_mul _)]
    ring
  rw [show (∫ ζ, (starRingEnd ℂ) (G ζ) * G (ζ + (k - l))) = ∫ ζ, Ψ ζ from rfl, hdiff]
  -- Cauchy–Schwarz for the two parts
  have cs1 : ∫ ζ, ‖G ζ‖ * ‖G (ζ + m)‖ ≤ N := by
    have := integral_mul_le_sqrt (μ := volume) (fun ζ => norm_nonneg (G ζ)) (fun ζ => norm_nonneg (G (ζ + m)))
      hc.norm.aestronglyMeasurable hcm.norm.aestronglyMeasurable hsq hsqm
    rw [hNm, Real.mul_self_sqrt (integral_nonneg fun ζ => by positivity)] at this
    exact this
  have cs2 : ∫ ζ, S.indicator u ζ * ‖G (ζ + m)‖ ≤ tauR G a R * Real.sqrt N := by
    have e : (fun ζ => S.indicator u ζ * ‖G (ζ + m)‖) = S.indicator (fun ζ => u ζ * ‖G (ζ + m)‖) := by
      ext ζ; by_cases hζ : ζ ∈ S <;> simp [hζ]
    rw [e, integral_indicator hS]
    have := integral_mul_le_sqrt (μ := volume.restrict S) hu0 (fun ζ => norm_nonneg (G (ζ + m)))
      hcu.aestronglyMeasurable hcm.norm.aestronglyMeasurable hu2i.integrableOn hsqm.integrableOn
    refine this.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (tauR_nonneg _ _ _))
    · unfold tauR; apply Real.sqrt_le_sqrt
      simp_rw [hu2]
      exact setIntegral_mono_on (hG.integrable_weight_sq hc _).integrableOn
        (hG.integrable_weight_sq hc _).integrableOn hS (fun ζ _ => by
          gcongr; exact one_le_one_add_norm ζ)
    · apply Real.sqrt_le_sqrt; rw [← hNm]
      exact setIntegral_le_integral hsqm (Filter.Eventually.of_forall fun ζ => by positivity)
  calc ‖∫ ζ, h ζ‖ ≤ ∫ ζ, Bd ζ := norm_integral_le_of_norm_le hBd (Filter.Eventually.of_forall hpt)
    _ = (∫ ζ, ε * f k * (‖G ζ‖ * ‖G (ζ + m)‖)) +
          ∫ ζ, (Cf + 1) * f k * (S.indicator u ζ * ‖G (ζ + m)‖) := integral_add (hi1.const_mul _) (hi2.const_mul _)
    _ = ε * f k * (∫ ζ, ‖G ζ‖ * ‖G (ζ + m)‖) + (Cf + 1) * f k * ∫ ζ, S.indicator u ζ * ‖G (ζ + m)‖ := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ ε * f k * N + (Cf + 1) * f k * (tauR G a R * Real.sqrt N) :=
        add_le_add (mul_le_mul_of_nonneg_left cs1 (by positivity))
          (mul_le_mul_of_nonneg_left cs2 (by positivity))
    _ = _ := by ring

/-- Cauchy–Schwarz: `|⟨q_l,q_k⟩| ≤ ‖q_k‖ ‖q_l‖`. -/
theorem qinner_norm_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {G : V → ℂ} (hG : RapidDecay G)
    (hc : Continuous G) (k l : V) :
    ‖qinner f G k l‖ ≤ Real.sqrt (qnorm f G k) * Real.sqrt (qnorm f G l) := by
  have hck : Continuous fun ω => G (ω - k) := hc.comp (continuous_id.sub continuous_const)
  have hcl : Continuous fun ω => G (ω - l) := hc.comp (continuous_id.sub continuous_const)
  have hsf : Measurable fun ω => Real.sqrt (f ω) := hf.meas.sqrt
  have e2 : ∀ (j : V) ω, (Real.sqrt (f ω) * ‖G (ω - j)‖) ^ 2 = f ω * ‖G (ω - j)‖ ^ 2 := fun j ω => by
    rw [mul_pow, Real.sq_sqrt (hf.pos ω).le]
  have := integral_mul_le_sqrt (μ := volume) (u := fun ω => Real.sqrt (f ω) * ‖G (ω - k)‖)
    (v := fun ω => Real.sqrt (f ω) * ‖G (ω - l)‖) (fun ω => by positivity) (fun ω => by positivity)
    (hsf.mul hck.norm.measurable).aestronglyMeasurable (hsf.mul hcl.norm.measurable).aestronglyMeasurable
    (by simp_rw [e2]; exact hf.integrable_qnorm hG hc k) (by simp_rw [e2]; exact hf.integrable_qnorm hG hc l)
  simp_rw [e2] at this
  unfold qinner
  refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ this)
  congr 1; ext ω
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hf.pos ω), RCLike.norm_conj]
  nth_rewrite 1 [← Real.mul_self_sqrt (hf.pos ω).le]
  ring

set_option maxHeartbeats 1000000 in
/-- **`gd-lem:taperc`(1)–(2) with rates** under the gradient bound `|∇log f| ≤ C_g w₁`: with `G = 𝓕χ`,
`τ_R = tauR G a R` (`2M_f ≤ a`, e.g. `a = 2M_f + 2d`), there is `C` (depending only on `C_f`, `M_f`, `C_g`, `a`, `χ`)
with, for `R ≥ 0`, `R + |k-l| ≤ |k|/2`,
`|‖q_k‖² - (2π)^d‖χ‖² f(k)| ≤ C (R/|k| + τ_R) (2π)^d‖χ‖² f(k)` and
`|⟨ũ_l,ũ_k⟩ - ĉ(l-k)/ĉ(0)| ≤ C ((R + |k-l|)/|k| + τ_R)`. -/
theorem qinner_rate_uniform {Cf Mf Cg : ℝ} (hCf : 1 ≤ Cf) (hMf : 0 ≤ Mf) (hCg : 0 ≤ Cg)
    {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : 2 * Mf ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf → LogGrad f Cg →
      ∀ k l : V, ∀ R : ℝ, 0 ≤ R → 0 < ‖k‖ → 2 * (R + ‖k - l‖) ≤ ‖k‖ →
      |qnorm f (angFT (cplx χ)) k - (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * f k| ≤
          C * (R / ‖k‖ + tauR (angFT (cplx χ)) a R) * ((∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * f k) ∧
      ‖qinner f (angFT (cplx χ)) k l /
          ((Real.sqrt (qnorm f (angFT (cplx χ)) k * qnorm f (angFT (cplx χ)) l) : ℝ) : ℂ) -
        chat χ (l - k) / chat χ 0‖ ≤ C * ((R + ‖k - l‖) / ‖k‖ + tauR (angFT (cplx χ)) a R) := by
  set G := angFT (cplx χ)
  have hG := hχ.cplx.rapidDecay
  have hc := hχ.cplx.continuous_angFT
  have haM : Mf ≤ a := by linarith
  set n := Module.finrank ℝ V
  set I2 := ∫ x, χ x ^ 2
  have hI2e : ∫ x, ‖cplx χ x‖ ^ 2 = I2 := by
    congr 1; ext x; simp [cplx, sq_abs]
  set N0 := ∫ ζ, ‖G ζ‖ ^ 2
  have hN0e : N0 = (2 * Real.pi) ^ n * I2 := by rw [← hI2e]; exact integral_norm_sq_angFT hχ.cplx
  have hI2 : 0 < I2 := by
    obtain ⟨x, hx⟩ := hne
    have hc2 : Continuous fun x => χ x ^ 2 := hχ.smooth.continuous.pow 2
    have hint : Integrable fun x => χ x ^ 2 :=
      hc2.integrable_of_hasCompactSupport (hχ.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
    refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint).2 ?_
    have hopen : IsOpen (Function.support fun x => χ x ^ 2) := hc2.isOpen_support
    have hmem : x ∈ Function.support fun x => χ x ^ 2 := by simpa using hx
    exact hopen.measure_pos volume ⟨x, hmem⟩
  have hN0 : 0 < N0 := by rw [hN0e]; positivity
  set c1 := 2 * Cg * Real.exp Cg
  have hc1 : 0 ≤ c1 := by positivity
  set τ0 := tauR G a (-1)
  have hτ0 : 0 ≤ τ0 := tauR_nonneg _ _ _
  set K0 := (Cf + 1) * τ0 / N0
  have hK0 : 0 ≤ K0 := by positivity
  set K2 := (Cf + 1) / Real.sqrt N0
  have hK2 : 0 ≤ K2 := by positivity
  set C := c1 + (2 + c1) * (c1 + K0) + K2
  have hC0 : 0 ≤ C := by positivity
  have hCK : c1 + K0 ≤ C := by
    have : 0 ≤ (1 + c1) * (c1 + K0) := by positivity
    simp only [C]; nlinarith
  refine ⟨4 * C, by positivity, fun f hf hg k l R hR hk hkl => ?_⟩
  have hfk := hf.pos k
  set τ := tauR G a R
  have hτ : 0 ≤ τ := tauR_nonneg _ _ _
  set r1 := R / ‖k‖
  set r2 := ‖k - l‖ / ‖k‖
  have hr1 : 0 ≤ r1 := by positivity
  have hr2 : 0 ≤ r2 := by positivity
  have hr2h : r2 ≤ 1 / 2 := by
    simp only [r2]; rw [div_le_iff₀ hk]; nlinarith [norm_nonneg (k - l)]
  set x := (R + ‖k - l‖) / ‖k‖ + τ
  have hx : x = r1 + r2 + τ := by simp only [x, r1, r2]; ring
  set A0 := N0 * f k
  have hA0 : 0 < A0 := by positivity
  have hK0N : K0 * N0 = (Cf + 1) * τ0 := by simp only [K0]; field_simp
  -- (1) at `k`
  have hNk0 := qnorm_rate hf hg hG hc haM k hR (by nlinarith [norm_nonneg (k - l)])
  have hNk : |qnorm f G k - A0| ≤ (c1 * r1 + K0 * τ) * A0 := by
    have e : f k * (c1 * r1 * N0 + (Cf + 1) * (τ0 * τ)) = (c1 * r1 + K0 * τ) * A0 := by
      simp only [A0]; rw [show (Cf + 1) * (τ0 * τ) = K0 * N0 * τ by rw [hK0N]; ring]; ring
    calc |qnorm f G k - A0| = |qnorm f G k - f k * N0| := by simp only [A0]; ring_nf
      _ ≤ _ := hNk0
      _ = _ := e
  have hNkx : |qnorm f G k - A0| ≤ C * x * A0 := by
    refine hNk.trans ?_
    rw [hx]; gcongr
    nlinarith [mul_nonneg hc1 hr2, mul_nonneg hK0 hr1, mul_nonneg hK0 hr2, mul_nonneg hc1 hτ, mul_nonneg
      (sub_nonneg.2 hCK) (add_nonneg (add_nonneg hr1 hr2) hτ)]
  refine ⟨?_, ?_⟩
  · refine (show |qnorm f G k - N0 * f k| ≤ _ from hNk.trans ?_)
    rw [mul_assoc]
    gcongr
    nlinarith [mul_nonneg hc1 hτ, mul_nonneg hK0 hr1, mul_nonneg (sub_nonneg.2 hCK) (add_nonneg hr1 hτ)]
  -- `f(l)` against `f(k)`
  have hlk : 2 * ‖l - k‖ ≤ ‖k‖ := by rw [norm_sub_rev]; nlinarith
  have hfl := hg.local_ratio hf.pos k (l - k) hlk
  rw [sub_add_cancel, norm_sub_rev] at hfl
  have hfl' : f l ≤ (1 + c1 / 2) * f k := by
    have h1 := (abs_le.mp hfl).2
    have : c1 * r2 * f k ≤ c1 * (1 / 2) * f k := by gcongr
    linarith
  -- `‖l‖ ≥ ‖k‖/2` and `2R ≤ ‖l‖`
  have hl : ‖k‖ - ‖k - l‖ ≤ ‖l‖ := by
    have := norm_sub_norm_le k (k - l); rwa [sub_sub_cancel] at this
  have hl2 : ‖k‖ ≤ 2 * ‖l‖ := by nlinarith
  have hlpos : 0 < ‖l‖ := by linarith
  have hNl0 := qnorm_rate hf hg hG hc haM l hR (by linarith [norm_nonneg (k - l)])
  have hRl : R / ‖l‖ ≤ 2 * r1 := by
    simp only [r1]; rw [div_le_iff₀ hlpos]
    rw [show 2 * (R / ‖k‖) * ‖l‖ = R * (2 * ‖l‖ / ‖k‖) by ring]
    have : 1 ≤ 2 * ‖l‖ / ‖k‖ := by rw [le_div_iff₀ hk]; linarith
    nlinarith
  have hNl : |qnorm f G l - A0| ≤ C * x * A0 := by
    have e : qnorm f G l - A0 = (qnorm f G l - f l * N0) + N0 * (f l - f k) := by simp only [A0]; ring
    rw [e]
    have hfl0 := (hf.pos l).le
    have t1 : |qnorm f G l - f l * N0| ≤ (1 + c1 / 2) * (2 * c1 * r1 + K0 * τ) * A0 := by
      refine hNl0.trans ?_
      have : f l * (c1 * (R / ‖l‖) * N0 + (Cf + 1) * (τ0 * τ)) = f l * N0 * (c1 * (R / ‖l‖) + K0 * τ) := by
        rw [show (Cf + 1) * (τ0 * τ) = K0 * N0 * τ by rw [hK0N]; ring]; ring
      rw [this]
      have h2 : c1 * (R / ‖l‖) + K0 * τ ≤ 2 * c1 * r1 + K0 * τ := by nlinarith
      have h3 : f l * N0 ≤ (1 + c1 / 2) * A0 := by simp only [A0]; nlinarith
      calc f l * N0 * (c1 * (R / ‖l‖) + K0 * τ) ≤ (1 + c1 / 2) * A0 * (2 * c1 * r1 + K0 * τ) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = _ := by ring
    have t2 : |N0 * (f l - f k)| ≤ c1 * r2 * A0 := by
      rw [abs_mul, abs_of_pos hN0]
      calc N0 * |f l - f k| ≤ N0 * (c1 * r2 * f k) := by gcongr
        _ = _ := by simp only [A0]; ring
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    rw [hx]
    have : (1 + c1 / 2) * (2 * c1 * r1 + K0 * τ) ≤ (2 + c1) * (c1 + K0) * (r1 + r2 + τ) := by
      nlinarith [mul_nonneg hc1 hr1, mul_nonneg hK0 hτ, mul_nonneg hc1 hτ, mul_nonneg hK0 hr1,
        mul_nonneg hc1 hr2, mul_nonneg hK0 hr2, mul_nonneg (mul_nonneg hc1 hc1) hr1,
        mul_nonneg (mul_nonneg hc1 hc1) hr2, mul_nonneg (mul_nonneg hc1 hc1) hτ,
        mul_nonneg (mul_nonneg hc1 hK0) hr1, mul_nonneg (mul_nonneg hc1 hK0) hr2,
        mul_nonneg (mul_nonneg hc1 hK0) hτ]
    have h4 : c1 * r2 ≤ c1 * (r1 + r2 + τ) := by nlinarith [mul_nonneg hc1 hr1, mul_nonneg hc1 hτ]
    have h5 : (2 + c1) * (c1 + K0) * (r1 + r2 + τ) + c1 * (r1 + r2 + τ) + K2 * (r1 + r2 + τ) =
        C * (r1 + r2 + τ) := by simp only [C]; ring
    have h6 : 0 ≤ K2 * (r1 + r2 + τ) := by positivity
    nlinarith
  -- the cross term
  have hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ (c1 * r1) * f k := by
    intro ζ hζ
    refine (hg.local_ratio hf.pos k ζ (by nlinarith [norm_nonneg (k - l)])).trans ?_
    simp only [c1, r1]
    gcongr
  have hP0 := qinner_sub_le_tau hf hG hc ha k l hR hε
  rw [integral_conj_angFT_shift hχ] at hP0
  set b := chat χ (l - k) / chat χ 0
  have hc0' : chat χ 0 = ((I2 : ℝ) : ℂ) := chat_zero' χ
  have hbA : b * ((A0 : ℝ) : ℂ) = ((f k : ℝ) : ℂ) * (((2 * Real.pi) ^ n : ℝ) * chat χ (l - k)) := by
    simp only [b, hc0', A0, hN0e]
    have : ((I2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hI2.ne'
    field_simp
    push_cast; ring
  have hsN : Real.sqrt N0 * Real.sqrt N0 = N0 := Real.mul_self_sqrt hN0.le
  have hK2N : K2 * N0 = (Cf + 1) * Real.sqrt N0 := by
    simp only [K2]
    have : 0 < Real.sqrt N0 := Real.sqrt_pos.2 hN0
    field_simp; nlinarith
  have hP : ‖qinner f G k l - b * ((A0 : ℝ) : ℂ)‖ ≤ C * x * A0 := by
    rw [hbA]
    refine hP0.trans ?_
    have e : f k * (c1 * r1 * N0 + (Cf + 1) * (τ * Real.sqrt N0)) = (c1 * r1 + K2 * τ) * A0 := by
      simp only [A0]
      have : (Cf + 1) * (τ * Real.sqrt N0) = K2 * τ * N0 := by rw [mul_comm K2 τ, mul_assoc, hK2N]; ring
      rw [this]; ring
    rw [e]; gcongr
    rw [hx]
    nlinarith [mul_nonneg hc1 hr2, mul_nonneg hc1 hτ, mul_nonneg hK2 hr1, mul_nonneg hK2 hr2,
      mul_nonneg (add_nonneg (add_nonneg hr1 hr2) hτ) (by positivity : (0 : ℝ) ≤ (2 + c1) * (c1 + K0))]
  have hb : ‖b‖ ≤ 1 := by
    simp only [b, norm_div, hc0', Complex.norm_real]
    rw [Real.norm_of_nonneg hI2.le, div_le_one hI2]; exact norm_chat_le χ _
  have hxpos : 0 ≤ x := by rw [hx]; positivity
  set η := C * x
  rcases le_or_gt η (1 / 2) with hη | hη
  · exact norm_div_sqrt_sub_le hA0 (by positivity) hη hNkx hNl hP hb |>.trans (le_of_eq (by ring))
  · -- trivial bound `≤ 2`
    have hNk0' : 0 ≤ qnorm f G k := integral_nonneg fun ω => mul_nonneg (hf.pos ω).le (by positivity)
    have hle1 : ‖qinner f G k l / ((Real.sqrt (qnorm f G k * qnorm f G l) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hNk0']
      exact div_le_one_of_le₀ (qinner_norm_le hf hG hc k l) (by positivity)
    calc _ ≤ ‖qinner f G k l / ((Real.sqrt (qnorm f G k * qnorm f G l) : ℝ) : ℂ)‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
      _ ≤ 4 * C * x := by nlinarith

/-- **`gd-lem:taperc`(1)–(2) with rates**, for one density (`qinner_rate_uniform`, whose constant depends only on
`C_f`, `M_f`, `C_g`, `a`, `χ`). -/
theorem qinner_rate {f : V → ℝ} {Cf Mf Cg : ℝ} (hf : DensityRatio f Cf Mf) (hg : LogGrad f Cg)
    {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : 2 * Mf ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l : V, ∀ R : ℝ, 0 ≤ R → 0 < ‖k‖ → 2 * (R + ‖k - l‖) ≤ ‖k‖ →
      |qnorm f (angFT (cplx χ)) k - (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * f k| ≤
          C * (R / ‖k‖ + tauR (angFT (cplx χ)) a R) * ((∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * f k) ∧
      ‖qinner f (angFT (cplx χ)) k l /
          ((Real.sqrt (qnorm f (angFT (cplx χ)) k * qnorm f (angFT (cplx χ)) l) : ℝ) : ℂ) -
        chat χ (l - k) / chat χ 0‖ ≤ C * ((R + ‖k - l‖) / ‖k‖ + tauR (angFT (cplx χ)) a R) := by
  obtain ⟨C, hC, h⟩ := qinner_rate_uniform hf.one_le_Cf hf.Mf_nonneg hg.Cg_nonneg hχ hne ha
  exact ⟨C, hC, h f hf hg⟩

set_option maxHeartbeats 1000000 in
/-- **Step of `lem:tv-sum`(a)** (bound for `e_k`): if `|g(ω) - g(k)| ≤ R o` for `|ω - k| ≤ R` and
`|g(ω) - g(k)| ≤ (1+|ω-k|)^A m` everywhere, with `M_f + A ≤ a`, then
`|∫ f (g - g(k)) |q_k|²| ≤ R o ‖q_k‖² + C_f f(k) m τ_{-1} τ_R`. -/
theorem ek_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {G : V → ℂ} (hG : RapidDecay G)
    (hc : Continuous G) {a A : ℝ} (hA : Mf + A ≤ a) {g : V → ℝ} (k : V) {R o m : ℝ}
    (hR : 0 ≤ R) (ho : 0 ≤ o) (hm : 0 ≤ m)
    (hnear : ∀ ω, ‖ω - k‖ ≤ R → |g ω - g k| ≤ R * o)
    (hfar : ∀ ω, |g ω - g k| ≤ (1 + ‖ω - k‖) ^ A * m) :
    |∫ ω, f ω * (g ω - g k) * ‖G (ω - k)‖ ^ 2| ≤
      R * o * qnorm f G k + Cf * f k * m * (tauR G a (-1) * tauR G a R) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  set S : Set V := {ζ : V | R < ‖ζ‖}
  have hS : MeasurableSet S := measurableSet_tail R
  set w : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ (Mf + A) * ‖G ζ‖ ^ 2
  have hw : Integrable w := hG.integrable_weight_sq hc (Mf + A)
  have hw0 : ∀ ζ, 0 ≤ w ζ := fun ζ => by have := one_add_norm_pos ζ; positivity
  have hq := hf.integrable_qnorm hG hc k
  have i1 : Integrable (fun ω => R * o * (f ω * ‖G (ω - k)‖ ^ 2)) := hq.const_mul _
  have i2 : Integrable (fun ω => Cf * f k * m * S.indicator w (ω - k)) :=
    ((hw.indicator hS).comp_sub_right k).const_mul _
  have hpt : ∀ ω, |f ω * (g ω - g k) * ‖G (ω - k)‖ ^ 2| ≤
      R * o * (f ω * ‖G (ω - k)‖ ^ 2) + Cf * f k * m * S.indicator w (ω - k) := by
    intro ω
    have hfω := hf.pos ω
    have hI : 0 ≤ S.indicator w (ω - k) := Set.indicator_nonneg (fun ζ _ => hw0 ζ) _
    rw [abs_mul, abs_mul, abs_of_pos hfω, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖G (ω - k)‖ ^ 2)]
    by_cases hωk : ‖ω - k‖ ≤ R
    · have h1 := hnear ω hωk
      have h3 : f ω * |g ω - g k| * ‖G (ω - k)‖ ^ 2 ≤ f ω * (R * o) * ‖G (ω - k)‖ ^ 2 := by gcongr
      have h4 : 0 ≤ Cf * f k * m * S.indicator w (ω - k) := by positivity
      have e2 : f ω * (R * o) * ‖G (ω - k)‖ ^ 2 = R * o * (f ω * ‖G (ω - k)‖ ^ 2) := by ring
      linarith
    · have hmem : ω - k ∈ S := by simp only [S, Set.mem_ofPred_eq]; linarith
      rw [Set.indicator_of_mem hmem]
      have hr := hf.ratio ω k
      have h2 := hfar ω
      have hp := one_add_norm_pos (ω - k)
      have e : (1 + ‖ω - k‖) ^ (Mf + A) = (1 + ‖ω - k‖) ^ Mf * (1 + ‖ω - k‖) ^ A := Real.rpow_add hp _ _
      have : f ω * |g ω - g k| * ‖G (ω - k)‖ ^ 2 ≤
          (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * ((1 + ‖ω - k‖) ^ A * m) * ‖G (ω - k)‖ ^ 2 := by
        gcongr
      have h5 : 0 ≤ R * o * (f ω * ‖G (ω - k)‖ ^ 2) := by positivity
      show _ ≤ _ + Cf * f k * m * ((1 + ‖ω - k‖) ^ (Mf + A) * ‖G (ω - k)‖ ^ 2)
      rw [e]
      calc f ω * |g ω - g k| * ‖G (ω - k)‖ ^ 2 ≤ _ := this
        _ = Cf * f k * m * ((1 + ‖ω - k‖) ^ Mf * (1 + ‖ω - k‖) ^ A * ‖G (ω - k)‖ ^ 2) := by ring
        _ ≤ _ := le_add_of_nonneg_left h5
  have hint : ∫ ω, (R * o * (f ω * ‖G (ω - k)‖ ^ 2) + Cf * f k * m * S.indicator w (ω - k)) =
      R * o * qnorm f G k + Cf * f k * m * ∫ ζ in S, w ζ := by
    unfold qnorm
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun ζ => S.indicator w ζ) k, integral_indicator hS]
  have hmono : ∫ ω, |f ω * (g ω - g k) * ‖G (ω - k)‖ ^ 2| ≤
      ∫ ω, (R * o * (f ω * ‖G (ω - k)‖ ^ 2) + Cf * f k * m * S.indicator w (ω - k)) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (i1.add i2)
      (Filter.Eventually.of_forall hpt)
  have htail : ∫ ζ in S, w ζ ≤ tauR G a (-1) * tauR G a R := tail_le_tau hG hc hA R
  have h0 : 0 ≤ Cf * f k * m := by positivity
  refine (abs_integral_le_integral_abs).trans (hmono.trans ?_)
  rw [hint]
  linarith [mul_le_mul_of_nonneg_left htail h0]

end GaussianLean.Taper
