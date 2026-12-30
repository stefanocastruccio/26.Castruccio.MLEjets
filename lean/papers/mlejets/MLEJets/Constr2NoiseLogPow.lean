import MLEJets.Constr2NoiseLog
import MLEJets.QuCloseLogPow
import MLEJets.NlBetaLowerAsymp

/-!
# Construction 2 with noise and the mixed Rayleigh clause for symbols of polynomial growth (`prop:nlkl`)

`constr2_mixed_concrete` (Constr2NoiseLog) gives the Rayleigh clause for `g₁ + g₂`, `g₁` with a power envelope and
`g₂` with the logarithmic oscillation `|g₂(ω) − g₂(k)| ≤ 2BW_k(ω)^{1/2}`. Here `W_k` is replaced by
`Φ^α_k = W_k(1 + ((1+|ω|)/(1+|k|))^{2α})` (`logWpow`), which admits symbols growing like `|ω|^{α}`
(the field symbol `e^{s} − 1` of `prop:nlkl` for `v₁ < 0`). The logarithmic rate becomes
`ϵ^L_n = C₂C₁ε_n^{β−α}(1 + log(1/ε_n))`, `ε_n = h_n^a`; it still satisfies `ϵ^L_n → 0`, `ϵ^L_n log(1/h_n) → 0`
provided `d < 2(β − α)`.

* `integrable_logWpow_mul`: `Φ^α_k f ∈ L¹` for `f ≤ C(1+|ω|)^{-2β}`, `d < 2(β − α)`.
* **`constr2_mixed_concrete_pow`**: `constr2_mixed_concrete` with `Φ^α_k` (no `∫W_kf₀ < ∞` hypothesis needed).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose
  MLEJets.QuClose MLEJets.QuCloseC
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Φ^α_k f ∈ L¹` for `0 ≤ f ≤ C(1+|ω|)^{-2β}`, `d < 2(β − α)`, `α ≥ 0`. -/
lemma integrable_logWpow_mul {α β Cf : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β - α)) {f : E → ℝ}
    (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfu : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) (k : E) :
    Integrable fun ω => logWpow α k ω * f ω := by
  have hint := (MLEJets.NlBeta.integrable_logPow_mul (d := d) 2 hβα).const_mul
    ((1 + Real.log (1 + ‖k‖)) ^ 2 * (Cf * (1 + (1 + ‖k‖) ^ (-(2 * α)))))
  refine hint.mono' (((measurable_logWpow α k).mul hfm).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have hW0 : 0 ≤ logW k ω := zero_le_one.trans (one_le_logW k ω)
  have hP0 : 0 ≤ logWpow α k ω := zero_le_one.trans (one_le_logWpow α k ω)
  have hω : 0 < 1 + ‖ω‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0 (hf0 ω)), logWpow_mul_eq]
  have h1 := MLEJets.NlBeta.logW_le k ω
  have hCf : 0 ≤ Cf := by
    have := (hf0 ω).trans (hfu ω)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  -- `f ≤ Cf(1+|ω|)^{-2(β−α)}` and `(1+|ω|)^{2α} f ≤ Cf(1+|ω|)^{-2(β−α)}`
  have hpow : (1 + ‖ω‖) ^ (-(2 * β)) ≤ (1 + ‖ω‖) ^ (-(2 * (β - α))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)
  have hf1 : f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * (β - α))) := (hfu ω).trans (by gcongr)
  have hf2 : (1 + ‖ω‖) ^ (2 * α) * f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * (β - α))) := by
    have e : (1 + ‖ω‖) ^ (-(2 * (β - α))) = (1 + ‖ω‖) ^ (2 * α) * (1 + ‖ω‖) ^ (-(2 * β)) := by
      rw [← Real.rpow_add hω]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_left (hfu ω) (Real.rpow_nonneg hω.le (2 * α))
    nlinarith
  set X := (1 + Real.log (1 + ‖k‖)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hk : 0 ≤ (1 + ‖k‖) ^ (-(2 * α)) := by positivity
  have hpw : 0 ≤ (1 + ‖ω‖) ^ (-(2 * (β - α))) := by positivity
  have hfp : 0 ≤ (1 + ‖ω‖) ^ (2 * α) * f ω := mul_nonneg (by positivity) (hf0 ω)
  calc logW k ω * f ω + (1 + ‖k‖) ^ (-(2 * α)) * (logW k ω * ((1 + ‖ω‖) ^ (2 * α) * f ω))
      ≤ X * (Cf * (1 + ‖ω‖) ^ (-(2 * (β - α)))) +
          (1 + ‖k‖) ^ (-(2 * α)) * (X * (Cf * (1 + ‖ω‖) ^ (-(2 * (β - α))))) := by
        have := hf0 ω
        gcongr
    _ = _ := by simp only [X]; ring

set_option maxHeartbeats 2000000 in
/-- **Construction 2 with noise and the mixed Rayleigh clause** on any annulus radius `K'_n ≤ h_n^{-(1-a)}`
(`a = closeExp d m`), `ε_N² = C h^d(1+K')^{2β}`. -/
theorem constr2_mixed_concrete_pow_K2r {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β) {α : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β - α))
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * β < 2 * (m : ℝ) + 2)
    {ι : Type} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d)
    (hx : True) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n) (ρ : ℕ → ℝ) (Kp : ℕ → ℝ)
    (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : (C.sub k e).Whitening) (ε' εU ϵL : ℕ → ℝ) (CN : ℝ),
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧ (∀ n, 0 ≤ ϵL n) ∧
      Tendsto ϵL atTop (𝓝 0) ∧ Tendsto (fun n => ϵL n * Real.log (1 / h n)) atTop (𝓝 0) ∧ 0 ≤ CN ∧
      ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → (Fin (k n) ⊕ Fin M') → ℂ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
      (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
      (∀ i (g₁ g₂ : E → ℝ) (Bw : ι → ℝ) (B : ℝ), Measurable g₁ → Measurable g₂ →
        (∀ ω, g₁ (-ω) = g₁ ω) → (∀ ω, g₂ (-ω) = g₂ ω) → (∀ b, 0 ≤ Bw b) →
        (∀ ω, |g₁ ω| ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b)) → 0 ≤ B →
        (∀ ω, |g₂ ω - g₂ (lat L i.1)| ≤ 2 * B * Real.sqrt (logWpow α (lat L i.1) ω)) →
        |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
            (fun p => g₁ p.1 + g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          (g₁ (lat L i.1) + g₂ (lat L i.1))| ≤
        ekC C.f0 χ (fun ω => g₁ ω + g₂ ω) (lat L i.1) +
          (ε' n * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) + ϵL n * B)) ∧
      ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → ℂ,
        (star (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i))).re ≤
          Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β)) ^ 2 * ∑ i, ‖c i‖ ^ 2 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hβm' : 2 * β < 2 * (m : ℝ) + 2 + d := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  have hfi : Integrable C.f0 := C.f0_int
  set CW := lprCW d m
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm'
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  -- the power and logarithmic `d_k` constants
  obtain ⟨Cp, hCp, Hp⟩ := tv_close_a_power_paper hf hfi hχ hne (Finset.univ : Finset ι) γ (fun b _ => hγ b)
  obtain ⟨C₁, C₂, hC₁, hC₂, Hl⟩ := lem_quclose_c_logpow_paper.{0} CW m hχ hne hf hfi (β₀ := β) (α := α) (cf := cf)
    (Cf := Cf) (M := 2 * β + 1 + d) hα hβα hβm hcf hCf.le (by linarith) (by linarith) hflo hfup
  have hWi : ∀ k : E, Integrable fun ω => logWpow α k ω * C.f0 ω := fun k =>
    integrable_logWpow_mul hα hβα C.f0_meas (fun ω => (C.f0_pos ω).le) hfup k
  set βl : ℝ := β - α with hβl
  have hβl0 : 0 < βl := by simp only [βl]; linarith
  obtain ⟨γG, hγG, HG⟩ := TaperGrid.norm_sum_nrmz_qVec_le hf hfi hχ hne hL
  set Cε := C' * (1 + 1 / cq) with hCε
  set a := closeExp d m with ha
  have hpos : (0 : ℝ) < (m : ℝ) + 1 + d := by positivity
  have ha0 : 0 < a := by simp only [a, closeExp]; positivity
  have ha1 : a < 1 := by
    have hmd' : (d : ℝ) ≤ m := by exact_mod_cast hmd
    simp only [a, closeExp]; rw [div_lt_one hpos]; linarith
  set K : ℕ → ℝ := fun n => h n ^ (-(1 - a)) with hK
  set lam : ℕ → ℝ := fun n => Real.log (1 / h n) with hlam
  set ε : ℕ → ℝ := fun n => Real.sqrt (closeEpsSq d Cε β (h n) (K n) (lam n) m) with hε
  have hhW : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  obtain ⟨hev1, hlim⟩ := close_eps_tendsto (C := Cε) hd hmd hβ0
  have hKe : ∀ n, K n = h n ^ (-1 + a) := fun n => by simp only [K]; congr 1; ring
  have hlimε : Tendsto ε atTop (𝓝 0) := by
    have := (hlim.comp hhW).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, ε, hKe, lam, a]
  -- the logarithmic scale `ε^L_n = h_n^a` and `ϵ^L_n`
  set εl : ℕ → ℝ := fun n => h n ^ a with hεl
  have hεl0 : ∀ n, 0 < εl n := fun n => Real.rpow_pos_of_pos (hh n) _
  have hεlT : Tendsto εl atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hεl0⟩
    have := (Real.continuousAt_rpow_const 0 a (Or.inr ha0.le)).tendsto.comp hh0
    simp only [Real.zero_rpow ha0.ne'] at this
    exact this
  set ϵ0 : ℝ → ℝ := fun x => C₁ * x ^ βl * (1 + Real.log (1 / x)) with hϵ0
  have hϵ0T : Tendsto ϵ0 (𝓝[>] 0) (𝓝 0) := by
    have hinv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    have hpos_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    have hla : Tendsto (fun x : ℝ => Real.log (1 / x) * x ^ βl) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop 1 hβl0).tendsto_div_nhds_zero
      have h2 := h1.comp hinv
      refine h2.congr' ?_
      filter_upwards [hpos_ev] with x hx
      simp only [Function.comp, Real.rpow_one, one_div, Real.inv_rpow hx.le, div_inv_eq_mul]
    have hxb : Tendsto (fun x : ℝ => x ^ βl) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 βl (Or.inr hβl0.le)).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simp only [Real.zero_rpow hβl0.ne'] at this
      exact this
    have := (hxb.add hla).const_mul C₁
    simp only [zero_add, mul_zero] at this
    refine this.congr fun x => ?_
    simp only [ϵ0]; ring
  set ϵL : ℕ → ℝ := fun n => C₂ * |ϵ0 (εl n)| with hϵL
  have hϵL0 : ∀ n, 0 ≤ ϵL n := fun n => mul_nonneg hC₂ (abs_nonneg _)
  have hϵLT : Tendsto ϵL atTop (𝓝 0) := by
    have := ((hϵ0T.comp hεlT).abs).const_mul C₂
    simpa using this
  have hϵLh : Tendsto (fun n => ϵL n * Real.log (1 / h n)) atTop (𝓝 0) := by
    have hs : 0 < a * βl := mul_pos ha0 hβl0
    have t1 := (tendsto_rpow_mul_log_pow hs 1).comp hhW
    have t2 := (tendsto_rpow_mul_log_pow hs 2).comp hhW
    have := ((t1.add (t2.const_mul a)).const_mul C₁).const_mul C₂
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hh0.eventually (ge_mem_nhds one_pos)] with n hn1
    have hhn := hh n
    have hl0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ hhn]; linarith)
    have e1 : (h n ^ a) ^ βl = h n ^ (a * βl) := by rw [← Real.rpow_mul hhn.le]
    have e2 : Real.log (1 / h n ^ a) = a * Real.log (1 / h n) := by
      rw [one_div, ← Real.inv_rpow hhn.le, Real.log_rpow (inv_pos.2 hhn), one_div]
    have hin : 0 ≤ ϵ0 (εl n) := by
      simp only [ϵ0, εl, e1, e2]; positivity
    simp only [Function.comp, ϵL, abs_of_nonneg hin]
    simp only [ϵ0, εl, e1, e2]
    ring
  -- the sub-designs
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hχ.compact.isCompact hK₂
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (uw : Fin k → E → ℝ), Function.Injective e ∧
      Function.Injective (fun i => C.x n (e i)) ∧
      (((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) →
        IsLPRWeights (fun i => C.x n (e i)) uw (tsupport χ) (h n) CW (lprKappa d m * h n ^ d) m) := by
    intro n
    by_cases hP : ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂)
    · obtain ⟨k, e, uw, he, hsep, hW⟩ := exists_isLPRWeights_sub m (C.x n) (hh n) (tsupport χ) K₂
        (isClosed_tsupport χ).measurableSet hP.1 hP.2
      exact ⟨k, e, uw, he, fun i j hij => by_contra fun hne => absurd (hsep i j hne)
        (by rw [show C.x n (e i) = C.x n (e j) from hij, dist_self]; exact not_le.2 (hh n)), fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e uw he hxe hW using hsel
  have hε0 : ∀ n, 0 ≤ ε n := fun n => Real.sqrt_nonneg _
  set CNq : ℝ := 1 ^ 2 * L ^ d / (9 / 16 * cq) with hCNq
  have hCNq0 : 0 ≤ CNq := by positivity
  have hCN : 0 ≤ lprKappa d m * CNq / cf := div_nonneg (mul_nonneg (lprKappa_nonneg d m) hCNq0) hcf.le
  set Wh' := (C.sub k e).sqrtWhitening (fun n => hxe n)
  refine ⟨k, e, he, Wh', fun n => Cp * ε n, fun n => 2 * (1 + Real.sqrt γG) * ε n, ϵL,
    lprKappa d m * CNq / cf, ?_, fun n => mul_nonneg (by positivity) (hε0 n), ?_, hϵL0, hϵLT, hϵLh, hCN, ?_⟩
  · simpa using hlimε.const_mul Cp
  · simpa using hlimε.const_mul (2 * (1 + Real.sqrt γG))
  have hP : ∀ᶠ n in atTop, ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
      ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) := by
    have h4 : Tendsto (fun n => 4 * markovConst d m * h n) atTop (𝓝 0) := by
      simpa using hh0.const_mul (4 * markovConst d m)
    filter_upwards [hfill, h4.eventually (ge_mem_nhds hδ)] with n hn1 hn2
    exact ⟨hn1, fun x hx => (Metric.closedBall_subset_closedBall hn2).trans (hball x hx)⟩
  have hεl2 : ∀ᶠ n in atTop, εl n ≤ 1 / 2 :=
    (tendsto_nhdsWithin_iff.1 hεlT).1.eventually (ge_mem_nhds (by norm_num))
  have hϵl4 : ∀ᶠ n in atTop, ϵ0 (εl n) ≤ 1 / 4 :=
    (hϵ0T.comp hεlT).eventually (ge_mem_nhds (by norm_num))
  have hh1 : ∀ᶠ n in atTop, h n ≤ 1 := hh0.eventually (ge_mem_nhds one_pos)
  filter_upwards [hP, hhW.eventually hev1, hlimε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hKp, hKp0, hεl2, hϵl4, hh1] with n hPn hn hε4 hKpn hKp0n hεln hϵln hh1n
  obtain ⟨hK1, hlam2, hlamKh⟩ := hn
  rw [← hKe n] at hK1 hlamKh
  have hK₁ : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hWn := hW n hPn
  obtain ⟨Ha, -, Hb⟩ := HC (fun i => C.x n (e n i)) (uw n) (tsupport χ) (h n) (lprKappa d m * h n ^ d)
    hWn hK₁ hK1 hlam2 hlamKh C.f0_meas hflo hfup
  -- comparison of the two `ε²`
  have hhn := hh n
  have hKn : 0 < K n := by simp only [K]; exact Real.rpow_pos_of_pos hhn _
  set X := (h n * K n) ^ (2 * m + 2) * lam n ^ (2 * (m : ℝ) + 2 + d) * K n ^ (2 * (d : ℝ)) +
    lam n ^ (-(2 * β)) with hX
  have hlam0 : 0 < lam n := by linarith
  have hX0 : 0 ≤ X := by positivity
  have hE1 : closeEpsSq d C' β (h n) (K n) (lam n) m = C' * X := rfl
  have hE2 : ε n ^ 2 = Cε * X := by
    simp only [ε]
    rw [Real.sq_sqrt (by unfold closeEpsSq; positivity)]
    rfl
  have hC'ε : C' * X ≤ ε n ^ 2 := by
    rw [hE2]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    have : 0 ≤ C' * (1 / cq) := by positivity
    simp only [Cε]; nlinarith
  have hSp : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ Kp n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  have hS : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ K n := fun i hi =>
    (hSp i hi).trans (by rw [hKe n]; convert hKpn using 2; ring)
  have hKp1 : 0 < 1 + Kp n := by linarith
  set S := annIdx d (2 * Real.pi / L) (ρ n) (Kp n)
  set x' := (C.sub k e).x n
  have hx' : x' = fun i => C.x n (e n i) := rfl
  -- closeness of the combinations and of each `p_k`
  have hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) *
      ‖lprM x' (uw n) (tvComb χ L S (tvCoef C.f0 χ L c)) ω - angFT (tvComb χ L S (tvCoef C.f0 χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε n ^ 2 * ∑ i ∈ S, ‖c i‖ ^ 2) := fun c => by
    refine (Hb _ hS c).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1]
    exact mul_le_mul_of_nonneg_right hC'ε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have H0 : ∀ i : ↥S, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) * ‖lprM x' (uw n) (modul (lat L i.1) (cplx χ)) ω -
      angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ε n * (eLpNorm (fun ω => angFT (cplx χ) (ω - lat L i.1)) 2
        (wμ volume C.f0)).toReal) ^ 2) := fun i => by
    have hk := hS i.1 i.2
    have H0 := Ha 0 le_rfl (by rw [mul_zero]; positivity) (lat L i.1) hk
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul, angFT_modul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf C.f0_int hχ, hE1]
    have hq := Hq (lat L i.1)
    have hfk : 0 ≤ C.f0 (lat L i.1) := (hf.pos _).le
    have hq0 : 0 ≤ qnorm C.f0 (angFT (cplx χ)) (lat L i.1) := le_trans (by positivity) hq
    rw [hE2]
    have h2 : C' * X * C.f0 (lat L i.1) ≤ Cε * X * (cq * C.f0 (lat L i.1)) := by
      have e : Cε * X * (cq * C.f0 (lat L i.1)) = C' * X * C.f0 (lat L i.1) * (cq + 1) := by
        simp only [Cε]; field_simp
      rw [e]
      have : 0 ≤ C' * X * C.f0 (lat L i.1) := by positivity
      nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_left hq ?_)
    simp only [Cε]; positivity
  have Hγ : ∀ i : ↥S, ∀ b ∈ (Finset.univ : Finset ι), ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ b)) * C.f0 ω) *
      ‖lprM x' (uw n) (modul (lat L i.1) (cplx χ)) ω - angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε n ^ 2 * (1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1)) := fun i b _ => by
    have hk := hS i.1 i.2
    have Hγ := Ha (γ b) (hγ b) (hγd b) (lat L i.1) hk
    simp only [angFT_modul] at Hγ
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1, mul_assoc (ε n ^ 2)]
    exact mul_le_mul_of_nonneg_right hC'ε (by have := (hf.pos (lat L i.1)).le; positivity)
  obtain ⟨hp0, hpu, hpc⟩ := pVec_close_coords hWn hf C.f0_int hχ hne hK₁ L S (hε0 n) hε4 hb hγG
    (fun c => HG S c)
  -- the log scale
  have hhεl : h n ≤ εl n := by
    have := Real.rpow_le_rpow_of_exponent_ge hhn hh1n ha1.le
    simpa [εl] using this
  have hkεl : ∀ i ∈ S, ‖lat L i‖ ≤ εl n / h n := fun i hi => by
    refine (hSp i hi).trans (hKpn.trans (le_of_eq ?_))
    simp only [εl]
    rw [show -(1 - a) = a - 1 by ring, Real.rpow_sub hhn, Real.rpow_one]
  -- the whitened test vectors
  set W := Wh'.W n
  have hWu : IsUnit W.det := Wh'.unit n
  have hWW : W⁻¹ * specCov volume x' C.f0 * W⁻¹ᵀ = 1 := Wh'.inv_eq n
  have hf0 : ∀ ω, 0 ≤ C.f0 ω := fun ω => (C.f0_pos ω).le
  set acoef : ↥S → Fin (k n) → ℂ := fun i => pCoef C.f0 χ x' (uw n) (lat L i.1)
  set φ : Fin (k n) → Lp ℂ 2 (wμ volume C.f0) := fun i => ∑ t, ((W⁻¹ i t : ℝ) : ℂ) • waveVec C.f0 (x' t)
  have hφ : Orthonormal ℂ φ := orthonormal_whiten_wave C.f0_meas hf0 hfi heven x' W⁻¹ hWW
  set u : ↥S → Fin (k n) → ℂ := fun i => (Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ acoef i
  have hsyn : ∀ i, ∑ j, u i j • φ j = ∑ t, acoef i t • waveVec C.f0 (x' t) := fun i =>
    synth_whiten (fun t => waveVec C.f0 (x' t)) W hWu (acoef i)
  obtain ⟨M', ut, hgram, hclose⟩ :=
    exists_model_coords hφ (fun i : ↥S => ModelClose.nrmz ℂ (qVec C.f0 χ (lat L i.1)))
  refine ⟨M', u, ut, fun i => ?_, fun i l => ?_, fun c => ?_, fun i g₁ g₂ Bw B hg₁ hg₂ he₁ he₂ hBw hg₁B hB hg₂B => ?_,
    fun c => ?_⟩
  · -- unit vectors
    have h1 : ⟪∑ j, u i j • φ j, ∑ j, u i j • φ j⟫_ℂ = star (u i) ⬝ᵥ u i := by
      rw [hφ.inner_sum (u i) (u i) Finset.univ]; simp [dotProduct]
    have hu1 : ‖∑ t, acoef i t • waveVec C.f0 (x' t)‖ = 1 := hpu i
    rw [← h1, hsyn, inner_self_eq_norm_sq_to_K, hu1]
    simp
  · rw [hgram]; exact inner_nrmz_qVec hf hfi hχ _ _
  · rw [hclose u c]
    simp_rw [hsyn]
    exact hpc c
  · -- the mixed Rayleigh clause
    have hgi : Integrable fun ω => (g₁ ω + g₂ ω) * C.f0 ω := by
      have hA : ∀ ω, |g₁ ω| ≤ ∑ b, Bw b := fun ω => (hg₁B ω).trans (Finset.sum_le_sum fun b _ => by
        have : (1 + ‖ω‖) ^ (-γ b) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ b])
        nlinarith [hBw b])
      have hk := lat L i.1
      refine ((hfi.const_mul (∑ b, Bw b + |g₂ (lat L i.1)|)).add ((hWi (lat L i.1)).const_mul (2 * B))).mono'
        ((hg₁.add hg₂).aestronglyMeasurable.mul C.f0_meas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => ?_)
      have h2 := abs_le_of_wEnv (logWpow α (lat L i.1)) (one_le_logWpow α (lat L i.1)) hB (lat L i.1) hg₂B ω
      have hf0' := hf0 ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0']
      simp only [Pi.add_apply]
      have := abs_add_le (g₁ ω) (g₂ ω)
      nlinarith [hA ω]
    have hray := rayleigh_whiten C.f0_meas hf0 heven x' W hWu (hg₁.add hg₂)
      (fun ω => by simp only [Pi.add_apply, he₁, he₂]) hgi (acoef i)
    have hval : (star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 x' W⁻¹)
        (fun p => g₁ p.1 + g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re =
        ∫ ω, (g₁ ω + g₂ ω) * C.f0 ω * ‖∑ t, acoef i t * Christoffel.wave (x' t) ω‖ ^ 2 := hray
    rw [hval]
    -- the two `dqTV` bounds
    have hA : ∀ ω, |g₁ ω| ≤ ∑ b, Bw b := fun ω => (hg₁B ω).trans (Finset.sum_le_sum fun b _ => by
        have : (1 + ‖ω‖) ^ (-γ b) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ b])
        nlinarith [hBw b])
    have hD₁ : dqTV C.f0 χ (lprM x' (uw n) (modul (lat L i.1) (cplx χ))) (lat L i.1) g₁ ≤
        Cp * ε n * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) :=
      Hp (lat L i.1) Bw (fun b _ => hBw b) (hε0 n) hε4 hg₁ (by simpa using hg₁B) _
        (memLp_p hfi χ x' (uw n) (lat L i.1)) (H0 i) (Hγ i)
    have hD₂ : dqTV C.f0 χ (lprM x' (uw n) (modul (lat L i.1) (cplx χ))) (lat L i.1) g₂ ≤
        C₂ * B * ϵ0 (εl n) :=
      Hl x' (uw n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hχ.compact.isCompact hK₁ hhn hhεl hεln
        hϵln (lat L i.1) (hkεl i.1 i.2) hB hg₂ hg₂B
    have hmix := quad_pCoef_mixed_w (logWpow α (lat L i.1)) (one_le_logWpow α (lat L i.1)) hf hfi hχ hne x' (uw n)
      (lat L i.1) hg₁ hg₂ hA hB hg₂B (hWi _) hD₁ hD₂
      (hp0 i)
    refine hmix.trans (add_le_add le_rfl (add_le_add le_rfl ?_))
    calc C₂ * B * ϵ0 (εl n) ≤ C₂ * B * |ϵ0 (εl n)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hC₂ hB)
      _ = ϵL n * B := by simp only [ϵL]; ring
  · -- the noise coordinates `W⁻ᵀu_k = a_k` (`lem:tv-noise`)
    have hu : ∀ i, ((W⁻¹)ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i = acoef i := fun i =>
      whiten_noise_coords W hWu (acoef i)
    simp_rw [hu]
    rw [re_star_dot_self]
    have hP₀ : 0 < 9 / 16 * cq * (cf * (1 + Kp n) ^ (-(2 * β))) := by positivity
    have hlow : ∀ i : ↥S, 9 / 16 * cq * (cf * (1 + Kp n) ^ (-(2 * β))) ≤ ‖pVec C.f0 χ x' (uw n) (lat L i.1)‖ ^ 2 :=
      fun i => by
        have h1 : 9 / 16 * qnorm C.f0 (angFT (cplx χ)) (lat L i.1) ≤ ‖pVec C.f0 χ x' (uw n) (lat L i.1)‖ ^ 2 :=
          pVec_norm_sq_ge hWn hf C.f0_int hχ hK₁ L S (hε0 n) hε4 hb i.1 i.2
        have h2 := Hq (lat L i.1)
        have h3 : cf * (1 + Kp n) ^ (-(2 * β)) ≤ C.f0 (lat L i.1) := by
          refine le_trans ?_ (hflo _)
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hcf.le
          linarith [hSp i.1 i.2]
        nlinarith
    have hN := pCoef_noise hWn a0 hL hχ.smooth.continuous hχ.compact h1 hsupp hK₁ C.f0 S hP₀ hlow c
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) (hN.trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)))
    · simp only [Finset.sum_apply, acoef]
      rfl
    have hX' : 0 ≤ lprKappa d m * CNq / cf * h n ^ d * (1 + Kp n) ^ (2 * β) := by positivity
    rw [Real.sq_sqrt hX', Real.rpow_neg hKp1.le, div_le_iff₀ (by rw [← Real.rpow_neg hKp1.le]; exact hP₀)]
    have h2 : (1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hKp1 _).ne'
    have e : lprKappa d m * CNq / cf * h n ^ d * (1 + Kp n) ^ (2 * β) *
        (9 / 16 * cq * (cf * ((1 + Kp n) ^ (2 * β))⁻¹)) =
        lprKappa d m * h n ^ d * 1 ^ 2 * L ^ d * ((1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹) := by
      simp only [CNq]; field_simp
    rw [e, h2, mul_one]

set_option linter.unusedVariables false in
/-- **Construction 2 with noise and the mixed Rayleigh clause** on any annulus radius `K'_n ≤ h_n^{-(1-a)}`
(`a = closeExp d m`), `ε_N² = C h^d(1+K')^{2β}`. -/
theorem constr2_mixed_concrete_pow {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β) {α : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β - α))
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * β < 2 * (m : ℝ) + 2)
    {ι : Type} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n) (ρ : ℕ → ℝ) (Kp : ℕ → ℝ)
    (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : (C.sub k e).Whitening) (ε' εU ϵL : ℕ → ℝ) (CN : ℝ),
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧ (∀ n, 0 ≤ ϵL n) ∧
      Tendsto ϵL atTop (𝓝 0) ∧ Tendsto (fun n => ϵL n * Real.log (1 / h n)) atTop (𝓝 0) ∧ 0 ≤ CN ∧
      ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → (Fin (k n) ⊕ Fin M') → ℂ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
      (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
      (∀ i (g₁ g₂ : E → ℝ) (Bw : ι → ℝ) (B : ℝ), Measurable g₁ → Measurable g₂ →
        (∀ ω, g₁ (-ω) = g₁ ω) → (∀ ω, g₂ (-ω) = g₂ ω) → (∀ b, 0 ≤ Bw b) →
        (∀ ω, |g₁ ω| ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b)) → 0 ≤ B →
        (∀ ω, |g₂ ω - g₂ (lat L i.1)| ≤ 2 * B * Real.sqrt (logWpow α (lat L i.1) ω)) →
        |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
            (fun p => g₁ p.1 + g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          (g₁ (lat L i.1) + g₂ (lat L i.1))| ≤
        ekC C.f0 χ (fun ω => g₁ ω + g₂ ω) (lat L i.1) +
          (ε' n * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) + ϵL n * B)) ∧
      ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → ℂ,
        (star (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i))).re ≤
          Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β)) ^ 2 * ∑ i, ‖c i‖ ^ 2 :=
  constr2_mixed_concrete_pow_K2r C hd hcf hCf hβ hα hβα hflo hfup heven hχ hne h1 a0 hL hsupp hK₂ m hmd hβm γ hγ hγd trivial h hh hh0 hfill ρ Kp hKp hKp0


end MLEJets.Part1Lower
