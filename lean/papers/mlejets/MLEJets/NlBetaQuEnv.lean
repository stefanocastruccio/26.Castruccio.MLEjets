import MLEJets.NlBetaMaternEnv
import MLEJets.NlPbConcrete
import MLEJets.NlBetaLowerAsymp

/-!
# Envelope systems for the centred smoothness score (logarithmic) plus power envelopes

Paper: `supp/part1.tex` l.620-623 (proof of `prop:quorders`, *Lower bound*): "By Assumption `ass:nlbeta`(i) with
Assumption F(i),(iii), `|s_a| ≤ Cw_{γ_a}`, `|∇s_a| ≤ Cw_{γ_a}w₁`, `|s_β^{(K)} − 2log{K/(1+|ω|)}| ≤ C` and
`|∇s_β^{(K)}| ≤ Cw₁`; so `s_v = v'_τ + g'`, where `g'` has the sum of power envelope systems with constants `C|v_a|`
and the logarithmic one with `B = C|v_β|` (Section `sec:tv-taper`)."

General (any symbol, no model):
* `lamE_comp`: `Λ_K(ω) ≤ 2Λ_K(k)` and `Λ_K(k) ≤ 2Λ_K(ω)` for `|ω − k| ≤ |k|/2` (`Λ_K = lamE K⁻¹`).
* `inv_one_add_comp`: the same for `(1+|ω|)⁻¹`.
* **`logGrad_envSys`**: a differentiable `g` with `|g| ≤ C_mΛ_K`, the logarithmic oscillation
  `|g(ω) − g(k)| ≤ C_d(1 + |log{(1+|ω|)/(1+|k|)}|)` and `|∇g| ≤ C_g(1+|ω|)⁻¹` has, for every `v`, the logarithmic
  envelope system `m = A|v|Λ_K`, `o = A|v|(1+|ω|)⁻¹` (constant `2`), `A` depending only on `C_m, C_d, C_g`.
* `EnvSys.mono`: an envelope system for `C_*` is one for every `C'_* ≥ C_*`; **`EnvSys.add`**: envelope systems add.
* `logOsc_of_centred`: `|g + 2log(1+|·|)| ≤ C` gives the logarithmic oscillation with `C_d = 2 + 2C`, and
  `|g + 2log K| ≤ (2 + C)Λ_K` (the centred score `s_β^{(K)} = s_β + 2log K`, `ass:nlbeta`(i) with Assumption F(i)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_comp_half {ω k : E} (h : ‖ω - k‖ ≤ ‖k‖ / 2) : ‖k‖ / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ 3 / 2 * ‖k‖ := by
  have h1 := norm_le_insert' ω k
  have h2 := norm_le_insert' k ω
  rw [norm_sub_rev] at h2
  constructor <;> linarith

lemma abs_log_ratio_le_log2 {ω k : E} (h : ‖ω - k‖ ≤ ‖k‖ / 2) :
    |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log 2 := by
  obtain ⟨c1, c2⟩ := norm_comp_half h
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  rw [abs_le, Real.log_div hω.ne' hk.ne']
  have u1 : 1 + ‖ω‖ ≤ 2 * (1 + ‖k‖) := by linarith
  have u2 : 1 + ‖k‖ ≤ 2 * (1 + ‖ω‖) := by linarith
  have l1 := Real.log_le_log hω u1
  have l2 := Real.log_le_log hk u2
  rw [Real.log_mul (by norm_num) hk.ne'] at l1
  rw [Real.log_mul (by norm_num) hω.ne'] at l2
  constructor <;> linarith

lemma lamE_le_two_of {K : ℝ} (hK : 0 < K) {ω k : E} (hq : |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log 2) :
    lamE K⁻¹ ω ≤ 2 * lamE K⁻¹ k := by
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hk1 := one_le_lamE K⁻¹ k
  unfold lamE at hk1 ⊢
  have e : Real.log (K⁻¹ * (1 + ‖ω‖)) = Real.log (K⁻¹ * (1 + ‖k‖)) + Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
    rw [Real.log_mul (inv_pos.2 hK).ne' (by positivity), Real.log_mul (inv_pos.2 hK).ne' (by positivity),
      Real.log_div (by positivity) (by positivity)]; ring
  rw [e]
  have := abs_add_le (Real.log (K⁻¹ * (1 + ‖k‖))) (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))
  linarith

/-- `Λ_K` is comparable on `|ω − k| ≤ |k|/2`. -/
lemma lamE_comp {K : ℝ} (hK : 0 < K) {ω k : E} (h : ‖ω - k‖ ≤ ‖k‖ / 2) :
    lamE K⁻¹ ω ≤ 2 * lamE K⁻¹ k ∧ lamE K⁻¹ k ≤ 2 * lamE K⁻¹ ω := by
  refine ⟨lamE_le_two_of hK (abs_log_ratio_le_log2 h), lamE_le_two_of hK ?_⟩
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  have := abs_log_ratio_le_log2 h
  rwa [Real.log_div hk.ne' hω.ne', ← abs_neg, neg_sub, ← Real.log_div hω.ne' hk.ne']

/-- `(1+|·|)⁻¹` is comparable on `|ω − k| ≤ |k|/2`. -/
lemma inv_one_add_comp {ω k : E} (h : ‖ω - k‖ ≤ ‖k‖ / 2) :
    (1 + ‖k‖)⁻¹ ≤ 2 * (1 + ‖ω‖)⁻¹ ∧ (1 + ‖ω‖)⁻¹ ≤ 2 * (1 + ‖k‖)⁻¹ := by
  obtain ⟨c1, c2⟩ := norm_comp_half h
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hω, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hk]; linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hk, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hω]; linarith

lemma comp_two_of {a x y : ℝ} (ha : 0 ≤ a) (h1 : x ≤ 2 * y) (h2 : y ≤ 2 * x) :
    (2 : ℝ)⁻¹ * (a * y) ≤ a * x ∧ a * x ≤ 2 * (a * y) := by
  constructor
  · have := mul_le_mul_of_nonneg_left h2 ha; nlinarith
  · have := mul_le_mul_of_nonneg_left h1 ha; nlinarith

/-- **The logarithmic envelope system of `vg`** (see the module docstring). -/
theorem logGrad_envSys (hd : 1 ≤ d) {K : ℝ} (hK : 0 < K) {g : E → ℝ} (hdiff : Differentiable ℝ g)
    {Cm Cd Cg : ℝ} (hm : ∀ ω, |g ω| ≤ Cm * lamE K⁻¹ ω)
    (hosc : ∀ ω k : E, |g ω - g k| ≤ Cd * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|))
    (hgr : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹) (v : ℝ) (S : Set E) :
    EnvSys S (fun ω => v * g ω) (fun ω => max (max Cm (3 * Cd)) (max (2 * Cg) 0) * |v| * lamE K⁻¹ ω)
      (fun ω => max (max Cm (3 * Cd)) (max (2 * Cg) 0) * |v| * (1 + ‖ω‖)⁻¹) 2 := by
  set A := max (max Cm (3 * Cd)) (max (2 * Cg) 0) with hA
  have hA0 : 0 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hAm : Cm ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hAd : 3 * Cd ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hAg : 2 * Cg ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAv : 0 ≤ A * |v| := mul_nonneg hA0 (abs_nonneg v)
  have hCd0 : 0 ≤ Cd := by
    have := (abs_nonneg _).trans (hosc 0 0)
    have h1 : (0 : ℝ) < 1 + |Real.log ((1 + ‖(0 : E)‖) / (1 + ‖(0 : E)‖))| := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ⟨fun ω => mul_nonneg hAv (zero_le_one.trans (one_le_lamE _ _)), fun ω => by positivity,
    fun ω k h => ?_, fun ω k h => ?_, fun ω hω => ?_, fun k _ ω => ?_, fun k _ ω h => ?_⟩
  · obtain ⟨c1, c2⟩ := lamE_comp hK h
    exact comp_two_of hAv c1 c2
  · obtain ⟨c1, c2⟩ := inv_one_add_comp h
    exact comp_two_of hAv c2 c1
  · -- (S1a)
    rw [abs_mul]
    have hl := one_le_lamE K⁻¹ ω
    calc |v| * |g ω| ≤ |v| * (Cm * lamE K⁻¹ ω) := mul_le_mul_of_nonneg_left (hm ω) (abs_nonneg _)
      _ ≤ |v| * (A * lamE K⁻¹ ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAm (by linarith)) (abs_nonneg _)
      _ = _ := by ring
  · -- (S1b)
    have h4 := log_one_add_le_two_rpow (d := d) hd (norm_nonneg (ω - k))
    have hr := abs_log_ratio_le_log (ω := ω) (k := k)
    have hk1 := one_le_lamE K⁻¹ k
    have hp1 : 1 ≤ (1 + ‖ω - k‖) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [norm_nonneg (ω - k)]) (by positivity)
    have hfr : ((finrank ℝ E : ℕ) : ℝ) / 2 = (d : ℝ) / 2 := by rw [finrank_euclideanSpace_fin]
    rw [hfr, ← mul_sub, abs_mul]
    set P := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have h1 : |g ω - g k| ≤ 3 * Cd * P := by
      refine (hosc ω k).trans ?_
      nlinarith
    have h2 : 3 * Cd * P ≤ A * P * lamE K⁻¹ k := by
      have : 3 * Cd * P ≤ A * P := mul_le_mul_of_nonneg_right hAd (by linarith)
      nlinarith [mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ P)]
    calc |v| * |g ω - g k| ≤ |v| * (A * P * lamE K⁻¹ k) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      _ = P * (A * |v| * lamE K⁻¹ k) := by ring
  · -- (S2), mean value theorem on `B(k, |k|/2)`
    have hk : 0 < 1 + ‖k‖ := by positivity
    have hconv : Convex ℝ (Metric.closedBall k (‖k‖ / 2)) := convex_closedBall _ _
    have hbd : ∀ ξ ∈ Metric.closedBall k (‖k‖ / 2), ‖fderiv ℝ g ξ‖ ≤ 2 * Cg * (1 + ‖k‖)⁻¹ := by
      intro ξ hξ
      rw [Metric.mem_closedBall, dist_eq_norm] at hξ
      have hc := (inv_one_add_comp hξ).2
      have hCg0 : 0 ≤ Cg := by
        have := (norm_nonneg _).trans (hgr ξ)
        exact nonneg_of_mul_nonneg_left this (by positivity)
      calc ‖fderiv ℝ g ξ‖ ≤ Cg * (1 + ‖ξ‖)⁻¹ := hgr ξ
        _ ≤ Cg * (2 * (1 + ‖k‖)⁻¹) := mul_le_mul_of_nonneg_left hc hCg0
        _ = _ := by ring
    have hkk : k ∈ Metric.closedBall k (‖k‖ / 2) := Metric.mem_closedBall_self (by positivity)
    have hωk : ω ∈ Metric.closedBall k (‖k‖ / 2) := by rw [Metric.mem_closedBall, dist_eq_norm]; exact h
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun ξ _ => hdiff ξ) hbd hkk hωk
    rw [Real.norm_eq_abs] at this
    rw [← mul_sub, abs_mul]
    have hi : 0 ≤ (1 + ‖k‖)⁻¹ := by positivity
    calc |v| * |g ω - g k| ≤ |v| * (2 * Cg * (1 + ‖k‖)⁻¹ * ‖ω - k‖) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ |v| * (A * (1 + ‖k‖)⁻¹ * ‖ω - k‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAg hi) (norm_nonneg _)
      _ = _ := by ring

/-- An envelope system for `C_*` is one for every larger constant. -/
theorem EnvSys.mono {S : Set E} {g' m o : E → ℝ} {Cs Cs' : ℝ} (h : EnvSys S g' m o Cs) (hCs : 0 < Cs)
    (hle : Cs ≤ Cs') : EnvSys S g' m o Cs' := by
  have hi : Cs'⁻¹ ≤ Cs⁻¹ := inv_anti₀ hCs hle
  refine ⟨h.m_nonneg, h.o_nonneg, fun ω k hk => ?_, fun ω k hk => ?_, h.s1a, h.s1b, h.s2⟩
  · obtain ⟨a, b⟩ := h.m_comp ω k hk
    have := h.m_nonneg k; have := h.m_nonneg ω
    exact ⟨(mul_le_mul_of_nonneg_right hi (h.m_nonneg k)).trans a,
      b.trans (mul_le_mul_of_nonneg_right hle (h.m_nonneg k))⟩
  · obtain ⟨a, b⟩ := h.o_comp ω k hk
    exact ⟨(mul_le_mul_of_nonneg_right hi (h.o_nonneg k)).trans a,
      b.trans (mul_le_mul_of_nonneg_right hle (h.o_nonneg k))⟩

/-- An envelope system for `C_*` is one for every `C'_* ≥ max(C_*, 1)` (no sign condition on `C_*`: for
`C_* < 1` the comparability at `ω = k` forces `m = o = 0`). -/
theorem EnvSys.mono' {S : Set E} {g' m o : E → ℝ} {Cs Cs' : ℝ} (h : EnvSys S g' m o Cs) (h1 : 1 ≤ Cs')
    (hle : Cs ≤ Cs') : EnvSys S g' m o Cs' := by
  rcases lt_or_ge Cs 1 with hlt | hge
  · have hm0 : ∀ k, m k = 0 := fun k => by
      have := (h.m_comp k k (by simp; positivity)).2
      have := h.m_nonneg k
      nlinarith
    have ho0 : ∀ k, o k = 0 := fun k => by
      have := (h.o_comp k k (by simp; positivity)).2
      have := h.o_nonneg k
      nlinarith
    refine ⟨h.m_nonneg, h.o_nonneg, fun ω k _ => ?_, fun ω k _ => ?_, h.s1a, h.s1b, h.s2⟩
    · simp [hm0]
    · simp [ho0]
  · exact EnvSys.mono h (by linarith) hle

/-- **Envelope systems add.** -/
theorem EnvSys.add {S : Set E} {g₁ m₁ o₁ g₂ m₂ o₂ : E → ℝ} {Cs : ℝ} (h₁ : EnvSys S g₁ m₁ o₁ Cs)
    (h₂ : EnvSys S g₂ m₂ o₂ Cs) :
    EnvSys S (fun ω => g₁ ω + g₂ ω) (fun ω => m₁ ω + m₂ ω) (fun ω => o₁ ω + o₂ ω) Cs := by
  refine ⟨fun ω => add_nonneg (h₁.m_nonneg ω) (h₂.m_nonneg ω),
    fun ω => add_nonneg (h₁.o_nonneg ω) (h₂.o_nonneg ω), fun ω k hk => ?_, fun ω k hk => ?_, fun ω hω => ?_,
    fun k hk ω => ?_, fun k hk ω h => ?_⟩
  · obtain ⟨a, b⟩ := h₁.m_comp ω k hk
    obtain ⟨c, e⟩ := h₂.m_comp ω k hk
    constructor <;> nlinarith
  · obtain ⟨a, b⟩ := h₁.o_comp ω k hk
    obtain ⟨c, e⟩ := h₂.o_comp ω k hk
    constructor <;> nlinarith
  · exact (abs_add_le _ _).trans (add_le_add (h₁.s1a ω hω) (h₂.s1a ω hω))
  · have e : g₁ ω + g₂ ω - (g₁ k + g₂ k) = (g₁ ω - g₁ k) + (g₂ ω - g₂ k) := by ring
    rw [e, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h₁.s1b k hk ω) (h₂.s1b k hk ω))
  · have e : g₁ ω + g₂ ω - (g₁ k + g₂ k) = (g₁ ω - g₁ k) + (g₂ ω - g₂ k) := by ring
    rw [e, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h₁.s2 k hk ω h) (h₂.s2 k hk ω h))

/-- **The centred smoothness score**: `|g + 2log(1+|·|)| ≤ C` gives `|g(ω) − g(k)| ≤ (2 + 2C)(1 + |log ratio|)`
and `|g + 2log K| ≤ (2 + C)Λ_K`. -/
theorem logOsc_of_centred {g : E → ℝ} {C : ℝ} (hg : ∀ ω, |g ω + 2 * Real.log (1 + ‖ω‖)| ≤ C) {K : ℝ}
    (hK : 0 < K) :
    (∀ ω k : E, |g ω - g k| ≤ (2 + 2 * C) * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|)) ∧
    ∀ ω : E, |g ω + 2 * Real.log K| ≤ (2 + C) * lamE K⁻¹ ω := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hg 0)
  constructor
  · intro ω k
    have hω : 0 < 1 + ‖ω‖ := by positivity
    have hk : 0 < 1 + ‖k‖ := by positivity
    have e : g ω - g k = (g ω + 2 * Real.log (1 + ‖ω‖)) - (g k + 2 * Real.log (1 + ‖k‖)) -
        2 * Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
      rw [Real.log_div hω.ne' hk.ne']; ring
    rw [e]
    have h1 := hg ω
    have h2 := hg k
    have h3 := abs_nonneg (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))
    calc _ ≤ |g ω + 2 * Real.log (1 + ‖ω‖)| + |g k + 2 * Real.log (1 + ‖k‖)| +
          |2 * Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          exact abs_sub _ _
      _ ≤ C + C + 2 * |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
          rw [abs_mul, abs_two]; linarith
      _ ≤ _ := by nlinarith
  · intro ω
    have hω : 0 < 1 + ‖ω‖ := by positivity
    have e : g ω + 2 * Real.log K = (g ω + 2 * Real.log (1 + ‖ω‖)) - 2 * Real.log (K⁻¹ * (1 + ‖ω‖)) := by
      rw [Real.log_mul (inv_pos.2 hK).ne' hω.ne', Real.log_inv]; ring
    rw [e]
    have hl := one_le_lamE K⁻¹ ω
    have hlam : |Real.log (K⁻¹ * (1 + ‖ω‖))| ≤ lamE K⁻¹ ω := by unfold lamE; linarith
    calc _ ≤ |g ω + 2 * Real.log (1 + ‖ω‖)| + |2 * Real.log (K⁻¹ * (1 + ‖ω‖))| := abs_sub _ _
      _ ≤ C + 2 * lamE K⁻¹ ω := by rw [abs_mul, abs_two]; linarith [hg ω]
      _ ≤ _ := by nlinarith

end MLEJets.NlBeta
