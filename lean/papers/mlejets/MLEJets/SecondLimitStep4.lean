import AsymptoticStats.LocalTailConvergence
import MLEJets.Partials19c

/-!
# Round 39f: Step 4 of `prop:secondlimit` (`B_h → B_D`), the interchange of limits

Paper: `supp/part2.tex`, proof of `prop:secondlimit`, Step 4. With `b_h(ω,η) = {s_h(ω) - s_h(η)}²|Π_h(ω,η)|²`,
`Q_ρ = {|ω|, |η| ≤ ρ}` and `T_h(ρ) = ∫_{|ω|>ρ}∫ b_h`, the paper argues: by symmetry `∬_{Q_ρᶜ} b_h ≤ 2T_h(ρ)`; on `Q_ρ`,
`b_h` is bounded and `b_h → b_D` pointwise, so `∬_{Q_ρ} b_h → ∬_{Q_ρ} b_D`; it remains to show
`lim_ρ limsup_h T_h(ρ) = 0`, and then `B_h → B_D < ∞` (Fatou).

* `P2_secondlimit_tail_sym`: the symmetry step `∬_{Q_ρᶜ} b ≤ 2∫_{|ω|>ρ}∫ b` for a symmetric nonnegative integrand.
* `P2_secondlimit_B`: `B_D` finite and `B_h → B_D`, from Step 1 pointwise limits, the bounds `|s_h| ≤ C_s`,
  `0 ≤ |Π_h|² ≤ C_k`, and the tail estimate `lim_ρ limsup_h T_h(ρ) = 0` (the content of Step 4 (i)-(ii), named input).
* `P2_prop_secondlimit_step4`: `prop:secondlimit` with the named input `limB` of `P2SecondLimitSteps` replaced by
  these (`P2SecondLimitStep4`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.SecondLimitStep4

open MeasureTheory Set Metric Filter Topology GaussianLean.Skeleton MLEJets.Partials19c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Symmetry step of Step 4: for `b ≥ 0` integrable with `b(η,ω) = b(ω,η)`,
`∫_{Q_ρᶜ} b ≤ 2∫_{|ω|>ρ} b`, `Q_ρ = B̄_ρ × B̄_ρ`. -/
theorem P2_secondlimit_tail_sym (b : E × E → ℝ) (hb : Integrable b (volume.prod volume))
    (hnn : ∀ z, 0 ≤ b z) (hsym : ∀ z, b z.swap = b z) (ρ : ℝ) :
    ∫ z in (closedBall (0 : E) ρ ×ˢ closedBall (0 : E) ρ)ᶜ, b z ∂(volume.prod volume) ≤
      2 * ∫ z in {z : E × E | ρ < ‖z.1‖}, b z ∂(volume.prod volume) := by
  set A : Set (E × E) := {z | ρ < ‖z.1‖}
  set B : Set (E × E) := {z | ρ < ‖z.2‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_norm.comp measurable_snd)
  have hBA : ∫ z in B, b z ∂(volume.prod volume) = ∫ z in A, b z ∂(volume.prod volume) := by
    have := (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure E))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding b A
    simpa [hsym, A, B, Set.preimage] using this
  have hsub : (closedBall (0 : E) ρ ×ˢ closedBall (0 : E) ρ)ᶜ = A ∪ B := by
    ext z; simp only [A, B, mem_compl_iff, mem_prod, mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
    constructor
    · intro h; by_contra h'; push Not at h'; exact h ⟨h'.1, h'.2⟩
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  rw [hsub]
  have hle : ∫ z in A ∪ B, b z ∂(volume.prod volume) ≤
      ∫ z in A, b z ∂(volume.prod volume) + ∫ z in B, b z ∂(volume.prod volume) := by
    rw [← integral_indicator (hA.union hB), ← integral_indicator hA, ← integral_indicator hB,
      ← integral_add (hb.indicator hA) (hb.indicator hB)]
    refine integral_mono (hb.indicator (hA.union hB)) ((hb.indicator hA).add (hb.indicator hB)) fun z => ?_
    simp only [indicator]
    by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ B <;> simp [h1, h2, hnn z]
  linarith

/-- **Step 4 inputs of `prop:secondlimit`.** `k = |Π_h|²`, `kD = |Π_D|²`. Step 1: `Π_h → Π_D` pointwise (hence
`k_h → k_D`); bounds `|s_h| ≤ C_s` and `0 ≤ k_h ≤ C_k` (`C_k = C₀²`); measurability and integrability of `b_h`; and
the tail estimate of Step 4 (i)-(ii): `lim_ρ limsup_h T_h(ρ) = 0`, `T_h(ρ) = ∫_{|ω|>ρ}∫ b_h`. -/
structure P2SecondLimitStep4 {ι : Type*} (s : ι → E → ℝ) (k : ι → E × E → ℝ) (l : Filter ι) (sD : E → ℝ)
    (kD : E × E → ℝ) (Cs Ck : ℝ) : Prop where
  k_nn : ∀ h z, 0 ≤ k h z
  s_bdd : ∀ h ω, |s h ω| ≤ Cs
  k_bdd : ∀ h z, k h z ≤ Ck
  k_meas : ∀ h, Measurable (k h)
  lim_k : ∀ z, Tendsto (fun h => k h z) l (𝓝 (kD z))
  intB : ∀ h, Integrable (fun z : E × E => (s h z.1 - s h z.2) ^ 2 * k h z) (volume.prod volume)
  tail : ∀ ε > 0, ∃ ρ : ℝ, ∀ ρ' ≥ ρ, ∀ᶠ h in l,
    ∫ z in {z : E × E | ρ' < ‖z.1‖}, (s h z.1 - s h z.2) ^ 2 * k h z ∂(volume.prod volume) ≤ ε

/-- **Step 4 of `prop:secondlimit`**: `B_D = ½∬{s(ω) - s(η)}²|Π_D|²` is finite and `B_h → B_D`, from the symmetry of
`k_h`, Step 1 pointwise limits, the bounds, and `lim_ρ limsup_h T_h(ρ) = 0`. -/
theorem P2_secondlimit_B {ι : Type*} {s : ι → E → ℝ} {k : ι → E × E → ℝ} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {sD : E → ℝ} {kD : E × E → ℝ} {Cs Ck : ℝ}
    (H : P2SecondLimitStep4 s k l sD kD Cs Ck) (sym : ∀ h ω η, k h (ω, η) = k h (η, ω))
    (s_meas : ∀ h, Measurable (s h)) (lim_s : ∀ ω, Tendsto (fun h => s h ω) l (𝓝 (sD ω))) :
    Integrable (fun z : E × E => (sD z.1 - sD z.2) ^ 2 * kD z) (volume.prod volume) ∧
      Tendsto (fun h => P2slB (s h) (k h)) l (𝓝 (P2slB sD kD)) := by
  set b : ι → E × E → ℝ := fun h z => (s h z.1 - s h z.2) ^ 2 * k h z
  set Q : ℕ → Set (E × E) := fun n => closedBall (0 : E) n ×ˢ closedBall (0 : E) n
  have hnn : ∀ h z, 0 ≤ b h z := fun h z => mul_nonneg (sq_nonneg _) (H.k_nn h z)
  have hbdd : ∀ h z, b h z ≤ (2 * Cs) ^ 2 * Ck := by
    intro h z
    have h1 : |s h z.1 - s h z.2| ≤ 2 * Cs := by
      have := abs_sub (s h z.1) (s h z.2); linarith [H.s_bdd h z.1, H.s_bdd h z.2]
    have h2 : (s h z.1 - s h z.2) ^ 2 ≤ (2 * Cs) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hCk : 0 ≤ Ck := (H.k_nn h z).trans (H.k_bdd h z)
    calc b h z ≤ (2 * Cs) ^ 2 * k h z := mul_le_mul_of_nonneg_right h2 (H.k_nn h z)
      _ ≤ (2 * Cs) ^ 2 * Ck := mul_le_mul_of_nonneg_left (H.k_bdd h z) (sq_nonneg _)
  have hmeas : ∀ h, AEStronglyMeasurable (b h) (volume.prod volume) := fun h =>
    ((((s_meas h).comp measurable_fst).sub ((s_meas h).comp measurable_snd)).pow_const 2 |>.mul
      (H.k_meas h)).aestronglyMeasurable
  have hlim : ∀ z, Tendsto (fun h => b h z) l (𝓝 ((sD z.1 - sD z.2) ^ 2 * kD z)) := fun z =>
    (((lim_s z.1).sub (lim_s z.2)).pow 2).mul (H.lim_k z)
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => measurableSet_closedBall.prod measurableSet_closedBall
  have hQmono : Monotone Q := fun m n hmn =>
    prod_mono (closedBall_subset_closedBall (by exact_mod_cast hmn))
      (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hQfin : ∀ n, (volume.prod volume) (Q n) < ⊤ := by
    intro n; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hQU : (⋃ n, Q n) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
    exact ⟨n, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hn),
      mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hn)⟩
  have hsymb : ∀ h z, b h z.swap = b h z := by
    intro h z; simp only [b, Prod.fst_swap, Prod.snd_swap]
    rw [show k h z.swap = k h z from (sym h z.2 z.1).trans (by rfl)]; ring
  have htail : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ᶠ h in l, ∫ x in (Q n)ᶜ, b h x ∂(volume.prod volume) ≤ ε := by
    intro ε hε
    obtain ⟨ρ, hρ⟩ := H.tail (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge ρ
    refine ⟨N, fun n hn => ?_⟩
    filter_upwards [hρ n (hN.trans (by exact_mod_cast hn))] with h hh
    have := P2_secondlimit_tail_sym (b h) (H.intB h) (hnn h) (hsymb h) n
    linarith
  obtain ⟨hint, hconv⟩ := AsymptoticStats.LocalTail.tendsto_integral_of_local_tail hQm hQmono hQfin hQU hmeas
    H.intB hnn hbdd hlim htail
  exact ⟨hint, hconv.const_mul (1 / 2)⟩

/-- **Inputs of `prop:secondlimit` with Step 4 decomposed**: those of `P2SecondLimitSteps` except `limB`, which is
replaced by the Step 4 inputs `P2SecondLimitStep4` (with `k_D = |Π_D|²`). -/
structure P2SecondLimitStepsB {ι : Type*} (I J : ι → ℝ) (c : ℝ) (s pd : ι → E → ℝ) (k : ι → E × E → ℝ)
    (l : Filter ι) (sD pdD : E → ℝ) (kD : E × E → ℝ) (C ρ₀ Cdom Cs Ck : ℝ) : Prop where
  sym : ∀ h ω η, k h (ω, η) = k h (η, ω)
  marg : ∀ h ω, ∫ η, k h (ω, η) = pd h ω
  int1 : ∀ h, Integrable (fun z : E × E => s h z.1 ^ 2 * k h z) (volume.prod volume)
  int2 : ∀ h, Integrable (fun z : E × E => s h z.1 * s h z.2 * k h z) (volume.prod volume)
  ints : ∀ h, Integrable (fun ω => s h ω ^ 2)
  intpd : ∀ h, Integrable (fun ω => s h ω ^ 2 * pd h ω)
  trace : ∀ h, 2 * I h = ∫ z, s h z.1 * s h z.2 * k h z ∂(volume.prod volume)
  whittle : ∀ h, 2 * J h = c * ∫ ω, s h ω ^ 2
  s_meas : ∀ h, Measurable (s h)
  pd_meas : ∀ h, Measurable (pd h)
  lim_s : ∀ ω, Tendsto (fun h => s h ω) l (𝓝 (sD ω))
  lim_pd : ∀ ω, Tendsto (fun h => pd h ω) l (𝓝 (pdD ω))
  two_sided : ∀ᶠ h in l, ∀ ω : E, ρ₀ ≤ ‖ω‖ → |pd h ω - c| ≤ C * ‖ω‖ ^ (-(1 / 4 : ℝ))
  dom : ∀ᶠ h in l, ∀ ω : E, |s h ω ^ 2 * (pd h ω - c)| ≤ Cdom * (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4))
  step4 : P2SecondLimitStep4 s k l sD kD Cs Ck

/-- **`prop:secondlimit`** with Steps 0, 3 and the interchange of limits of Step 4 proved: `I_{h,JJ} - J_{h,JJ} → L_D =
½(A_D - B_D)` with `B_D = ½∬{s(ω) - s(η)}²|Π_D(ω,η)|²`, both integrals finite, and `|Π_D(ω,ω) - c_D| ≤ C|ω|^{-1/4}`. -/
theorem P2_prop_secondlimit_step4 {ι : Type*} {I J : ι → ℝ} {c : ℝ} {s pd : ι → E → ℝ} {k : ι → E × E → ℝ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {sD pdD : E → ℝ} {kD : E × E → ℝ} {C ρ₀ Cdom Cs Ck : ℝ}
    (H : P2SecondLimitStepsB I J c s pd k l sD pdD kD C ρ₀ Cdom Cs Ck) :
    Tendsto (fun h => I h - J h) l (𝓝 ((1 / 2) * (P2slA c sD pdD - P2slB sD kD))) ∧
      Integrable (fun ω => sD ω ^ 2 * (pdD ω - c)) ∧
      Integrable (fun z : E × E => (sD z.1 - sD z.2) ^ 2 * kD z) (volume.prod volume) ∧
      ∀ ω : E, ρ₀ ≤ ‖ω‖ → |pdD ω - c| ≤ C * ‖ω‖ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hBint, hB⟩ := P2_secondlimit_B H.step4 H.sym H.s_meas H.lim_s
  obtain ⟨h1, h2, h3⟩ := P2_prop_secondlimit_steps (BD := P2slB sD kD)
    ⟨H.sym, H.marg, H.int1, H.int2, H.ints, H.intpd, H.trace, H.whittle, H.s_meas, H.pd_meas, H.lim_s, H.lim_pd,
      H.two_sided, H.dom, hB⟩
  exact ⟨h1, h2, hBint, h3⟩

end MLEJets.SecondLimitStep4
