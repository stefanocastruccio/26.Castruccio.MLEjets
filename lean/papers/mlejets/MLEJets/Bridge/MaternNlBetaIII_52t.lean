import MLEJets.Bridge.MaternNlBetaII_52t

/-!
# `ass:nlbeta`(iii) for the Matérn `(τ, a, β)` family

Paper: `supp/part2.tex` l.551 (`ass:nlbeta`(iii), separation on bands) and l.556–557 (Matérn:
"`log(f_ϑ/f_{ϑ₀}) = (τ−τ₀) − 2(β−β₀)log|ω| + O(|ω|⁻²)` varies on the band by `2|β−β₀|log 2` along each ray, giving
(iii)").

* **`matern_sep_52t`**: for every `d ≥ 1` and every parameter set with `a ∈ [0, a_u]` and `|β| ≤ B`: there is `c > 0`
  such that for all large `K`, every `ϑ` in the set with `|β−β₀| ≥ 1/log K` and every `a ∈ ℝ`,
  `c·min{(β−β₀)², 1} ≤ K^{-d}∫_{K/2≤|ω|≤K} min{(log(f_ϑ/f_{ϑ₀}) − a)², 1}` (the `sep` field of `NlBetaAss_52m`; the
  nuisance is trivial for this family). It holds in every dimension; `d ≥ 4` is not needed.

Proof: on the band, `ℓ = (τ−τ₀) − 2(β−β₀)log|ω| + r`, `|r| ≤ 4a_u(B+β₀)/K²`. Between the sub-bands
`S₁ = {K/2 ≤ |ω| ≤ 3K/5}` and `S₂ = {9K/10 ≤ |ω| ≤ K}` the values of `ℓ` differ by at least
`2|β−β₀|log(3/2) − 8a_u(B+β₀)/K² ≥ |β−β₀|/3`; so for every `a` one of the sub-bands has `|ℓ − a| ≥ |β−β₀|/6`
throughout, and both have volume `≥ c K^d`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ℓ = (τ−τ₀) − 2(β−β₀)log|ω| + r` with `|r| ≤ 4a_u(B+β₀)/K²` on `|ω| ≥ K/2`. -/
lemma ell_log_expand {θ θ0 : Fin 3 → ℝ} {au B K : ℝ} (ha : 0 ≤ θ 1) (ha0 : 0 ≤ θ0 1) (hau : θ 1 ≤ au)
    (ha0u : θ0 1 ≤ au) (hB : |θ 2| ≤ B) (hβ0 : 0 < θ0 2) (hK : 0 < K) {ω : E} (hω : K / 2 ≤ ‖ω‖) :
    |mEll θ ω - mEll θ0 ω - ((θ 0 - θ0 0) - 2 * (θ 2 - θ0 2) * Real.log ‖ω‖)| ≤ 4 * au * (B + θ0 2) / K ^ 2 := by
  set ρ := ‖ω‖
  have hρ : 0 < ρ := by linarith
  have hρ2 : K ^ 2 / 4 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (by linarith) hω 2; nlinarith
  have hexp : ∀ x : ℝ, 0 ≤ x → x ≤ au →
      Real.log (x + ρ ^ 2) = 2 * Real.log ρ + Real.log (1 + x / ρ ^ 2) ∧
        0 ≤ Real.log (1 + x / ρ ^ 2) ∧ Real.log (1 + x / ρ ^ 2) ≤ 4 * au / K ^ 2 := by
    intro x hx hxu
    have hq : 0 ≤ x / ρ ^ 2 := by positivity
    refine ⟨?_, Real.log_nonneg (by linarith), ?_⟩
    · have : x + ρ ^ 2 = ρ ^ 2 * (1 + x / ρ ^ 2) := by field_simp; ring
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    · refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ au := hx.trans hxu
      nlinarith
  obtain ⟨e1, l1, u1⟩ := hexp (θ 1) ha hau
  obtain ⟨e0, l0, u0⟩ := hexp (θ0 1) ha0 ha0u
  have he : mEll θ ω - mEll θ0 ω - ((θ 0 - θ0 0) - 2 * (θ 2 - θ0 2) * Real.log ρ) =
      -(θ 2 * Real.log (1 + θ 1 / ρ ^ 2)) + θ0 2 * Real.log (1 + θ0 1 / ρ ^ 2) := by
    simp only [mEll, ρ] at e1 e0 ⊢; rw [e1, e0]; ring
  rw [he]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  calc |-(θ 2 * Real.log (1 + θ 1 / ρ ^ 2)) + θ0 2 * Real.log (1 + θ0 1 / ρ ^ 2)|
      ≤ |θ 2 * Real.log (1 + θ 1 / ρ ^ 2)| + |θ0 2 * Real.log (1 + θ0 1 / ρ ^ 2)| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    _ ≤ B * (4 * au / K ^ 2) + θ0 2 * (4 * au / K ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg l1, abs_of_nonneg l0, abs_of_pos hβ0]
        exact add_le_add (mul_le_mul hB u1 l1 hB0) (mul_le_mul_of_nonneg_left u0 hβ0.le)
    _ = 4 * au * (B + θ0 2) / K ^ 2 := by ring

lemma one_third_le_log_three_halves : 1 / 3 ≤ Real.log (3 / 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h ⊢; linarith

/-- A pointwise lower bound on a sub-annulus integrates against the band. -/
lemma sub_lower {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ ω, 0 ≤ f ω) {r1 r2 s1 s2 m : ℝ} (h1 : r1 ≤ s1)
    (h2 : s2 ≤ r2) (hm : ∀ ω : E, s1 ≤ ‖ω‖ → ‖ω‖ ≤ s2 → m ≤ f ω) :
    m * volume.real (closedAnnulus s1 s2 : Set E) ≤ ∫ ω in (closedAnnulus r1 r2 : Set E), f ω := by
  have hSf : volume (closedAnnulus s1 s2 : Set E) < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
  have a1 : ∫ ω in (closedAnnulus s1 s2 : Set E), m ≤ ∫ ω in (closedAnnulus s1 s2 : Set E), f ω :=
    setIntegral_mono_on (integrableOn_const hSf.ne) (integrableOn_cont_annulus hf _ _)
      (closedAnnulus_measurableSet _ _) fun ω hω => hm ω hω.1 hω.2
  have a2 : ∫ ω in (closedAnnulus s1 s2 : Set E), f ω ≤ ∫ ω in (closedAnnulus r1 r2 : Set E), f ω :=
    setIntegral_mono_set (integrableOn_cont_annulus hf _ _) (Eventually.of_forall hf0)
      (Eventually.of_forall fun x hx => (closedAnnulus_sub (d := d) h1 h2) hx)
  rw [setIntegral_const, smul_eq_mul] at a1
  linarith

set_option maxHeartbeats 800000 in
/-- **`ass:nlbeta`(iii) for Matérn** (any `d ≥ 1`). -/
theorem matern_sep_52t (hd : 0 < d) {θ0 : Fin 3 → ℝ} {Θ : Set (Fin 3 → ℝ)} {au B : ℝ}
    (ha0 : 0 < θ0 1 ∧ θ0 1 ≤ au) (hβ0 : 0 < θ0 2) (hΘ : ∀ θ ∈ Θ, 0 < θ 1 ∧ θ 1 ≤ au ∧ |θ 2| ≤ B) :
    ∃ c > 0, ∀ᶠ K in atTop, ∀ θ ∈ Θ, 1 / Real.log K ≤ |θ 2 - θ0 2| → ∀ a : ℝ,
      c * min ((θ 2 - θ0 2) ^ 2) 1 ≤
        K ^ (-(d : ℝ)) * ∫ ω in {ω : E | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
          min ((mEll θ ω - mEll θ0 ω - a) ^ 2) 1 := by
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := vol_ball_pos hd
  set cS := min ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) (1 - (9 / 10 : ℝ) ^ d) * V
  have hc1 : 0 < (3 / 5 : ℝ) ^ d - (1 / 2) ^ d := sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne')
  have hc2 : 0 < 1 - (9 / 10 : ℝ) ^ d := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) hd.ne')
  have hcS : 0 < cS := mul_pos (lt_min hc1 hc2) hV
  set Cr := 4 * au * (B + θ0 2)
  refine ⟨cS / 36, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (6 * |Cr| + 1) 3)] with K hKmax
  intro θ hθ hβ a
  obtain ⟨ha, hau, hB⟩ := hΘ θ hθ
  have hK3 : 3 ≤ K := (le_max_right _ _).trans hKmax
  have hKC : 6 * |Cr| + 1 ≤ K := (le_max_left _ _).trans hKmax
  have hK0 : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  have hlogKK : Real.log K < K := (Real.log_le_sub_one_of_pos hK0).trans_lt (by linarith)
  set y := θ 2 - θ0 2
  set ℓ : E → ℝ := fun ω => mEll θ ω - mEll θ0 ω
  have hℓc : Continuous ℓ := (continuous_mEll ha).sub (continuous_mEll ha0.1)
  have hy0 : 1 / K ≤ |y| := le_trans (one_div_le_one_div_of_le hlogK hlogKK.le) hβ
  -- the remainder is small against `|y|`
  have hCr : 2 * (Cr / K ^ 2) ≤ |y| / 3 := by
    have h1 : 2 * (Cr / K ^ 2) ≤ 2 * |Cr| / K ^ 2 := by
      have hK2 : (0 : ℝ) ≤ K ^ 2 := by positivity
      have h0 : Cr / K ^ 2 ≤ |Cr| / K ^ 2 := div_le_div_of_nonneg_right (le_abs_self Cr) hK2
      have e : 2 * |Cr| / K ^ 2 = 2 * (|Cr| / K ^ 2) := by ring
      linarith
    have h2 : 2 * |Cr| / K ^ 2 ≤ 1 / (3 * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [abs_nonneg Cr]
    have h3 : 1 / (3 * K) ≤ |y| / 3 := by
      rw [show 1 / (3 * K) = (1 / K) / 3 by field_simp]; linarith
    linarith
  have hr : ∀ ω : E, K / 2 ≤ ‖ω‖ → |ℓ ω - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω‖)| ≤ Cr / K ^ 2 := fun ω hω =>
    ell_log_expand ha.le ha0.1.le hau ha0.2 hB hβ0 hK0 hω
  -- separation between the sub-bands
  have hsep : ∀ ω1 ω2 : E, K / 2 ≤ ‖ω1‖ → ‖ω1‖ ≤ 3 * K / 5 → 9 * K / 10 ≤ ‖ω2‖ →
      |y| / 3 ≤ |ℓ ω1 - ℓ ω2| := by
    intro ω1 ω2 h1 h1' h2
    have hρ1 : 0 < ‖ω1‖ := by linarith
    have hρ2 : 0 < ‖ω2‖ := by linarith
    have hL : 1 / 3 ≤ Real.log ‖ω2‖ - Real.log ‖ω1‖ := by
      rw [← Real.log_div hρ2.ne' hρ1.ne']
      refine one_third_le_log_three_halves.trans (Real.log_le_log (by norm_num) ?_)
      rw [le_div_iff₀ hρ1]; nlinarith
    have r1 := hr ω1 h1
    have r2 := hr ω2 (by linarith)
    have e : ℓ ω1 - ℓ ω2 = 2 * y * (Real.log ‖ω2‖ - Real.log ‖ω1‖) +
        ((ℓ ω1 - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω1‖)) - (ℓ ω2 - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω2‖))) := by
      ring
    have hmain : 2 * |y| / 3 ≤ |2 * y * (Real.log ‖ω2‖ - Real.log ‖ω1‖)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos (show 0 < Real.log ‖ω2‖ - Real.log ‖ω1‖ by linarith)]
      nlinarith [abs_nonneg y]
    have hrem : |(ℓ ω1 - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω1‖)) -
        (ℓ ω2 - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω2‖))| ≤ 2 * (Cr / K ^ 2) :=
      (abs_sub _ _).trans (by linarith)
    rw [e]
    have := abs_sub_abs_le_abs_sub (2 * y * (Real.log ‖ω2‖ - Real.log ‖ω1‖))
      (-((ℓ ω1 - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω1‖)) - (ℓ ω2 - ((θ 0 - θ0 0) - 2 * y * Real.log ‖ω2‖))))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  -- the integrand and its lower bound
  set f : E → ℝ := fun ω => min ((ℓ ω - a) ^ 2) 1
  have hfc : Continuous f := ((hℓc.sub continuous_const).pow 2).min continuous_const
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_min (sq_nonneg _) zero_le_one
  have hmin : ∀ ω, |y| / 6 ≤ |ℓ ω - a| → min (y ^ 2) 1 / 36 ≤ f ω := by
    intro ω h
    have h2 : y ^ 2 / 36 ≤ (ℓ ω - a) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h 2
      rw [sq_abs, div_pow] at this; nlinarith [sq_abs y]
    simp only [f]
    refine le_min ?_ ?_
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans h2
    · have := min_le_right (y ^ 2) 1; linarith
  have hKd : K ^ (-(d : ℝ)) * K ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hK0]; simp
  have hband : {ω : E | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K} = closedAnnulus (K / 2) K := rfl
  rw [hband]
  have hm0 : 0 ≤ min (y ^ 2) 1 / 36 := by positivity
  -- one of the two sub-bands carries the bound
  have hlow : min (y ^ 2) 1 / 36 * (cS * K ^ d) ≤ ∫ ω in (closedAnnulus (K / 2) K : Set E), f ω := by
    by_cases hcase : ∃ ω1 : E, K / 2 ≤ ‖ω1‖ ∧ ‖ω1‖ ≤ 3 * K / 5 ∧ |ℓ ω1 - a| < |y| / 6
    · obtain ⟨ω1, h1, h1', h1a⟩ := hcase
      have hS := sub_lower (d := d) hfc hf0 (r1 := K / 2) (r2 := K) (s1 := 9 * K / 10) (s2 := K)
        (m := min (y ^ 2) 1 / 36) (by linarith) le_rfl fun ω h2 _ => hmin ω (by
          have := hsep ω1 ω h1 h1' h2
          have h3 : |ℓ ω1 - ℓ ω| ≤ |ℓ ω1 - a| + |ℓ ω - a| := by
            rw [show ℓ ω1 - ℓ ω = (ℓ ω1 - a) - (ℓ ω - a) by ring]; exact abs_sub _ _
          linarith)
      have hv : cS * K ^ d ≤ volume.real (closedAnnulus (9 * K / 10) K : Set E) := by
        rw [MLEJets.NlBeta.vol_closedAnnulus hd (by linarith) (by linarith)]
        simp only [cS]
        have : min ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) (1 - (9 / 10 : ℝ) ^ d) ≤ 1 - (9 / 10 : ℝ) ^ d :=
          min_le_right _ _
        have e : (K ^ d - (9 * K / 10) ^ d) = (1 - (9 / 10 : ℝ) ^ d) * K ^ d := by
          rw [show 9 * K / 10 = (9 / 10) * K by ring, mul_pow]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ K ^ d * V)
        nlinarith
      exact (mul_le_mul_of_nonneg_left hv hm0).trans hS
    · push Not at hcase
      have hS := sub_lower (d := d) hfc hf0 (r1 := K / 2) (r2 := K) (s1 := K / 2) (s2 := 3 * K / 5)
        (m := min (y ^ 2) 1 / 36) le_rfl (by linarith) fun ω h1 h1' => hmin ω (hcase ω h1 h1')
      have hv : cS * K ^ d ≤ volume.real (closedAnnulus (K / 2) (3 * K / 5) : Set E) := by
        rw [MLEJets.NlBeta.vol_closedAnnulus hd (by linarith) (by linarith)]
        simp only [cS]
        have : min ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) (1 - (9 / 10 : ℝ) ^ d) ≤ (3 / 5 : ℝ) ^ d - (1 / 2) ^ d :=
          min_le_left _ _
        have e : ((3 * K / 5) ^ d - (K / 2) ^ d) = ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) * K ^ d := by
          rw [show 3 * K / 5 = (3 / 5) * K by ring, show K / 2 = (1 / 2) * K by ring, mul_pow, mul_pow]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ K ^ d * V)
        nlinarith
      exact (mul_le_mul_of_nonneg_left hv hm0).trans hS
  have hKpos : 0 < K ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hK0 _
  calc cS / 36 * min (y ^ 2) 1 = K ^ (-(d : ℝ)) * (min (y ^ 2) 1 / 36 * (cS * K ^ d)) := by
        rw [show K ^ (-(d : ℝ)) * (min (y ^ 2) 1 / 36 * (cS * K ^ d)) =
          (K ^ (-(d : ℝ)) * K ^ d) * (cS / 36 * min (y ^ 2) 1) by ring, hKd, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hKpos.le

end MLEJets.Bridge.MaternNlBetaR52t
