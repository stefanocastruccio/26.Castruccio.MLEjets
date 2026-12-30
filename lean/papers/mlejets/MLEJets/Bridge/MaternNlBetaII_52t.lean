import MLEJets.Bridge.MaternNlBetaIV_52t

/-!
# `ass:nlbeta`(ii) for the Matérn `(τ, a, β)` family in every dimension `d ≥ 4`

Paper: `supp/part2.tex` l.549–550 (`ass:nlbeta`(ii), nondegeneracy) and l.556–560 (Matérn: "in `d = 4` the score of
the range has normalised correlation `O((log K)^{-1/2})` with them, giving (ii)"; "for `d ≥ 5`, (ii) needs the linear
independence of `1`, `log(1/|ξ|)` and `|ξ|^{-2}` on the unit ball").

The score system at the truth `ϑ₀ = (τ₀, a₀, β₀)` and frequency `K` (`gramSys_52m` of the 52m package with `iτ = 0`,
`iβ = 2`): `1` (for `τ`), `s_a = ∂_a log f₀ = −β₀/(a₀+|ω|²)`, `s^{(K)}_β = ∂_β log f₀ + 2log K = 2log K − log(a₀+|ω|²)`.

* **`matern_gram_52t`**: there is `c > 0` such that for all large `K` and all `v`,
  `c Σₐ vₐ² ∫_{1≤|ω|≤K} sₐ² ≤ ∫_{1≤|ω|≤K}(Σₐ vₐsₐ)²` (the `gram` field of `NlBetaAss_52m`);
* **`matern_nondeg_b_52t`**: `c∫_{1≤|ω|≤K}w_2² ≤ ∫_{1≤|ω|≤K}s_a²` for every `K` (the `nondeg_b` field, `γ_a = 2`).

The proof is the explicit Gram argument of `MaternNlBetaIV_52t` with the linear combination in place of the log ratio
(`key_real_lin_52t`): second log-scale differences isolate `s_a`, first differences `s_β`, the outer shell the
constant. The same argument covers `d = 4` and `d ≥ 5` (no case split).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1
open scoped Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The band `{1 ≤ |ω| ≤ K}` (`bandK_52m`). -/
def bandK (K : ℝ) : Set E := {ω | 1 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K}

/-- The score system of `ass:nlbeta`(ii) for Matérn at the truth (`gramSys_52m`, `iτ = 0`, `iβ = 2`). -/
def gramSys (θ0 : Fin 3 → ℝ) (K : ℝ) (a : Fin 3) (ω : E) : ℝ :=
  if a = 0 then 1 else if a = 2 then -Real.log (θ0 1 + ‖ω‖ ^ 2) + 2 * Real.log K
  else -θ0 2 / (θ0 1 + ‖ω‖ ^ 2)

lemma bandK_eq (K : ℝ) : (bandK K : Set E) = closedAnnulus 1 K := rfl

/-- **Generic integrated ray bound**: a pointwise three-scale bound on `|ω| ≥ R₀` integrates to
`P|A| + Q∫_A|ω|⁻⁴ ≤ 24000∫_{R₀≤|ω|≤K}ℓ²`, `A = {R₀ ≤ |ω| ≤ K/4}`. -/
theorem ray_int_gen {ℓ : E → ℝ} (hℓc : Continuous ℓ) {P Q R0 K : ℝ} (hR01 : 0 < R0) (hK : 0 ≤ K)
    (hpt : ∀ ω : E, R0 ≤ ‖ω‖ → P + Q * (1 / (‖ω‖ ^ 2) ^ 2) ≤
      8000 * (ℓ ((1 : ℝ) • ω) ^ 2 + ℓ ((2 : ℝ) • ω) ^ 2 + ℓ ((4 : ℝ) • ω) ^ 2)) :
    P * volume.real (closedAnnulus R0 (K / 4) : Set E) +
        Q * ∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2 ≤
      24000 * ∫ ω in (closedAnnulus R0 K : Set E), ℓ ω ^ 2 := by
  set A : Set E := closedAnnulus R0 (K / 4)
  have hsc : ∀ s : ℝ, Continuous fun ω : E => ℓ (s • ω) ^ 2 :=
    fun s => (hℓc.comp (continuous_const_smul s)).pow 2
  have hA : MeasurableSet A := closedAnnulus_measurableSet _ _
  have hAf : volume A < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
  have hint := int_le_helper hA hAf (integrableOn_inv_sq_sq hR01)
    (integrableOn_cont_annulus (continuous_const.mul (((hsc 1).add (hsc 2)).add (hsc 4))) R0 (K / 4))
    (fun ω hω => hpt ω hω.1)
  have hsplit : ∫ ω in A, 8000 * (ℓ ((1 : ℝ) • ω) ^ 2 + ℓ ((2 : ℝ) • ω) ^ 2 + ℓ ((4 : ℝ) • ω) ^ 2) =
      8000 * ((∫ ω in A, ℓ ((1 : ℝ) • ω) ^ 2) + (∫ ω in A, ℓ ((2 : ℝ) • ω) ^ 2) + ∫ ω in A, ℓ ((4 : ℝ) • ω) ^ 2) := by
    have i1 : IntegrableOn (fun ω => ℓ ((1 : ℝ) • ω) ^ 2) A := integrableOn_cont_annulus (hsc 1) _ _
    have i2 : IntegrableOn (fun ω => ℓ ((2 : ℝ) • ω) ^ 2) A := integrableOn_cont_annulus (hsc 2) _ _
    have i4 : IntegrableOn (fun ω => ℓ ((4 : ℝ) • ω) ^ 2) A := integrableOn_cont_annulus (hsc 4) _ _
    rw [integral_const_mul, integral_add _ i4, integral_add i1 i2]
    exact i1.add i2
  have hF2 : Continuous fun ω => ℓ ω ^ 2 := hℓc.pow 2
  have s1 := scale_int_le (R0 := R0) hF2 (fun ω => sq_nonneg _) (le_refl 1) (by norm_num) hK
  have s2 := scale_int_le (R0 := R0) hF2 (fun ω => sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2) (by norm_num) hK
  have s4 := scale_int_le (R0 := R0) hF2 (fun ω => sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4) le_rfl hK
  have hint' := le_trans hint (le_of_eq hsplit)
  simp only [one_smul] at hint' s1 s2 s4 ⊢
  linarith

/-- **Generic outer-shell bound**: a pointwise bound `x² ≤ 3ℓ² + W` on `{K/2 ≤ |ω| ≤ K}` integrates. -/
theorem outer_int_gen {ℓ : E → ℝ} (hℓc : Continuous ℓ) {x W K : ℝ}
    (hpt : ∀ ω : E, K / 2 ≤ ‖ω‖ → ‖ω‖ ≤ K → x ^ 2 ≤ 3 * ℓ ω ^ 2 + W) :
    x ^ 2 * volume.real (closedAnnulus (K / 2) K : Set E) ≤
      3 * (∫ ω in (closedAnnulus (K / 2) K : Set E), ℓ ω ^ 2) + W * volume.real (closedAnnulus (K / 2) K : Set E) := by
  set S : Set E := closedAnnulus (K / 2) K
  have hS : MeasurableSet S := closedAnnulus_measurableSet _ _
  have hSf : volume S < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
  have h := int_le_helper (F := fun ω => 3 * ℓ ω ^ 2) (g := fun _ => (0 : ℝ)) (k := 0) (c := x ^ 2 - W) hS hSf
    (integrableOn_const hSf.ne) (integrableOn_cont_annulus (continuous_const.mul (hℓc.pow 2)) _ _)
    (fun ω hω => by have := hpt ω hω.1 hω.2; simp only [zero_mul, add_zero]; linarith)
  rw [integral_const_mul] at h
  simp only [zero_mul, add_zero] at h
  nlinarith [h]

/-- `|2log K − log(a₀+|ω|²)| ≤ log 4` on `{K/2 ≤ |ω| ≤ K}` when `a₀ ≤ K²`. -/
lemma abs_LK_outer {a0 K : ℝ} (ha0 : 0 ≤ a0) (hK : 0 < K) (hKa : a0 ≤ K ^ 2) {ω : E} (h1 : K / 2 ≤ ‖ω‖)
    (h2 : ‖ω‖ ≤ K) : |2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2)| ≤ Real.log 4 := by
  set t := ‖ω‖ ^ 2 with ht
  have ht1 : K ^ 2 / 4 ≤ t := by
    have := pow_le_pow_left₀ (by linarith) h1 2; rw [ht]; nlinarith
  have ht2 : t ≤ K ^ 2 := by rw [ht]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hK2 : 0 < K ^ 2 / 4 := by positivity
  have hlK : Real.log (K ^ 2) = 2 * Real.log K := by rw [Real.log_pow]; push_cast; ring
  have hl4 : Real.log (K ^ 2 / 4) = 2 * Real.log K - Real.log 4 := by
    rw [Real.log_div (by positivity) (by norm_num), hlK]
  have hl2 : Real.log (2 * K ^ 2) = Real.log 2 + 2 * Real.log K := by
    rw [Real.log_mul (by norm_num) (by positivity), hlK]
  have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have l1 : Real.log (K ^ 2 / 4) ≤ Real.log (a0 + t) := Real.log_le_log hK2 (by linarith)
  have l2 : Real.log (a0 + t) ≤ Real.log (2 * K ^ 2) := Real.log_le_log (by linarith) (by linarith)
  rw [abs_le]; constructor <;> linarith

/-- `|2log K − log(a₀+|ω|²)| ≤ (2 + log 4 + log(1+a₀))(1 + |log((1+|ω|)/K)|)` on `|ω| ≥ 1`. -/
lemma abs_LK_le_env {a0 K : ℝ} (ha0 : 0 ≤ a0) (hK : 0 < K) {ω : E} (h1 : 1 ≤ ‖ω‖) :
    |2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2)| ≤
      (2 + Real.log 4 + Real.log (1 + a0)) * (1 + |Real.log ((1 + ‖ω‖) / K)|) := by
  set ρ := ‖ω‖
  have hρ : 0 < ρ := by linarith
  have hb : |2 * Real.log (1 + ρ) - Real.log (a0 + ρ ^ 2)| ≤ Real.log 4 + Real.log (1 + a0) := by
    have e : 2 * Real.log (1 + ρ) = Real.log ((1 + ρ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
    rw [e, ← Real.log_div (by positivity) (by positivity)]
    have r1 : 1 / (1 + a0) ≤ (1 + ρ) ^ 2 / (a0 + ρ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have r2 : (1 + ρ) ^ 2 / (a0 + ρ ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hpos : 0 < (1 + ρ) ^ 2 / (a0 + ρ ^ 2) := by positivity
    have l1 := Real.log_le_log (by positivity) r1
    have l2 := Real.log_le_log hpos r2
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub] at l1
    have : 0 ≤ Real.log (1 + a0) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have e2 : 2 * Real.log K - Real.log (a0 + ρ ^ 2) =
      -2 * Real.log ((1 + ρ) / K) + (2 * Real.log (1 + ρ) - Real.log (a0 + ρ ^ 2)) := by
    rw [Real.log_div (by positivity) hK.ne']; ring
  rw [e2]
  have h0 : 0 ≤ Real.log 4 + Real.log (1 + a0) :=
    add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
  have habs := abs_nonneg (Real.log ((1 + ρ) / K))
  calc |-2 * Real.log ((1 + ρ) / K) + (2 * Real.log (1 + ρ) - Real.log (a0 + ρ ^ 2))|
      ≤ |-2 * Real.log ((1 + ρ) / K)| + |2 * Real.log (1 + ρ) - Real.log (a0 + ρ ^ 2)| := abs_add_le _ _
    _ ≤ 2 * |Real.log ((1 + ρ) / K)| + (Real.log 4 + Real.log (1 + a0)) := by
        rw [abs_mul]; norm_num; linarith
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 1600000 in
/-- **`ass:nlbeta`(ii), Gram part, for Matérn in every `d ≥ 4`**: the normalised Gram matrix of `1`,
`s^{(K)}_β` and `s_a` in `L²({1 ≤ |ω| ≤ K})` has eigenvalues `≥ c > 0` for all large `K`. -/
theorem matern_gram_52t (hd : 4 ≤ d) {θ0 : Fin 3 → ℝ} (ha0 : 0 < θ0 1) (hβ0 : 0 < θ0 2) :
    ∃ c > 0, ∀ᶠ K in atTop, ∀ v : Fin 3 → ℝ,
      c * ∑ a, v a ^ 2 * ∫ ω in (bandK K : Set E), gramSys θ0 K a ω ^ 2 ≤
        ∫ ω in (bandK K : Set E), (∑ a, v a * gramSys θ0 K a ω) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  set a0 := θ0 1
  set b := θ0 2
  set R0 : ℝ := 1 + 14 * a0
  have hR01 : 1 ≤ R0 := by linarith
  have hR0 : 14 * a0 ≤ R0 ^ 2 := by nlinarith
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := vol_ball_pos hd0
  set c4 : ℝ := (4 : ℝ) ^ d
  have hc4 : 0 < c4 := by positivity
  set Vb1 := volume.real {ω : E | ‖ω‖ ≤ 1}
  have hVb1 : 0 ≤ Vb1 := measureReal_nonneg
  set VR0 := volume.real {ω : E | ‖ω‖ ≤ R0}
  have hVR0 : 0 ≤ VR0 := measureReal_nonneg
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  set Cb := 6 * (Vb1 + MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1))
  have hCb : 0 ≤ Cb := by
    have := MLEJets.Part1Lower.Vd_nonneg d; positivity
  set Ce := 2 + Real.log 4 + Real.log (1 + a0)
  have hCe : 0 ≤ Ce := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + a0)
    positivity
  set CY := 48000 * c4 / V
  set CZ := 24000 / b ^ 2
  set CR := VR0 * c4 / (128 * V)
  set CQ := 6 + 6 * Real.log 4 ^ 2 * V * CY + 96 * b ^ 2 * (2 * c4 * CZ) / 256 +
    Ce ^ 2 * Cb * CY + b ^ 2 * (CR * CZ + CZ + 2 * c4 * CZ)
  have hCY : 0 ≤ CY := by positivity
  have hCZ : 0 ≤ CZ := by positivity
  have hCR : 0 ≤ CR := by positivity
  have hCQ : 0 < CQ := by
    have : 0 ≤ Real.log 4 ^ 2 := sq_nonneg _
    positivity
  refine ⟨1 / CQ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (8 * R0) 3)] with K hKmax
  intro v
  have hK8 : 8 * R0 ≤ K := (le_max_left _ _).trans hKmax
  have hK3 : 3 ≤ K := (le_max_right _ _).trans hKmax
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKa : a0 ≤ K ^ 2 := by nlinarith
  -- the combination
  set ℓ : E → ℝ := fun ω => v 0 + v 2 * (2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2)) + v 1 * (-b / (a0 + ‖ω‖ ^ 2))
    with hℓdef
  have hℓc : Continuous ℓ := by
    have hl := continuous_log_add_sq (d := d) ha0
    have hden : Continuous fun ω : E => a0 + ‖ω‖ ^ 2 := continuous_const.add (continuous_norm.pow 2)
    exact (continuous_const.add (continuous_const.mul (continuous_const.sub hl))).add
      (continuous_const.mul (continuous_const.div hden fun ω => (add_pos_of_pos_of_nonneg ha0 (sq_nonneg _)).ne'))
  have hsum : ∀ ω : E, ∑ a, v a * gramSys θ0 K a ω = ℓ ω := by
    intro ω
    simp only [Fin.sum_univ_three, gramSys, Fin.isValue, ↓reduceIte, Fin.reduceEq, ℓ, a0, b]
    ring
  set G := ∫ ω in (closedAnnulus 1 K : Set E), ℓ ω ^ 2
  set GR := ∫ ω in (closedAnnulus R0 K : Set E), ℓ ω ^ 2
  have hGR : GR ≤ G := setIntegral_mono_set (integrableOn_cont_annulus (hℓc.pow 2) _ _)
    (Eventually.of_forall fun ω => sq_nonneg _)
    (Eventually.of_forall fun x hx => (closedAnnulus_sub (d := d) hR01 le_rfl) hx)
  have hG0 : 0 ≤ GR := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
  set J := ∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2
  have hJ0 : 0 ≤ J := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => by positivity
  -- Step 1: rays
  have h1 := ray_int_gen (d := d) (P := v 2 ^ 2) (Q := b ^ 2 * v 1 ^ 2) hℓc (by linarith : (0:ℝ) < R0)
    hK0.le (fun ω hω => by
      have hρ : 0 < ‖ω‖ := by linarith
      have ht : 0 < ‖ω‖ ^ 2 := by positivity
      have htR : R0 ^ 2 ≤ ‖ω‖ ^ 2 := pow_le_pow_left₀ (by linarith) hω 2
      have key := key_real_lin_52t (x := v 0 + 2 * v 2 * Real.log K) (y := v 2) (z := -b * v 1) ha0.le
        (by linarith) ht
      have e : ∀ s : ℝ, ℓ (s • ω) = v 0 + 2 * v 2 * Real.log K - v 2 * Real.log (a0 + s ^ 2 * ‖ω‖ ^ 2) +
          -b * v 1 / (a0 + s ^ 2 * ‖ω‖ ^ 2) := by
        intro s
        simp only [ℓ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [e 1, e 2, e 4]
      rw [show (1 : ℝ) ^ 2 * ‖ω‖ ^ 2 = ‖ω‖ ^ 2 by ring, show (2 : ℝ) ^ 2 * ‖ω‖ ^ 2 = 4 * ‖ω‖ ^ 2 by ring,
        show (4 : ℝ) ^ 2 * ‖ω‖ ^ 2 = 16 * ‖ω‖ ^ 2 by ring]
      have e2 : b ^ 2 * v 1 ^ 2 * (1 / (‖ω‖ ^ 2) ^ 2) = (-b * v 1) ^ 2 / (‖ω‖ ^ 2) ^ 2 := by ring
      rw [e2]; exact key)
  -- Step 2: outer shell
  have h2 := outer_int_gen (d := d) hℓc (x := v 0) (K := K)
    (W := 3 * Real.log 4 ^ 2 * v 2 ^ 2 + 48 * b ^ 2 * v 1 ^ 2 / K ^ 4) (fun ω h1' h2' => by
      have hL := abs_LK_outer (d := d) ha0.le hK0 hKa h1' h2'
      set t := ‖ω‖ ^ 2
      have ht1 : K ^ 2 / 4 ≤ t := by
        have := pow_le_pow_left₀ (by linarith) h1' 2; nlinarith
      have hden : 0 < a0 + t := by positivity
      have hs : |b / (a0 + t)| ≤ 4 * b / K ^ 2 := by
        rw [abs_of_pos (by positivity), div_le_div_iff₀ hden (by positivity)]; nlinarith
      have hx : v 0 = ℓ ω - v 2 * (2 * Real.log K - Real.log (a0 + t)) + v 1 * (b / (a0 + t)) := by
        simp only [ℓ, t]; ring
      have hL2 : (2 * Real.log K - Real.log (a0 + t)) ^ 2 ≤ Real.log 4 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
      have hs2 : (b / (a0 + t)) ^ 2 ≤ 16 * b ^ 2 / K ^ 4 := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans (le_of_eq ?_)
        field_simp; ring
      rw [hx]
      have q1 : (v 2 * (2 * Real.log K - Real.log (a0 + t))) ^ 2 ≤ Real.log 4 ^ 2 * v 2 ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (v 2)]
      have q2 : (v 1 * (b / (a0 + t))) ^ 2 ≤ 16 * b ^ 2 * v 1 ^ 2 / K ^ 4 := by
        rw [mul_pow]
        calc v 1 ^ 2 * (b / (a0 + t)) ^ 2 ≤ v 1 ^ 2 * (16 * b ^ 2 / K ^ 4) :=
              mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          _ = 16 * b ^ 2 * v 1 ^ 2 / K ^ 4 := by ring
      have sq3 : ∀ p q r : ℝ, (p - q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
        nlinarith [sq_nonneg (p + q), sq_nonneg (p - r), sq_nonneg (q + r)]
      have := sq3 (ℓ ω) (v 2 * (2 * Real.log K - Real.log (a0 + t))) (v 1 * (b / (a0 + t)))
      refine this.trans ?_
      have e48 : 3 * (16 * b ^ 2 * v 1 ^ 2 / K ^ 4) = 48 * b ^ 2 * v 1 ^ 2 / K ^ 4 := by ring
      linarith)
  have hGout : ∫ ω in (closedAnnulus (K / 2) K : Set E), ℓ ω ^ 2 ≤ GR :=
    setIntegral_mono_set (integrableOn_cont_annulus (hℓc.pow 2) _ _)
      (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall fun x hx => (closedAnnulus_sub (d := d) (by linarith) le_rfl) hx)
  -- volumes
  have hKd : 0 < K ^ d := by positivity
  have hK4d : (K / 4) ^ d = K ^ d / c4 := div_pow K 4 d
  have hA : K ^ d * V / (2 * c4) ≤ volume.real (closedAnnulus R0 (K / 4) : Set E) := by
    have := vol_annulus_ge (d := d) hd0 (r1 := R0) (r2 := K / 4) (by linarith) (by linarith)
    rw [hK4d] at this
    calc K ^ d * V / (2 * c4) = K ^ d / c4 * V / 2 := by field_simp
      _ ≤ _ := this
  have hAout1 : K ^ d * V / 2 ≤ volume.real (closedAnnulus (K / 2) K : Set E) :=
    vol_annulus_ge (d := d) hd0 (by linarith) (by linarith)
  have hAout2 : volume.real (closedAnnulus (K / 2) K : Set E) ≤ K ^ d * V :=
    vol_annulus_le (d := d) hd0 (by linarith) (by linarith)
  have hJl : (4 / K) ^ 4 * (K ^ d * V) ≤ 2 * c4 * J := by
    have h := J_lower (d := d) hd0 (R0 := R0) (K := K) (by linarith) (by linarith)
    have hv := vol_annulus_ge (d := d) hd0 (r1 := K / 8) (r2 := K / 4) (by linarith) (by linarith)
    rw [hK4d] at hv
    have h4 : 0 < (4 / K) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hv h4.le
    have e : (4 / K) ^ 4 * (K ^ d * V) = 2 * c4 * ((4 / K) ^ 4 * (K ^ d / c4 * V / 2)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (this.trans h) (by positivity)
  -- `|B_{R₀}| ≤ C_R J`
  have hVRJ : VR0 ≤ CR * J := by
    have hKd4 : (4 / K) ^ 4 * K ^ d = 256 * K ^ (d - 4) := by
      have : K ^ d = K ^ (d - 4) * K ^ 4 := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp; ring
    have hK4 : 1 ≤ K ^ (d - 4) := one_le_pow₀ hK1
    have : 128 * V / c4 ≤ J := by
      have e : (4 / K) ^ 4 * (K ^ d * V) = 256 * K ^ (d - 4) * V := by rw [← mul_assoc, hKd4]
      rw [e] at hJl
      rw [div_le_iff₀ hc4]; nlinarith
    simp only [CR]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left this hVR0
    have e : VR0 * (128 * V / c4) * c4 = VR0 * (128 * V) := by field_simp
    nlinarith
  -- (a1), (a2), (a3)
  have hb2 : 0 < b ^ 2 := by positivity
  have hYA : v 2 ^ 2 * volume.real (closedAnnulus R0 (K / 4) : Set E) ≤ 24000 * GR := by
    have : 0 ≤ b ^ 2 * v 1 ^ 2 * J := by positivity
    linarith
  have hZJ' : b ^ 2 * (v 1 ^ 2 * J) ≤ 24000 * GR := by
    have : 0 ≤ v 2 ^ 2 * volume.real (closedAnnulus R0 (K / 4) : Set E) :=
      mul_nonneg (sq_nonneg _) measureReal_nonneg
    nlinarith
  have a2 : v 1 ^ 2 * J ≤ CZ * GR := by
    simp only [CZ]; rw [div_mul_eq_mul_div, le_div_iff₀ hb2]; linarith
  have a1 : v 2 ^ 2 * K ^ d ≤ CY * GR := by
    have h := mul_le_mul_of_nonneg_left hA (sq_nonneg (v 2))
    have e : v 2 ^ 2 * (K ^ d * V / (2 * c4)) = v 2 ^ 2 * K ^ d * (V / (2 * c4)) := by ring
    rw [e] at h
    have hp : 0 < V / (2 * c4) := by positivity
    have : v 2 ^ 2 * K ^ d ≤ 24000 * GR / (V / (2 * c4)) := by rw [le_div_iff₀ hp]; linarith
    calc v 2 ^ 2 * K ^ d ≤ 24000 * GR / (V / (2 * c4)) := this
      _ = CY * GR := by simp only [CY]; field_simp; ring
  have a3 : v 1 ^ 2 * ((4 / K) ^ 4 * (K ^ d * V)) ≤ 2 * c4 * CZ * GR := by
    calc v 1 ^ 2 * ((4 / K) ^ 4 * (K ^ d * V)) ≤ v 1 ^ 2 * (2 * c4 * J) :=
          mul_le_mul_of_nonneg_left hJl (sq_nonneg _)
      _ = 2 * c4 * (v 1 ^ 2 * J) := by ring
      _ ≤ 2 * c4 * (CZ * GR) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = 2 * c4 * CZ * GR := by ring
  have a4 : v 0 ^ 2 * (K ^ d * V) ≤ 6 * GR + 6 * Real.log 4 ^ 2 * V * (v 2 ^ 2 * K ^ d) +
      96 * b ^ 2 * (v 1 ^ 2 * ((4 / K) ^ 4 * (K ^ d * V))) / 256 := by
    set Ao := volume.real (closedAnnulus (K / 2) K : Set E)
    have e1 : v 0 ^ 2 * (K ^ d * V) ≤ 2 * (v 0 ^ 2 * Ao) := by nlinarith [sq_nonneg (v 0)]
    have e2 : (3 * Real.log 4 ^ 2 * v 2 ^ 2 + 48 * b ^ 2 * v 1 ^ 2 / K ^ 4) * Ao ≤
        (3 * Real.log 4 ^ 2 * v 2 ^ 2 + 48 * b ^ 2 * v 1 ^ 2 / K ^ 4) * (K ^ d * V) :=
      mul_le_mul_of_nonneg_left hAout2 (by positivity)
    have e3 : (3 * Real.log 4 ^ 2 * v 2 ^ 2 + 48 * b ^ 2 * v 1 ^ 2 / K ^ 4) * (K ^ d * V) =
        3 * Real.log 4 ^ 2 * V * (v 2 ^ 2 * K ^ d) + 48 * b ^ 2 * (v 1 ^ 2 * ((4 / K) ^ 4 * (K ^ d * V))) / 256 := by
      field_simp; ring
    linarith
  -- upper bounds of the Gram diagonal
  have hband_sub : (closedAnnulus 1 K : Set E) ⊆ {ω : E | ‖ω‖ ≤ K} := closedAnnulus_sub_ball le_rfl
  have g0 : ∫ ω in (bandK K : Set E), gramSys θ0 K 0 ω ^ 2 ≤ K ^ d * V := by
    have h1 : ∀ ω : E, gramSys θ0 K 0 ω = 1 := fun ω => by simp [gramSys]
    simp only [h1, one_pow, bandK_eq]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact vol_annulus_le (d := d) hd0 zero_le_one hK1
  have g2 : ∫ ω in (bandK K : Set E), gramSys θ0 K 2 ω ^ 2 ≤ Ce ^ 2 * (Cb * K ^ d) := by
    have hq3 := int_envβ_le (d := d) hd2 hK1
    have hq3' : ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤ Cb * K ^ d := by
      refine hq3.trans ?_
      have hKK : K * K ^ ((d : ℝ) - 1) = K ^ d := by
        rw [Real.rpow_sub hK0, Real.rpow_one, Real.rpow_natCast]; field_simp
      have hKd' : K ≤ K ^ d := by
        calc K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ d := pow_le_pow_right₀ hK1 (by omega)
      have e : 6 * K * (Vb1 + MLEJets.Part1Lower.Vd d * 2 ^ d * K ^ ((d : ℝ) - 1) / ((d : ℝ) - 1)) =
          6 * Vb1 * K + 6 * (MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1)) * (K * K ^ ((d : ℝ) - 1)) := by
        ring
      rw [e, hKK]
      simp only [Cb]
      have : 0 ≤ MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1) := by
        have := MLEJets.Part1Lower.Vd_nonneg d; positivity
      nlinarith
    have hcEnv : Continuous fun ω : E => (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 :=
      (continuous_const.add ((Real.continuousOn_log.comp_continuous
        ((continuous_const.add continuous_norm).div_const K) fun ω => by
          have : 0 < (1 + ‖ω‖) / K := by positivity
          exact this.ne').abs)).pow 2
    have hmono : ∫ ω in (closedAnnulus 1 K : Set E), (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤
        ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 :=
      setIntegral_mono_set (integrableOn_cont_ball hcEnv K) (Eventually.of_forall fun ω => sq_nonneg _)
        (Eventually.of_forall fun x hx => hband_sub hx)
    have hpt : ∫ ω in (bandK K : Set E), gramSys θ0 K 2 ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K : Set E), Ce ^ 2 * (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 := by
      rw [bandK_eq]
      refine setIntegral_mono_on ?_ (integrableOn_cont_annulus (continuous_const.mul hcEnv) _ _)
        (closedAnnulus_measurableSet _ _) fun ω hω => ?_
      · refine integrableOn_cont_annulus (F := fun ω => gramSys θ0 K 2 ω ^ 2) ?_ _ _
        simp only [gramSys, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact ((continuous_log_add_sq (d := d) ha0).neg.add continuous_const).pow 2
      · simp only [gramSys, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        have := abs_LK_le_env (d := d) ha0.le hK0 hω.1
        rw [show -Real.log (θ0 1 + ‖ω‖ ^ 2) + 2 * Real.log K = 2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2) by ring,
          ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [integral_const_mul] at hpt
    calc _ ≤ _ := hpt
      _ ≤ Ce ^ 2 * (Cb * K ^ d) := mul_le_mul_of_nonneg_left (hmono.trans hq3') (sq_nonneg _)
  have g1 : ∫ ω in (bandK K : Set E), gramSys θ0 K 1 ω ^ 2 ≤ b ^ 2 * (VR0 + J + (4 / K) ^ 4 * (K ^ d * V)) := by
    -- pointwise `s_a² ≤ b²·(1+|ω|)^{-4}`-type bound via `|ω|⁻⁴` and `1`
    set f : E → ℝ := fun ω => 1 / (‖ω‖ ^ 2) ^ 2
    have hfc : ContinuousOn f (closedAnnulus 1 K : Set E) :=
      continuousOn_const.div ((continuous_norm.pow 2).pow 2).continuousOn fun ω hω => by
        have : 0 < ‖ω‖ := lt_of_lt_of_le one_pos hω.1
        show (‖ω‖ ^ 2) ^ 2 ≠ 0
        positivity
    have hfi : IntegrableOn f (closedAnnulus 1 K : Set E) := integrableOn_inv_sq_sq one_pos
    have hpt : ∫ ω in (bandK K : Set E), gramSys θ0 K 1 ω ^ 2 ≤ ∫ ω in (closedAnnulus 1 K : Set E), b ^ 2 * f ω := by
      rw [bandK_eq]
      refine setIntegral_mono_on ?_ (hfi.const_mul _) (closedAnnulus_measurableSet _ _) fun ω hω => ?_
      · refine integrableOn_cont_annulus (F := fun ω => gramSys θ0 K 1 ω ^ 2) ?_ _ _
        simp only [gramSys, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun ω => (add_pos_of_pos_of_nonneg ha0 (sq_nonneg _)).ne').pow 2
      · simp only [gramSys, Fin.isValue, Fin.reduceEq, ↓reduceIte, f]
        have hρ : 0 < ‖ω‖ := lt_of_lt_of_le one_pos hω.1
        rw [div_pow, neg_pow_two]
        rw [show b ^ 2 * (1 / (‖ω‖ ^ 2) ^ 2) = b ^ 2 / (‖ω‖ ^ 2) ^ 2 by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    rw [integral_const_mul] at hpt
    -- split the annulus
    have hsub : (closedAnnulus 1 K : Set E) ⊆ (closedAnnulus 1 R0 : Set E) ∪ ((closedAnnulus R0 (K / 4) : Set E) ∪
        closedAnnulus (K / 4) K) := by
      intro ω hω
      by_cases h1 : ‖ω‖ ≤ R0
      · exact Or.inl ⟨hω.1, h1⟩
      · by_cases h2 : ‖ω‖ ≤ K / 4
        · exact Or.inr (Or.inl ⟨(not_le.1 h1).le, h2⟩)
        · exact Or.inr (Or.inr ⟨(not_le.1 h2).le, hω.2⟩)
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by simp only [f]; positivity
    have iB : IntegrableOn f (closedAnnulus 1 R0 : Set E) := integrableOn_inv_sq_sq one_pos
    have iA1 : IntegrableOn f (closedAnnulus R0 (K / 4) : Set E) := integrableOn_inv_sq_sq (by linarith)
    have iA2 : IntegrableOn f (closedAnnulus (K / 4) K : Set E) := integrableOn_inv_sq_sq (by linarith)
    have st1 : ∫ ω in (closedAnnulus 1 K : Set E), f ω ≤ ∫ ω in (closedAnnulus 1 R0 : Set E) ∪
        ((closedAnnulus R0 (K / 4) : Set E) ∪ closedAnnulus (K / 4) K), f ω :=
      setIntegral_mono_set (iB.union (iA1.union iA2)) (Eventually.of_forall hf0)
        (Eventually.of_forall fun x hx => hsub hx)
    have st2 := setIntegral_union_le' hf0 iB (iA1.union iA2)
    have st3 := setIntegral_union_le' hf0 iA1 iA2
    have hB : ∫ ω in (closedAnnulus 1 R0 : Set E), f ω ≤ VR0 := by
      have hBf : volume (closedAnnulus 1 R0 : Set E) < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
      have : ∫ ω in (closedAnnulus 1 R0 : Set E), f ω ≤ ∫ ω in (closedAnnulus 1 R0 : Set E), (1 : ℝ) :=
        setIntegral_mono_on iB (integrableOn_const hBf.ne) (closedAnnulus_measurableSet _ _) fun ω hω => by
          simp only [f]
          have hρ : 1 ≤ ‖ω‖ := hω.1
          rw [div_le_one (by positivity)]
          have : 1 ≤ ‖ω‖ ^ 2 := one_le_pow₀ hρ
          nlinarith
      rw [setIntegral_const, smul_eq_mul, mul_one] at this
      refine this.trans (measureReal_mono (fun ω hω => hω.2) (isCompact_setBall R0).measure_lt_top.ne)
    have hA2 : ∫ ω in (closedAnnulus (K / 4) K : Set E), f ω ≤ (4 / K) ^ 4 * (K ^ d * V) := by
      have hA2f : volume (closedAnnulus (K / 4) K : Set E) < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
      have : ∫ ω in (closedAnnulus (K / 4) K : Set E), f ω ≤ ∫ ω in (closedAnnulus (K / 4) K : Set E), (4 / K) ^ 4 :=
        setIntegral_mono_on iA2 (integrableOn_const hA2f.ne) (closedAnnulus_measurableSet _ _) fun ω hω => by
          have hρ : K / 4 ≤ ‖ω‖ := hω.1
          have hρ0 : 0 < ‖ω‖ := by linarith
          simp only [f]
          rw [div_le_iff₀ (by positivity)]
          have h2 : (K / 4) ^ 4 ≤ (‖ω‖ ^ 2) ^ 2 := by
            rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) hρ 4
          have h3 : (4 / K) ^ 4 * (K / 4) ^ 4 = 1 := by
            rw [← mul_pow]; field_simp
          nlinarith [pow_pos (show (0:ℝ) < 4 / K by positivity) 4]
      rw [setIntegral_const, smul_eq_mul] at this
      have hv := vol_annulus_le (d := d) hd0 (r1 := K / 4) (r2 := K) (by linarith) (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < 4 / K by positivity) 4]
    have hsum2 : ∫ ω in (closedAnnulus 1 K : Set E), f ω ≤ VR0 + J + (4 / K) ^ 4 * (K ^ d * V) := by
      simp only [J]; linarith
    calc _ ≤ _ := hpt
      _ ≤ b ^ 2 * (VR0 + J + (4 / K) ^ 4 * (K ^ d * V)) := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
  -- assembly
  have hS : ∑ a, v a ^ 2 * ∫ ω in (bandK K : Set E), gramSys θ0 K a ω ^ 2 ≤ CQ * G := by
    rw [Fin.sum_univ_three]
    have t0 := mul_le_mul_of_nonneg_left g0 (sq_nonneg (v 0))
    have t1 := mul_le_mul_of_nonneg_left g1 (sq_nonneg (v 1))
    have t2 := mul_le_mul_of_nonneg_left g2 (sq_nonneg (v 2))
    have u1 : v 2 ^ 2 * (Ce ^ 2 * (Cb * K ^ d)) ≤ Ce ^ 2 * Cb * (CY * GR) := by
      rw [show v 2 ^ 2 * (Ce ^ 2 * (Cb * K ^ d)) = Ce ^ 2 * Cb * (v 2 ^ 2 * K ^ d) by ring]
      exact mul_le_mul_of_nonneg_left a1 (by positivity)
    have u2 : v 1 ^ 2 * (b ^ 2 * (VR0 + J + (4 / K) ^ 4 * (K ^ d * V))) ≤
        b ^ 2 * (CR * (CZ * GR) + CZ * GR + 2 * c4 * CZ * GR) := by
      have w1 : v 1 ^ 2 * VR0 ≤ CR * (CZ * GR) := by
        calc v 1 ^ 2 * VR0 ≤ v 1 ^ 2 * (CR * J) := mul_le_mul_of_nonneg_left hVRJ (sq_nonneg _)
          _ = CR * (v 1 ^ 2 * J) := by ring
          _ ≤ CR * (CZ * GR) := mul_le_mul_of_nonneg_left a2 hCR
      have : v 1 ^ 2 * (b ^ 2 * (VR0 + J + (4 / K) ^ 4 * (K ^ d * V))) =
          b ^ 2 * (v 1 ^ 2 * VR0 + v 1 ^ 2 * J + v 1 ^ 2 * ((4 / K) ^ 4 * (K ^ d * V))) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hb2.le
    have u0 : v 0 ^ 2 * (K ^ d * V) ≤ 6 * GR + 6 * Real.log 4 ^ 2 * V * (CY * GR) +
        96 * b ^ 2 * (2 * c4 * CZ * GR) / 256 := by
      have q1 : 6 * Real.log 4 ^ 2 * V * (v 2 ^ 2 * K ^ d) ≤ 6 * Real.log 4 ^ 2 * V * (CY * GR) :=
        mul_le_mul_of_nonneg_left a1 (by positivity)
      have q2 : 96 * b ^ 2 * (v 1 ^ 2 * ((4 / K) ^ 4 * (K ^ d * V))) / 256 ≤ 96 * b ^ 2 * (2 * c4 * CZ * GR) / 256 := by
        gcongr
      linarith
    have key : v 0 ^ 2 * (∫ ω in (bandK K : Set E), gramSys θ0 K 0 ω ^ 2) +
        v 1 ^ 2 * (∫ ω in (bandK K : Set E), gramSys θ0 K 1 ω ^ 2) +
        v 2 ^ 2 * (∫ ω in (bandK K : Set E), gramSys θ0 K 2 ω ^ 2) ≤
        (6 * GR + 6 * Real.log 4 ^ 2 * V * (CY * GR) + 96 * b ^ 2 * (2 * c4 * CZ * GR) / 256) +
          b ^ 2 * (CR * (CZ * GR) + CZ * GR + 2 * c4 * CZ * GR) + Ce ^ 2 * Cb * (CY * GR) := by
      linarith
    refine key.trans ?_
    have e : (6 * GR + 6 * Real.log 4 ^ 2 * V * (CY * GR) + 96 * b ^ 2 * (2 * c4 * CZ * GR) / 256) +
          b ^ 2 * (CR * (CZ * GR) + CZ * GR + 2 * c4 * CZ * GR) + Ce ^ 2 * Cb * (CY * GR) = CQ * GR := by
      simp only [CQ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hGR hCQ.le
  have hG : ∫ ω in (bandK K : Set E), (∑ a, v a * gramSys θ0 K a ω) ^ 2 = G := by
    rw [bandK_eq]; simp only [hsum]; rfl
  rw [hG]
  calc 1 / CQ * ∑ a, v a ^ 2 * ∫ ω in (bandK K : Set E), gramSys θ0 K a ω ^ 2 ≤ 1 / CQ * (CQ * G) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = G := by field_simp

/-- **`ass:nlbeta`(ii), the `b_j` part, for Matérn**: `∫_{1≤|ω|≤K}s_a² ≥ c∫_{1≤|ω|≤K}w_2²` for every `K`, with
`c = β₀²/max(a₀,1)²`. -/
theorem matern_nondeg_b_52t {θ0 : Fin 3 → ℝ} (ha0 : 0 < θ0 1) (hβ0 : 0 < θ0 2) (K : ℝ) :
    θ0 2 ^ 2 / max (θ0 1) 1 ^ 2 * ∫ ω in (bandK K : Set E), GaussianLean.R1.wP 2 ω ^ 2 ≤
      ∫ ω in (bandK K : Set E), gramSys θ0 K 1 ω ^ 2 := by
  rw [← integral_const_mul]
  have hm : 0 < max (θ0 1) 1 := lt_max_of_lt_right one_pos
  refine setIntegral_mono_on ?_ ?_ (closedAnnulus_measurableSet _ _) fun ω hω => ?_
  · refine integrableOn_cont_annulus (F := fun ω => θ0 2 ^ 2 / max (θ0 1) 1 ^ 2 * GaussianLean.R1.wP 2 ω ^ 2) ?_ _ _
    have : (fun ω : E => θ0 2 ^ 2 / max (θ0 1) 1 ^ 2 * GaussianLean.R1.wP 2 ω ^ 2) =
        fun ω => θ0 2 ^ 2 / max (θ0 1) 1 ^ 2 * (1 / ((1 + ‖ω‖) ^ 2) ^ 2) := by
      funext ω; rw [wP2_sq_eq]
    rw [this]; exact continuous_const.mul continuous_wP2_sq
  · refine integrableOn_cont_annulus (F := fun ω => gramSys θ0 K 1 ω ^ 2) ?_ _ _
    simp only [gramSys, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun ω => (add_pos_of_pos_of_nonneg ha0 (sq_nonneg _)).ne').pow 2
  · simp only [gramSys, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [wP2_sq_eq, div_pow, neg_pow_two]
    set m := max (θ0 1) 1
    have hρ := norm_nonneg ω
    have hden : θ0 1 + ‖ω‖ ^ 2 ≤ m * (1 + ‖ω‖) ^ 2 := by
      have h1 : θ0 1 ≤ m := le_max_left _ _
      have h2 : 1 ≤ m := le_max_right _ _
      nlinarith [sq_nonneg ‖ω‖]
    have hd0 : 0 < θ0 1 + ‖ω‖ ^ 2 := by positivity
    have hsq : (θ0 1 + ‖ω‖ ^ 2) ^ 2 ≤ m ^ 2 * ((1 + ‖ω‖) ^ 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hd0.le hden 2
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (θ0 2)]

end MLEJets.Bridge.MaternNlBetaR52t
