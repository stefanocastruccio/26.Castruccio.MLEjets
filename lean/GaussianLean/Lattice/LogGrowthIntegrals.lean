import GaussianLean.Lattice.RadialOrders

/-!
# Logarithmic growth of critical radial integrals (polar coordinates)

For an additive Haar measure `μ` on a finite-dimensional real normed space `E` of dimension `n ≥ 1`, with
`V = μ(B(0,1))` (so `|S^{n-1}| = nV`):

* `rpow_neg_sub_le_add_rpow_neg`: the Bernoulli-type bound `s^{-p} - pcs^{-p-1} ≤ (c+s)^{-p}` (`s > 0`, `c, p ≥ 0`);
* `abs_integral_ball_add_sq_sub_log_le`: **`|∫_{|x|<1}(c+|x|²)^{-n/2} dμ - (nV/2)log(1/c)| ≤ V(1+n²)`** for
  `0 < c ≤ 1` (split at `|x| = √c`; on the annulus compare with `|x|^{-n}`, `integral_annulus_inv_dim`);
* `tendsto_integral_ball_add_sq_div_log`: hence `∫_{|x|<1}(c+|x|²)^{-n/2} / log(1/c) → nV/2` as `c → 0⁺`;
* `log_le_integral_annulus_wpow`: **`(nV/2ⁿ) log R ≤ ∫_{1≤|x|<R}(1+|x|)^{-n} dμ`** for `R ≥ 1` (the critical order
  `w_{n/2}²` grows logarithmically).

All class 1. Used for Example `ex:matern` (`d = 4`: `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`) and the boundary order
`γ = d/2` of `lem:pc-env` in the MLE-jets paper.
-/

set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Metric Set Real Filter
open scoped Topology

/-- **Bernoulli-type lower bound**: `s^{-p} - pcs^{-p-1} ≤ (c+s)^{-p}` for `s > 0`, `c ≥ 0`, `p ≥ 0`. -/
lemma rpow_neg_sub_le_add_rpow_neg {s c p : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hp : 0 ≤ p) :
    s ^ (-p) - p * c * s ^ (-p - 1) ≤ (c + s) ^ (-p) := by
  set t := c / s with ht_def
  have ht : 0 ≤ t := div_nonneg hc hs.le
  have h1t : 0 < 1 + t := by linarith
  have e1 : c + s = s * (1 + t) := by simp only [t]; field_simp; ring
  have e2 : (c + s) ^ (-p) = s ^ (-p) * (1 + t) ^ (-p) := by rw [e1, mul_rpow hs.le h1t.le]
  have hl : Real.log (1 + t) ≤ t := by have := Real.log_le_sub_one_of_pos h1t; linarith
  have hb : 1 - p * t ≤ (1 + t) ^ (-p) := by
    rw [rpow_def_of_pos h1t]
    have := add_one_le_exp (Real.log (1 + t) * -p)
    nlinarith [mul_nonneg hp (sub_nonneg.2 hl)]
  have e3 : p * c * s ^ (-p - 1) = s ^ (-p) * (p * t) := by
    rw [rpow_sub_one hs.ne']; simp only [t]; field_simp
  rw [e2, e3]
  have h0 := rpow_nonneg hs.le (-p)
  nlinarith [mul_le_mul_of_nonneg_left hb h0]

/-- `(r²)^b = r^{2b}` for `r ≥ 0`. -/
lemma sq_rpow_eq {r : ℝ} (hr : 0 ≤ r) (b : ℝ) : (r ^ 2) ^ b = r ^ (2 * b) := by
  rw [← rpow_natCast r 2, ← rpow_mul hr]; norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma integrableOn_ball_add_sq_rpow {c : ℝ} (hc : 0 < c) (p r : ℝ) :
    IntegrableOn (fun x : E => (c + ‖x‖ ^ 2) ^ (-p)) (ball (0 : E) r) μ := by
  have hcont : Continuous fun x : E => (c + ‖x‖ ^ 2) ^ (-p) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (add_pos_of_pos_of_nonneg hc (sq_nonneg _)).ne'
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) r)).mono_set ball_subset_closedBall

/-- **Logarithmic growth, polar coordinates**: for `0 < c ≤ 1`,
`|∫_{|x|<1}(c+|x|²)^{-n/2} dμ - (nV/2) log(1/c)| ≤ V(1+n²)`, `n = dim E`, `V = μ(B(0,1))`. -/
theorem abs_integral_ball_add_sq_sub_log_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    |∫ x in ball (0 : E) 1, (c + ‖x‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) / 2)) ∂μ -
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) / 2 * Real.log (1 / c)| ≤
      μ.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) ^ 2) := by
  set n := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  set p : ℝ := (n : ℝ) / 2 with hp_def
  have hp : 0 ≤ p := by positivity
  set φ : E → ℝ := fun x => (c + ‖x‖ ^ 2) ^ (-p)
  set ρ := √c
  have hρ : 0 < ρ := Real.sqrt_pos.2 hc0
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.2 hc1
  have hρ2 : ρ ^ 2 = c := Real.sq_sqrt hc0.le
  have hV : 0 ≤ V := measureReal_nonneg
  have hint := integrableOn_ball_add_sq_rpow μ hc0 p 1
  have hsub1 : ball (0 : E) ρ ⊆ ball 0 1 := ball_subset_ball hρ1
  have hsub2 : (annulus ρ 1 : Set E) ⊆ ball 0 1 := fun x hx => mem_ball_zero_iff.2 hx.2
  have hU : ball (0 : E) 1 = ball 0 ρ ∪ annulus ρ 1 := by
    ext x
    simp only [mem_union, mem_ball_zero_iff]
    constructor
    · intro hx
      by_cases h : ‖x‖ < ρ
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.1 h, hx⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hD : Disjoint (ball (0 : E) ρ) (annulus ρ 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
    have h2 : ρ ≤ ‖x‖ := hx'.1
    linarith
  have hI : ∫ x in ball (0 : E) 1, φ x ∂μ = (∫ x in ball (0 : E) ρ, φ x ∂μ) + ∫ x in annulus ρ 1, φ x ∂μ := by
    rw [hU]
    exact setIntegral_union hD (measurableSet_annulus ρ 1) (hint.mono_set hsub1) (hint.mono_set hsub2)
  -- the inner ball: `0 ≤ I₁ ≤ V`
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by positivity
  have hI1 : 0 ≤ ∫ x in ball (0 : E) ρ, φ x ∂μ := setIntegral_nonneg measurableSet_ball fun x _ => hφ0 x
  have hI1' : ∫ x in ball (0 : E) ρ, φ x ∂μ ≤ V := by
    have hle : ∫ x in ball (0 : E) ρ, φ x ∂μ ≤ ∫ x in ball (0 : E) ρ, c ^ (-p) ∂μ :=
      setIntegral_mono_on (hint.mono_set hsub1) (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
        fun x _ => rpow_le_rpow_of_nonpos hc0 (by nlinarith [norm_nonneg x]) (by linarith)
    have hvol : μ.real (ball (0 : E) ρ) = ρ ^ n * V := by
      rw [measureReal_def, Measure.addHaar_ball μ 0 hρ.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      rfl
    have hρn : ρ ^ n * c ^ (-p) = 1 := by
      rw [show ρ ^ n = c ^ p by
        show (√c) ^ n = c ^ p
        rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hc0.le]; congr 1; simp only [p]; ring,
        rpow_neg hc0.le, mul_inv_cancel₀ (rpow_pos_of_pos hc0 _).ne']
    rw [setIntegral_const, hvol, smul_eq_mul] at hle
    calc _ ≤ ρ ^ n * V * c ^ (-p) := hle
      _ = V := by rw [mul_comm (ρ ^ n) V, mul_assoc, hρn, mul_one]
  -- the annulus
  have hlog : Real.log (1 / ρ) = Real.log (1 / c) / 2 := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_sqrt hc0.le]; ring
  have hA0 := integral_annulus_inv_dim μ hρ hρ1
  rw [hlog] at hA0
  have hiA : IntegrableOn (fun x : E => ‖x‖ ^ (-(n : ℝ))) (annulus ρ 1) μ :=
    integrableOn_annulus_rpow μ hρ (by positivity)
  have hiB : IntegrableOn (fun x : E => ‖x‖ ^ (-((n : ℝ) + 2))) (annulus ρ 1) μ :=
    integrableOn_annulus_rpow μ hρ (by positivity)
  have hnorm : ∀ x ∈ (annulus ρ 1 : Set E), 0 < ‖x‖ := fun x hx => lt_of_lt_of_le hρ hx.1
  have hup : ∫ x in annulus ρ 1, φ x ∂μ ≤ ∫ x in annulus ρ 1, ‖x‖ ^ (-(n : ℝ)) ∂μ := by
    refine setIntegral_mono_on (hint.mono_set hsub2) hiA (measurableSet_annulus ρ 1) fun x hx => ?_
    have hx := hnorm x hx
    calc φ x ≤ (‖x‖ ^ 2) ^ (-p) := rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = ‖x‖ ^ (-(n : ℝ)) := by rw [sq_rpow_eq (norm_nonneg x)]; congr 1; simp only [p]; ring
  have hB := integral_annulus_rpow μ (γ := ((n : ℝ) + 2) / 2) hρ hρ1 (by intro h; linarith)
  rw [show -2 * (((n : ℝ) + 2) / 2) = -((n : ℝ) + 2) by ring,
    show (n : ℝ) - 2 * (((n : ℝ) + 2) / 2) = -2 by ring, one_rpow, rpow_neg hρ.le, rpow_two, hρ2] at hB
  have hlow : ∫ x in annulus ρ 1, (‖x‖ ^ (-(n : ℝ)) - p * c * ‖x‖ ^ (-((n : ℝ) + 2))) ∂μ ≤
      ∫ x in annulus ρ 1, φ x ∂μ := by
    refine setIntegral_mono_on (hiA.sub (hiB.const_mul _)) (hint.mono_set hsub2) (measurableSet_annulus ρ 1)
      fun x hx => ?_
    have hx := hnorm x hx
    have := rpow_neg_sub_le_add_rpow_neg (s := ‖x‖ ^ 2) (by positivity) hc0.le hp
    rw [sq_rpow_eq (norm_nonneg x), sq_rpow_eq (norm_nonneg x)] at this
    convert this using 3 <;> simp only [p] <;> ring_nf
  rw [integral_sub hiA (hiB.const_mul _), integral_const_mul, hA0, hB] at hlow
  rw [hA0] at hup
  have hK : p * c * (n * V * ((1 - c⁻¹) / -2)) = n ^ 2 * V * (1 - c) / 4 := by
    simp only [p]; field_simp; ring
  rw [hK] at hlow
  have hK' : n ^ 2 * V * (1 - c) / 4 ≤ n ^ 2 * V := by
    have : 0 ≤ (n : ℝ) ^ 2 * V := by positivity
    nlinarith
  change |∫ x in ball (0 : E) 1, φ x ∂μ - n * V / 2 * Real.log (1 / c)| ≤ V * (1 + (n : ℝ) ^ 2)
  rw [hI, abs_sub_le_iff]
  have e : (n : ℝ) * V * (Real.log (1 / c) / 2) = n * V / 2 * Real.log (1 / c) := by ring
  constructor <;> nlinarith

/-- **`∫_{|x|<1}(c+|x|²)^{-n/2} dμ / log(1/c) → nV/2`** as `c → 0⁺`. -/
theorem tendsto_integral_ball_add_sq_div_log :
    Tendsto (fun c : ℝ => (∫ x in ball (0 : E) 1, (c + ‖x‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) / 2)) ∂μ) /
      Real.log (1 / c)) (𝓝[>] 0) (𝓝 (Module.finrank ℝ E * μ.real (ball (0 : E) 1) / 2)) := by
  set n := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  set K := V * (1 + (n : ℝ) ^ 2)
  have hL : Tendsto (fun c : ℝ => Real.log (1 / c)) (𝓝[>] 0) atTop := by
    simp_rw [one_div]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c ≤ 1 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun c hc => ⟨hc.1, hc.2.le⟩
  have hsmall : Tendsto (fun c : ℝ => K / Real.log (1 / c)) (𝓝[>] 0) (𝓝 0) := hL.const_div_atTop K
  have hdiff : Tendsto (fun c : ℝ => (∫ x in ball (0 : E) 1, (c + ‖x‖ ^ 2) ^ (-((n : ℝ) / 2)) ∂μ) /
      Real.log (1 / c) - n * V / 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hev, hL.eventually_gt_atTop 0] with c hc hl
    rw [Real.norm_eq_abs, show (∫ x in ball (0 : E) 1, (c + ‖x‖ ^ 2) ^ (-((n : ℝ) / 2)) ∂μ) / Real.log (1 / c) -
        n * V / 2 = ((∫ x in ball (0 : E) 1, (c + ‖x‖ ^ 2) ^ (-((n : ℝ) / 2)) ∂μ) -
          n * V / 2 * Real.log (1 / c)) / Real.log (1 / c) by field_simp, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (abs_integral_ball_add_sq_sub_log_le μ hc.1 hc.2) hl.le
  simpa using hdiff.add_const (n * V / 2)

/-- **The critical order grows logarithmically**: `(nV/2ⁿ) log R ≤ ∫_{1≤|x|<R}(1+|x|)^{-n} dμ` for `R ≥ 1`. -/
theorem log_le_integral_annulus_wpow {R : ℝ} (hR : 1 ≤ R) :
    Module.finrank ℝ E * μ.real (ball (0 : E) 1) / 2 ^ Module.finrank ℝ E * Real.log R ≤
      ∫ x in annulus 1 R, (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) ∂μ := by
  set n := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  have hA := integral_annulus_inv_dim μ one_pos hR
  rw [div_one] at hA
  have hsub : (annulus 1 R : Set E) ⊆ closedBall 0 R := fun x hx =>
    mem_closedBall_zero_iff.2 (le_of_lt hx.2)
  have hcont : Continuous fun x : E => (1 + ‖x‖) ^ (-(n : ℝ)) :=
    (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  have hi1 : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-(n : ℝ))) (annulus 1 R) μ :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set hsub
  have hi2 : IntegrableOn (fun x : E => (2 : ℝ) ^ (-(n : ℝ)) * ‖x‖ ^ (-(n : ℝ))) (annulus 1 R) μ :=
    (integrableOn_annulus_rpow μ one_pos (by positivity)).const_mul _
  have hle : ∫ x in annulus 1 R, (2 : ℝ) ^ (-(n : ℝ)) * ‖x‖ ^ (-(n : ℝ)) ∂μ ≤
      ∫ x in annulus 1 R, (1 + ‖x‖) ^ (-(n : ℝ)) ∂μ := by
    refine setIntegral_mono_on hi2 hi1 (measurableSet_annulus 1 R) fun x hx => ?_
    have hx1 : (1 : ℝ) ≤ ‖x‖ := hx.1
    rw [← mul_rpow (by norm_num) (norm_nonneg x)]
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp)
  rw [integral_const_mul, hA] at hle
  have e : (2 : ℝ) ^ (-(n : ℝ)) = 1 / 2 ^ n := by rw [rpow_neg (by norm_num), rpow_natCast, one_div]
  rw [e] at hle
  calc (n : ℝ) * V / 2 ^ n * Real.log R = 1 / 2 ^ n * (n * V * Real.log R) := by ring
    _ ≤ _ := hle

/-- `∫_{1≤|x|<R}(1+|x|)^{-n} dμ → ∞` as `R → ∞`. -/
theorem tendsto_integral_annulus_wpow_atTop :
    Tendsto (fun R : ℝ => ∫ x in annulus 1 R, (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) ∂μ) atTop atTop := by
  have hV : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hn : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hc : 0 < (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) / 2 ^ Module.finrank ℝ E := by positivity
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun R hR => log_le_integral_annulus_wpow μ hR) ?_
  exact Real.tendsto_log_atTop.const_mul_atTop hc

/-- `|B₁| = π²/2` in `ℝ⁴` (round-26 merge; was in `MLEJets/GammaSD4Log`). -/
lemma volume_real_ball_euclid_four : volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) = π ^ 2 / 2 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) (0 : EuclideanSpace ℝ (Fin 4)) 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat]
  exact ENNReal.toReal_ofReal (by positivity)

end GaussianLean
