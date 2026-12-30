import MLEJets.Bridge.NlBetaAugTransfer_52o

/-!
# `lem:semiaug` for `NlBetaFamily`: the band separation `ass:nlbeta`(iii) for the augmented family

`supp/semipar.tex`, proof of `thm:semipar`(c), branch (iv): "`log(1+th_⋆) = O(K^{-γ'})` on the band of
Assumption `nlbeta`(iii), and `|min{x²,1} − min{y²,1}| ≤ 2|x−y|`, so the left side of Assumption `nlbeta`(iii) changes
by `O(K^{-γ'}) = o((log K)^{-2})`, negligible against `c min{(β−β₀)²,1} ≥ c(log K)^{-2}`".

* `HStar.abs_log_ratio_le_52o`: `|log(1+th_⋆) − log(1+t₀h_⋆)| ≤ (C⋆/m₀) w_{γ'}` for `t, t₀ ∈ [0,1]`;
* `tendsto_log_sq_mul_rpow_52o`: `(log K)² (K/2)^{-γ'} → 0`;
* **`NlBetaFamily.aug_sep_52o`**: `ass:nlbeta`(iii) (in the form of the field `sep` of the 52m package) for the
  working family gives it for the augmented family on `H × [0,1]` with reference `(η₀,t₀)`, constant `c/2`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)

namespace MLEJets.Bridge.HStar

variable {d : ℕ} {γ' : ℝ} (hs : HStar d γ')

/-- `|log(1+th_⋆) − log(1+t₀h_⋆)| ≤ (C⋆/m₀) w_{γ'}` for `t, t₀ ∈ [0,1]`. -/
lemma abs_log_ratio_le_52o (hγ : 0 ≤ γ') {t t0 : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (ω : EuclideanSpace ℝ (Fin d)) :
    |Real.log (1 + t * hs.h ω) - Real.log (1 + t0 * hs.h ω)| ≤ hs.C / hs.m0 * wN γ' ‖ω‖ := by
  have h1 := (hs.one_add_Icc_52o hγ ht ω).1
  have h2 := (hs.one_add_Icc_52o hγ ht0 ω).1
  refine (MLEJets.NlBeta.abs_log_sub_log_le_52o hs.m0_pos h1 h2).trans ?_
  have hd : |1 + t * hs.h ω - (1 + t0 * hs.h ω)| ≤ hs.C * wN γ' ‖ω‖ := by
    have : 1 + t * hs.h ω - (1 + t0 * hs.h ω) = (t - t0) * hs.h ω := by ring
    rw [this, abs_mul]
    have htt : |t - t0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht0.1, ht0.2]
    calc |t - t0| * |hs.h ω| ≤ 1 * (hs.C * wN γ' ‖ω‖) := mul_le_mul htt (hs.bd ω) (abs_nonneg _) zero_le_one
      _ = hs.C * wN γ' ‖ω‖ := one_mul _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hd hs.m0_pos.le

end MLEJets.Bridge.HStar

namespace MLEJets.NlBeta

/-- `(log K)² (K/2)^{-γ'} → 0` for `γ' > 0`. -/
lemma tendsto_log_sq_mul_rpow_52o {γ' : ℝ} (hγ' : 0 < γ') :
    Tendsto (fun K : ℝ => Real.log K ^ 2 * (K / 2) ^ (-γ')) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hγ').tendsto_div_nhds_zero
  have h' := h.const_mul ((2 : ℝ)⁻¹ ^ (-γ'))
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  have e1 : (K / 2) ^ (-γ') = K ^ (-γ') * (2 : ℝ)⁻¹ ^ (-γ') := by
    rw [div_eq_mul_inv, Real.mul_rpow hK.le (by norm_num)]
  have e2 : Real.log K ^ (2 : ℝ) = Real.log K ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1, e2, Real.rpow_neg hK.le, div_eq_mul_inv]
  ring

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ') (t0 : ℝ)
  (ht0 : t0 ∈ Icc (0 : ℝ) 1)

/-- **`ass:nlbeta`(iii) for the augmented family** (`supp/semipar.tex`, proof of `thm:semipar`(c)): the band
separation of the working family on `Θ × H` gives it for the augmented family on `Θ × H × [0,1]`, with reference
nuisance `(η₀,t₀)` and constant `c/2`. On the band `{K/2 ≤ |ω| ≤ K}`, `log(1+th_⋆) − log(1+t₀h_⋆) = O(K^{-γ'})`,
`|min{x²,1} − min{y²,1}| ≤ 2|x−y|`, the band has volume `O(K^d)`, and `K^{-γ'} = o((log K)^{-2})` while
`c min{(β−β₀)²,1} ≥ c(log K)^{-2}`. -/
theorem aug_sep_52o {Θ : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {c : ℝ} (hc : 0 < c) (hγ' : 0 < γ')
    (h : ∀ᶠ K in atTop, ∀ θ ∈ Θ, ∀ η ∈ H, 1 / Real.log K ≤ |θ P.iβ - P.β0| → ∀ a : ℝ,
      c * min ((θ P.iβ - P.β0) ^ 2) 1 ≤
        K ^ (-(d : ℝ)) * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
          min ((P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω - a) ^ 2) 1) :
    ∀ᶠ K in atTop, ∀ θ ∈ Θ, ∀ e ∈ augSet H (Icc (0 : ℝ) 1),
      1 / Real.log K ≤ |θ (P.aug_52o hs hγ t0 ht0).iβ - (P.aug_52o hs hγ t0 ht0).β0| → ∀ a : ℝ,
      c / 2 * min ((θ (P.aug_52o hs hγ t0 ht0).iβ - (P.aug_52o hs hγ t0 ht0).β0) ^ 2) 1 ≤
        K ^ (-(d : ℝ)) * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
          min (((P.aug_52o hs hγ t0 ht0).ℓ θ e ω -
            (P.aug_52o hs hγ t0 ht0).ℓ (P.aug_52o hs hγ t0 ht0).ϑ0 (P.aug_52o hs hγ t0 ht0).η0 ω - a) ^ 2) 1 := by
  set A : ℝ := hs.C / hs.m0 with hA
  set V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal with hV
  have hA0 : 0 ≤ A := div_nonneg hs.C_nonneg hs.m0_pos.le
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set B : ℝ := 2 * A * V with hB
  have hB0 : 0 ≤ B := by positivity
  -- the eventual inequality in `K`
  have hlim : Tendsto (fun K : ℝ => B * (Real.log K ^ 2 * (K / 2) ^ (-γ'))) atTop (𝓝 0) := by
    simpa using (tendsto_log_sq_mul_rpow_52o hγ').const_mul B
  have hev1 : ∀ᶠ K : ℝ in atTop, B * (Real.log K ^ 2 * (K / 2) ^ (-γ')) ≤ c / 2 :=
    hlim.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h, hev1, eventually_gt_atTop (Real.exp 1)] with K hK hK1 hKe θ hθ e he hβ a
  have hK0 : 0 < K := (Real.exp_pos 1).trans hKe
  have hlog1 : 1 < Real.log K := by rw [Real.lt_log_iff_exp_lt hK0]; exact hKe
  have hlog0 : 0 < Real.log K := by linarith
  -- `c min{(β−β₀)²,1} ≥ c(log K)^{-2}`
  set z := θ P.iβ - P.β0 with hz
  have hβ' : 1 / Real.log K ≤ |z| := hβ
  have hmin : (1 / Real.log K) ^ 2 ≤ min (z ^ 2) 1 := by
    refine le_min ?_ ?_
    · have := pow_le_pow_left₀ (by positivity) hβ' 2
      rwa [sq_abs] at this
    · rw [div_pow, one_pow, div_le_one (by positivity)]
      nlinarith
  have hpert : B * (K / 2) ^ (-γ') ≤ c / 2 * min (z ^ 2) 1 := by
    have h1 : B * (K / 2) ^ (-γ') = B * (Real.log K ^ 2 * (K / 2) ^ (-γ')) * (1 / Real.log K) ^ 2 := by
      field_simp
    rw [h1]
    calc B * (Real.log K ^ 2 * (K / 2) ^ (-γ')) * (1 / Real.log K) ^ 2 ≤ c / 2 * (1 / Real.log K) ^ 2 :=
          mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ c / 2 * min (z ^ 2) 1 := mul_le_mul_of_nonneg_left hmin (by linarith)
  -- the band
  set S : Set (EuclideanSpace ℝ (Fin d)) := {ω | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hSsub : S ⊆ closedBall 0 K := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hSfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := K)).ne
      (measure_mono hSsub)
  have hvolS : volume.real S ≤ K ^ d * V := by
    refine (measureReal_mono hSsub measure_closedBall_lt_top.ne).trans (le_of_eq ?_)
    rw [measureReal_def, Measure.addHaar_closedBall volume 0 hK0.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- the two integrands
  set x : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => P.ℓ θ (augP e) ω - P.ℓ P.ϑ0 P.η0 ω - a with hx
  set y : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (P.aug_52o hs hγ t0 ht0).ℓ θ e ω -
    (P.aug_52o hs hγ t0 ht0).ℓ (P.aug_52o hs hγ t0 ht0).ϑ0 (P.aug_52o hs hγ t0 ht0).η0 ω - a with hy
  have hxm : Measurable fun ω => min (x ω ^ 2) 1 :=
    ((((P.meas θ (augP e)).sub (P.meas P.ϑ0 P.η0)).sub_const a).pow_const 2).min measurable_const
  have hym : Measurable fun ω => min (y ω ^ 2) 1 :=
    (((((P.aug_52o hs hγ t0 ht0).meas θ e).sub ((P.aug_52o hs hγ t0 ht0).meas _ _)).sub_const a).pow_const
      2).min measurable_const
  have hbd : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → IntegrableOn (fun ω => min (f ω ^ 2) 1) S := by
    intro f hf
    refine Measure.integrableOn_of_bounded (M := 1) hSfin
      ((hf.pow_const 2).min measurable_const).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hxI : IntegrableOn (fun ω => min (x ω ^ 2) 1) S :=
    hbd x (((P.meas θ (augP e)).sub (P.meas P.ϑ0 P.η0)).sub_const a)
  have hyI : IntegrableOn (fun ω => min (y ω ^ 2) 1) S :=
    hbd y ((((P.aug_52o hs hγ t0 ht0).meas θ e).sub ((P.aug_52o hs hγ t0 ht0).meas _ _)).sub_const a)
  -- pointwise comparison on the band
  have hpt : ∀ ω ∈ S, min (x ω ^ 2) 1 - 2 * A * (K / 2) ^ (-γ') ≤ min (y ω ^ 2) 1 := by
    intro ω hω
    have hyx : y ω - x ω = Real.log (1 + augL e * hs.h ω) - Real.log (1 + t0 * hs.h ω) := by
      simp only [hy, hx, aug_ℓ_52o, aug_ϑ0_52o, aug_η0_52o, augP_J, augL_J]
      ring
    have hg := hs.abs_log_ratio_le_52o hγ he.2 ht0 ω
    have hw : wN γ' ‖ω‖ ≤ (K / 2) ^ (-γ') := by
      unfold wN
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [abs_of_nonneg (norm_nonneg _)]; linarith [hω.1]
    have h2 := abs_min_sq_one_sub_le_52o (x ω) (y ω)
    rw [abs_sub_comm (x ω), hyx] at h2
    have h3 : 2 * |Real.log (1 + augL e * hs.h ω) - Real.log (1 + t0 * hs.h ω)| ≤ 2 * A * (K / 2) ^ (-γ') := by
      have := mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hw hA0)) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h4 := (abs_le.1 (h2.trans h3)).2
    linarith
  have hint : (∫ ω in S, min (x ω ^ 2) 1) - volume.real S * (2 * A * (K / 2) ^ (-γ')) ≤
      ∫ ω in S, min (y ω ^ 2) 1 := by
    have hm := setIntegral_mono_on (f := fun ω => min (x ω ^ 2) 1 - 2 * A * (K / 2) ^ (-γ'))
      (hxI.sub (integrableOn_const hSfin)) hyI hSm hpt
    have he : ∫ ω in S, (min (x ω ^ 2) 1 - 2 * A * (K / 2) ^ (-γ')) =
        (∫ ω in S, min (x ω ^ 2) 1) - ∫ ω in S, (2 * A * (K / 2) ^ (-γ')) :=
      integral_sub (f := fun ω => min (x ω ^ 2) 1) (g := fun _ => 2 * A * (K / 2) ^ (-γ')) hxI
        (integrableOn_const hSfin)
    rw [he, setIntegral_const, smul_eq_mul] at hm
    exact hm
  -- assemble
  have hKd : K ^ (-(d : ℝ)) * K ^ d = 1 := by
    rw [Real.rpow_neg hK0.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hK0 d).ne']
  have hKd0 : 0 ≤ K ^ (-(d : ℝ)) := by positivity
  have hx' : c * min (z ^ 2) 1 ≤ K ^ (-(d : ℝ)) * ∫ ω in S, min (x ω ^ 2) 1 := hK θ hθ (augP e) he.1 hβ a
  have hcorr : K ^ (-(d : ℝ)) * (volume.real S * (2 * A * (K / 2) ^ (-γ'))) ≤ B * (K / 2) ^ (-γ') := by
    have hc0 : 0 ≤ 2 * A * (K / 2) ^ (-γ') := by positivity
    calc K ^ (-(d : ℝ)) * (volume.real S * (2 * A * (K / 2) ^ (-γ')))
        ≤ K ^ (-(d : ℝ)) * ((K ^ d * V) * (2 * A * (K / 2) ^ (-γ'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvolS hc0) hKd0
      _ = (K ^ (-(d : ℝ)) * K ^ d) * (2 * A * V) * (K / 2) ^ (-γ') := by ring
      _ = B * (K / 2) ^ (-γ') := by rw [hKd, one_mul]
  have hmono := mul_le_mul_of_nonneg_left hint hKd0
  rw [mul_sub] at hmono
  show c / 2 * min (z ^ 2) 1 ≤ K ^ (-(d : ℝ)) * ∫ ω in S, min (y ω ^ 2) 1
  linarith

end NlBetaFamily

end MLEJets.NlBeta
