import MLEJets.Skeleton.Part3

/-!
# `lem:pc-norm`, stochastic part: change of norming in an expansion

`P3_norming_change` (`MLEJets.Skeleton.Part3`) is the deterministic part of `lem:pc-norm`
(`Δ_h(η*)Δ_h⁻¹ → I`, `Γ(η*) = Γ`).  Here the stochastic part, for random vectors in a normed space:

* `tendstoInMeasure_clm_of_OP`: `‖Aₙ‖ → 0` and `Xₙ = O_P(1)` give `AₙXₙ = o_P(1)`;
* `tendstoInMeasure_clm_of_bdd`: `‖Dₙ‖` bounded and `Yₙ = o_P(1)` give `DₙYₙ = o_P(1)`;
* `pc_norm_score`: with `Dₙ → 1`, `Z*ₙ = O_P(1)`: `DₙZ*ₙ = Z*ₙ + o_P(1)` (`Z_h(η*) = Δ_hΔ_h(η*)⁻¹Z*_h`);
* `pc_norm_expand`: with `Dₙ → 1` (`Dₙ = Δ_h⁻¹Δ_h(η*)`), `Γₙ*⁻¹ → Γ⁻¹`, `Z*ₙ = O_P(1)`, an expansion
  `T*ₙ = Γₙ*⁻¹Z*ₙ + o_P(1)` (`T*ₙ = Δ_h(η*)⁻¹(T_h-ϑ₀)`) gives `DₙT*ₙ = Γ⁻¹(DₙZ*ₙ) + o_P(1)`, i.e.
  `Δ_h⁻¹(T_h-ϑ₀) = Γ⁻¹Z_h(η*) + o_P(1)` (the converse is the same statement with `Dₙ⁻¹`).
-/

namespace MLEJets

open MeasureTheory Filter Topology GaussianLean.Skeleton

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}

lemma ennreal_tendsto_zero_of_real {u : ℕ → ENNReal}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal η) : Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases htop : δ = ⊤
  · exact Eventually.of_forall fun n => htop ▸ le_top
  · have hr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
    filter_upwards [h _ hr] with n hn
    rwa [ENNReal.ofReal_toReal htop] at hn

/-- `‖Aₙ‖ → 0` and `Xₙ = O_P(1)` give `AₙXₙ → 0` in probability. -/
theorem tendstoInMeasure_clm_of_OP {A : ℕ → E →L[ℝ] E} {X : ℕ → Ω → E}
    (hA : Tendsto (fun n => ‖A n‖) atTop (𝓝 0)) (hX : P3OP P X) :
    TendstoInMeasure P (fun n ω => A n (X n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ennreal_tendsto_zero_of_real fun η hη => ?_
  obtain ⟨K, hK⟩ := hX η hη
  have hK1 : 0 < |K| + 1 := by positivity
  have hsmall : ∀ᶠ n in atTop, ‖A n‖ < ε / (|K| + 1) :=
    (hA.eventually (gt_mem_nhds (by positivity))).mono fun n hn => hn
  filter_upwards [hK, hsmall] with n hn hs
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hc; push Not at hc
  have h1 : ‖A n (X n ω)‖ ≤ ‖A n‖ * ‖X n ω‖ := (A n).le_opNorm _
  have h2 : ‖A n‖ * ‖X n ω‖ ≤ ‖A n‖ * (|K| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) (norm_nonneg _)
  have h3 : ‖A n‖ * (|K| + 1) < ε := by rwa [lt_div_iff₀ hK1] at hs
  linarith

/-- `‖Dₙ‖ ≤ B` eventually and `Yₙ → 0` in probability give `DₙYₙ → 0` in probability. -/
theorem tendstoInMeasure_clm_of_bdd {D : ℕ → E →L[ℝ] E} {Y : ℕ → Ω → E} {B : ℝ} (hB : 0 < B)
    (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ B) (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n ω => D n (Y n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY (ε / B) (by positivity))
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hD] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  rw [div_le_iff₀ hB]
  calc ε ≤ ‖D n (Y n ω)‖ := hω
    _ ≤ ‖D n‖ * ‖Y n ω‖ := (D n).le_opNorm _
    _ ≤ B * ‖Y n ω‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = ‖Y n ω‖ * B := mul_comm _ _

/-- Sum of two sequences tending to `0` in probability. -/
theorem tendstoInMeasure_add_zero {Y W : ℕ → Ω → E} (hY : TendstoInMeasure P Y atTop 0)
    (hW : TendstoInMeasure P W atTop 0) : TendstoInMeasure P (fun n ω => Y n ω + W n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY hW ⊢
  intro ε hε
  have h2 := (hY (ε / 2) (by positivity)).add (hW (ε / 2) (by positivity))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hc; push Not at hc
  have := norm_add_le (Y n ω) (W n ω)
  linarith [hc.1, hc.2]

/-- **`lem:pc-norm`, score**: `Dₙ → 1` and `Z*ₙ = O_P(1)` give `DₙZ*ₙ - Z*ₙ → 0` in probability
(`Z_h(η*) = Δ_hΔ_h(η*)⁻¹Z*_h = Z*_h + o_P(1)`). -/
theorem pc_norm_score {D : ℕ → E →L[ℝ] E} {Zs : ℕ → Ω → E} (hD : Tendsto D atTop (𝓝 1))
    (hZ : P3OP P Zs) : TendstoInMeasure P (fun n ω => D n (Zs n ω) - Zs n ω) atTop 0 := by
  have hA : Tendsto (fun n => ‖D n - 1‖) atTop (𝓝 0) := by
    simpa using (hD.sub_const 1).norm
  simpa using tendstoInMeasure_clm_of_OP (X := Zs) hA hZ

/-- **`lem:pc-norm`, expansion**: with `Dₙ → 1`, `Gₙ → G` (`Gₙ = Γₙ(η*)⁻¹`, `G = Γ⁻¹`), `Z*ₙ = O_P(1)` and
`T*ₙ - GₙZ*ₙ → 0` in probability: `DₙT*ₙ - G(DₙZ*ₙ) → 0` in probability. -/
theorem pc_norm_expand {D Gs : ℕ → E →L[ℝ] E} {G : E →L[ℝ] E} {Ts Zs : ℕ → Ω → E}
    (hD : Tendsto D atTop (𝓝 1)) (hG : Tendsto Gs atTop (𝓝 G)) (hZ : P3OP P Zs)
    (hexp : TendstoInMeasure P (fun n ω => Ts n ω - Gs n (Zs n ω)) atTop 0) :
    TendstoInMeasure P (fun n ω => D n (Ts n ω) - G (D n (Zs n ω))) atTop 0 := by
  -- `DT* - G D Z* = D(T* - G*Z*) + (D G* - G D) Z*`
  have hcoef : Tendsto (fun n => ‖D n * Gs n - G * D n‖) atTop (𝓝 0) := by
    have : Tendsto (fun n => D n * Gs n - G * D n) atTop (𝓝 (1 * G - G * 1)) :=
      (hD.mul hG).sub (tendsto_const_nhds.mul hD)
    simpa using this.norm
  have h1 := tendstoInMeasure_clm_of_OP (X := Zs) hcoef hZ
  have hbd : ∀ᶠ n in atTop, ‖D n‖ ≤ ‖(1 : E →L[ℝ] E)‖ + 1 :=
    (hD.norm.eventually (gt_mem_nhds (by linarith : ‖(1 : E →L[ℝ] E)‖ < ‖(1 : E →L[ℝ] E)‖ + 1))).mono
      fun n hn => hn.le
  have h2 := tendstoInMeasure_clm_of_bdd (by positivity) hbd hexp
  have := tendstoInMeasure_add_zero h2 h1
  refine this.congr_left (fun n => ae_of_all _ fun ω => ?_)
  simp only [map_sub, ContinuousLinearMap.mul_def]
  simp

end MLEJets
