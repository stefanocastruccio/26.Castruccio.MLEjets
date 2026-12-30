import MLEJets.Bridge.NoisyBvmPaper_52h
import MLEJets.Bridge.ThmBvmNoNoise_52h

/-!
# every prior of the paper gives an admissible local prior (`BvMPrior`)

`thm:bvm` / `prop:bvm` take a prior `π(dϑ)π_H(dη)` with `π` having a density on `Θ` that is bounded, continuous and
positive at `ϑ₀`, and `π_H` any probability on `H` (a point mass if the nuisance is fixed). The Lean statements quantify
over local prior densities `pₙ` with `BvMPrior`. This file shows that the paper's priors are among them:

* `bvmPrior_of_density` (generic): for a measurable, nonnegative, bounded density `π` continuous and positive at
  `ϑ₀`, local maps `Dₙ` (measurable, `sup_{‖u‖≤T}‖Dₙu‖ → 0`), measurable bounded local sets `Uₙ` eventually containing
  every ball, and a probability `π_H` carried by `H₁`, the local density `pₙ(u) = 1_{Uₙ}(u) π(ϑ₀ + Dₙu)` (the density of
  `Δₙ⁻¹(ϑ - ϑ₀)` up to the constant Jacobian `det Δₙ`, which cancels in the posterior) is `BvMPrior Uₙ H₁ p π_H`;
* `bvmPrior_of_density_ev`: the same when `Uₙ` is bounded only for all large `n` (density set to `0` for the others);
* `bvmPrior_noNoise_52h`: the no-noise local sets `Uₙ = Δₙ⁻¹(Θ - ϑ₀)` for positive normings `Δₙ → 0`;
* `bvmPrior_noNoise_model_52h`: in the model of the no-noise 52h statements, under `ass:info` (which gives
  `Δₙ > 0` for all large `n` and `Δₙ → 0`), every prior of the paper is admissible on `(𝓜).Uθ`;
* `bvmPrior_noisy_52h`: the measurement-error local sets `noisyLinSet = Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))` with the joint prior
  density of `(ϑ, σ_ε²)` (`Dₙv = Δₙv`, `θ₀ = (ϑ₀, σ₀²)`).

So the hypotheses `BvMPrior …` in `BvMLik'` are met by every prior of the paper (non-vacuity of the conclusions and
faithfulness of the prior class).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set GaussianLean.Skeleton.LK GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

section Generic

variable {q : ℕ} {N : Type*} [MeasurableSpace N]

/-- **A paper prior gives an admissible local prior** (generic form). -/
theorem bvmPrior_of_density {π : (Fin q → ℝ) → ℝ} (hπm : Measurable π) (hπ0 : ∀ θ, 0 ≤ π θ)
    {B : ℝ} (hπB : ∀ θ, π θ ≤ B) {θ₀ : Fin q → ℝ} (hπc : ContinuousAt π θ₀) (hπpos : 0 < π θ₀)
    {D : ℕ → (Fin q → ℝ) → (Fin q → ℝ)} (hDm : ∀ n, Measurable (D n))
    (hD : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ‖D n u‖ ≤ ε)
    {U : ℕ → Set (Fin q → ℝ)} (hUm : ∀ n, MeasurableSet (U n)) (hUb : ∀ n, Bornology.IsBounded (U n))
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    {H₁ : Set N} {πH : Measure N} [IsProbabilityMeasure πH] (hπH : πH H₁ᶜ = 0) :
    BvMPrior U H₁ (fun n u => (U n).indicator (fun u => π (θ₀ + D n u)) u) πH := by
  refine ⟨⟨π θ₀, B, AsymptoticStats.priorLocal_of_continuousAt hπc hπpos hD hU, fun n u => ⟨?_, ?_⟩⟩,
    fun n u hu => Set.indicator_of_notMem hu _, fun n => ?_, inferInstance, hπH⟩
  · exact Set.indicator_nonneg (fun u _ => hπ0 _) u
  · show (U n).indicator (fun u => π (θ₀ + D n u)) u ≤ B
    by_cases hu : u ∈ U n
    · rw [Set.indicator_of_mem hu]; exact hπB _
    · rw [Set.indicator_of_notMem hu]; exact (hπ0 θ₀).trans (hπB θ₀)
  · have hf : Measurable fun u => π (θ₀ + D n u) := hπm.comp (measurable_const.add (hDm n))
    refine (integrable_indicator_iff (hUm n)).2 ?_
    refine Measure.integrableOn_of_bounded (M := B) (hUb n).measure_lt_top.ne hf.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hπ0 _)]; exact hπB _

/-- `bvmPrior_of_density` when the local sets are only known to be bounded for all large `n` (`G n`): the paper's
local density is used for those `n` and `0` for the finitely many others (which changes no asymptotic conclusion). -/
theorem bvmPrior_of_density_ev {π : (Fin q → ℝ) → ℝ} (hπm : Measurable π) (hπ0 : ∀ θ, 0 ≤ π θ)
    {B : ℝ} (hπB : ∀ θ, π θ ≤ B) {θ₀ : Fin q → ℝ} (hπc : ContinuousAt π θ₀) (hπpos : 0 < π θ₀)
    {D : ℕ → (Fin q → ℝ) → (Fin q → ℝ)} (hDm : ∀ n, Measurable (D n))
    (hD : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ‖D n u‖ ≤ ε)
    {U : ℕ → Set (Fin q → ℝ)} (hUm : ∀ n, MeasurableSet (U n)) {G : ℕ → Prop} [DecidablePred G]
    (hG : ∀ᶠ n in atTop, G n) (hUb : ∀ n, G n → Bornology.IsBounded (U n))
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    {H₁ : Set N} {πH : Measure N} [IsProbabilityMeasure πH] (hπH : πH H₁ᶜ = 0) :
    BvMPrior U H₁ (fun n u => if G n then (U n).indicator (fun u => π (θ₀ + D n u)) u else 0) πH := by
  obtain ⟨hp₀, hloc⟩ := AsymptoticStats.priorLocal_of_continuousAt hπc hπpos hD hU
  refine ⟨⟨π θ₀, B, ⟨hp₀, fun T δ hδ => ?_⟩, fun n u => ?_⟩, fun n u hu => ?_, fun n => ?_, inferInstance, hπH⟩
  · filter_upwards [hloc T δ hδ, hG] with n hn hGn u hu
    simp only [if_pos hGn]; exact hn u hu
  · by_cases hGn : G n
    · simp only [if_pos hGn]
      refine ⟨Set.indicator_nonneg (fun u _ => hπ0 _) u, ?_⟩
      by_cases hu : u ∈ U n
      · rw [Set.indicator_of_mem hu]; exact hπB _
      · rw [Set.indicator_of_notMem hu]; exact (hπ0 θ₀).trans (hπB θ₀)
    · simp only [if_neg hGn]; exact ⟨le_rfl, (hπ0 θ₀).trans (hπB θ₀)⟩
  · by_cases hGn : G n
    · simp only [if_pos hGn]; exact Set.indicator_of_notMem hu _
    · simp only [if_neg hGn]
  · by_cases hGn : G n
    · simp only [if_pos hGn]
      have hf : Measurable fun u => π (θ₀ + D n u) := hπm.comp (measurable_const.add (hDm n))
      refine (integrable_indicator_iff (hUm n)).2 ?_
      refine Measure.integrableOn_of_bounded (M := B) (hUb n hGn).measure_lt_top.ne hf.aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hπ0 _)]; exact hπB _
    · simp only [if_neg hGn]; exact integrable_zero _ _ _

end Generic

section NoNoise

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} [MeasurableSpace N]

/-- **No noise**: the paper's prior density `π` on `Θ` (measurable, nonnegative, bounded, continuous and positive at
`ϑ₀`) gives `BvMPrior` on `Uₙ = Δₙ⁻¹(Θ - ϑ₀)` (`P1ScoreFamily.locSet`), for any compact `Θ ∈ 𝓝ϑ₀`, positive
normings `Δₙ → 0`, and any nuisance probability carried by `H₁`. -/
theorem bvmPrior_noNoise_52h (P : P1ScoreFamily q N d) {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘ : Θ ∈ 𝓝 P.θ0) {π : (Fin q → ℝ) → ℝ} (hπm : Measurable π) (hπ0 : ∀ θ, 0 ≤ π θ) {B : ℝ}
    (hπB : ∀ θ, π θ ≤ B) (hπc : ContinuousAt π P.θ0) (hπpos : 0 < π P.θ0)
    {H₁ : Set N} {πH : Measure N} [IsProbabilityMeasure πH] (hπH : πH H₁ᶜ = 0) :
    BvMPrior (P.locSet Δ Θ) H₁
      (fun n u => (P.locSet Δ Θ n).indicator (fun u => π (P.θ0 + fun a => Δ n a * u a)) u) πH := by
  have hp : ∀ n, Continuous fun u : Fin q → ℝ => p3Loc P.θ0 (Δ n) u := fun n => by unfold p3Loc; fun_prop
  refine bvmPrior_of_density (D := fun n u a => Δ n a * u a) hπm hπ0 hπB hπc hπpos (fun n => by fun_prop)
    ?_ (fun n => (hΘc.isClosed.preimage (hp n)).measurableSet) (fun n => ?_)
    (P.balls_locSet hΔ0 hΘ) hπH
  · intro T ε hε
    have hT : 0 < |T| + 1 := by positivity
    have hev : ∀ᶠ n in atTop, ∀ a, |Δ n a| ≤ ε / (|T| + 1) := by
      rw [eventually_all]; intro a
      exact (Metric.tendsto_nhds.1 (hΔ0 a) _ (div_pos hε hT)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn; exact hn.le
    filter_upwards [hev] with n hn u hu
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun a => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hua : |u a| ≤ |T| + 1 := ((norm_le_pi_norm u a).trans hu).trans ((le_abs_self T).trans (by linarith))
    calc |Δ n a| * |u a| ≤ ε / (|T| + 1) * (|T| + 1) :=
          mul_le_mul (hn a) hua (abs_nonneg _) (div_nonneg hε.le hT.le)
      _ = ε := by field_simp
  · obtain ⟨Kc, hKc, hsub, -⟩ := P.locSet_sub_compact (fun a => hΔ n a) hΘc
    exact hKc.isBounded.subset hsub

end NoNoise

section NoNoiseModel

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

open Classical in
include hΘc in
/-- **No noise, in the model of the 52h statements**: under `ass:info` (`hinfo`, with `Kₙ → ∞`, `2γ_a ≤ d`), every
prior density `π` of the paper (measurable, nonnegative, bounded, continuous and positive at `ϑ₀`) and every nuisance
probability carried by `H₁` give an admissible local prior on `Uₙ = Δₙ⁻¹(Θ - ϑ₀)`: the density of `Δₙ⁻¹(ϑ - ϑ₀)`
(`π(ϑ₀ + Δₙu)` on `Uₙ`, up to the constant Jacobian) for all `n` with `Δₙ > 0` — all large `n` — and `0` for the
finitely many others. So `thm_bvm_nonoise_paper_52h` etc. apply to every prior of the paper. -/
theorem bvmPrior_noNoise_model_52h (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    [MeasurableSpace N] (hinfo : InfoAss (𝓜)) {π : (Fin q → ℝ) → ℝ} (hπm : Measurable π)
    (hπ0 : ∀ θ, 0 ≤ π θ) {B : ℝ} (hπB : ∀ θ, π θ ≤ B) (hπc : ContinuousAt π P.θ0) (hπpos : 0 < π P.θ0)
    {H₁ : Set N} {πH : Measure N} [IsProbabilityMeasure πH] (hπH : πH H₁ᶜ = 0) :
    BvMPrior (𝓜).Uθ H₁ (fun n u => if ∀ a, 0 < (Pe).Δn K x hx n a then
      ((𝓜).Uθ n).indicator (fun u => π (P.θ0 + fun a => (Pe).Δn K x hx n a * u a)) u else 0) πH := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := (Pe).Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => (Pe).info_scale K x hx ((Pe).Δn K x hx) n (Pe).η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ a, Tendsto (fun n => (Pe).Δn K x hx n a) atTop (𝓝 0) := hnorm.2.1
  obtain ⟨⟨c, hc, hdiag⟩, _, _⟩ := hinfo
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < (𝓜).Jm n a := by
    rw [eventually_all]; intro a; exact (hJ a).eventually_gt_atTop 0
  have hG : ∀ᶠ n in atTop, ∀ a, 0 < (Pe).Δn K x hx n a := by
    filter_upwards [hdiag, hJpos] with n h1 h2 a
    have hI : 0 < (𝓜).I n a a := lt_of_lt_of_le (mul_pos hc (h2 a)) (h1 a)
    show 0 < 1 / √((𝓜).I n a a)
    positivity
  have hp : ∀ n, Continuous fun u : Fin q → ℝ => p3Loc P.θ0 ((Pe).Δn K x hx n) u := fun n => by
    unfold p3Loc; fun_prop
  refine bvmPrior_of_density_ev (D := fun n u a => (Pe).Δn K x hx n a * u a) hπm hπ0 hπB hπc hπpos
    (fun n => by fun_prop) ?_ (fun n => (hΘc.isClosed.preimage (hp n)).measurableSet) hG
    (fun n hGn => ?_) ((Pe).balls_locSet hΔ0 hΘ) hπH
  · intro T ε hε
    have hT : 0 < |T| + 1 := by positivity
    have hev : ∀ᶠ n in atTop, ∀ a, |(Pe).Δn K x hx n a| ≤ ε / (|T| + 1) := by
      rw [eventually_all]; intro a
      exact (Metric.tendsto_nhds.1 (hΔ0 a) _ (div_pos hε hT)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn; exact hn.le
    filter_upwards [hev] with n hn u hu
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun a => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hua : |u a| ≤ |T| + 1 := ((norm_le_pi_norm u a).trans hu).trans ((le_abs_self T).trans (by linarith))
    calc |(Pe).Δn K x hx n a| * |u a| ≤ ε / (|T| + 1) * (|T| + 1) :=
          mul_le_mul (hn a) hua (abs_nonneg _) (div_nonneg hε.le hT.le)
      _ = ε := by field_simp
  · obtain ⟨Kc, hKc, hsub, -⟩ := (Pe).locSet_sub_compact hGn hΘc
    exact hKc.isBounded.subset hsub

end NoNoiseModel

section Noisy

variable {q r d : ℕ}

/-- **Measurement error**: the paper's joint prior density `π` of `(ϑ, σ_ε²)` on `Θ × S` (as a function on
`ℝ^{q+1}`, last coordinate `σ_ε²`; measurable, nonnegative, bounded, continuous and positive at `(ϑ₀, σ₀²)`) gives
`BvMPrior` on the paper's local sets `noisyLinSet Θ S = Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))`, for compact `Θ ∈ 𝓝ϑ₀`, compact
`S ∈ 𝓝σ₀²`, positive normings `Δₙ → 0`, and any nuisance probability carried by `H₁`. -/
theorem bvmPrior_noisy_52h (P : P1ScoreFamily q (P2Vec r) d) {Δ : ℕ → Fin (q + 1) → ℝ} (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {σ0sq : ℝ} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘ : Θ ∈ 𝓝 P.θ0) {S : Set ℝ} (hSc : IsCompact S) (hS0 : S ∈ 𝓝 σ0sq)
    {π : (Fin (q + 1) → ℝ) → ℝ} (hπm : Measurable π) (hπ0 : ∀ θ, 0 ≤ π θ) {B : ℝ} (hπB : ∀ θ, π θ ≤ B)
    (hπc : ContinuousAt π (Fin.snoc P.θ0 σ0sq)) (hπpos : 0 < π (Fin.snoc P.θ0 σ0sq))
    {H₁ : Set (P2Vec r)} {πH : Measure (P2Vec r)} [IsProbabilityMeasure πH] (hπH : πH H₁ᶜ = 0) :
    BvMPrior (P.noisyLinSet Δ σ0sq Θ S) H₁
      (fun n v => (P.noisyLinSet Δ σ0sq Θ S n).indicator
        (fun v => π (Fin.snoc P.θ0 σ0sq + fun a => Δ n a * v a)) v) πH := by
  refine bvmPrior_of_density (D := fun n v a => Δ n a * v a) hπm hπ0 hπB hπc hπpos (fun n => by fun_prop)
    ?_ (fun n => (P.isCompact_noisyLinSet Δ hΔ σ0sq hΘc hSc n).isClosed.measurableSet)
    (fun n => (P.isCompact_noisyLinSet Δ hΔ σ0sq hΘc hSc n).isBounded)
    (P.balls_noisyLinSet Δ hΔ0 hΘ hS0) hπH
  intro T ε hε
  have hT : 0 < |T| + 1 := by positivity
  have hev : ∀ᶠ n in atTop, ∀ a, |Δ n a| ≤ ε / (|T| + 1) := by
    rw [eventually_all]; intro a
    exact (Metric.tendsto_nhds.1 (hΔ0 a) _ (div_pos hε hT)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero] at hn; exact hn.le
  filter_upwards [hev] with n hn u hu
  refine (pi_norm_le_iff_of_nonneg hε.le).2 fun a => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hua : |u a| ≤ |T| + 1 := ((norm_le_pi_norm u a).trans hu).trans ((le_abs_self T).trans (by linarith))
  calc |Δ n a| * |u a| ≤ ε / (|T| + 1) * (|T| + 1) :=
        mul_le_mul (hn a) hua (abs_nonneg _) (div_nonneg hε.le hT.le)
    _ = ε := by field_simp

end Noisy

end MLEJets.Bridge
