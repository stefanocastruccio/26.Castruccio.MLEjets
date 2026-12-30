import MLEJets.SecondLimitStep4

/-!
# The tail estimate of Step 4 of `prop:secondlimit`

`b_h(ω,η) = {s_h(ω)-s_h(η)}²k_h(ω,η)`, `k_h = |Π_h|²`. From the localisation of the kernel at radius `|ω|^{1/2}`, the local
Lipschitz bound of the scores and the pointwise limits: `lim_ρ limsup_h ∫_{|ω|>ρ}∫b_h = 0` (`sl_tail_58e`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The inputs of the tail estimate. `δ h ω η` is the distance of `ω - η` to the dual lattice. -/
structure SlTail_58e {ι : Type*} (l : Filter ι) (s : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (pd : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (kD : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (pdD : EuclideanSpace ℝ (Fin d) → ℝ)
    (Cs Ck C₀ A ρ₀ : ℝ) : Prop where
  Cs_nn : 0 ≤ Cs
  A_nn : 0 ≤ A
  k_nn : ∀ h z, 0 ≤ k h z
  k_bdd : ∀ h z, k h z ≤ Ck
  k_meas : ∀ h, Measurable (k h)
  k_sym : ∀ h ω η, k h (ω, η) = k h (η, ω)
  s_meas : ∀ h, Measurable (s h)
  δ_meas : ∀ h, Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => δ h z.1 z.2
  δ_nn : ∀ h ω η, 0 ≤ δ h ω η
  δ_sym : ∀ h ω η, δ h ω η = δ h η ω
  marg : ∀ h ω, Integrable (fun η => k h (ω, η)) ∧ ∫ η, k h (ω, η) = pd h ω
  pd_le : ∀ h ω, pd h ω ≤ C₀
  score : ∀ h ω, s h ω ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ))
  loc : ∀ h ω, ρ₀ ≤ ‖ω‖ → ∫⁻ η, {η | √‖ω‖ < δ h ω η}.indicator (fun η => ENNReal.ofReal (k h (ω, η))) η ≤
    ENNReal.ofReal (A * (1 + ‖ω‖) ^ (-(1 / 4 : ℝ)))
  lip : ∀ h ω η, ρ₀ ≤ ‖ω‖ → k h (ω, η) ≠ 0 → δ h ω η ≤ ‖ω‖ / 2 →
    (s h ω - s h η) ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-((d : ℝ) + 2)) * δ h ω η ^ 2
  tri : ∀ h ω η, k h (ω, η) ≠ 0 → ‖η‖ ≤ ‖ω‖ + δ h ω η
  lim_k : ∀ z, Tendsto (fun h => k h z) l (𝓝 (kD z))
  lim_pd : ∀ ω, Tendsto (fun h => pd h ω) l (𝓝 (pdD ω))
  margD : ∀ ω, Integrable (fun η => kD (ω, η)) ∧ ∫ η, kD (ω, η) = pdD ω

variable {ι : Type*} {l : Filter ι} {s : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {k : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {pd : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {kD : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {pdD : EuclideanSpace ℝ (Fin d) → ℝ}
    {Cs Ck C₀ A ρ₀ : ℝ}

/-- `J(r) = ∫_{|ω|>r}(1+|ω|)^{-(d+1/4)}dω`. -/
def tailJ_58e (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω : EuclideanSpace ℝ (Fin d), {ω : EuclideanSpace ℝ (Fin d) | r < ‖ω‖}.indicator
    (fun ω => ENNReal.ofReal ((1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)))) ω

lemma meas_gt_58e (r : ℝ) : MeasurableSet {ω : E | r < ‖ω‖} := measurableSet_lt measurable_const measurable_norm

lemma tail_tendsto_58e {g : E → ℝ≥0∞} (hg : ∫⁻ ω, g ω ≠ ⊤) (hgm : Measurable g) :
    Tendsto (fun r : ℝ => ∫⁻ ω, {ω : E | r < ‖ω‖}.indicator g ω) atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure E)) (l := (atTop : Filter ℝ))
    (F := fun r ω => {ω : E | r < ‖ω‖}.indicator g ω) (f := fun _ => 0) g
    (Eventually.of_forall fun r => hgm.indicator (meas_gt_58e r))
    (Eventually.of_forall fun r => ae_of_all _ fun ω => indicator_le_self _ _ ω) hg
    (ae_of_all _ fun ω => ?_)
  · simpa using h1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖ω‖] with r hr
    rw [indicator_of_notMem]; simpa using hr

lemma tailJ_tendsto_58e : Tendsto (tailJ_58e d) atTop (𝓝 0) := by
  refine tail_tendsto_58e ?_ (by fun_prop)
  have h1 : Integrable fun ω : E => (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  exact h1.lintegral_lt_top.ne

/-- The far part, integrated: `∫_{|ω|>r}(1+|ω|)^{-d}∫_{δ>|ω|^{1/2}}k_h ≤ A J(r)`. -/
lemma far_part_58e (H : SlTail_58e l s k δ pd kD pdD Cs Ck C₀ A ρ₀) (h : ι) {r : ℝ} (hr : ρ₀ ≤ r) :
    ∫⁻ z : E × E, {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2}.indicator
      (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ))) * ENNReal.ofReal (k h z)) z ∂(volume.prod volume) ≤
      ENNReal.ofReal A * tailJ_58e d r := by
  have hS : MeasurableSet {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} :=
    (measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)).inter
      (measurableSet_lt (measurable_norm.comp measurable_fst).sqrt (H.δ_meas h))
  have hm : Measurable fun z : E × E => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ))) * ENNReal.ofReal (k h z) :=
    (by fun_prop : Measurable fun z : E × E => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ)))).mul (H.k_meas h).ennreal_ofReal
  rw [lintegral_prod _ (hm.indicator hS).aemeasurable, tailJ_58e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  by_cases hω : r < ‖ω‖
  · have e : ∀ η, {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2}.indicator
        (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ))) * ENNReal.ofReal (k h z)) (ω, η) =
        ENNReal.ofReal ((1 + ‖ω‖) ^ (-(d : ℝ))) * {η | √‖ω‖ < δ h ω η}.indicator (fun η => ENNReal.ofReal (k h (ω, η))) η := by
      intro η
      by_cases h1 : √‖ω‖ < δ h ω η
      · rw [indicator_of_mem (show (ω, η) ∈ {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} from ⟨hω, h1⟩),
          indicator_of_mem (show η ∈ {η | √‖ω‖ < δ h ω η} from h1)]
      · rw [indicator_of_notMem (fun h2 : (ω, η) ∈ {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} => h1 h2.2),
          indicator_of_notMem (fun h2 : η ∈ {η | √‖ω‖ < δ h ω η} => h1 h2), mul_zero]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, indicator_of_mem (show ω ∈ {ω : E | r < ‖ω‖} from hω)]
    refine (mul_le_mul_right (H.loc h ω (hr.trans hω.le)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul H.A_nn]
    congr 1
    rw [mul_left_comm, ← Real.rpow_add (by positivity)]
    congr 2; ring
  · have e : ∀ η, {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2}.indicator
        (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ))) * ENNReal.ofReal (k h z)) (ω, η) = 0 := fun η =>
      indicator_of_notMem (fun h2 : (ω, η) ∈ {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} => hω h2.1) _
    simp only [e, lintegral_zero]; exact zero_le

/-- The near part, integrated. -/
lemma near_part_58e (H : SlTail_58e l s k δ pd kD pdD Cs Ck C₀ A ρ₀) (h : ι) (r : ℝ) :
    ∫⁻ z : E × E, {z : E × E | r < ‖z.1‖}.indicator
      (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4))) * ENNReal.ofReal (k h z)) z ∂(volume.prod volume) ≤
      ENNReal.ofReal C₀ * tailJ_58e d r := by
  have hS : MeasurableSet {z : E × E | r < ‖z.1‖} := measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)
  have hm : Measurable fun z : E × E => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4))) * ENNReal.ofReal (k h z) :=
    (by fun_prop : Measurable fun z : E × E => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4)))).mul (H.k_meas h).ennreal_ofReal
  rw [lintegral_prod _ (hm.indicator hS).aemeasurable, tailJ_58e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  by_cases hω : r < ‖ω‖
  · have e : ∀ η, {z : E × E | r < ‖z.1‖}.indicator
        (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4))) * ENNReal.ofReal (k h z)) (ω, η) =
        ENNReal.ofReal ((1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4))) * ENNReal.ofReal (k h (ω, η)) := fun η =>
      indicator_of_mem (show (ω, η) ∈ {z : E × E | r < ‖z.1‖} from hω) _
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, indicator_of_mem (show ω ∈ {ω : E | r < ‖ω‖} from hω), mul_comm,
      ← ofReal_integral_eq_lintegral_ofReal (H.marg h ω).1 (ae_of_all _ fun _ => H.k_nn h _), (H.marg h ω).2]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (H.pd_le h ω)) _
  · have e : ∀ η, {z : E × E | r < ‖z.1‖}.indicator
        (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4))) * ENNReal.ofReal (k h z)) (ω, η) = 0 := fun η =>
      indicator_of_notMem (fun h2 : (ω, η) ∈ {z : E × E | r < ‖z.1‖} => hω h2) _
    simp only [e, lintegral_zero]; exact zero_le

/-- **The compact part**: for fixed `M`, the mass of `k_h` on `{|η| ≤ M, |ω| > ρ}` is small for `ρ` large, uniformly in small `h`. -/
lemma compact_part_58e [l.IsCountablyGenerated] (H : SlTail_58e l s k δ pd kD pdD Cs Ck C₀ A ρ₀) (hkD : ∀ z, 0 ≤ kD z)
    (M : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, ∀ᶠ h in l, ∫⁻ z : E × E, {z : E × E | r < ‖z.1‖ ∧ ‖z.2‖ ≤ M}.indicator
      (fun z => ENNReal.ofReal (k h z)) z ∂(volume.prod volume) ≤ ε := by
  -- the inner integrals
  set gD : ℝ → E → ℝ≥0∞ := fun r η => ENNReal.ofReal (pdD η - ∫ ω in closedBall (0 : E) r, kD (η, ω))
  set g : ι → ℝ → E → ℝ≥0∞ := fun h r η => ENNReal.ofReal (pd h η - ∫ ω in closedBall (0 : E) r, k h (η, ω))
  have hcompl : ∀ r : ℝ, {ω : E | r < ‖ω‖} = (closedBall (0 : E) r)ᶜ := fun r => by ext ω; simp
  have hinner : ∀ h r η, ∫⁻ ω, {ω : E | r < ‖ω‖}.indicator (fun ω => ENNReal.ofReal (k h (η, ω))) ω = g h r η := by
    intro h r η
    have h1 := integral_add_compl (measurableSet_closedBall (x := (0 : E)) (ε := r)) (H.marg h η).1
    rw [(H.marg h η).2] at h1
    rw [lintegral_indicator (meas_gt_58e r), hcompl, ← ofReal_integral_eq_lintegral_ofReal (H.marg h η).1.integrableOn
      (ae_of_all _ fun _ => H.k_nn h _)]
    simp only [g]; congr 1; linarith
  have hgm : ∀ h r, Measurable (g h r) := fun h r => by
    have : g h r = fun η => ∫⁻ ω, {ω : E | r < ‖ω‖}.indicator (fun ω => ENNReal.ofReal (k h (η, ω))) ω := by
      funext η; exact (hinner h r η).symm
    rw [this]
    have hm2 : Measurable fun z : E × E => {z : E × E | r < ‖z.2‖}.indicator (fun z => ENNReal.ofReal (k h z)) z :=
      (H.k_meas h).ennreal_ofReal.indicator (measurableSet_lt measurable_const (measurable_norm.comp measurable_snd))
    exact hm2.lintegral_prod_right'
  have hbn : ∀ h r η, 0 ≤ ∫ ω in closedBall (0 : E) r, k h (η, ω) := fun h r η => integral_nonneg fun _ => H.k_nn h _
  have hglim : ∀ r η, Tendsto (fun h => g h r η) l (𝓝 (gD r η)) := by
    intro r η
    have hfin : volume (closedBall (0 : E) r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have h1 : Tendsto (fun h => ∫ ω in closedBall (0 : E) r, k h (η, ω)) l (𝓝 (∫ ω in closedBall (0 : E) r, kD (η, ω))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => Ck) (Eventually.of_forall fun h =>
        ((H.k_meas h).comp measurable_prodMk_left).aestronglyMeasurable) (Eventually.of_forall fun h => ae_of_all _ fun ω => ?_)
        (integrableOn_const hfin) (ae_of_all _ fun ω => H.lim_k _)
      rw [Real.norm_of_nonneg (H.k_nn h _)]; exact H.k_bdd h _
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((H.lim_pd η).sub h1)
  have hball : volume (closedBall (0 : E) M) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hdomfin : ∫⁻ _η in closedBall (0 : E) M, ENNReal.ofReal C₀ ≠ ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball
  have hgle : ∀ h r η, g h r η ≤ ENNReal.ofReal C₀ := fun h r η =>
    ENNReal.ofReal_le_ofReal (by linarith [H.pd_le h η, hbn h r η])
  rcases l.eq_or_neBot with hl | hl
  · exact ⟨0, by simp [hl]⟩
  have hgDle : ∀ r η, gD r η ≤ ENNReal.ofReal C₀ := fun r η => le_of_tendsto (hglim r η) (Eventually.of_forall fun h => hgle h r η)
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hgDm : ∀ r, Measurable (gD r) := fun r => measurable_of_tendsto_metrizable (f := fun n => g (u n) r)
    (fun n => hgm _ _) (tendsto_pi_nhds.2 fun η => (hglim r η).comp hu)
  have h1 : ∀ r, Tendsto (fun h => ∫⁻ η in closedBall (0 : E) M, g h r η) l (𝓝 (∫⁻ η in closedBall (0 : E) M, gD r η)) := fun r =>
    tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C₀) (Eventually.of_forall fun h => hgm h r)
      (Eventually.of_forall fun h => ae_of_all _ fun η => hgle h r η) hdomfin (ae_of_all _ fun η => hglim r η)
  have h2 : Tendsto (fun r : ℝ => ∫⁻ η in closedBall (0 : E) M, gD r η) atTop (𝓝 0) := by
    have h3 := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict (closedBall (0 : E) M))
      (l := (atTop : Filter ℝ)) (F := fun r η => gD r η) (f := fun _ => 0) (fun _ => ENNReal.ofReal C₀)
      (Eventually.of_forall fun r => hgDm r)
      (Eventually.of_forall fun r => ae_of_all _ fun η => hgDle r η) hdomfin (ae_of_all _ fun η => ?_)
    · simpa using h3
    · have h4 := tendsto_setIntegral_of_monotone (μ := (volume : Measure E)) (f := fun ω => kD (η, ω))
        (s := fun r : ℝ => closedBall (0 : E) r) (fun r => measurableSet_closedBall)
        (fun a b hab => closedBall_subset_closedBall hab) (H.margD η).1.integrableOn
      have h5 : (⋃ r : ℝ, closedBall (0 : E) r) = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨‖x‖, by simp⟩
      rw [h5, setIntegral_univ, (H.margD η).2] at h4
      have h6 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds (x := pdD η).sub h4)
      rw [sub_self, ENNReal.ofReal_zero] at h6
      exact h6
  obtain ⟨r, hr⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  refine ⟨r, ?_⟩
  filter_upwards [(h1 r).eventually (gt_mem_nhds hr)] with h hh
  refine le_trans (le_of_eq ?_) hh.le
  have hS : MeasurableSet {z : E × E | r < ‖z.1‖ ∧ ‖z.2‖ ≤ M} :=
    (measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)).inter
      (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
  rw [lintegral_prod_symm _ ((H.k_meas h).ennreal_ofReal.indicator hS).aemeasurable, ← lintegral_indicator measurableSet_closedBall]
  refine lintegral_congr fun η => ?_
  by_cases hη : ‖η‖ ≤ M
  · rw [indicator_of_mem (show η ∈ closedBall (0 : E) M by simpa using hη), ← hinner]
    refine lintegral_congr fun ω => ?_
    by_cases hω : r < ‖ω‖
    · rw [indicator_of_mem (show (ω, η) ∈ {z : E × E | r < ‖z.1‖ ∧ ‖z.2‖ ≤ M} from ⟨hω, hη⟩),
        indicator_of_mem (show ω ∈ {ω : E | r < ‖ω‖} from hω), H.k_sym]
    · rw [indicator_of_notMem (fun h2 : (ω, η) ∈ {z : E × E | r < ‖z.1‖ ∧ ‖z.2‖ ≤ M} => hω h2.1),
        indicator_of_notMem (fun h2 : ω ∈ {ω : E | r < ‖ω‖} => hω h2)]
  · rw [indicator_of_notMem (show η ∉ closedBall (0 : E) M by simpa using hη)]
    have e : ∀ ω, {z : E × E | r < ‖z.1‖ ∧ ‖z.2‖ ≤ M}.indicator (fun z => ENNReal.ofReal (k h z)) (ω, η) = 0 := fun ω =>
      indicator_of_notMem (fun h2 : (ω, η) ∈ {z : E × E | r < ‖z.1‖ ∧ ‖z.2‖ ≤ M} => hη h2.2) _
    simp only [e, lintegral_zero]

/-- Pointwise bound of `b_h` for `|ω| > max(ρ₀,4)`. -/
lemma pt_bound_58e (H : SlTail_58e l s k δ pd kD pdD Cs Ck C₀ A ρ₀) (h : ι) (ω η : E) {M : ℝ} (hM : 9 ≤ M) (hω0 : ρ₀ ≤ ‖ω‖)
    (hω4 : 4 ≤ ‖ω‖) :
    (s h ω - s h η) ^ 2 * k h (ω, η) ≤ Cs * ((1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) * k h (ω, η)) +
      3 * Cs * ((if √‖ω‖ < δ h ω η then 1 else 0) * ((1 + ‖ω‖) ^ (-(d : ℝ)) * k h (ω, η))) +
      2 * Cs * ((if M < ‖η‖ ∧ √‖η‖ < δ h η ω then 1 else 0) * ((1 + ‖η‖) ^ (-(d : ℝ)) * k h (η, ω))) +
      2 * Cs * ((if ‖η‖ ≤ M then 1 else 0) * k h (ω, η)) := by
  have hCs := H.Cs_nn
  have hk := H.k_nn h (ω, η)
  have hk' := H.k_nn h (η, ω)
  have p1 : 0 ≤ (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) := by positivity
  have p2 : 0 ≤ (1 + ‖ω‖) ^ (-(d : ℝ)) := by positivity
  have p3 : 0 ≤ (1 + ‖η‖) ^ (-(d : ℝ)) := by positivity
  have t1 : 0 ≤ Cs * ((1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) * k h (ω, η)) := by positivity
  have t2 : 0 ≤ 3 * Cs * ((if √‖ω‖ < δ h ω η then 1 else 0) * ((1 + ‖ω‖) ^ (-(d : ℝ)) * k h (ω, η))) := by
    split_ifs <;> simp <;> positivity
  have t3 : 0 ≤ 2 * Cs * ((if M < ‖η‖ ∧ √‖η‖ < δ h η ω then 1 else 0) * ((1 + ‖η‖) ^ (-(d : ℝ)) * k h (η, ω))) := by
    split_ifs <;> simp <;> positivity
  have t4 : 0 ≤ 2 * Cs * ((if ‖η‖ ≤ M then 1 else 0) * k h (ω, η)) := by split_ifs <;> simp <;> positivity
  by_cases hk0 : k h (ω, η) = 0
  · rw [hk0, mul_zero]; rw [hk0] at t1 t2 t4; linarith
  have hsq : √‖ω‖ ≤ ‖ω‖ / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hδ := H.δ_nn h ω η
  by_cases hd1 : δ h ω η ≤ ‖ω‖ / 2
  · have hl := H.lip h ω η hω0 hk0 hd1
    by_cases hd2 : √‖ω‖ < δ h ω η
    · have h1 : (s h ω - s h η) ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ)) := by
        refine hl.trans ?_
        have h2 : δ h ω η ^ 2 ≤ (1 + ‖ω‖) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; exact pow_le_pow_left₀ hδ (by linarith) 2
        calc _ ≤ Cs * (1 + ‖ω‖) ^ (-((d : ℝ) + 2)) * (1 + ‖ω‖) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
      have h3 := mul_le_mul_of_nonneg_right h1 hk
      rw [ite_eq_left hd2]
      rw [ite_eq_left hd2] at t2
      have : 0 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ)) * k h (ω, η) := by positivity
      linarith
    · push Not at hd2
      have h1 : (s h ω - s h η) ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) := by
        refine hl.trans ?_
        have h2 : δ h ω η ^ 2 ≤ (1 + ‖ω‖) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          have := pow_le_pow_left₀ hδ hd2 2
          rw [Real.sq_sqrt (norm_nonneg _)] at this; linarith
        calc _ ≤ Cs * (1 + ‖ω‖) ^ (-((d : ℝ) + 2)) * (1 + ‖ω‖) ^ (1 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = Cs * (1 + ‖ω‖) ^ (-((d : ℝ) + 1)) := by rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hCs
      have h3 := mul_le_mul_of_nonneg_right h1 hk
      linarith
  · push Not at hd1
    have hd2 : √‖ω‖ < δ h ω η := hsq.trans_lt hd1
    have h1 : (s h ω - s h η) ^ 2 ≤ 2 * (Cs * (1 + ‖ω‖) ^ (-(d : ℝ))) + 2 * (Cs * (1 + ‖η‖) ^ (-(d : ℝ))) := by
      nlinarith [H.score h ω, H.score h η, sq_nonneg (s h ω + s h η)]
    have h3 := mul_le_mul_of_nonneg_right h1 hk
    rw [ite_eq_left hd2]
    rw [ite_eq_left hd2] at t2
    have h0 : 0 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ)) * k h (ω, η) := by positivity
    by_cases hη : ‖η‖ ≤ M
    · rw [ite_eq_left hη]
      have h4 : (1 + ‖η‖) ^ (-(d : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η]) (by simp)
      have h5 : Cs * (1 + ‖η‖) ^ (-(d : ℝ)) * k h (ω, η) ≤ Cs * k h (ω, η) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCs h4) hk
      linarith
    · have hη' := hη
      push Not at hη
      have htri := H.tri h ω η hk0
      have h5 : √‖η‖ < δ h η ω := by
        rw [← H.δ_sym h ω η]
        have h6 : √‖η‖ ≤ ‖η‖ / 3 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
        linarith
      rw [ite_eq_left (show M < ‖η‖ ∧ √‖η‖ < δ h η ω from ⟨hη, h5⟩), ← H.k_sym h ω η]
      rw [ite_eq_right hη'] 
      linarith

/-- **`lim_ρ limsup_h ∫_{|ω|>ρ}∫b_h = 0`.** -/
theorem sl_tail_58e [l.IsCountablyGenerated] (H : SlTail_58e l s k δ pd kD pdD Cs Ck C₀ A ρ₀) (hkD : ∀ z, 0 ≤ kD z) :
    ∀ ε > 0, ∃ ρ : ℝ, ∀ ρ' ≥ ρ, ∀ᶠ h in l,
      ∫ z in {z : E × E | ρ' < ‖z.1‖}, (s h z.1 - s h z.2) ^ 2 * k h z ∂(volume.prod volume) ≤ ε := by
  intro ε hε
  have hε4 : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hCs := H.Cs_nn
  have hJ : ∀ c : ℝ≥0∞, c ≠ ⊤ → ∀ᶠ r in atTop, c * tailJ_58e d r ≤ ENNReal.ofReal (ε / 4) := fun c hc => by
    have h1 := ENNReal.Tendsto.const_mul (tailJ_tendsto_58e (d := d)) (Or.inr hc)
    rw [mul_zero] at h1
    exact ENNReal.tendsto_nhds_zero.1 h1 _ hε4
  obtain ⟨M, hM1, hM2⟩ := ((hJ (ENNReal.ofReal (2 * Cs) * ENNReal.ofReal A) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).and (eventually_ge_atTop (max 9 ρ₀))).exists
  have hc4 : 0 < ENNReal.ofReal (ε / 4 / (2 * Cs + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨rM, hrM⟩ := compact_part_58e H hkD M hc4
  obtain ⟨r1, hr1⟩ := eventually_atTop.1 ((hJ (ENNReal.ofReal Cs * ENNReal.ofReal C₀) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).and (hJ (ENNReal.ofReal (3 * Cs) * ENNReal.ofReal A) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)))
  refine ⟨max (max r1 rM) (max 4 ρ₀), fun ρ' hρ' => ?_⟩
  have hρ1 : r1 ≤ ρ' := (le_max_left _ _).trans ((le_max_left _ _).trans hρ')
  have hρM : rM ≤ ρ' := (le_max_right _ _).trans ((le_max_left _ _).trans hρ')
  have hρ4 : 4 ≤ ρ' := (le_max_left _ _).trans ((le_max_right _ _).trans hρ')
  have hρ0 : ρ₀ ≤ ρ' := (le_max_right _ _).trans ((le_max_right _ _).trans hρ')
  obtain ⟨a1, a2⟩ := hr1 ρ' hρ1
  filter_upwards [hrM] with h hh
  set S : Set (E × E) := {z : E × E | ρ' < ‖z.1‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)
  have hbm : Measurable fun z : E × E => (s h z.1 - s h z.2) ^ 2 * k h z :=
    ((((H.s_meas h).comp measurable_fst).sub ((H.s_meas h).comp measurable_snd)).pow_const 2).mul (H.k_meas h)
  have hbnn : ∀ z : E × E, 0 ≤ (s h z.1 - s h z.2) ^ 2 * k h z := fun z => mul_nonneg (sq_nonneg _) (H.k_nn h z)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hbnn) hbm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  -- the four majorants
  set F1 : E × E → ℝ≥0∞ := fun z => {z : E × E | ρ' < ‖z.1‖}.indicator
      (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4))) * ENNReal.ofReal (k h z)) z
  set F2 : ℝ → E × E → ℝ≥0∞ := fun r z => {z : E × E | r < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2}.indicator
      (fun z => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ))) * ENNReal.ofReal (k h z)) z
  set F4 : E × E → ℝ≥0∞ := fun z => {z : E × E | rM < ‖z.1‖ ∧ ‖z.2‖ ≤ M}.indicator (fun z => ENNReal.ofReal (k h z)) z
  have hF1m : Measurable F1 :=
    ((by fun_prop : Measurable fun z : E × E => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-((d : ℝ) + 1 / 4)))).mul
      (H.k_meas h).ennreal_ofReal).indicator hS
  have hF2m : ∀ r, Measurable (F2 r) := fun r =>
    ((by fun_prop : Measurable fun z : E × E => ENNReal.ofReal ((1 + ‖z.1‖) ^ (-(d : ℝ)))).mul
      (H.k_meas h).ennreal_ofReal).indicator ((measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)).inter
      (measurableSet_lt (measurable_norm.comp measurable_fst).sqrt (H.δ_meas h)))
  have hle : ∀ z, S.indicator (fun z : E × E => ENNReal.ofReal ((s h z.1 - s h z.2) ^ 2 * k h z)) z ≤
      ENNReal.ofReal Cs * F1 z + ENNReal.ofReal (3 * Cs) * F2 ρ' z + ENNReal.ofReal (2 * Cs) * F2 M z.swap +
        ENNReal.ofReal (2 * Cs) * F4 z := by
    rintro ⟨ω, η⟩
    by_cases hω : ρ' < ‖ω‖
    · rw [indicator_of_mem (show (ω, η) ∈ S from hω)]
      have hp := pt_bound_58e H h ω η ((le_max_left _ _).trans hM2) (hρ0.trans hω.le) (hρ4.trans hω.le)
      refine (ENNReal.ofReal_le_ofReal hp).trans ?_
      have k1 := H.k_nn h (ω, η)
      have k2 := H.k_nn h (η, ω)
      refine (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
        le_rfl)).trans (le_of_eq ?_)
      congr 1
      · congr 1
        · congr 1
          · rw [ENNReal.ofReal_mul hCs, ENNReal.ofReal_mul (by positivity)]
            simp only [F1]; rw [indicator_of_mem (show (ω, η) ∈ {z : E × E | ρ' < ‖z.1‖} from hω)]
          · rw [ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [F2]
            by_cases h1 : √‖ω‖ < δ h ω η
            · rw [ite_eq_left h1, one_mul, indicator_of_mem (show (ω, η) ∈ {z : E × E | ρ' < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} from ⟨hω, h1⟩),
                ENNReal.ofReal_mul (by positivity)]
            · rw [ite_eq_right h1, zero_mul, ENNReal.ofReal_zero, indicator_of_notMem
                (fun h2 : (ω, η) ∈ {z : E × E | ρ' < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} => h1 h2.2)]
        · rw [ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [F2, Prod.swap_prod_mk]
          by_cases h1 : M < ‖η‖ ∧ √‖η‖ < δ h η ω
          · rw [ite_eq_left h1, one_mul, indicator_of_mem (show (η, ω) ∈ {z : E × E | M < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} from h1),
              ENNReal.ofReal_mul (by positivity)]
          · rw [ite_eq_right h1, zero_mul, ENNReal.ofReal_zero, indicator_of_notMem
              (fun h2 : (η, ω) ∈ {z : E × E | M < ‖z.1‖ ∧ √‖z.1‖ < δ h z.1 z.2} => h1 h2)]
      · rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [F4]
        by_cases h1 : ‖η‖ ≤ M
        · rw [ite_eq_left h1, one_mul, indicator_of_mem (show (ω, η) ∈ {z : E × E | rM < ‖z.1‖ ∧ ‖z.2‖ ≤ M} from
            ⟨hρM.trans_lt hω, h1⟩)]
        · rw [ite_eq_right h1, zero_mul, ENNReal.ofReal_zero, indicator_of_notMem
            (fun h2 : (ω, η) ∈ {z : E × E | rM < ‖z.1‖ ∧ ‖z.2‖ ≤ M} => h1 h2.2)]
    · rw [indicator_of_notMem (show (ω, η) ∉ S from hω)]; exact zero_le
  rw [← lintegral_indicator hS]
  refine (lintegral_mono hle).trans ?_
  have hswm : Measurable fun z : E × E => F2 M z.swap := (hF2m M).comp measurable_swap
  have m1 : Measurable fun z : E × E => ENNReal.ofReal Cs * F1 z := hF1m.const_mul _
  have m2 : Measurable fun z : E × E => ENNReal.ofReal Cs * F1 z + ENNReal.ofReal (3 * Cs) * F2 ρ' z :=
    m1.add ((hF2m ρ').const_mul _)
  have m3 : Measurable fun z : E × E => ENNReal.ofReal Cs * F1 z + ENNReal.ofReal (3 * Cs) * F2 ρ' z +
    ENNReal.ofReal (2 * Cs) * F2 M z.swap := m2.add (hswm.const_mul _)
  rw [lintegral_add_left m3, lintegral_add_left m2, lintegral_add_left m1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have b1 : ENNReal.ofReal Cs * ∫⁻ z, F1 z ∂(volume.prod volume) ≤ ENNReal.ofReal (ε / 4) :=
    (mul_le_mul_right (near_part_58e H h ρ') _).trans (by rw [← mul_assoc]; exact a1)
  have b2 : ENNReal.ofReal (3 * Cs) * ∫⁻ z, F2 ρ' z ∂(volume.prod volume) ≤ ENNReal.ofReal (ε / 4) :=
    (mul_le_mul_right (far_part_58e H h hρ0) _).trans (by rw [← mul_assoc]; exact a2)
  have b3 : ENNReal.ofReal (2 * Cs) * ∫⁻ z, F2 M (Prod.swap z) ∂(volume.prod volume) ≤ ENNReal.ofReal (ε / 4) := by
    rw [lintegral_prod_swap (μ := (volume : Measure E)) (ν := (volume : Measure E)) (F2 M)]
    exact (mul_le_mul_right (far_part_58e H h ((le_max_right _ _).trans hM2)) _).trans (by rw [← mul_assoc]; exact hM1)
  have b4 : ENNReal.ofReal (2 * Cs) * ∫⁻ z, F4 z ∂(volume.prod volume) ≤ ENNReal.ofReal (ε / 4) := by
    refine (mul_le_mul_right hh _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine (add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end MLEJets.Bridge
#print axioms MLEJets.Bridge.sl_tail_58e
