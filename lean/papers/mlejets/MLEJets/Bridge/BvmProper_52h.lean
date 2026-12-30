import MLEJets.Skeleton.LikThm
import MLEJets.Bridge.OneStepMeasurable

/-!
# Bernstein–von Mises without the properness / first-moment premises

`BvMLik` (Skeleton `LikThm`) asks, for every admissible prior, that the posterior be proper and have a first moment
(`∀ n ω, Integrable (margPost …)`, `∀ n ω, Integrable (‖u‖ * margPost …)`), and only then concludes. The paper assumes
neither ("no moment condition on the prior is needed", `prop:bvm`). This file

* defines `BvMLik'`: the same conclusion (total variation and posterior mean) for **every** admissible prior, with
  no premise on the posterior;
* proves `margPost_integrable_of_contOn`: if `Uₙ` lies in a compact set `Kₙ`, the nuisance prior lives on a compact
  set `H`, and `(u,η) ↦ Lₙ(u,η)(ω)` is continuous on `Kₙ × H`, then for every admissible prior the posterior is proper
  and has a first moment (bounded continuous likelihood ratio on a compact set, bounded prior density vanishing off
  `Uₙ`);
* `bvmLik'_of_bvmLik`: hence `BvMLik → BvMLik'` under that continuity, and `bvmLik'_of_bvmLik_single` for a point
  mass nuisance prior (`H = {η*}`, continuity in `u` only).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Proper

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [TopologicalSpace N]
  [MeasurableSpace N] [OpensMeasurableSpace N] [T2Space N]

/-- **Bernstein–von Mises, unconditional form** (`thm:bvm`, `prop:bvm`): for every admissible prior (`BvMPrior`), the
posterior of the local parameter is `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` up to `o_P(1)` in total variation and its mean is
`Γₙ⁻¹Zₙ + o_P(1)`. No premise on the posterior (properness, moments). -/
def BvMLik' (P : ∀ n, Measure (Ω n)) (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  ∀ (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N), BvMPrior U H₁ p πH →
    AsymptoticStats.BvMTV P (margPost L p πH) Z Γ ∧ AsymptoticStats.BvMMean P (margPost L p πH) Z Γ

/-- **Properness and first moment of the posterior** in the model: if `Uₙ ⊆ Kₙ` compact, the nuisance prior is
carried by `H₁ ⊆ H` with `H` compact, and `(u,η) ↦ Lₙ(u,η)(ω)` is continuous on `Kₙ × H`, then for every admissible
prior `u ↦ margPost(u)` and `u ↦ ‖u‖ margPost(u)` are integrable. -/
theorem margPost_integrable_of_contOn {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {U : ℕ → Set (Fin q → ℝ)}
    {H₁ H : Set N} (hH : IsCompact H) (hH1 : H₁ ⊆ H) {p : ℕ → (Fin q → ℝ) → ℝ} {πH : Measure N}
    (hp : BvMPrior U H₁ p πH) {n : ℕ} {Kc : Set (Fin q → ℝ)} (hKc : IsCompact Kc) (hUK : U n ⊆ Kc) (ω : Ω n)
    (hc : ContinuousOn (fun z : (Fin q → ℝ) × N => L n z.1 z.2 ω) (Kc ×ˢ H)) :
    Integrable (fun u => margPost L p πH n u ω) ∧ Integrable (fun u => ‖u‖ * margPost L p πH n u ω) := by
  classical
  obtain ⟨⟨p₀, B, _, hpB⟩, hpU, hpint, hprob, hπ1⟩ := hp
  have hπH : πH Hᶜ = 0 := measure_mono_null (compl_subset_compl.2 hH1) hπ1
  set Kp := Kc ×ˢ H with hKp
  have hKpc : IsCompact Kp := hKc.prod hH
  have hfc : ContinuousOn (fun z : (Fin q → ℝ) × N => Real.exp (L n z.1 z.2 ω)) Kp :=
    Real.continuous_exp.comp_continuousOn hc
  obtain ⟨M, hM⟩ := hKpc.exists_bound_of_continuousOn hfc
  set M' := max M 0
  -- the indicator version is measurable on the product
  set F : (Fin q → ℝ) × N → ℝ := Kp.piecewise (fun z => Real.exp (L n z.1 z.2 ω)) (fun _ => 0) with hF
  have hFm : Measurable F :=
    ContinuousOn.measurable_piecewise hfc continuousOn_const hKpc.isClosed.measurableSet
  have hFle : ∀ z, F z ≤ M' := by
    intro z
    by_cases hz : z ∈ Kp
    · simp only [hF, Set.piecewise_eq_of_mem _ _ _ hz]
      have := hM z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      exact this.trans (le_max_left _ _)
    · simp only [hF, Set.piecewise_eq_of_notMem _ _ _ hz]; exact le_max_right _ _
  set G : (Fin q → ℝ) → ENNReal := fun u => ∫⁻ η, ENNReal.ofReal (F (u, η)) ∂πH with hG
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp hFm).lintegral_prod_right'
  have hGle : ∀ u, (G u).toReal ≤ M' := by
    intro u
    have h1 : G u ≤ ENNReal.ofReal M' := by
      calc G u ≤ ∫⁻ _, ENNReal.ofReal M' ∂πH := lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hFle _)
        _ = ENNReal.ofReal M' := by rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) h1
  have hae : ∀ᵐ η ∂πH, η ∈ H := by
    exact (measure_eq_zero_iff_ae_notMem.1 hπH).mono fun η h => by simpa using h
  have heq : ∀ u, margPost L p πH n u ω = p n u * (G u).toReal := by
    intro u
    by_cases hu : u ∈ U n
    · simp only [margPost]
      congr 2
      refine lintegral_congr_ae (hae.mono fun η hη => ?_)
      have hm : (u, η) ∈ Kp := Set.mk_mem_prod (hUK hu) hη
      simp only [hF, Set.piecewise_eq_of_mem _ _ _ hm]
    · simp [margPost, hpU n u hu]
  have hmeas : AEStronglyMeasurable (fun u => p n u * (G u).toReal) volume :=
    (hpint n).aestronglyMeasurable.mul hGm.ennreal_toReal.aestronglyMeasurable
  have hInt : Integrable (fun u => p n u * (G u).toReal) := by
    refine ((hpint n).norm.const_mul M').mono' hmeas (Eventually.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_eq_abs (G u).toReal, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hGle u) (norm_nonneg _)
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  refine ⟨by simpa only [heq] using hInt, ?_⟩
  have hInt2 : Integrable (fun u => ‖u‖ * (p n u * (G u).toReal)) := by
    refine (hInt.norm.const_mul (max R 0)).mono'
      (continuous_norm.aestronglyMeasurable.mul hmeas) (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_norm]
    by_cases hu : u ∈ U n
    · exact mul_le_mul_of_nonneg_right ((hR u (hUK hu)).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [hpU n u hu]
  simpa only [heq] using hInt2

/-- **`BvMLik → BvMLik'`** when, for every `n`, `Uₙ` lies in a compact set on which (jointly with `η ∈ H`, `H`
compact, `H₁ ⊆ H`) the log-likelihood ratio is continuous. -/
theorem bvmLik'_of_bvmLik {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)} {H₁ H : Set N}
    (h : BvMLik P L Z Γ U H₁) (hH : IsCompact H) (hH1 : H₁ ⊆ H)
    (hK : ∀ n, ∃ Kc : Set (Fin q → ℝ), IsCompact Kc ∧ U n ⊆ Kc ∧
      ∀ ω, ContinuousOn (fun z : (Fin q → ℝ) × N => L n z.1 z.2 ω) (Kc ×ˢ H)) :
    BvMLik' P L Z Γ U H₁ := by
  intro p πH hp
  refine h p πH hp (fun n ω => ?_) (fun n ω => ?_)
  · obtain ⟨Kc, hKc, hUK, hc⟩ := hK n
    exact (margPost_integrable_of_contOn hH hH1 hp hKc hUK ω (hc ω)).1
  · obtain ⟨Kc, hKc, hUK, hc⟩ := hK n
    exact (margPost_integrable_of_contOn hH hH1 hp hKc hUK ω (hc ω)).2

/-- `BvMLik'` gives back `BvMLik` (the premises are just dropped). -/
theorem bvmLik_of_bvmLik' {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (h : BvMLik' P L Z Γ U H₁) : BvMLik P L Z Γ U H₁ := fun p πH hp _ _ => h p πH hp

/-- **`BvMLik ↔ BvMLik'`** under the continuity hypothesis of `bvmLik'_of_bvmLik`. -/
theorem bvmLik_iff_bvmLik' {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)} {H₁ H : Set N}
    (hH : IsCompact H) (hH1 : H₁ ⊆ H)
    (hK : ∀ n, ∃ Kc : Set (Fin q → ℝ), IsCompact Kc ∧ U n ⊆ Kc ∧
      ∀ ω, ContinuousOn (fun z : (Fin q → ℝ) × N => L n z.1 z.2 ω) (Kc ×ˢ H)) :
    BvMLik P L Z Γ U H₁ ↔ BvMLik' P L Z Γ U H₁ :=
  ⟨fun h => bvmLik'_of_bvmLik h hH hH1 hK, bvmLik_of_bvmLik'⟩

/-- `ConvP` only depends on the sequence eventually. -/
lemma convP_congr_ev {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} (h : ∀ᶠ n in atTop, X n = Y n)
    (hX : AsymptoticStats.ConvP P X) : AsymptoticStats.ConvP P Y := by
  intro ε hε
  refine (hX ε hε).congr' (h.mono fun n hn => ?_)
  simp only [hn]

/-- **`BvMLik → BvMLik'`, eventual form**: the continuity on a compact set is only needed for all large `n` (for the
finitely many other `n` the prior is replaced by `0`, which changes neither conclusion). -/
theorem bvmLik'_of_bvmLik_ev {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)} {H₁ H : Set N}
    (h : BvMLik P L Z Γ U H₁) (hH : IsCompact H) (hH1 : H₁ ⊆ H)
    (hK : ∀ᶠ n in atTop, ∃ Kc : Set (Fin q → ℝ), IsCompact Kc ∧ U n ⊆ Kc ∧
      ∀ ω, ContinuousOn (fun z : (Fin q → ℝ) × N => L n z.1 z.2 ω) (Kc ×ˢ H)) :
    BvMLik' P L Z Γ U H₁ := by
  classical
  intro p πH hp
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hK
  set p' : ℕ → (Fin q → ℝ) → ℝ := fun n u => if n0 ≤ n then p n u else 0 with hp'
  obtain ⟨⟨p₀, B, ⟨hp₀, hloc⟩, hpB⟩, hpU, hpint, hprob, hπ1⟩ := hp
  have hp'adm : BvMPrior U H₁ p' πH := by
    refine ⟨⟨p₀, max B 0, ⟨hp₀, fun T δ hδ => ?_⟩, fun n u => ?_⟩, fun n u hu => ?_, fun n => ?_, hprob, hπ1⟩
    · filter_upwards [hloc T δ hδ, eventually_ge_atTop n0] with n hn hn' u hu
      simp only [hp', if_pos hn']; exact hn u hu
    · by_cases hn : n0 ≤ n
      · simp only [hp', if_pos hn]; exact ⟨(hpB n u).1, (hpB n u).2.trans (le_max_left _ _)⟩
      · simp only [hp', if_neg hn]; exact ⟨le_rfl, le_max_right _ _⟩
    · by_cases hn : n0 ≤ n
      · simp only [hp', if_pos hn]; exact hpU n u hu
      · simp only [hp', if_neg hn]
    · by_cases hn : n0 ≤ n
      · simp only [hp', if_pos hn]; exact hpint n
      · simp only [hp', if_neg hn]; exact integrable_zero _ _ _
  have hp_adm : BvMPrior U H₁ p πH := ⟨⟨p₀, B, ⟨hp₀, hloc⟩, hpB⟩, hpU, hpint, hprob, hπ1⟩
  have hint : ∀ n ω, Integrable (fun u => margPost L p' πH n u ω) ∧
      Integrable (fun u => ‖u‖ * margPost L p' πH n u ω) := by
    intro n ω
    by_cases hn : n0 ≤ n
    · obtain ⟨Kc, hKc, hUK, hc⟩ := hn0 n hn
      exact margPost_integrable_of_contOn hH hH1 hp'adm hKc hUK ω (hc ω)
    · have h0 : (fun u => margPost L p' πH n u ω) = fun _ => 0 := by
        funext u; simp [margPost, hp', if_neg hn]
      have h1 : (fun u => ‖u‖ * margPost L p' πH n u ω) = fun _ => 0 := by
        funext u; simp [margPost, hp', if_neg hn]
      rw [h0, h1]
      exact ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩
  obtain ⟨hTV, hMean⟩ := h p' πH hp'adm (fun n ω => (hint n ω).1) (fun n ω => (hint n ω).2)
  have heq : ∀ᶠ n in atTop, margPost L p' πH n = margPost L p πH n := by
    filter_upwards [eventually_ge_atTop n0] with n hn
    funext u ω; simp [margPost, hp', if_pos hn]
  refine ⟨convP_congr_ev (heq.mono fun n hn => ?_) hTV, fun i => convP_congr_ev (heq.mono fun n hn => ?_) (hMean i)⟩
  · funext ω; simp only [hn]
  · funext ω; simp only [hn]

end Proper

end MLEJets.Bridge
