import AsymptoticStats.Optimality

/-!
# Local asymptotic minimax: the asymptotic Bayes reduction

First half of Hájek's proof of the local asymptotic minimax theorem (van der Vaart 1998,
Thm 8.11): for **every** measurable estimator sequence `Tₙ` (no regularity, no tightness) in a
LAN sequence of experiments, and every finite prior `π` on a finite set `I` of local alternatives,
the asymptotic Bayes risk is bounded below by the Bayes risk of the Gaussian limit experiment:

`∫⁻ inf_t ∑_{h ∈ I} π(h) ℓ(t - h) exp(⟪h, z⟫ - ½ hᵀΓh) dN(0, Γ)(z)
    ≤ liminf_n ∑_{h ∈ I} π(h) E_{Qₙʰ} ℓ(Tₙ - h)`.

The proof is direct (no asymptotic representation theorem, no weak compactness): since
`Qₙʰ ≪ Pₙ`, each risk is exactly `∫ ℓ(Tₙ - h) e^{Λₙʰ} dPₙ`; pointwise in `ω` the Bayes sum is
at least `G(Λₙ(ω))` where `G(λ) = inf_t ∑ π(h) ℓ(t - h) e^{λ_h}`; `G` is multiplicatively
Lipschitz (`G(λ') ≤ e^δ G(λ)` when `λ' ≤ λ + δ`), so LAN lets us replace `Λₙʰ` by
`⟪h, Δₙ⟫ - ½hᵀΓh` up to a factor `e^δ` off an event of vanishing probability, and the
lower-semicontinuous portmanteau theorem passes to the limit `Δₙ ⇒ N(0, Γ)`.

## Main results

* `lintegral_le_liminf_lintegral_of_lowerSemicontinuous`: portmanteau for lower semicontinuous
  `[0, ∞]`-valued functions (Mathlib has it only for continuous real functions);
* `bayesInf`: the pointwise Bayes infimum `inf_t ∑_{h ∈ I} π(h) ℓ(t - h) e^{λ_h}`;
  `bayesInf_le_exp_mul` (multiplicative Lipschitz bound), `lowerSemicontinuous_bayesInf_inner`,
  `sum_mul_bayesInf_le` (superadditivity in the loss), `bayesInf_mono`;
* `lintegral_bayesInf_le_liminf_bayes_risk`: **the asymptotic Bayes reduction** (every
  measurable estimator, every measurable loss, every finite prior);
* `card_inv_mul_lintegral_bayesInf_le_liminf_max_risk`: max risk over `I` dominates the
  uniform-prior limit Bayes risk;
* `LimitBayesBound q`: the Bayes bound in the Gaussian shift limit experiment (a statement about
  one Gaussian experiment, no sequences), and `lamStatement_of_limitBayesBound`:
  **`LimitBayesBound q → LAMStatement q`**;
* `LimitBayesBoundSets q` (the same for indicator losses `1_{Cᶜ}`, `C` closed convex symmetric,
  along a fixed sequence of finite sets) and `limitBayesBound_of_sets` (layer-cake reduction),
  `lamStatement_of_limitBayesBoundSets`;
* `isBowlShaped_inner_sq`, `lowerSemicontinuous_inner_sq`,
  `lintegral_inner_sq_multivariateGaussian` (`∫⟪a,x⟫² dN(0,S) = aᵀSa`) and the MSE corollary
  `lam_inner_sq_of_lamStatement`: `LAMStatement q →` worst-case asymptotic MSE of `⟪a, Tₙ⟫`
  is `≥ aᵀΓ⁻¹a` for every estimator.

**Not proved here**: `LimitBayesBoundSets q` itself (the Gaussian-shift Bayes risk of uniform
priors on fine wide grids; route: Riemann/lattice comparison of the grid sum with a Lebesgue
integral, Anderson's lemma for shifted sets, and `N(0,Γ⁻¹)(C + B_r) → N(0,Γ⁻¹)(C)` for closed
`C`). Hence `LAMStatement q` remains conditional.
-/

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace AsymptoticStats

/-! ### Portmanteau for lower semicontinuous functions -/

section Portmanteau

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

/-- **Monotone convergence for truncations**: `∫⁻ f = sup_K ∫⁻ min(f, K)`. -/
lemma lintegral_eq_iSup_lintegral_min {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ⨆ K : ℕ, ∫⁻ x, min (f x) K ∂μ := by
  have hsup : ∀ x, f x = ⨆ K : ℕ, min (f x) K := by
    intro x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, ⨆ K : ℕ, min (f x) K ∂μ := lintegral_congr fun x => hsup x
    _ = ⨆ K : ℕ, ∫⁻ x, min (f x) K ∂μ := by
        refine lintegral_iSup (fun K => hf.min measurable_const) ?_
        intro a b hab x
        exact min_le_min_left _ (by exact_mod_cast hab)

/-- **Portmanteau, lower semicontinuous real version**: if `μ G ≤ liminf μₙ G` for all open `G`,
then `∫ f dμ ≤ liminf ∫ f dμₙ` for every nonnegative lower semicontinuous `f`. -/
lemma lintegral_le_liminf_lintegral_of_lowerSemicontinuous_real
    {μ : Measure X} {μs : ℕ → Measure X} {f : X → ℝ} (hf : LowerSemicontinuous f) (f_nn : 0 ≤ f)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ atTop.liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i)) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall f_nn) hf.measurable.aemeasurable]
  calc ∫⁻ (t : ℝ) in Set.Ioi 0, μ {a | t < f a}
      ≤ ∫⁻ (t : ℝ) in Set.Ioi 0, atTop.liminf (fun i ↦ (μs i) {a | t < f a}) :=
        lintegral_mono (fun t ↦ h_opens _ (hf.isOpen_preimage t))
    _ ≤ atTop.liminf (fun i ↦ ∫⁻ (t : ℝ) in Set.Ioi 0, (μs i) {a | t < f a}) :=
        lintegral_liminf_le (fun n ↦ Antitone.measurable (fun s t hst ↦
            measure_mono (fun ω hω ↦ lt_of_le_of_lt hst hω)))

/-- **Portmanteau for lower semicontinuous `[0, ∞]`-valued functions**: if `μ G ≤ liminf μₙ G`
for all open `G`, then `∫⁻ f dμ ≤ liminf ∫⁻ f dμₙ` for every lower semicontinuous `f`. -/
lemma lintegral_le_liminf_lintegral_of_lowerSemicontinuous
    {μ : Measure X} {μs : ℕ → Measure X} {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G)) :
    ∫⁻ x, f x ∂μ ≤ atTop.liminf (fun i ↦ ∫⁻ x, f x ∂(μs i)) := by
  have key : ∀ K : ℕ, ∫⁻ x, min (f x) K ∂μ ≤ atTop.liminf (fun i ↦ ∫⁻ x, f x ∂(μs i)) := by
    intro K
    have hK : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
    have hg : LowerSemicontinuous fun x => ENNReal.truncateToReal K (f x) :=
      (ENNReal.continuous_truncateToReal hK).comp_lowerSemicontinuous hf
        (ENNReal.monotone_truncateToReal hK)
    have e : ∀ x, ENNReal.ofReal (ENNReal.truncateToReal K (f x)) = min (f x) K := by
      intro x
      rw [ENNReal.truncateToReal, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hK (min_le_left _ _)),
        min_comm]
    have := lintegral_le_liminf_lintegral_of_lowerSemicontinuous_real hg
      (fun _ => ENNReal.truncateToReal_nonneg) h_opens
    simp_rw [e] at this
    exact this.trans (liminf_le_liminf (Eventually.of_forall fun n =>
      lintegral_mono fun x => min_le_left _ _))
  rw [lintegral_eq_iSup_lintegral_min hf.measurable]
  exact iSup_le key

end Portmanteau

/-! ### The pointwise Bayes infimum -/

section BayesInf

variable {q : ℕ}

/-- The pointwise **Bayes infimum** `inf_t ∑_{h ∈ I} π(h) ℓ(t - h) e^{lam h}` of the posterior
risk, for a loss `ℓ`, a finite set `I` of local alternatives with prior weights `π` and
log-likelihood ratios `lam`. -/
noncomputable def bayesInf (ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (I : Finset (EuclideanSpace ℝ (Fin q))) (π : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (lam : EuclideanSpace ℝ (Fin q) → ℝ) : ℝ≥0∞ :=
  ⨅ t, ∑ h ∈ I, π h * ℓ (t - h) * ENNReal.ofReal (Real.exp (lam h))

variable {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} {I : Finset (EuclideanSpace ℝ (Fin q))}
  {π : EuclideanSpace ℝ (Fin q) → ℝ≥0∞}

/-- **Multiplicative Lipschitz bound** for the Bayes infimum: if `lam' ≤ lam + δ` on `I`, then
`G(lam') ≤ e^δ G(lam)`. -/
theorem bayesInf_le_exp_mul {lam lam' : EuclideanSpace ℝ (Fin q) → ℝ} {δ : ℝ}
    (h : ∀ h ∈ I, lam' h ≤ lam h + δ) :
    bayesInf ℓ I π lam' ≤ ENNReal.ofReal (Real.exp δ) * bayesInf ℓ I π lam := by
  unfold bayesInf
  rw [ENNReal.mul_iInf_of_ne (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top]
  refine le_iInf fun t => (iInf_le _ t).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  calc π g * ℓ (t - g) * ENNReal.ofReal (Real.exp (lam' g))
      ≤ π g * ℓ (t - g) * ENNReal.ofReal (Real.exp δ * Real.exp (lam g)) := by
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [h g hg])
    _ = _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

/-- The Gaussian-shift Bayes infimum `z ↦ G(⟪·, z⟫ - c)` is **lower semicontinuous**. -/
theorem lowerSemicontinuous_bayesInf_inner (c : EuclideanSpace ℝ (Fin q) → ℝ) :
    LowerSemicontinuous fun z : EuclideanSpace ℝ (Fin q) =>
      bayesInf ℓ I π (fun h => ⟪h, z⟫ - c h) := by
  set R : ℝ := ∑ h ∈ I, ‖h‖ with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun h _ => norm_nonneg h
  have bound : ∀ z z' : EuclideanSpace ℝ (Fin q),
      bayesInf ℓ I π (fun h => ⟪h, z⟫ - c h) ≤
        ENNReal.ofReal (Real.exp (R * ‖z' - z‖)) * bayesInf ℓ I π (fun h => ⟪h, z'⟫ - c h) := by
    intro z z'
    refine bayesInf_le_exp_mul fun h hh => ?_
    have h1 : ⟪h, z⟫ - ⟪h, z'⟫ ≤ ‖h‖ * ‖z' - z‖ := by
      rw [← inner_sub_right]
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [norm_sub_rev]
    have h2 : ‖h‖ ≤ R := Finset.single_le_sum (f := fun h => ‖h‖)
      (fun h _ => norm_nonneg h) hh
    have h3 : ‖h‖ * ‖z' - z‖ ≤ R * ‖z' - z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith
  intro z y hy
  have hytop : y ≠ ∞ := ne_top_of_lt hy
  have ht : Tendsto (fun z' : EuclideanSpace ℝ (Fin q) =>
      ENNReal.ofReal (Real.exp (R * ‖z' - z‖)) * y) (𝓝 z) (𝓝 y) := by
    have hc : Continuous fun z' : EuclideanSpace ℝ (Fin q) =>
        ENNReal.ofReal (Real.exp (R * ‖z' - z‖)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := ENNReal.Tendsto.mul_const (hc.tendsto z) (Or.inr hytop)
    simpa using this
  filter_upwards [ht.eventually (gt_mem_nhds hy)] with z' hz'
  have hb := bound z z'
  have hne0 : ENNReal.ofReal (Real.exp (R * ‖z' - z‖)) ≠ 0 := by simp [Real.exp_pos]
  have hz'' : ENNReal.ofReal (Real.exp (R * ‖z' - z‖)) * y <
      ENNReal.ofReal (Real.exp (R * ‖z' - z‖)) * bayesInf ℓ I π (fun h => ⟪h, z'⟫ - c h) :=
    hz'.trans_le hb
  exact (ENNReal.mul_lt_mul_iff_right hne0 ENNReal.ofReal_ne_top).1 hz''

end BayesInf

/-! ### The asymptotic Bayes reduction -/

section Reduction

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)}
  [∀ h n, IsProbabilityMeasure (Q h n)]
  {T Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ}
  {Γ : Matrix (Fin q) (Fin q) ℝ}

/-- **Asymptotic Bayes reduction** (first half of Hájek's proof of the local asymptotic minimax
theorem, van der Vaart 1998, Thm 8.11). For LAN experiments `Qₙʰ ≪ Pₙ` with log-likelihood ratios
`Λₙʰ = ⟪h, Δₙ⟫ - ½hᵀΓh + o_P(1)` and `Δₙ ⇒ N(0, Γ)` under `Pₙ`, for **every** measurable
estimator sequence `Tₙ` (not assumed regular or tight), every measurable loss `ℓ ≥ 0`, every
finite set `I` of local alternatives and weights `π`:
`∫⁻ inf_t ∑_{h∈I} π(h) ℓ(t-h) e^{⟪h,z⟫ - ½hᵀΓh} dN(0,Γ)(z) ≤ liminf_n ∑_{h∈I} π(h) E_{Qₙʰ} ℓ(Tₙ-h)`.
The left side is the Bayes risk for the prior `π` in the Gaussian shift limit experiment. -/
theorem lintegral_bayesInf_le_liminf_bayes_risk
    (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ))
    (hT : ∀ n, Measurable (T n)) {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : Measurable ℓ)
    (I : Finset (EuclideanSpace ℝ (Fin q))) (π : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) :
    ∫⁻ z, bayesInf ℓ I π (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)
        ∂(multivariateGaussian 0 Γ) ≤
      liminf (fun n => ∑ h ∈ I, π h * ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) atTop := by
  set c : EuclideanSpace ℝ (Fin q) → ℝ := fun h => h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2 with hc
  set F : EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun z => bayesInf ℓ I π (fun h => ⟪h, z⟫ - c h)
    with hF
  have hFlsc : LowerSemicontinuous F := lowerSemicontinuous_bayesInf_inner c
  set B : ℕ → ℝ≥0∞ := fun n => ∑ h ∈ I, π h * ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n) with hBdef
  set N := multivariateGaussian 0 Γ
  -- (1) the Bayes risk dominates the integral of the pointwise Bayes infimum
  have h1 : ∀ n, ∫⁻ ω, bayesInf ℓ I π (fun h => Λ h n ω) ∂(P n) ≤ B n := by
    intro n
    have hmeas : ∀ h, Measurable fun ω => (Q h n).rnDeriv (P n) ω * ℓ (T n ω - h) := fun h =>
      (Measure.measurable_rnDeriv _ _).mul (hℓ.comp ((hT n).sub_const h))
    have hrisk : ∀ h, ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n) =
        ∫⁻ ω, (Q h n).rnDeriv (P n) ω * ℓ (T n ω - h) ∂(P n) := fun h =>
      (lintegral_rnDeriv_mul (hQP h n) (hℓ.comp ((hT n).sub_const h)).aemeasurable).symm
    have hB : B n = ∫⁻ ω, ∑ h ∈ I, π h * ((Q h n).rnDeriv (P n) ω * ℓ (T n ω - h)) ∂(P n) := by
      simp only [hBdef, hrisk]
      rw [lintegral_finsetSum _ (fun h _ => (hmeas h).const_mul _)]
      exact Finset.sum_congr rfl fun h _ => (lintegral_const_mul _ (hmeas h)).symm
    rw [hB]
    refine lintegral_mono_ae ?_
    have hall : ∀ᵐ ω ∂(P n), ∀ h ∈ I,
        (Q h n).rnDeriv (P n) ω = ENNReal.ofReal (Real.exp (Λ h n ω)) := by
      rw [eventually_all_finset]
      intro h _
      filter_upwards [hΛ h n, Measure.rnDeriv_lt_top (Q h n) (P n)] with ω h1 h2
      rw [← h1, ENNReal.ofReal_toReal h2.ne]
    filter_upwards [hall] with ω hω
    refine (iInf_le _ (T n ω)).trans (le_of_eq (Finset.sum_congr rfl fun h hh => ?_))
    rw [hω h hh]
    ring
  -- (2) for each `δ > 0` and truncation level `K`
  have h2 : ∀ δ > (0 : ℝ), ∀ K : ℕ,
      ∫⁻ z, min (F z) K ∂N ≤ ENNReal.ofReal (Real.exp δ) * liminf B atTop := by
    intro δ hδ K
    set Bad : ∀ n, Set (Ω n) := fun n => ⋃ h ∈ I, {ω | δ ≤ |Λ h n ω - (⟪h, Δ n ω⟫ - c h)|}
      with hBad_def
    have hBad : Tendsto (fun n => P n (Bad n)) atTop (𝓝 0) := by
      have hs : Tendsto (fun n => ∑ h ∈ I, P n {ω | δ ≤ |Λ h n ω - (⟪h, Δ n ω⟫ - c h)|})
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum I fun h _ => hLAN h δ hδ
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
        (fun n => zero_le) (fun n => measure_biUnion_finset_le _ _)
    set S : ∀ n, Set (Ω n) := fun n => toMeasurable (P n) (Bad n) with hS_def
    have hgood : ∀ n ω, ω ∉ S n →
        F (Δ n ω) ≤ ENNReal.ofReal (Real.exp δ) * bayesInf ℓ I π (fun h => Λ h n ω) := by
      intro n ω hω
      have hω' : ω ∉ Bad n := fun h => hω (subset_toMeasurable _ _ h)
      refine bayesInf_le_exp_mul fun h hh => ?_
      have : ¬ δ ≤ |Λ h n ω - (⟪h, Δ n ω⟫ - c h)| := fun hle =>
        hω' (mem_iUnion₂.2 ⟨h, hh, hle⟩)
      push Not at this
      linarith [(abs_lt.1 this).1]
    have h3 : ∀ n, ∫⁻ ω, min (F (Δ n ω)) K ∂(P n) ≤
        ENNReal.ofReal (Real.exp δ) * B n + K * P n (Bad n) := by
      intro n
      have hSm : MeasurableSet (S n) := measurableSet_toMeasurable _ _
      rw [← lintegral_add_compl _ hSm, add_comm]
      gcongr ?_ + ?_
      · calc ∫⁻ ω in (S n)ᶜ, min (F (Δ n ω)) K ∂P n
            ≤ ∫⁻ ω in (S n)ᶜ, ENNReal.ofReal (Real.exp δ) *
                bayesInf ℓ I π (fun h => Λ h n ω) ∂P n :=
              setLIntegral_mono' hSm.compl fun ω hω => (min_le_left _ _).trans (hgood n ω hω)
          _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp δ) * bayesInf ℓ I π (fun h => Λ h n ω) ∂P n :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (Real.exp δ) * ∫⁻ ω, bayesInf ℓ I π (fun h => Λ h n ω) ∂P n :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr; exact h1 n
      · calc ∫⁻ ω in S n, min (F (Δ n ω)) K ∂P n ≤ ∫⁻ ω in S n, (K : ℝ≥0∞) ∂P n :=
              setLIntegral_mono' hSm fun ω _ => min_le_right _ _
          _ = K * P n (S n) := setLIntegral_const _ _
          _ = _ := by rw [hS_def, measure_toMeasurable]
    have hlsc : LowerSemicontinuous fun z => min (F z) K := hFlsc.inf lowerSemicontinuous_const
    have h4 : ∫⁻ z, min (F z) K ∂N ≤
        liminf (fun n => ∫⁻ ω, min (F (Δ n ω)) K ∂(P n)) atTop := by
      have hopen : ∀ G, IsOpen G → N G ≤ liminf (fun n => (P n).map (Δ n) G) atTop := by
        intro G hG
        have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΔ.tendsto hG
        simpa [N, Measure.map_id] using this
      refine (lintegral_le_liminf_lintegral_of_lowerSemicontinuous hlsc hopen).trans
        (le_of_eq ?_)
      congr 1
      funext n
      exact lintegral_map' hlsc.measurable.aemeasurable (hΔ.forall_aemeasurable n)
    have hKB : Tendsto (fun n => (K : ℝ≥0∞) * P n (Bad n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hBad (Or.inr (ENNReal.natCast_ne_top K))
    calc ∫⁻ z, min (F z) K ∂N
        ≤ liminf (fun n => ∫⁻ ω, min (F (Δ n ω)) K ∂(P n)) atTop := h4
      _ ≤ liminf ((fun n => ENNReal.ofReal (Real.exp δ) * B n) +
            fun n => (K : ℝ≥0∞) * P n (Bad n)) atTop :=
          liminf_le_liminf (Eventually.of_forall h3)
      _ = liminf (fun n => ENNReal.ofReal (Real.exp δ) * B n) atTop :=
          ENNReal.liminf_add_of_right_tendsto_zero hKB _
      _ = _ := ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top
  -- (3) remove the truncation and let `δ → 0`
  have h5 : ∀ δ > (0 : ℝ), ∫⁻ z, F z ∂N ≤ ENNReal.ofReal (Real.exp δ) * liminf B atTop := by
    intro δ hδ
    rw [lintegral_eq_iSup_lintegral_min hFlsc.measurable]
    exact iSup_le (h2 δ hδ)
  by_cases hL : liminf B atTop = ∞
  · rw [hL]; exact le_top
  have hone : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 1) := by
    have : Tendsto (fun k : ℕ => Real.exp (1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using this
    simpa using ENNReal.tendsto_ofReal this
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (1 / ((k : ℝ) + 1))) * liminf B atTop)
      atTop (𝓝 (liminf B atTop)) := by
    simpa using ENNReal.Tendsto.mul_const hone (Or.inr hL)
  exact ge_of_tendsto' ht fun k => h5 _ Nat.one_div_pos_of_nat

/-! ### Reduction of the local asymptotic minimax theorem to the limit experiment -/

/-- **Bayes lower bound in the Gaussian shift limit experiment, uniform finite priors**:
for every `Γ ≻ 0` and every bowl-shaped lower semicontinuous loss `ℓ`, the minimax risk
`∫ ℓ dN(0, Γ⁻¹)` of the Gaussian shift experiment `N(Γh, Γ)` (observed through `z`, with
likelihood ratios `e^{⟪h, z⟫ - ½hᵀΓh}` against `N(0, Γ)`) is approached by Bayes risks of uniform
priors on finite sets `I`:
`∫⁻ ℓ dN(0,Γ⁻¹) ≤ sup_I |I|⁻¹ ∫⁻ inf_t ∑_{h∈I} ℓ(t - h) e^{⟪h,z⟫ - ½hᵀΓh} dN(0,Γ)(z)`.
This is a statement about a single Gaussian experiment (no sequences); by
`lamStatement_of_limitBayesBound` it implies the local asymptotic minimax theorem
`LAMStatement q`. -/
def LimitBayesBound (q : ℕ) : Prop :=
  ∀ (Γ : Matrix (Fin q) (Fin q) ℝ), Γ.PosDef →
    ∀ (ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞), IsBowlShaped ℓ → LowerSemicontinuous ℓ →
      ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin q)), (I.card : ℝ≥0∞)⁻¹ *
          ∫⁻ z, bayesInf ℓ I 1 (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)
            ∂(multivariateGaussian 0 Γ)

/-- **Max risk over a finite set dominates the limit uniform-prior Bayes risk**: under LAN, for
every measurable estimator sequence `Tₙ`, measurable loss `ℓ` and finite set `I`,
`|I|⁻¹ ∫⁻ inf_t ∑_{h∈I} ℓ(t-h) e^{⟪h,z⟫ - ½hᵀΓh} dN(0,Γ)(z) ≤ liminf_n max_{h∈I} E_{Qₙʰ} ℓ(Tₙ-h)`. -/
theorem card_inv_mul_lintegral_bayesInf_le_liminf_max_risk {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)} [∀ h n, IsProbabilityMeasure (Q h n)]
    {T Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ}
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ))
    (hT : ∀ n, Measurable (T n)) {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : Measurable ℓ)
    (I : Finset (EuclideanSpace ℝ (Fin q))) :
    (I.card : ℝ≥0∞)⁻¹ * ∫⁻ z, bayesInf ℓ I 1 (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)
        ∂(multivariateGaussian 0 Γ) ≤
      liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) atTop := by
  have hA := lintegral_bayesInf_le_liminf_bayes_risk hQP hΛ hLAN hΔ hT hℓ I 1
  set L := liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) atTop
  have hle : liminf (fun n => ∑ h ∈ I, (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) h *
      ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) atTop ≤ (I.card : ℝ≥0∞) * L := by
    rw [← ENNReal.liminf_const_mul_of_ne_top (ENNReal.natCast_ne_top _)]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    simp only [Pi.one_apply, one_mul]
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun h hh =>
      Finset.le_sup (f := fun h => ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) hh
  calc (I.card : ℝ≥0∞)⁻¹ * ∫⁻ z, bayesInf ℓ I 1 (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)
        ∂(multivariateGaussian 0 Γ) ≤ (I.card : ℝ≥0∞)⁻¹ * ((I.card : ℝ≥0∞) * L) := by
        gcongr
        exact hA.trans hle
    _ ≤ L := by
        by_cases h0 : I.card = 0
        · simp [h0]
        · rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast h0)
            (ENNReal.natCast_ne_top _), one_mul]

/-- **The local asymptotic minimax theorem reduces to the limit experiment**:
`LimitBayesBound q → LAMStatement q`. -/
theorem lamStatement_of_limitBayesBound (hB : LimitBayesBound q) : LAMStatement q := by
  intro Ω _ P _ Q _ Δ Λ Γ hΓ hQP hΛ hLAN hΔ T hT ℓ hbowl hlsc
  refine (hB Γ hΓ ℓ hbowl hlsc).trans (iSup_mono fun I => ?_)
  exact card_inv_mul_lintegral_bayesInf_le_liminf_max_risk hQP hΛ hLAN hΔ hT hbowl.measurable I

end Reduction

/-! ### Squared error of linear combinations -/

section MSE

variable {q : ℕ}

/-- **Squared error of a linear combination is bowl-shaped**: `x ↦ ⟪a, x⟫²`. -/
theorem isBowlShaped_inner_sq (a : EuclideanSpace ℝ (Fin q)) :
    IsBowlShaped fun x : EuclideanSpace ℝ (Fin q) => ENNReal.ofReal (⟪a, x⟫ ^ 2) where
  measurable := ENNReal.measurable_ofReal.comp (by fun_prop)
  neg x := by simp [inner_neg_right]
  convex_le c := by
    have hJ : Convex ℝ {y : ℝ | ENNReal.ofReal (y ^ 2) ≤ c} := by
      refine convex_iff_ordConnected.2 ⟨fun y1 hy1 y2 hy2 y hy => ?_⟩
      have hsq : y ^ 2 ≤ max (y1 ^ 2) (y2 ^ 2) := by
        rcases le_total 0 y with h0 | h0
        · exact le_max_of_le_right (by nlinarith [hy.1, hy.2])
        · exact le_max_of_le_left (by nlinarith [hy.1, hy.2])
      calc ENNReal.ofReal (y ^ 2) ≤ ENNReal.ofReal (max (y1 ^ 2) (y2 ^ 2)) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = max (ENNReal.ofReal (y1 ^ 2)) (ENNReal.ofReal (y2 ^ 2)) := ENNReal.ofReal_max _ _
        _ ≤ c := max_le hy1 hy2
    exact hJ.linear_preimage (innerₛₗ ℝ a)

/-- `x ↦ ⟪a, x⟫²` is continuous, hence lower semicontinuous. -/
theorem lowerSemicontinuous_inner_sq (a : EuclideanSpace ℝ (Fin q)) :
    LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin q) => ENNReal.ofReal (⟪a, x⟫ ^ 2) :=
  (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous

/-- **Variance of a linear combination of a centred Gaussian vector**:
`∫⁻ ⟪a, x⟫² dN(0, S) = aᵀ S a`. -/
theorem lintegral_inner_sq_multivariateGaussian {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) (a : EuclideanSpace ℝ (Fin q)) :
    ∫⁻ x, ENNReal.ofReal (⟪a, x⟫ ^ 2) ∂(multivariateGaussian 0 S) =
      ENNReal.ofReal (a.ofLp ⬝ᵥ S *ᵥ a.ofLp) := by
  have hmp := measurePreserving_inner_multivariateGaussian (μ := 0) hS a
  rw [hmp.lintegral_comp (f := fun y : ℝ => ENNReal.ofReal (y ^ 2))
    (ENNReal.measurable_ofReal.comp (by fun_prop))]
  simp only [inner_zero_right]
  set v : ℝ≥0 := (a.ofLp ⬝ᵥ S *ᵥ a.ofLp).toNNReal
  have hint : ∫ y, y ^ 2 ∂(gaussianReal 0 v) = v := by
    have := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simpa [integral_id_gaussianReal] using this
  rw [← ofReal_integral_eq_lintegral_ofReal, hint]
  · simp only [v, Real.coe_toNNReal']
    rw [max_eq_left]
    simpa using hS.dotProduct_mulVec_nonneg a.ofLp
  · exact (memLp_id_gaussianReal 2).integrable_sq
  · exact Eventually.of_forall fun y => sq_nonneg y

/-- **Local asymptotic minimax bound for the squared error of linear combinations** (the special
case used for jet-term estimators): granted the local asymptotic minimax theorem
`LAMStatement q` (which follows from `LimitBayesBound q` by `lamStatement_of_limitBayesBound`),
for **every** measurable estimator sequence `Tₙ` in a LAN sequence with information `Γ ≻ 0` and
every direction `a`, the worst-case (over finite sets of local alternatives) asymptotic mean
squared error of `⟪a, Tₙ⟫` is at least `aᵀΓ⁻¹a`. -/
theorem lam_inner_sq_of_lamStatement (hL : LAMStatement q) {Ω : ℕ → Type}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)) [∀ h n, IsProbabilityMeasure (Q h n)]
    (Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ))
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (hT : ∀ n, Measurable (T n))
    (a : EuclideanSpace ℝ (Fin q)) :
    ENNReal.ofReal (a.ofLp ⬝ᵥ Γ⁻¹ *ᵥ a.ofLp) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun n => I.sup fun h => ∫⁻ ω, ENNReal.ofReal (⟪a, T n ω - h⟫ ^ 2) ∂(Q h n))
          atTop := by
  rw [← lintegral_inner_sq_multivariateGaussian hΓ.inv.posSemidef a]
  exact hL P Q Δ Λ Γ hΓ hQP hΛ hLAN hΔ T hT _ (isBowlShaped_inner_sq a)
    (lowerSemicontinuous_inner_sq a)

end MSE

/-! ### Reduction of the limit Bayes bound to indicator losses of closed convex sets -/

section Sets

variable {q : ℕ}

/-- **Superadditivity of the Bayes infimum** in the loss. -/
theorem sum_mul_bayesInf_le {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞)
    (ℓ : ι → EuclideanSpace ℝ (Fin q) → ℝ≥0∞) (I : Finset (EuclideanSpace ℝ (Fin q)))
    (π : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) (lam : EuclideanSpace ℝ (Fin q) → ℝ) :
    ∑ j ∈ s, c j * bayesInf (ℓ j) I π lam ≤
      bayesInf (fun x => ∑ j ∈ s, c j * ℓ j x) I π lam := by
  refine le_iInf fun t => ?_
  calc ∑ j ∈ s, c j * bayesInf (ℓ j) I π lam
      ≤ ∑ j ∈ s, c j * ∑ h ∈ I, π h * ℓ j (t - h) * ENNReal.ofReal (Real.exp (lam h)) := by
        gcongr with j hj
        exact iInf_le _ t
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- The Bayes infimum is monotone in the loss. -/
theorem bayesInf_mono {ℓ ℓ' : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : ∀ x, ℓ x ≤ ℓ' x)
    (I : Finset (EuclideanSpace ℝ (Fin q))) (π : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (lam : EuclideanSpace ℝ (Fin q) → ℝ) : bayesInf ℓ I π lam ≤ bayesInf ℓ' I π lam :=
  iInf_mono fun t => Finset.sum_le_sum fun h _ => by gcongr; exact hℓ _

/-- Superadditivity of `liminf` over finite sums in `[0, ∞]`. -/
theorem sum_liminf_le_liminf_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    ∑ j ∈ s, liminf (u j) atTop ≤ liminf (fun k => ∑ j ∈ s, u j k) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (add_le_add_right ih _).trans ?_
    refine (ENNReal.le_liminf_add _ _).trans (le_of_eq ?_)
    congr 1
    funext k
    rw [Finset.sum_insert ha]
    rfl

/-- **Layer-cake lower approximation**: with
`ℓₘ(y) = ∑_{j < m²} m⁻¹ 1{y > (j+1)/m}`, every `y ∈ [0, ∞]` satisfies `y ≤ liminf_m ℓₘ(y)`. -/
theorem le_liminf_layer (y : ℝ≥0∞) :
    y ≤ liminf (fun m : ℕ => ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ *
      {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y) atTop := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨r', hrr', hr'y⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hrr'' : r < r' := by exact_mod_cast hrr'
  refine le_liminf_of_le (by isBoundedDefault) ?_
  -- for `m` large, `k = ⌈r m⌉₊` satisfies `r ≤ k/m < r'` and `k ≤ m²`
  obtain ⟨M, hM⟩ := exists_nat_gt (max ((r' - r : ℝ)⁻¹) ((r : ℝ) + 1))
  have hpos : (0 : ℝ) < r' - r := by
    have : (r : ℝ) < r' := by exact_mod_cast hrr''
    linarith
  filter_upwards [eventually_ge_atTop M] with m hm
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (r' - r : ℝ)⁻¹ < m := lt_of_le_of_lt (le_max_left _ _) (hM.trans_le hmM)
  have hm2 : (r : ℝ) + 1 < m := lt_of_le_of_lt (le_max_right _ _) (hM.trans_le hmM)
  have hmpos : (0 : ℝ) < m := by linarith [r.2]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by
    have : m ≠ 0 := by rintro rfl; simp at hmpos
    exact_mod_cast this
  set k := ⌈(r : ℝ) * m⌉₊ with hk
  have hk1 : (r : ℝ) * m ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < r * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkm : k ≤ m ^ 2 := by
    have : (k : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  have hkr' : (k : ℝ) / m < r' := by
    rw [div_lt_iff₀ hmpos]
    have : 1 < (r' - r : ℝ) * m := by
      rw [inv_lt_iff_one_lt_mul₀ hpos] at hm1
      linarith
    nlinarith
  have hkr : (r : ℝ) ≤ k / m := by rw [le_div_iff₀ hmpos]; exact hk1
  -- each of the first `k` indicators is `1`
  have hterm : ∀ j ∈ Finset.range k, (m : ℝ≥0∞)⁻¹ *
      {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y = (m : ℝ≥0∞)⁻¹ := by
    intro j hj
    have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
    have hlt : ((j : ℝ≥0∞) + 1) / m < y := by
      have h1 : ((j : ℝ≥0∞) + 1) / m = ENNReal.ofReal (((j : ℝ) + 1) / m) := by
        rw [ENNReal.ofReal_div_of_pos hmpos]
        congr 1
        · rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
        · simp
      rw [h1]
      refine lt_of_le_of_lt ?_ hr'y
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right ?_ hmpos.le).trans hkr'.le)
      exact_mod_cast hjk
    rw [Set.indicator_of_mem (by simpa using hlt), Pi.one_apply, mul_one]
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal ((k : ℝ) / m) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hkr
    _ = ∑ j ∈ Finset.range k, (m : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_div_of_pos hmpos,
          div_eq_mul_inv]
        simp
    _ = ∑ j ∈ Finset.range k, (m : ℝ≥0∞)⁻¹ *
          {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y :=
        (Finset.sum_congr rfl hterm).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hkm)

/-- The layer-cake lower approximation is below the identity:
`∑_{j < N} m⁻¹ 1{y > (j+1)/m} ≤ y`. -/
theorem sum_layer_le (y : ℝ≥0∞) (m N : ℕ) :
    ∑ j ∈ Finset.range N, (m : ℝ≥0∞)⁻¹ *
      {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y ≤ y := by
  suffices h : ∀ N : ℕ, ∑ j ∈ Finset.range N, (m : ℝ≥0∞)⁻¹ *
      {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y ≤ y ∧
      ∑ j ∈ Finset.range N, (m : ℝ≥0∞)⁻¹ *
        {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y ≤ (N : ℝ≥0∞) / m from (h N).1
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hy : y ≤ ((N : ℝ≥0∞) + 1) / m
    · rw [Set.indicator_of_notMem (by simpa using hy), mul_zero, add_zero]
      refine ⟨ih.1, ih.2.trans ?_⟩
      gcongr
      simp
    · have hlt : ((N : ℝ≥0∞) + 1) / m < y := not_le.1 hy
      rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply, mul_one]
      have h2 : ∑ j ∈ Finset.range N, (m : ℝ≥0∞)⁻¹ *
          {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 y + (m : ℝ≥0∞)⁻¹ ≤
          ((N + 1 : ℕ) : ℝ≥0∞) / m := by
        calc _ ≤ (N : ℝ≥0∞) / m + (m : ℝ≥0∞)⁻¹ := by gcongr; exact ih.2
          _ = ((N + 1 : ℕ) : ℝ≥0∞) / m := by
            rw [div_eq_mul_inv, div_eq_mul_inv, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine ⟨h2.trans ?_, h2⟩
      push_cast
      exact hlt.le

/-- **Bayes lower bound in the limit experiment for indicator losses of closed convex symmetric
sets**, along a fixed sequence of finite sets `I k` (e.g. finer and wider grids) that does not
depend on the set: `N(0,Γ⁻¹)(Cᶜ) ≤ liminf_k |I k|⁻¹ ∫⁻ inf_t ∑_{h∈I k} 1{t - h ∉ C} e^{⟪h,z⟫ -
½hᵀΓh} dN(0,Γ)(z)`. By `limitBayesBound_of_sets` this implies `LimitBayesBound q`, hence the local
asymptotic minimax theorem. -/
def LimitBayesBoundSets (q : ℕ) : Prop :=
  ∀ (Γ : Matrix (Fin q) (Fin q) ℝ), Γ.PosDef → ∃ I : ℕ → Finset (EuclideanSpace ℝ (Fin q)),
    ∀ C : Set (EuclideanSpace ℝ (Fin q)), IsClosed C → Convex ℝ C → (∀ x ∈ C, -x ∈ C) →
      multivariateGaussian 0 Γ⁻¹ Cᶜ ≤ liminf (fun k => ((I k).card : ℝ≥0∞)⁻¹ *
        ∫⁻ z, bayesInf (Cᶜ.indicator 1) (I k) 1 (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)
          ∂(multivariateGaussian 0 Γ)) atTop

/-- **Layer-cake reduction**: the limit Bayes bound for indicator losses of closed convex
symmetric sets implies it for all bowl-shaped lower semicontinuous losses. -/
theorem limitBayesBound_of_sets (hS : LimitBayesBoundSets q) : LimitBayesBound q := by
  intro Γ hΓ ℓ hb hlsc
  obtain ⟨I, hI⟩ := hS Γ hΓ
  set lam : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) → ℝ :=
    fun z h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2 with hlam
  set N := multivariateGaussian 0 Γ
  set G : ℕ → ℝ≥0∞ := fun k => ((I k).card : ℝ≥0∞)⁻¹ * ∫⁻ z, bayesInf ℓ (I k) 1 (lam z) ∂N
    with hG
  suffices h : ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤ liminf G atTop by
    refine h.trans ((liminf_le_limsup (f := atTop) (u := G)).trans
      (limsup_le_iSup.trans (iSup_le fun k => ?_)))
    exact le_iSup (fun J : Finset (EuclideanSpace ℝ (Fin q)) => (J.card : ℝ≥0∞)⁻¹ *
      ∫⁻ z, bayesInf ℓ J 1 (lam z) ∂N) (I k)
  set C : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
    fun m j => ℓ ⁻¹' {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m} with hC
  have hCc : ∀ m j, IsClosed (C m j) := fun m j => hlsc.isClosed_preimage _
  have hCv : ∀ m j, Convex ℝ (C m j) := fun m j => hb.convex_le _
  have hCs : ∀ m j, ∀ x ∈ C m j, -x ∈ C m j := by
    intro m j x hx
    simpa [hC, hb.neg] using hx
  set ℓm : ℕ → EuclideanSpace ℝ (Fin q) → ℝ≥0∞ :=
    fun m x => ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ * (C m j)ᶜ.indicator 1 x with hℓm
  have hind : ∀ m j x, (C m j)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) x =
      {s : ℝ≥0∞ | s ≤ ((j : ℝ≥0∞) + 1) / m}ᶜ.indicator 1 (ℓ x) := by
    intro m j x
    by_cases hx : ℓ x ≤ ((j : ℝ≥0∞) + 1) / m
    · rw [Set.indicator_of_notMem (by simpa [hC] using hx),
        Set.indicator_of_notMem (by simpa using hx)]
    · rw [Set.indicator_of_mem (by simpa [hC] using hx),
        Set.indicator_of_mem (by simpa using hx)]
      rfl
  have hℓm_le : ∀ m x, ℓm m x ≤ ℓ x := by
    intro m x
    simp only [hℓm, hind]
    exact sum_layer_le _ _ _
  have hmeasC : ∀ m j, Measurable ((C m j)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)) :=
    fun m j => measurable_one.indicator (hCc m j).measurableSet.compl
  have hℓm_meas : ∀ m, Measurable (ℓm m) := fun m =>
    Finset.measurable_sum _ fun j _ => (hmeasC m j).const_mul _
  -- the bound for each truncation level `m ≥ 1`
  have hm : ∀ m : ℕ, 1 ≤ m → ∫⁻ x, ℓm m x ∂(multivariateGaussian 0 Γ⁻¹) ≤ liminf G atTop := by
    intro m hm1
    have hminv : (m : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by exact_mod_cast (by omega : m ≠ 0))
    set g : ℕ → ℕ → ℝ≥0∞ := fun j k => ((I k).card : ℝ≥0∞)⁻¹ *
      ∫⁻ z, bayesInf ((C m j)ᶜ.indicator 1) (I k) 1 (lam z) ∂N with hg
    calc ∫⁻ x, ℓm m x ∂(multivariateGaussian 0 Γ⁻¹)
        = ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ * multivariateGaussian 0 Γ⁻¹ (C m j)ᶜ := by
          simp only [hℓm]
          rw [lintegral_finsetSum _ fun j _ => (hmeasC m j).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_const_mul _ (hmeasC m j),
            lintegral_indicator_one (hCc m j).measurableSet.compl]
      _ ≤ ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ * liminf (g j) atTop := by
          gcongr with j hj
          exact hI _ (hCc m j) (hCv m j) (hCs m j)
      _ = ∑ j ∈ Finset.range (m ^ 2), liminf (fun k => (m : ℝ≥0∞)⁻¹ * g j k) atTop := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.liminf_const_mul_of_ne_top hminv]
      _ ≤ liminf (fun k => ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ * g j k) atTop :=
          sum_liminf_le_liminf_sum _ _
      _ ≤ liminf G atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          have hFm : ∀ j, Measurable fun z =>
              bayesInf ((C m j)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)) (I k) 1
                (lam z) := fun j =>
            (lowerSemicontinuous_bayesInf_inner _).measurable
          calc ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ * g j k
              = ((I k).card : ℝ≥0∞)⁻¹ * ∫⁻ z, ∑ j ∈ Finset.range (m ^ 2), (m : ℝ≥0∞)⁻¹ *
                  bayesInf ((C m j)ᶜ.indicator 1) (I k) 1 (lam z) ∂N := by
                rw [lintegral_finsetSum _ fun j _ => (hFm j).const_mul _, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [lintegral_const_mul _ (hFm j), hg]
                ring
            _ ≤ ((I k).card : ℝ≥0∞)⁻¹ * ∫⁻ z, bayesInf ℓ (I k) 1 (lam z) ∂N := by
                gcongr with z
                exact (sum_mul_bayesInf_le _ _ _ _ _ _).trans
                  (bayesInf_mono (hℓm_le m) _ _ _)
  -- Fatou
  have hpt : ∀ x, ℓ x ≤ liminf (fun m => ℓm m x) atTop := by
    intro x
    simp only [hℓm, hind]
    exact le_liminf_layer _
  calc ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹)
      ≤ ∫⁻ x, liminf (fun m => ℓm m x) atTop ∂(multivariateGaussian 0 Γ⁻¹) :=
        lintegral_mono hpt
    _ ≤ liminf (fun m => ∫⁻ x, ℓm m x ∂(multivariateGaussian 0 Γ⁻¹)) atTop :=
        lintegral_liminf_le hℓm_meas
    _ ≤ liminf G atTop :=
        liminf_le_of_frequently_le' (Eventually.frequently
          ((eventually_ge_atTop 1).mono fun m hm1 => hm m hm1))

/-- **The local asymptotic minimax theorem follows from the limit-experiment bound for sets**. -/
theorem lamStatement_of_limitBayesBoundSets (hS : LimitBayesBoundSets q) : LAMStatement q :=
  lamStatement_of_limitBayesBound (limitBayesBound_of_sets hS)

end Sets

end AsymptoticStats
