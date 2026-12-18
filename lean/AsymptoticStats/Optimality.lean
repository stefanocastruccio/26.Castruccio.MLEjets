import AsymptoticStats.PrekopaLeindlerND
import AsymptoticStats.ConvolutionMulti

/-!
# Optimality of regular estimators (bowl-shaped losses)

Consequences of Anderson's lemma and Hájek's convolution theorem (van der Vaart 1998, §8.5,
Lemma 8.5 and Thm 8.8 / Cor. 8.9) on `E = EuclideanSpace ℝ (Fin q)`.

## Main definitions

* `IsBowlShaped ℓ`: a loss `ℓ : E → ℝ≥0∞` that is measurable, even, and has convex sublevel
  sets `{ℓ ≤ c}` (hence every sublevel set is convex, symmetric and measurable);
* `LAMStatement`: the precise statement of the local asymptotic minimax theorem
  (van der Vaart 1998, Thm 8.11), recorded as a `Prop` for future work (not proved).

## Main results

* `IsBowlShaped.convex_lt`, `IsBowlShaped.measurableSet_lt`: strict sublevel sets are convex
  and measurable;
* examples: `isBowlShaped_comp_norm` (`g ∘ ‖·‖` with `g` monotone), `isBowlShaped_norm_rpow`
  (`‖x‖^p`), `isBowlShaped_min_norm_sq` (`min (‖x‖², K)`), `isBowlShaped_indicator_compl`
  (`1 - 1_C` for `C` convex, symmetric, measurable);
* `anderson_lintegral`: **Anderson's lemma for losses**: `∫⁻ ℓ dN(0,S) ≤ ∫⁻ ℓ(x + a) dN(0,S)(x)`;
* `anderson_lintegral_conv`: for every probability measure `M`,
  `∫⁻ ℓ dN(0,S) ≤ ∫⁻ ℓ d(N(0,S) ∗ M)`;
* `lintegral_le_of_regular`: under the hypotheses of `hajek_convolution_multi`,
  `∫⁻ ℓ dN(0,Γ⁻¹) ≤ ∫⁻ ℓ dL` for every bowl-shaped `ℓ`;
* `tendsto_risk_of_regular` / `integral_le_liminf_risk_of_regular`: for a bounded continuous
  nonnegative loss `ℓ` with `ofReal ∘ ℓ` bowl-shaped, the risks `E_{Qₙʰ} ℓ(Tₙ - h)` converge to
  `∫ ℓ dL ≥ ∫ ℓ dN(0,Γ⁻¹)`, for every `h`; in particular
  `∫ ℓ dN(0,Γ⁻¹) ≤ liminf_n E_{Qₙʰ} ℓ(Tₙ - h)`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Set
open scoped Topology ENNReal NNReal RealInnerProductSpace Pointwise BoundedContinuousFunction

namespace AsymptoticStats

variable {q : ℕ}

/-! ### Bowl-shaped losses -/

/-- A loss `ℓ : ℝ^q → [0, ∞]` is **bowl-shaped** (van der Vaart 1998, §8.5) if it is
measurable, symmetric (`ℓ(-x) = ℓ(x)`), and all its sublevel sets `{ℓ ≤ c}` are convex.
Equivalently, every sublevel set `{ℓ ≤ c}` is convex, symmetric and measurable. -/
structure IsBowlShaped (ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) : Prop where
  /-- `ℓ` is measurable. -/
  measurable : Measurable ℓ
  /-- `ℓ` is even. -/
  neg : ∀ x, ℓ (-x) = ℓ x
  /-- The sublevel sets of `ℓ` are convex. -/
  convex_le : ∀ c, Convex ℝ {x | ℓ x ≤ c}

namespace IsBowlShaped

variable {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞}

/-- The strict sublevel sets `{ℓ < c}` of a bowl-shaped loss are convex. -/
theorem convex_lt (hℓ : IsBowlShaped ℓ) (c : ℝ≥0∞) : Convex ℝ {x | ℓ x < c} := by
  intro x hx y hy a b ha hb hab
  have hx' : x ∈ {z | ℓ z ≤ max (ℓ x) (ℓ y)} := by simp
  have hy' : y ∈ {z | ℓ z ≤ max (ℓ x) (ℓ y)} := by simp
  exact lt_of_le_of_lt (hℓ.convex_le _ hx' hy' ha hb hab) (max_lt (show ℓ x < c from hx) (show ℓ y < c from hy))

/-- The strict sublevel sets `{ℓ < c}` of a bowl-shaped loss are measurable. -/
theorem measurableSet_lt (hℓ : IsBowlShaped ℓ) (c : ℝ≥0∞) : MeasurableSet {x | ℓ x < c} :=
  _root_.measurableSet_lt hℓ.measurable measurable_const

/-- The sublevel sets `{ℓ ≤ c}` of a bowl-shaped loss are measurable. -/
theorem measurableSet_le (hℓ : IsBowlShaped ℓ) (c : ℝ≥0∞) : MeasurableSet {x | ℓ x ≤ c} :=
  _root_.measurableSet_le hℓ.measurable measurable_const

end IsBowlShaped

/-- **Radial losses are bowl-shaped**: `x ↦ g ‖x‖` for any monotone `g : ℝ → [0, ∞]`. -/
theorem isBowlShaped_comp_norm {g : ℝ → ℝ≥0∞} (hg : Monotone g) :
    IsBowlShaped (q := q) fun x => g ‖x‖ where
  measurable := hg.measurable.comp measurable_norm
  neg x := by simp
  convex_le c := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    refine le_trans (hg (b := max ‖x‖ ‖y‖) ?_) ?_
    · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * max ‖x‖ ‖y‖ + b * max ‖x‖ ‖y‖ := by gcongr <;> simp
        _ = max ‖x‖ ‖y‖ := by rw [← add_mul, hab, one_mul]
    · rcases le_total ‖x‖ ‖y‖ with h | h
      · rw [max_eq_right h]; exact hy
      · rw [max_eq_left h]; exact hx

/-- **`‖x‖^p` is bowl-shaped** for every `p ≥ 0` (as `(ofReal ‖x‖)^p` in `[0, ∞]`). -/
theorem isBowlShaped_norm_rpow {p : ℝ} (hp : 0 ≤ p) :
    IsBowlShaped (q := q) fun x => ENNReal.ofReal ‖x‖ ^ p :=
  isBowlShaped_comp_norm fun _ _ h => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp

/-- **Truncated squared error `min (‖x‖², K)` is bowl-shaped**. -/
theorem isBowlShaped_min_norm_sq (K : ℝ≥0∞) :
    IsBowlShaped (q := q) fun x => min (ENNReal.ofReal ‖x‖ ^ 2) K :=
  isBowlShaped_comp_norm fun _ _ h => min_le_min_right _ (pow_le_pow_left (ENNReal.ofReal_le_ofReal h) 2)

/-- **`1 - 1_C` is bowl-shaped** (the loss `1{x ∉ C}`) for `C` convex, symmetric and measurable. -/
theorem isBowlShaped_indicator_compl {C : Set (EuclideanSpace ℝ (Fin q))} (hC : Convex ℝ C)
    (hCs : ∀ x ∈ C, -x ∈ C) (hCm : MeasurableSet C) :
    IsBowlShaped (Cᶜ.indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)) where
  measurable := measurable_one.indicator hCm.compl
  neg x := by
    by_cases hx : x ∈ C
    · have : -x ∈ C := hCs x hx
      simp [hx, this]
    · have : -x ∉ C := fun h => hx (by simpa using hCs _ h)
      simp [hx, this]
  convex_le c := by
    by_cases hc : 1 ≤ c
    · have : {x | Cᶜ.indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) x ≤ c} = univ := by
        refine eq_univ_of_forall fun x => ?_
        exact le_trans (indicator_le_self' (fun _ _ => zero_le_one) x) hc
      rw [this]; exact convex_univ
    · have : {x | Cᶜ.indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) x ≤ c} = C := by
        refine Set.ext fun x => ?_
        by_cases hx : x ∈ C <;> simp [hx, hc]
      rw [this]; exact hC

/-! ### Anderson's lemma for losses -/

/-- **Anderson's lemma for bowl-shaped losses** (van der Vaart 1998, Lemma 8.5): for every
covariance matrix `S` (degenerate allowed), every bowl-shaped `ℓ` and every shift `a`,
`∫⁻ ℓ dN(0,S) ≤ ∫⁻ ℓ(x + a) dN(0,S)(x)`. Proof: layer-cake formula and Anderson's lemma for the
(convex, symmetric, measurable) strict sublevel sets of `ℓ`. -/
theorem anderson_lintegral (S : Matrix (Fin q) (Fin q) ℝ) {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsBowlShaped ℓ) (a : EuclideanSpace ℝ (Fin q)) :
    ∫⁻ x, ℓ x ∂(multivariateGaussian 0 S) ≤ ∫⁻ x, ℓ (x + a) ∂(multivariateGaussian 0 S) := by
  set μ := multivariateGaussian 0 S
  have hm : Measurable fun x => ℓ (x + a) := hℓ.measurable.comp (measurable_add_const a)
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hℓ.measurable.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le μ hm.aemeasurable]
  refine lintegral_mono fun t => ?_
  set C := {x | ℓ x < ENNReal.ofReal t}
  have hCs : ∀ x ∈ C, -x ∈ C := fun x hx => by simpa [C, hℓ.neg] using hx
  have h1 : {x | ENNReal.ofReal t ≤ ℓ x} = Cᶜ := by ext x; simp [C]
  have h2 : {x | ENNReal.ofReal t ≤ ℓ (x + a)} = ((-a) +ᵥ C)ᶜ := by
    ext x; simp [C, Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  rw [h1, h2, prob_compl_eq_one_sub (hℓ.measurableSet_lt _),
    prob_compl_eq_one_sub ((hℓ.measurableSet_lt _).const_vadd _)]
  exact tsub_le_tsub_left (anderson_multivariateGaussian S (hℓ.convex_lt _) hCs
    (hℓ.measurableSet_lt _) (-a)) 1

/-- **Anderson's lemma for convolutions**: for every covariance matrix `S`, every probability
measure `M` on `ℝ^q` and every bowl-shaped `ℓ`, `∫⁻ ℓ dN(0,S) ≤ ∫⁻ ℓ d(N(0,S) ∗ M)`. -/
theorem anderson_lintegral_conv (S : Matrix (Fin q) (Fin q) ℝ)
    {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : IsBowlShaped ℓ)
    (M : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure M] :
    ∫⁻ x, ℓ x ∂(multivariateGaussian 0 S) ≤ ∫⁻ x, ℓ x ∂(multivariateGaussian 0 S ∗ M) := by
  rw [Measure.lintegral_conv hℓ.measurable,
    lintegral_lintegral_swap (f := fun x y => ℓ (x + y))
      (hℓ.measurable.comp measurable_add).aemeasurable]
  calc ∫⁻ x, ℓ x ∂(multivariateGaussian 0 S)
      = ∫⁻ _y, ∫⁻ x, ℓ x ∂(multivariateGaussian 0 S) ∂M := by simp
    _ ≤ _ := lintegral_mono fun y => anderson_lintegral S hℓ y

/-! ### Optimality of regular estimators -/

section Regular

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)}
  [∀ h n, IsProbabilityMeasure (Q h n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {T Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ}
  {Γ : Matrix (Fin q) (Fin q) ℝ} {T' Δ' : Ω' → EuclideanSpace ℝ (Fin q)}
  {L : Measure (EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure L]

/-- **Optimality of regular estimators** (van der Vaart 1998, Cor. 8.9 / §8.5): under the
hypotheses of `hajek_convolution_multi` (LAN with `Γ ≻ 0`, joint convergence
`(Tₙ, Δₙ) ⇒ (T, Δ)` with `Δ ~ N(0, Γ)`, regularity `Tₙ - h ⇒ L` under `Qₙʰ`), for every
bowl-shaped loss `ℓ`: `∫⁻ ℓ dN(0, Γ⁻¹) ≤ ∫⁻ ℓ dL`. -/
theorem lintegral_le_of_regular (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : IsBowlShaped ℓ) :
    ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤ ∫⁻ x, ℓ x ∂L := by
  rw [hajek_convolution_multi hΓ hQP hΛ hLAN hJ hΔ' hreg]
  exact anderson_lintegral_conv _ hℓ _

/-- **Asymptotic risk of regular estimators, bounded continuous losses**: under the hypotheses of
`hajek_convolution_multi`, for a bounded continuous loss `ℓ ≥ 0` such that `ofReal ∘ ℓ` is
bowl-shaped, and every `h`, the risks `E_{Qₙʰ} ℓ(Tₙ - h)` converge to `∫ ℓ dL`, and
`∫ ℓ dN(0, Γ⁻¹) ≤ ∫ ℓ dL`. -/
theorem tendsto_risk_of_regular (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (ℓ : EuclideanSpace ℝ (Fin q) →ᵇ ℝ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : IsBowlShaped fun x => ENNReal.ofReal (ℓ x)) (h : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun n => ∫ ω, ℓ (T n ω - h) ∂(Q h n)) atTop (𝓝 (∫ x, ℓ x ∂L)) ∧
      ∫ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤ ∫ x, ℓ x ∂L := by
  constructor
  · have hr := hreg h
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hr.forall_aemeasurable
      hr.aemeasurable_limit).1 hr ℓ
  · have hnn : ∀ μ : Measure (EuclideanSpace ℝ (Fin q)), 0 ≤ᵐ[μ] fun x => ℓ x :=
      fun _ => Eventually.of_forall hℓ0
    rw [integral_eq_lintegral_of_nonneg_ae (hnn _) ℓ.continuous.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (hnn _) ℓ.continuous.aestronglyMeasurable]
    exact ENNReal.toReal_mono (ℓ.integrable L).lintegral_lt_top.ne
      (lintegral_le_of_regular hΓ hQP hΛ hLAN hJ hΔ' hreg hℓ)

/-- **Local asymptotic lower bound for regular estimators, bounded continuous losses**: under the
hypotheses of `hajek_convolution_multi`, for a bounded continuous loss `ℓ ≥ 0` with `ofReal ∘ ℓ`
bowl-shaped and every `h`, `∫ ℓ dN(0, Γ⁻¹) ≤ liminf_n E_{Qₙʰ} ℓ(Tₙ - h)` (in fact the risks
converge, see `tendsto_risk_of_regular`). -/
theorem integral_le_liminf_risk_of_regular (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (multivariateGaussian 0 Γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L)
    (ℓ : EuclideanSpace ℝ (Fin q) →ᵇ ℝ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : IsBowlShaped fun x => ENNReal.ofReal (ℓ x)) (h : EuclideanSpace ℝ (Fin q)) :
    ∫ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
      liminf (fun n => ∫ ω, ℓ (T n ω - h) ∂(Q h n)) atTop := by
  obtain ⟨ht, hle⟩ := tendsto_risk_of_regular hΓ hQP hΛ hLAN hJ hΔ' hreg ℓ hℓ0 hℓ h
  rw [ht.liminf_eq]
  exact hle

end Regular

/-! ### The local asymptotic minimax theorem (statement only) -/

/-- **Statement of the local asymptotic minimax theorem** (van der Vaart 1998, Thm 8.11, in the
local-parameter form; *not proved here*, recorded for future work). For local experiments
`Q h n ≪ P n` (`h ∈ ℝ^q`) with log-likelihood ratios `Λ h n` satisfying LAN with `Γ ≻ 0` and
central sequence `Δₙ ⇒ N(0, Γ)` under `Pₙ`, for **every** estimator sequence `Tₙ` (measurable,
not assumed regular) and every bowl-shaped, lower semicontinuous loss `ℓ`,
`sup_{I finite} liminf_n max_{h ∈ I} E_{Qₙʰ} ℓ(Tₙ - h) ≥ ∫ ℓ dN(0, Γ⁻¹)`.
(The lower-semicontinuity assumption is the one under which the Bayes / asymptotic-representation
proof goes through; it only weakens the statement.) -/
def LAMStatement (q : ℕ) : Prop :=
  ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n))
    [∀ h n, IsProbabilityMeasure (Q h n)]
    (Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ),
    Γ.PosDef → (∀ h n, Q h n ≪ P n) →
    (∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω)) →
    (∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2))) →
    TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ) →
    ∀ (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)), (∀ n, Measurable (T n)) →
    ∀ (ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞), IsBowlShaped ℓ → LowerSemicontinuous ℓ →
      ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
          liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) atTop

end AsymptoticStats
