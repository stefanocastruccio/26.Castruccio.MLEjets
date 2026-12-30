import MLEJets.Bridge.ExpConv_56b
import AsymptoticStats.LAMAeMeasurable

/-!
# The conclusions of `thm:nuislan`, `thm:indep`, `cor:adaptive`(a)-(b) for the data on a design

`X` is the Gaussian experiment of the data `(Y(t))_{t∈Tₙ}` in the local coordinates of a model norming `Δₙ^{mod}`,
`ρₙ` the ratio of the paper's norming to it (`Δₙ = ρₙΔₙ^{mod}`), `Γ` the paper's limit. So `X.P n (ρₙ⊙u) η` is
`P_{ϑ₀+Δₙu,η}`, `ρₙ ⊙ X.Z n η = Δₙ∇ℓₙ(ϑ₀,η)` is the paper's `Zₙ(η)`, and `(ρₙ)_a X.Γ n η a b (ρₙ)_b` is the entry
`(a,b)` of `ΔₙIₙ(η)Δₙ`.

* `NuisLan_56b` : `thm:nuislan` (a) (exact information), (b), (c), for every `η ∈ H`;
* `Indep_56b` : `thm:indep` (a), (b), (c);
* `Adapt_56b` : `cor:adaptive` (a), (b);
* **`nuisPkg_56b`**: all three from the model-norming facts at every `η ∈ H` ((c1)-(c4) of `thm:lk-main`, attainment),
  `P1FieldIndep`, and the field facts.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Shared56b

open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean
open GaussianLean.Skeleton.LK
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv IsBowlShaped)
open scoped ENNReal InnerProductSpace

section Defs

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}

/-- **The conclusions of `thm:nuislan`** in the paper's norming, for every `η ∈ H`:
(a) `ΔₙIₙ(η)Δₙ → Γ` and `Δₙ{Iₙ(η) - Iₙ(η₀)}Δₙ → 0`;
(b) `log dP_{ϑ₀+Δₙuₙ,η}/dP_{ϑ₀,η} = uₙᵀZₙ(η) - ½uₙᵀΓuₙ + o_P(1)` under `P_{ϑ₀,η}` for bounded `uₙ`, and
`Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}`; (c) `Zₙ(η) - Zₙ(η₀) → 0` in `P₀`-probability. -/
def NuisLan_56b (X : Exper Ω q N) (ρ : ℕ → Fin q → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (H : Set N) : Prop :=
  ∀ η ∈ H,
    ((∀ a b, Tendsto (fun n => ρ n a * X.Γ n η a b * ρ n b) atTop (𝓝 (Γ a b))) ∧
      ∀ a b, Tendsto (fun n => ρ n a * (X.Γ n η a b - X.Γ n X.η₀ a b) * ρ n b) atTop (𝓝 0)) ∧
    ((∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (Pb X η) (fun n ω => (X.L n (fun a => ρ n a * u n a) η ω - X.L n 0 η ω) -
        (u n ⬝ᵥ (fun a => ρ n a * X.Z n η ω a) - quad Γ (u n) / 2))) ∧
      ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)),
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * X.Z n η ω a)) atTop id
          (fun n => X.P n 0 η) (multivariateGaussian 0 Γ)) ∧
    ConvP (Pb X X.η₀) (fun n ω => ‖(fun a => ρ n a * X.Z n η ω a) - fun a => ρ n a * X.Z n X.η₀ ω a‖)

/-- **The conclusions of `cor:adaptive`(a)-(b)** in the paper's norming:
(a) at every `(ϑ₀,η)`, `η ∈ H`, the convolution theorem (`LocalMinimaxConv`: the limit law of a regular estimator is
`N(0,Γ⁻¹) ∗ M`) and the local asymptotic minimax bound (every estimator `Tₙ` of the local parameter, every bowl-shaped
lower semicontinuous loss), with the same `N(0,Γ⁻¹)` for every `η`;
(b) if `Tₙ = Δₙ⁻¹(ϑ̂-ϑ₀)` has `Tₙ = Γ⁻¹Zₙ(η*) + o_P(1)` under `P_{ϑ₀,η*}` for one `η* ∈ H`, then
`Tₙ = Γ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` for every `η ∈ H`, and (`Tₙ` measurable) `ϑ̂` is regular and efficient at
`(ϑ₀,η)`: `Tₙ - h ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀+Δₙh,η}` for every `h`. -/
def Adapt_56b (X : Exper Ω q N) (ρ : ℕ → Fin q → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (H : Set N) : Prop :=
  (∀ η ∈ H, ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)),
    AsymptoticStats.LocalMinimaxConv (fun n => X.P n 0 η)
      (fun (h : EuclideanSpace ℝ (Fin q)) n => X.P n (fun a => ρ n a * h.ofLp a) η)
      (fun n ω => WithLp.toLp 2 (fun a => ρ n a * X.Z n η ω a)) Γ ∧
    ∀ T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q), (∀ n, AEMeasurable (T n) (X.P n 0 η)) →
      ∀ ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
            liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (T n ω - h) ∂(X.P n (fun a => ρ n a * h.ofLp a) η)) atTop) ∧
  ∀ ηs ∈ H, ∀ T : ∀ n, Ω n → Fin q → ℝ,
    ConvP (Pb X ηs) (fun n ω => ‖T n ω - Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n ηs ω a)‖) →
    ∀ η ∈ H, ConvP (Pb X η) (fun n ω => ‖T n ω - Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n η ω a)‖) ∧
      ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)), (∀ n, AEMeasurable (T n) (X.P n 0 η)) →
        AsymptoticStats.AttainsBound
          (fun (h : EuclideanSpace ℝ (Fin q)) n => X.P n (fun a => ρ n a * h.ofLp a) η)
          (fun n ω => WithLp.toLp 2 (T n ω)) Γ

end Defs

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (t : ∀ n, Fin (m n) → E) (D : Set E)
  (Qf : N → Measure (E → ℝ))

/-- **The conclusions of `thm:indep`** in the paper's norming:
(a) for `η ∈ H` the laws of the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)` are equivalent, `Lₙ(η) → L(η)` in
`P₀`-probability (on the path space, the data being the field at the design points), and `P_{ϑ₀,η}`, `P₀` are mutually
contiguous; (b) `Zₙ(η₀)` is asymptotically independent of every bounded functional of the field on `D`
(`P1FieldIndep`), and `(Zₙ(η₀), Lₙ(η₁), …, Lₙ(η_k)) ⇒ (Z, L(η₁), …, L(η_k))` under `P₀`, `Z ~ N(0,Γ)` independent of
the field; (c) the experiments converge to `(N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_D)` (`ExpConv_56b`, `prodLLR_density_56b`). -/
def Indep_56b (ρ : ℕ → Fin q → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (H : Set N) : Prop :=
  (∀ η ∈ H, FieldEquiv μ D (Qf η) ∧
    AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n y => X.L n 0 η (fieldData t n y) - fieldLogLik μ D (Qf η) y) ∧
    MutContig (Pb X X.η₀) (Pb X η)) ∧
  (P1FieldIndep μ X t D ∧ ∀ (k : ℕ) (ηs : Fin k → N), (∀ j, ηs j ∈ H) →
    TendstoInDistribution
      (fun n y => scoreLikVec (fun a => ρ n a * X.Z n X.η₀ (fieldData t n y) a)
        (fun j => X.L n 0 (ηs j) (fieldData t n y)))
      atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1))
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ))) ∧
  ExpConv_56b μ X t D Qf H ρ id Γ

end Field

section Proofs

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}

/-- `ρₙ ⊙ (Zₙ(η) - Zₙ(η'))` is `o_P(1)` if `Zₙ(η) - Zₙ(η')` is. -/
theorem convP_scale_56b {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) {A B : ∀ n, Ω n → Fin q → ℝ}
    (h : ConvP P (fun n ω => ‖A n ω - B n ω‖)) :
    ConvP P (fun n ω => ‖(fun a => ρ n a * A n ω a) - fun a => ρ n a * B n ω a‖) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖ρ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto ρ (tendsto_pi_nhds.2 hρ)).exists_norm_le
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  intro ε hε
  refine tendsto_zero_of_le' (h (ε / (C + 1)) (by positivity)) (Eventually.of_forall fun n =>
    measure_mono fun ω hω => ?_)
  have hω' : ε ≤ |‖(fun a => ρ n a * A n ω a) - fun a => ρ n a * B n ω a‖| := hω
  show ε / (C + 1) ≤ |‖A n ω - B n ω‖|
  rw [abs_norm] at hω' ⊢
  rw [div_le_iff₀ (by positivity)]
  refine hω'.trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_)
  have e : ((fun a => ρ n a * A n ω a) - fun a => ρ n a * B n ω a) a = ρ n a * (A n ω - B n ω) a := by
    simp only [Pi.sub_apply]; ring
  rw [e, norm_mul, mul_comm]
  exact mul_le_mul (norm_le_pi_norm _ a) (((norm_le_pi_norm (ρ n) a).trans (hC n)).trans (by linarith))
    (norm_nonneg _) (norm_nonneg _)

/-- `|M v|_∞ = o_P(1)` if `|v|_∞ = o_P(1)`, for a fixed matrix. -/
theorem convP_mulVec_56b {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    (M : Matrix (Fin q) (Fin q) ℝ) {A : ∀ n, Ω n → Fin q → ℝ} (h : ConvP P (fun n ω => ‖A n ω‖)) :
    ConvP P (fun n ω => ‖M *ᵥ A n ω‖) := by
  set F : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  intro ε hε
  refine tendsto_zero_of_le' (h (ε / (‖F‖ + 1)) (by positivity)) (Eventually.of_forall fun n =>
    measure_mono fun ω hω => ?_)
  have hω' : ε ≤ |‖M *ᵥ A n ω‖| := hω
  show ε / (‖F‖ + 1) ≤ |‖A n ω‖|
  rw [abs_norm] at hω' ⊢
  rw [div_le_iff₀ (by positivity)]
  have h1 : ‖M *ᵥ A n ω‖ ≤ ‖F‖ * ‖A n ω‖ := F.le_opNorm (A n ω)
  nlinarith [norm_nonneg (A n ω)]

/-- **LAN at `(ϑ₀,η)` read at the truth**: the expansion under `P₀` with the score `Zₙ(η₀)`. -/
theorem lan_at_truth_56b {η : N} (hc3 : MutContig (Pb X X.η₀) (Pb X η))
    (hc2 : ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖))
    {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) (u : Fin q → ℝ) {V : ℕ → ℝ}
    (hlan : ConvP (Pb X η) (fun n ω => (X.L n (fun a => ρ n a * u a) η ω - X.L n 0 η ω) -
      (u ⬝ᵥ (fun a => ρ n a * X.Z n η ω a) - V n))) :
    AsymptoticStats.ConvP (Pb X X.η₀) (fun n ω => (X.L n (fun a => ρ n a * u a) η ω - X.L n 0 η ω) -
      (u ⬝ᵥ (fun a => ρ n a * X.Z n X.η₀ ω a) - V n)) := by
  have h1 : ConvP (Pb X X.η₀) _ := hlan.of_contig hc3.2
  have h2 := convP_scale_56b hρ hc2
  have h3 : AsymptoticStats.ConvP (Pb X X.η₀) (fun n ω => ∑ a, (u a *
      ((fun a => ρ n a * X.Z n η ω a) - fun a => ρ n a * X.Z n X.η₀ ω a) a)) :=
    AsymptoticStats.ConvP.sum _ fun a _ => by
      have h4 := (AsymptoticStats.convP_norm_iff.1 (show AsymptoticStats.ConvP (Pb X X.η₀) _ from h2)) a
      have := h4.mul_bddP (AsymptoticStats.BddP.of_bound (X := fun _ _ => u a) |u a|
        (Eventually.of_forall fun n => ae_of_all _ fun _ => le_rfl))
      exact this.of_abs_le fun n ω => le_of_eq (by rw [mul_comm])
  refine ((show AsymptoticStats.ConvP (Pb X X.η₀) _ from h1).add h3).of_abs_le fun n ω => le_of_eq ?_
  congr 1
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {t : ∀ n, Fin (m n) → E} {D : Set E}
  {Qf : N → Measure (E → ℝ)}

/-- **`thm:nuislan`, `thm:indep`, `cor:adaptive`(a)-(b) in a renorming** from the model-norming facts. -/
theorem nuisPkg_56b {H : Set N} (hη₀ : X.η₀ ∈ H) (hP : ∀ n u η, IsProbabilityMeasure (X.P n u η))
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀)
    (hdens : ∀ n u η, X.P n u η = (X.P n 0 X.η₀).withDensity fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω)))
    (hLm : ∀ n u η, Measurable (X.L n u η)) (hZm : ∀ n η, Measurable (X.Z n η))
    (hc : ∀ η ∈ H, (∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) ∧ MutContig (Pb X X.η₀) (Pb X η))
    (hLAN : ∀ η ∈ H, LANAt X η)
    (hatt : ∀ η ∈ H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, ExpandsUnder X T η η → AttainsAt X T η)
    (hQp : ∀ η, IsProbabilityMeasure (Qf η)) (hQ : ∀ η ∈ H, FieldEquiv μ D (Qf η)) {Dn : Prop}
    (hfld : Dn → P1FieldIndep μ X t D ∧
      ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
        (fun n y => X.L n 0 η (fieldData t n y) - fieldLogLik μ D (Qf η) y))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => X.Γ n X.η₀) atTop (𝓝 Γ))
    {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) :
    NuisLan_56b X ρ Γ H ∧ (Dn → Indep_56b μ X t D Qf ρ Γ H) ∧ Adapt_56b X ρ Γ H := by
  have hΓη : ∀ η ∈ H, Tendsto (fun n => X.Γ n η) atTop (𝓝 Γ) := fun η hη =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      have h1 := ((hc η hη).1 i j).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn i) j)
      rw [zero_add] at h1
      exact h1.congr fun n => by ring
  have hlanρ := fun η (hη : η ∈ H) => lan_renorm_56b X η hρ (hΓη η hη) (hLAN η hη)
  have hclt := fun η (hη : η ∈ H) =>
    score_clt_56b X η (fun n v => hP n v η) hΓ hρ hΓn (hΓη η hη) (fun n => hZm n η) (hatt η hη)
  -- local experiments at `η`: absolute continuity and likelihood ratios
  have hdm : ∀ n u η, Measurable fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω - X.L n 0 η ω)) := fun n u η =>
    ((hLm n u η).sub (hLm n 0 η)).exp.ennreal_ofReal
  have hdη : ∀ n u η, X.P n u η = (X.P n 0 η).withDensity
      fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω - X.L n 0 η ω)) := fun n u η => by
    rw [hdens n 0 η, ← withDensity_mul _ (hLm n 0 η).exp.ennreal_ofReal
      (hdm n u η), hdens n u η]
    congr 1; funext ω
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hac : ∀ n u η, X.P n u η ≪ X.P n 0 η := fun n u η => by
    conv_lhs => rw [hdη n u η]
    exact withDensity_absolutelyContinuous _ _
  have hrn : ∀ n u η, ∀ᵐ ω ∂(X.P n 0 η), ((X.P n u η).rnDeriv (X.P n 0 η) ω).toReal =
      Real.exp (X.L n u η ω - X.L n 0 η ω) := fun n u η => by
    have := hP n 0 η
    have h := Measure.rnDeriv_withDensity (X.P n 0 η) (hdm n u η)
    rw [← hdη n u η] at h
    filter_upwards [h] with ω hω
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hinner : ∀ (h : EuclideanSpace ℝ (Fin q)) (v : Fin q → ℝ), ⟪h, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin q))⟫_ℝ
      = h.ofLp ⬝ᵥ v := fun h v => by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hlan' : ∀ η ∈ H, ∀ h : EuclideanSpace ℝ (Fin q), AsymptoticStats.ConvP (fun n => X.P n 0 η)
      (fun n ω => (X.L n (fun a => ρ n a * h.ofLp a) η ω - X.L n 0 η ω) -
        (⟪h, (WithLp.toLp 2 (fun a => ρ n a * X.Z n η ω a) : EuclideanSpace ℝ (Fin q))⟫_ℝ -
          h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)) := fun η hη h => by
    have h1 := hlanρ η hη (fun _ => h.ofLp) ⟨‖h.ofLp‖, fun _ => le_rfl⟩
    simp only [hinner]
    exact h1
  refine ⟨fun η hη => ⟨⟨fun a b => ?_, fun a b => ?_⟩, ⟨hlanρ η hη, fun _ => hclt η hη⟩,
    convP_scale_56b hρ (hc η hη).2.1⟩, fun hDn => ⟨fun η hη => ⟨hQ η hη, (hfld hDn).2 η hη, (hc η hη).2.2⟩,
      ⟨(hfld hDn).1, fun k ηs hηs => ?_⟩, ?_⟩,
    fun η hη _ => ⟨?_, fun T hT ℓ hℓ hlsc => ?_⟩, fun ηs hηs T hT η hη => ?_⟩
  · have h1 := ((hρ a).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hΓη η hη) a) b)).mul (hρ b)
    simpa using h1
  · have h1 := ((hρ a).mul ((hc η hη).1 a b)).mul (hρ b)
    simpa using h1
  · obtain ⟨hind, hL⟩ := hfld hDn
    exact score_lik_joint_56b (φ := id) hind (fun n => hZm n _) tendsto_id hΓ.posSemidef hΓn hρ ηs
      (fun n j => hLm n 0 (ηs j)) (fun j => hL _ (hηs j))
  · obtain ⟨hind, hL⟩ := hfld hDn
    refine expConv_56b hind (fun n => hZm n _) hP hlaw hdens hLm tendsto_id hΓ hΓn hρ hQp hQ hL fun η hη u => ?_
    exact lan_at_truth_56b (hc η hη).2.2 (hc η hη).2.1 hρ u (V := fun _ => quad Γ u / 2)
      (hlanρ η hη (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩)
  · exact AsymptoticStats.localMinimaxConv hΓ (fun h n => hac n _ η) (fun h n => hrn n _ η) (hlan' η hη)
      (hclt η hη)
  · exact AsymptoticStats.lam_of_aemeasurable (fun n => X.P n 0 η)
      (fun (h : EuclideanSpace ℝ (Fin q)) n => X.P n (fun a => ρ n a * h.ofLp a) η) _ _ hΓ (fun h n => hac n _ η)
      (fun h n => hrn n _ η) (hlan' η hη) (hclt η hη) T hT ℓ hℓ hlsc
  · -- transfer of the expansion
    have hcs := hc ηs hηs
    have hce := hc η hη
    have hcont : Contig (Pb X ηs) (Pb X η) := hcs.2.2.2.trans hce.2.2.1
    have h1 : ConvP (Pb X η) _ := hT.of_contig hcont
    have h2 : ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n ηs ω - X.Z n η ω‖) :=
      hcs.2.1.of_le hce.2.1 fun n ω => by
        rw [abs_norm, abs_norm, abs_norm]
        calc ‖X.Z n ηs ω - X.Z n η ω‖ = ‖(X.Z n ηs ω - X.Z n X.η₀ ω) - (X.Z n η ω - X.Z n X.η₀ ω)‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
    have h3 : ConvP (Pb X η) (fun n ω => ‖Γ⁻¹ *ᵥ ((fun a => ρ n a * X.Z n ηs ω a) - fun a => ρ n a * X.Z n η ω a)‖) :=
      (convP_mulVec_56b Γ⁻¹ (convP_scale_56b hρ h2)).of_contig hce.2.2.1
    have hexp : ConvP (Pb X η) (fun n ω => ‖T n ω - Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n η ω a)‖) :=
      h1.of_le h3 fun n ω => by
        rw [abs_norm, abs_norm, abs_norm, mulVec_sub]
        calc ‖T n ω - Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n η ω a)‖ =
              ‖(T n ω - Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n ηs ω a)) + (Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n ηs ω a) -
                Γ⁻¹ *ᵥ (fun a => ρ n a * X.Z n η ω a))‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
    refine ⟨hexp, fun _ hTm => ?_⟩
    refine AsymptoticStats.attainsBound_of_isEfficientExpansion (P := fun n => X.P n 0 η)
      (Δ := fun n ω => WithLp.toLp 2 (fun a => ρ n a * X.Z n η ω a)) hΓ (fun h n => hac n _ η)
      (fun h n => hrn n _ η) (hlan' η hη) (hclt η hη)
      (fun n => (WithLp.measurable_toLp 2 _).comp_aemeasurable (hTm n)) ?_
    -- sup norm to Euclidean norm
    have h4 := AsymptoticStats.convP_norm_iff.1 (show AsymptoticStats.ConvP (Pb X η) _ from hexp)
    refine (AsymptoticStats.ConvP.sum Finset.univ fun a _ => (h4 a).abs).of_abs_le fun n ω => ?_
    rw [abs_norm]
    refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)]
    rfl

/-- The three packages are monotone in `H`. -/
theorem pkg_mono_56b {H H' : Set N} (hHH : H ⊆ H') {ρ : ℕ → Fin q → ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    {Dn : Prop} (h : NuisLan_56b X ρ Γ H' ∧ (Dn → Indep_56b μ X t D Qf ρ Γ H') ∧ Adapt_56b X ρ Γ H') :
    NuisLan_56b X ρ Γ H ∧ (Dn → Indep_56b μ X t D Qf ρ Γ H) ∧ Adapt_56b X ρ Γ H :=
  ⟨fun η hη => h.1 η (hHH hη),
    fun hDn => ⟨fun η hη => (h.2.1 hDn).1 η (hHH hη),
      ⟨(h.2.1 hDn).2.1.1, fun k ηs hηs => (h.2.1 hDn).2.1.2 k ηs fun j => hHH (hηs j)⟩,
      fun k u ηs hηs => (h.2.1 hDn).2.2 k u ηs fun j => hHH (hηs j)⟩,
    ⟨fun η hη => h.2.2.1 η (hHH hη), fun ηs hηs T hT η hη => h.2.2.2 ηs (hHH hηs) T hT η (hHH hη)⟩⟩

end Proofs

end MLEJets.Shared56b
