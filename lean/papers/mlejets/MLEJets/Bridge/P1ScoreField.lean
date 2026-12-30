import MLEJets.Bridge.P1ScoreModel

/-!
# Part 1: `thm:lk-field`(ii), (iii) on the model of a `P1ScoreFamily` (`L²` route), and `thm:genlan` without
`FieldThm`

The concrete (ii), (iii) of `thm:lk-field` (`P1FieldIndep`, `P1FieldExpConv`, `MLEJets.Bridge.IdentifyFieldP1`) need,
besides the law of the data, only the matrix conditions `GaussCond0` (`‖Dₙ,ₐ‖_op → 0`, `tr Dₙ,ₐ² ≤ C`) at the truth.
`IdentifyFieldP1` takes them from `PaperHyp0` (a `FinRep`); here they come from the `L²` route
(`gaussCond0_of_repMatL2`, `paperHyp0L2_of_l2Rep`, `l2Rep_hypCM`), as in `genlan_P1L2_symb`:

* `p1FieldIndep_of_gc`, `p1FieldExpConv_of_gc`: (ii), (iii) from `GaussCond0` (no `FinRep`);
* `gaussCond0_of_symb`: `GaussCond0` of the Part 1 data from the `pa-lem:verify` inputs on `{η₀}`;
* `P1ScoreFamily.fieldO`: the field-level objects of the model, with their concrete meaning (`O.indep` =
  `P1FieldIndep`, `O.expConv H` = `P1FieldExpConv` with `Qf η` the law of the field with spectral density
  `f_{ϑ₀,η}`, `O.etaConv H₁ S` = `P1FieldEtaConv` with `Lc η` the field log-likelihood on `D`);
* `P1ScoreFamily.law0` (the data are the field at the design points), `P1ScoreFamily.dense_of` (the model's `Dense`
  gives `FieldDesignDense`);
* **`genlan_P1Score_field`**: `thm:genlan` on `P.model … P.fieldO …` with **no `FieldThm`**: (ii), (iii) are derived;
  (iv) does not enter `thm:genlan` (its conclusion mentions only `O.indep`, `O.expConv`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK ProbabilityTheory
open AsymptoticStats (FieldEquiv fieldLogLik)
open scoped ENNReal Matrix.Norms.L2Operator InnerProductSpace

set_option linter.unusedSectionVars false

/-! ### (ii), (iii) from `GaussCond0` -/

section Gc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {t : ∀ n, Fin (m n) → E}

lemma p1FieldA_norm_tendsto_gc (g0 : GaussCond0 C) (a : Fin q) :
    Tendsto (fun n => ‖p1FieldA C n a‖) atTop (𝓝 0) := by
  have h := (g0.hnorm a).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [p1FieldA, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

lemma p1FieldA_cov_bdd_gc (g0 : GaussCond0 C) :
    ∃ K, ∀ n a b, |AsymptoticStats.quadScoreCov (p1FieldA C n) a b| ≤ K := by
  obtain ⟨K, hK⟩ := g0.lan.h3
  exact ⟨K / 2, quadScoreCov_half_bdd (fun n a => C.Dw n C.η₀ a) (fun n a => C.Dw_symm n C.η₀ a) hK⟩

/-- **Concrete `thm:lk-field`(ii) from `GaussCond0`** (`field_lk_ii_mixing`; as `p1FieldIndep_of_paperHyps`
without `FinRep`). -/
theorem p1FieldIndep_of_gc (hX : IsCovExper X C) (g0 : GaussCond0 C)
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀) {D : Set E}
    (hTD : ∀ n, (fieldDesign (t n) : Set E) ⊆ D) : P1FieldIndep μ X t D := by
  intro u s Vc B hVm hVC
  have hu : ∃ K, ∀ (_ : ℕ) a, |u a| ≤ K :=
    ⟨‖u‖, fun _ a => by simpa [Real.norm_eq_abs] using norm_le_pi_norm u a⟩
  have hmix := AsymptoticStats.field_lk_ii_mixing μ D (fun n => fieldDesign (t n)) hTD (p1FieldW μ C t)
    (fun n i => fieldWhite_mem μ _ _ i) (p1FieldW_orthonormal hX hlaw) (p1FieldA C)
    (fun n a => p1FieldA_isHermitian n a) (fun a => p1FieldA_norm_tendsto_gc g0 a) (p1FieldA_cov_bdd_gc g0)
    (fun _ => u) hu s hVm hVC
  refine hmix.congr fun n => ?_
  have e1 : ∫ x, Complex.exp (Complex.I * ((s * ∑ a, u a *
        AsymptoticStats.quadScore μ (p1FieldA C n) (p1FieldW μ C t n) x a : ℝ) : ℂ)) * Vc x ∂(gaussianField μ) =
      ∫ x, Complex.exp (Complex.I * ((s * ∑ a, u a * X.Z n X.η₀ (fieldData t n x) a : ℝ) : ℂ)) * Vc x
        ∂(gaussianField μ) := by
    refine integral_congr_ae ?_
    filter_upwards [p1_Z_ae (t := t) hX n] with x hx
    rw [hx]
  rw [e1, p1_Γ_eq hX n]

/-- **Concrete `thm:lk-field`(iii) from `GaussCond0`** (`field_lk_iii_llr`, `field_lk_iii_mutContig`; as
`p1FieldExpConv_of_paperHyps` without `FinRep`). -/
theorem p1FieldExpConv_of_gc (hX : IsCovExper X C) (g0 : GaussCond0 C)
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀) {D : Set E} (hD : FieldDesignDense D t)
    {Qf : N → Measure (E → ℝ)} (hQf : ∀ η, IsProbabilityMeasure (Qf η)) {H : Set N}
    (hequiv : ∀ η ∈ H, FieldEquiv μ D (Qf η)) : P1FieldExpConv μ X t D Qf H := by
  intro k ηs hηs Pu hPu hPuQ hQPu u hexp φ hφ Γ hΓ
  have : ∀ j, IsProbabilityMeasure (Qf (ηs j)) := fun j => hQf _
  have hexp' : ∀ j, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun n x =>
      trimLogLR (Qf (ηs j)) (Pu n j) (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E)) x -
        (∑ a, u j a * AsymptoticStats.quadScore μ (p1FieldA C n) (p1FieldW μ C t n) x a -
          (u j ⬝ᵥ AsymptoticStats.quadScoreCov (p1FieldA C n) *ᵥ u j) / 2)) := fun j =>
    convP_congr_ae (fun n => by
      filter_upwards [p1_Z_ae (t := t) hX n] with x hx
      rw [hx, p1_Γ_eq hX n]) (hexp j)
  have hΓ' : Tendsto (fun i => AsymptoticStats.quadScoreCov (p1FieldA C (φ i))) atTop (𝓝 Γ) :=
    hΓ.congr fun i => p1_Γ_eq hX (φ i)
  have hQ : ∀ j, FieldEquiv μ D (Qf (ηs j)) := fun j => hequiv _ (hηs j)
  refine ⟨AsymptoticStats.field_lk_iii_llr μ D (fun n => fieldDesign (t n)) hD.subset hD.2 (p1FieldW μ C t)
    (fun n i => fieldWhite_mem μ _ _ i) (p1FieldW_orthonormal hX hlaw) (p1FieldA C)
    (fun n a => p1FieldA_isHermitian n a) (fun a => p1FieldA_norm_tendsto_gc g0 a) (fun j => Qf (ηs j)) hQ Pu
    hPuQ hQPu u hexp' φ hφ Γ hΓ', fun j => ?_⟩
  exact AsymptoticStats.field_lk_iii_mutContig μ D (fun n => fieldDesign (t n)) hD.subset hD.2 (p1FieldW μ C t)
    (fun n i => fieldWhite_mem μ _ _ i) (p1FieldW_orthonormal hX hlaw) (p1FieldA C)
    (fun n a => p1FieldA_isHermitian n a) (fun a => p1FieldA_norm_tendsto_gc g0 a) (fun j => Qf (ηs j)) hQ Pu
    hPuQ hQPu u hexp' φ hφ Γ hΓ' j

end Gc

/-! ### `GaussCond0` of the Part 1 data from the `pa-lem:verify` inputs (`L²` route) -/

section Gc0

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
  [NormedSpace ℝ N] {d : ℕ} {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)}
  {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {M : Model Ω q N d}

/-- **`GaussCond0` of the Part 1 data** (`‖Dₙ,ₐ‖_op → 0`, `tr Dₙ,ₐ² ≤ C`) from the inputs of `genlan_P1L2_symb`
on a set `H ∋ η₀` (`l2Rep_hypCM`, `paperHyp0L2_of_l2Rep`, `gaussCond0_of_repMatL2`). -/
theorem gaussCond0_of_symb (Wh : C.Whitening) (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) (hη₀ : C.η0 ∈ H)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hmm : ∀ a, Measurable (m a)) (hΔ0 : ∀ a, Tendsto (fun n => M.Δ n a) atTop (𝓝 0))
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀) {w : ℝ → ℝ}
    (hW : (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HW w)
    (hN : ∀ η ∈ H, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg w η)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω) :
    GaussCond0 (C.toCovData hx hpos DrE) := by
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hη₀ hdr hC2 hmm hΔ0 hdens hW hN
  have hc0 := hC _ hη₀
  exact gaussCond0_of_repMatL2 (P1CovData.paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh
    (fun n η a => hdr n a 0 η) (P1CovData.integrable_dSig_of_dom DrE (fun n η a => hdr n a 0 η) hdom) hc0.1 hc0.2.1 hC)

end Gc0

/-! ### The field-level objects of the model of a family -/

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

attribute [local instance] Classical.propDecidable

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

/-- The spectral measure `f₀(ω)dω` of the truth. -/
noncomputable abbrev μ0 : Measure E := spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)

/-- The law of the field with spectral density `f_{ϑ₀,η}`. -/
noncomputable def Qf (η : N) : Measure (E → ℝ) :=
  gaussianField (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 η ω))

lemma Qf_prob (η : N) : IsProbabilityMeasure (P.Qf η) := by unfold Qf; infer_instance

/-- The Gaussian experiment of the model (independent of the field-level objects). -/
noncomputable abbrev expE (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) :
    Exper (fun n => EuclideanSpace ℝ (Fin (K n))) q N :=
  ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).toExper

/-- **The field-level objects of `thm:lk-field` for the model**, with their concrete meaning on the path space
(`P₀` = the field with spectral density `f₀`): (ii) `P1FieldIndep`, (iii) `P1FieldExpConv` with the field laws
`Qf η`, (iv) `P1FieldEtaConv` with the field log-likelihood `Lc η = log dP_{ϑ₀,η}/dP₀ |_{𝓕_D}`. -/
noncomputable def fieldO (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (Dset : Set E) : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N where
  indep := P1FieldIndep P.μ0 (P.expE K x hx) x Dset
  expConv H := P1FieldExpConv P.μ0 (P.expE K x hx) x Dset P.Qf H
  etaConv H₁ S := P1FieldEtaConv (q := q) P.μ0 x (fun η => fieldLogLik P.μ0 Dset (P.Qf η)) H₁ S

/-- **The data are the field at the design points**: under `P₀` (spectral density `f₀`), `(Y(xₙ,ᵢ))ᵢ` has the law
`N(0, Σₙ(0,η₀))` of the data at the truth (`map_eval_gaussianField`, `spectralCov_spectralMeasure`). -/
theorem law0 (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    (gaussianField P.μ0).map (fieldData x n) = (P.expE K x hx).P n 0 (P.expE K x hx).η₀ := by
  set Cd := (P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))
  have hP : (P.expE K x hx).P n 0 (P.expE K x hx).η₀ = multivariateGaussian 0 (Cd.Sig n 0 Cd.η₀) :=
    (CovData.isCovExper_toExper Cd).P_eq n 0 _
  rw [hP]
  have hS := (Cd.Sig_pd n 0 Cd.η₀).posSemidef
  have hSx : ∀ i j, Cd.Sig n 0 Cd.η₀ i j = spectralCov P.μ0 (x n i - x n j) := fun i j => by
    rw [spectralCov_spectralMeasure (P.integrable_exp P.θ0 P.η0) (fun ω => (Real.exp_pos _).le)]
    show (∫ ω, Real.cos ⟪ω, x n i - x n j⟫_ℝ * Real.exp (P.ℓ (p3Loc P.θ0 (P.Δn K x hx n) 0) P.η0 ω)) = _
    rw [p3Loc_zero]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have h := map_eval_gaussianField P.μ0 (x n) hS hSx
  have e : fieldData x n = (WithLp.toLp 2) ∘ (fun ω : E → ℝ => fun i => ω (x n i)) := rfl
  have hm1 : Measurable (fun ω : E → ℝ => fun i => ω (x n i)) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hm2 : Measurable (WithLp.toLp 2 : (Fin (K n) → ℝ) → EuclideanSpace ℝ (Fin (K n))) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [e, ← Measure.map_map hm2 hm1, h, Measure.map_map hm2 (PiLp.continuous_ofLp 2 _).measurable]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ (Fin (K n)) → EuclideanSpace ℝ (Fin (K n))) = id := by
    funext y; rfl
  rw [this, Measure.map_id]
  rfl

/-- **`Dense` of the model gives `FieldDesignDense`** (nearest design point; `K_n ≥ 1`). -/
theorem dense_of {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} {Dset : Set E} (hK : ∀ n, 1 ≤ K n)
    (hxD : ∀ n j, x n j ∈ Dset) (hd : ∀ y ∈ Dset, ∀ ε > 0, ∀ᶠ n in atTop, ∃ j, dist (x n j) y < ε) :
    FieldDesignDense Dset x := by
  refine ⟨hxD, fun s hs => ?_⟩
  have hex : ∀ n, ∃ j, ∀ i, dist (x n j) s ≤ dist (x n i) s := fun n => by
    have : Nonempty (Fin (K n)) := ⟨⟨0, hK n⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => dist (x n i) s) Finset.univ_nonempty
    exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩
  choose j hj using hex
  refine ⟨fun n => x n (j n), Eventually.of_forall fun n => mem_fieldDesign _ _, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hd s hs ε hε)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨i, hi⟩ := hn₀ n hn
  exact (hj n i).trans_lt hi

end P1ScoreFamily

/-! ### `thm:genlan` on the model of the family, `FieldThm` derived for (ii), (iii) -/

section GenlanField

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset (P.fieldO K x hx Dset) trE2 kl₁ kl₂

/-- **`thm:genlan` for a family satisfying the paper's Section 2 conditions, on its model, without `FieldThm`**:
`genlan_P1Score_model` with the field-level objects given their concrete meaning (`P.fieldO`) and `thm:lk-field`(ii),
(iii) **derived** on the `L²` route: `GaussCond0` at the truth from the `pa-lem:verify` inputs on `{η₀}`
(`gaussCond0_of_symb`), the data are the field at the design points (`law0`), `Dense` gives the density of the
design (`dense_of`), `Equiv H` is the equivalence of the field laws `Qf η` (`fieldEquiv`); then
`p1FieldIndep_of_gc`, `p1FieldExpConv_of_gc` (Peccati–Tudor / Le Cam third lemma, `field_lk_ii_mixing`,
`field_lk_iii_llr`, `field_lk_iii_mutContig`). `thm:lk-field`(iv) is not used by `thm:genlan`: `genlan_P1Score_model`
is applied to the same model with the `etaConv` component replaced by `True` (its conclusion only involves
`O.indep`, `O.expConv`). Remaining paper input: `ass:info` (`InfoAss`). -/
theorem genlan_P1Score_field (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {H₂ Hc : Set N}
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hη₀ : P.η0 ∈ H₂) :
    (LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreMoments (𝓜).E ∧ ScoreCLT (𝓜).E ∧ LamAt (𝓜).E (𝓜).E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
    ((𝓜).Dense → (𝓜).O.indep ∧ (𝓜).O.expConv H₂) := by
  -- `GaussCond0` at the truth (as in `genlan_P1Score_model` / `genlan_P1Score`, on `Hc = {η₀}`)
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hη0H : {P.η0} ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  have I := P.symbInputs (𝓜) K x (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U) hΔ0 (le_max_left _ _)
    (le_max_right _ _) (fun _ _ hu => hu) hη0H hballs hL2
    (P1ScoreFamily.nuis_base_mono (M := 𝓜) rfl (fun _ => subset_rfl) hη0H)
  have g0 := gaussCond0_of_symb (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) I (mem_singleton _) (P.hdr _) (P.hC2 K x _) P.measurable_m
    hnorm.2.1 (P.hdens K x _ hD hx hxD) (l2Rep_HW P.γ'_gt _)
    (fun η hη => P.hN1seg K x _ hΔ0 (le_max_right _ _) (by rw [mem_singleton_iff.1 hη]; exact P.η0_mem))
    (P.hdom K x _)
  have hX := CovData.isCovExper_toExper
    ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx)))
  -- `FieldThm` for the model with `etaConv` replaced by `True` ((iv) is not used by `thm:genlan`)
  let O' : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N :=
    { indep := (P.fieldO K x hx Dset).indep, expConv := (P.fieldO K x hx Dset).expConv,
      etaConv := fun _ _ => True }
  have hF : FieldThm (P.model K x hx Θ Dset O' trE2 kl₁ kl₂).E (P.model K x hx Θ Dset O' trE2 kl₁ kl₂).R
      (P.model K x hx Θ Dset O' trE2 kl₁ kl₂).O (P.model K x hx Θ Dset O' trE2 kl₁ kl₂).Dense
      (P.model K x hx Θ Dset O' trE2 kl₁ kl₂).Equiv :=
    ⟨fun hd _ => p1FieldIndep_of_gc hX g0 (P.law0 K x hx) (P1ScoreFamily.dense_of hK hxD hd).subset,
      fun H hd he _ => p1FieldExpConv_of_gc hX g0 (P.law0 K x hx) (P1ScoreFamily.dense_of hK hxD hd) P.Qf_prob he,
      fun _ _ _ _ _ _ _ _ _ => trivial⟩
  exact genlan_P1Score_model P hx (O := O') hD hxD hK hΘ hΘU hF hKt hγd hinfo hHc hη₀

end GenlanField

end MLEJets.Bridge
