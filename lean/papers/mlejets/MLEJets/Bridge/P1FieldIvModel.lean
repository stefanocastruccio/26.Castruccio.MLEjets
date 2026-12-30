import MLEJets.Bridge.P1FieldIvEquicont
import MLEJets.Bridge.P1LkD3Rate
import MLEJets.Bridge.P1RemlL2
import AsymptoticStats.ContinuousVersion
import GaussianLean.GaussianFields.RestrictionLRMap
import MLEJets.Bridge.LamMinimax

/-!
# Part 1: `thm:lk-field`(iv) on the concrete model, with the version of the paper

(paper: `supp/tool_lik.tex`, `thm:lk-field`(iv): "`L` has a version with continuous paths on `H` and
`sup_H|Lₙ - L| → 0` in probability; … with `M ⊂ H₁` the set of maximisers of `L` on `H₁`, `dist(η̂, M) → 0` in
probability".)

* `p1FieldEtaConv_at` (general): the transport block of `p1FieldEtaConv_of_inputs_equicont` with the equicontinuity and
  the regularity of `Lc` asked only at the given `H` (the version `Lc` depends on `H`);
* `P1ScoreFamily.lawη`: the data at `(ϑ₀,η)` are the field with spectral density `f_{ϑ₀,η}` at the design points;
* `P1ScoreFamily.L_eq_field`: `Lₙ(0,η)(Y(xₙ)) = log dP_{ϑ₀,η}|_{𝓕_{Tₙ}}/dP₀|_{𝓕_{Tₙ}}` a.s. (`trimLR_comap_ae_eq`);
* `P1ScoreFamily.fieldOc`, `P1ScoreFamily.fieldLink`: the field objects with the field log-likelihood in a given version
  `Lc`, and the structural link `P1FieldLink` for them (all fields derived);
* **`P1ScoreFamily.fieldIv_model`**: for every admissible `(U,𝒰,H,H₁)` with `int H ≠ ∅` or `H` a single point, dense design and `Equiv H`,
  the field log-likelihood has a version `Lc` with measurable marginals and continuous paths on `H`
  (`AsymEquicontInProb.exists_continuous_version`), and every maximiser selection satisfies
  `infDist(η̂ₙ, argmax_{H₁} Lc) → 0` in probability. Inputs: `JointC2` (`ass:score`(a)), the design, `2γ_a ≤ d`,
  `ass:info`, `Θ` a neighbourhood of `ϑ₀` with a margin in `U`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open ProbabilityTheory GaussianLean.Density
open AsymptoticStats (FieldEquiv fieldLogLik dataLogLik)
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d}
  {D : Set E} {t : ∀ n, Fin (m n) → E} {Qf : N → Measure (E → ℝ)} {Lc : N → (E → ℝ) → ℝ}

/-- **Concrete (iv) at a given `H`** (`p1FieldEtaConv_of_inputs_equicont` with the equicontinuity and the regularity
of the version `Lc` asked only at this `H`). -/
theorem p1FieldEtaConv_at
    (hL : P1FieldLink μ M D t Qf Lc) (hd3 : LkD3 M.E M.R) (hrate : LkRate M.E M.R)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hd : M.Dense) (he : M.Equiv H) (hAll : AllHyp M.E M.R U 𝒰 H H₁)
    (hEq' : AsymptoticStats.AsymEquicontInProb (Pb M.E M.E.η₀) (fun n η ω => M.E.L n 0 η ω) H)
    (hreg : MLEJets.FieldRegular Lc H)
    (S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N) (hS : MaxSel M.E.L (Pb M.E M.E.η₀) U H₁ S) :
    P1FieldEtaConv (q := q) μ t Lc H₁ S := by
  have hD := hL.dense hd
  have hy : ∀ n, Measurable (fieldData t n) := measurable_fieldData t
  have hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = Pb M.E M.E.η₀ n := hL.law0
  obtain ⟨-, -, -, -, hHc, -, -, -, hH₁H, hH₁c, -⟩ := hAll.1
  have hDA : DAdm (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) U H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  have hS0 : MaxSel (fun n u η ω => M.E.L n u η ω + (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) n u η)
      (Pb M.E M.E.η₀) U H₁ S := by simpa only [add_zero] using hS
  have htight := hrate U 𝒰 H H₁ hAll _ hDA S hS0
  have hd3' := hd3 U 𝒰 H H₁ hAll
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => M.E.L n 0 η (fieldData t n x) - Lc η x) := by
    intro η hη
    have := hL.Qf_prob η
    refine convP_congr_ae (fun n => ?_) (AsymptoticStats.field_lk_i_convP μ D (fun n => fieldDesign (t n)) hD.subset
      hD.2 (Qf η) (hL.equiv H he η hη))
    filter_upwards [hL.L_eq n η, hL.version η] with x h1 h2
    rw [h1, h2]
  have htight' : AsymptoticStats.BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => ‖(S n (fieldData t n x)).1‖) := by
    intro γ hγ
    obtain ⟨K, hK⟩ := htight γ hγ
    exact ⟨K, hK.mono fun n hn =>
      (measure_preimage_le_of_map hy hlaw n {ω | K < |‖(S n ω).1‖|}).trans hn⟩
  have hEq'' : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n η x => M.E.L n 0 η (fieldData t n x)) H := by
    intro ε hε γ hγ
    obtain ⟨δ, hδ, hK⟩ := hEq' ε hε γ hγ
    exact ⟨δ, hδ, hK.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |M.E.L n 0 η ω - M.E.L n 0 η' ω|}).trans hn⟩
  have hd3'' : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField μ {x | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |M.E.L n u η (fieldData t n x) - M.E.L n 0 η (fieldData t n x) -
        AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u|}) atTop (𝓝 0) :=
    fun T ε hε => tendsto_preimage_of_map hy hlaw (A := fun n => {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |M.E.L n u η ω - M.E.L n 0 η ω - AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ ω) u|})
      (hd3' T ε hε)
  have hmax' : Tendsto (fun n => gaussianField μ {x | ¬ ((S n (fieldData t n x)).1 ∈ U n ∧
      (S n (fieldData t n x)).2 ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁, M.E.L n u η (fieldData t n x) ≤
        M.E.L n (S n (fieldData t n x)).1 (S n (fieldData t n x)).2 (fieldData t n x))}) atTop (𝓝 0) :=
    tendsto_preimage_of_map hy hlaw (A := fun n => {ω | ¬ ((S n ω).1 ∈ U n ∧ (S n ω).2 ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, M.E.L n u η ω ≤ M.E.L n (S n ω).1 (S n ω).2 ω)}) hS
  obtain ⟨-, h2⟩ := AsymptoticStats.unifConv_and_argmax_of_expansion_equicont (μ := gaussianField μ) (V := Fin q → ℝ)
    (Ln := fun n u η x => M.E.L n u η (fieldData t n x))
    (Q := fun n u x => AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u)
    (uh := fun n x => (S n (fieldData t n x)).1) (eh := fun n x => (S n (fieldData t n x)).2) (U := U)
    hHc hH₁c hH₁H hpt hEq'' hreg.1 hreg.2 hd3'' htight' hmax'
  intro ε hε
  simpa only [abs_of_nonneg Metric.infDist_nonneg] using h2 ε hε

end General

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))

/-- `Σₙ(0,η)` is the covariance of the field with spectral density `f_{ϑ₀,η}` at the design points. -/
lemma Sig_zero_eq_spectralCov (n : ℕ) (η : N) (i j : Fin (K n)) :
    ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).Sig n 0 η i j =
      spectralCov (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 η ω)) (x n i - x n j) := by
  rw [spectralCov_spectralMeasure (P.integrable_exp P.θ0 η) (fun ω => (Real.exp_pos _).le)]
  show (∫ ω, Real.cos ⟪ω, x n i - x n j⟫_ℝ * Real.exp (P.ℓ (p3Loc P.θ0 (P.Δn K x hx n) 0) η ω)) = _
  rw [p3Loc_zero]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- **The data at `(ϑ₀,η)` are the field with spectral density `f_{ϑ₀,η}` at the design points.** -/
theorem lawη (n : ℕ) (η : N) :
    (P.Qf η).map (fieldData x n) = (P.expE K x hx).P n 0 η := by
  set Cd := (P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))
  have hP : (P.expE K x hx).P n 0 η = multivariateGaussian 0 (Cd.Sig n 0 η) :=
    (CovData.isCovExper_toExper Cd).P_eq n 0 _
  rw [hP]
  have h := map_eval_gaussianField (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 η ω)) (x n)
    (Cd.Sig_pd n 0 η).posSemidef (P.Sig_zero_eq_spectralCov hx n η)
  have e : fieldData x n = (WithLp.toLp 2) ∘ (fun ω : Ed → ℝ => fun i => ω (x n i)) := rfl
  have hm1 : Measurable (fun ω : Ed → ℝ => fun i => ω (x n i)) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hm2 : Measurable (WithLp.toLp 2 : (Fin (K n) → ℝ) → EuclideanSpace ℝ (Fin (K n))) :=
    (PiLp.continuous_toLp 2 _).measurable
  unfold Qf
  rw [e, ← Measure.map_map hm2 hm1, h, Measure.map_map hm2 (PiLp.continuous_ofLp 2 _).measurable]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ (Fin (K n)) → EuclideanSpace ℝ (Fin (K n))) = id := by
    funext y; rfl
  rw [this, Measure.map_id]
  rfl

/-- **The data log-likelihood is the log-likelihood ratio of the field on `σ(Y(xₙ,ᵢ) : i)`** (a.s. under `P₀`). -/
theorem L_eq_field (n : ℕ) (η : N) :
    (fun y => (P.expE K x hx).L n 0 η (fieldData x n y)) =ᵐ[gaussianField P.μ0]
      dataLogLik P.μ0 (fieldDesign (x n)) (P.Qf η) := by
  set Cd := (P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))
  set f : (Ed → ℝ) → EuclideanSpace ℝ (Fin (K n)) := fieldData x n with hfdef
  have hf : Measurable f := measurable_fieldData x n
  have hσ : GaussianLean.fieldSigma (fieldDesign (x n) : Set Ed) = MeasurableSpace.comap f inferInstance := by
    have e1 : (fieldDesign (x n) : Set Ed) = Set.range (x n) := by
      simp [fieldDesign, Finset.coe_image, Set.image_univ]
    have e2 : f = (WithLp.toLp 2) ∘ (fun ω : Ed → ℝ => fun i => ω (x n i)) := rfl
    rw [e1, fieldSigma_range_eq_comap, e2, WithLp.measurableSpace, MeasurableSpace.comap_comp]
    rfl
  have hS0 := Cd.Sig_pd n 0 Cd.η₀
  have hS1 := Cd.Sig_pd n 0 η
  have hmapf : ∀ η', (P.Qf η').map f = multivariateGaussian 0 (Cd.Sig n 0 η') := fun η' =>
    (P.lawη hx n η').trans ((CovData.isCovExper_toExper Cd).P_eq n 0 _)
  have hμ0 : gaussianField P.μ0 = P.Qf Cd.η₀ := rfl
  set ρ : EuclideanSpace ℝ (Fin (K n)) → ℝ≥0∞ := fun y => ENNReal.ofReal
    (mvGaussianPDFReal (Cd.Sig n 0 η) y / mvGaussianPDFReal (Cd.Sig n 0 Cd.η₀) y)
  have hρ : Measurable ρ := ((measurable_mvGaussianPDFReal _).div (measurable_mvGaussianPDFReal _)).ennreal_ofReal
  have hQ : (P.Qf η).map f = ((gaussianField P.μ0).map f).withDensity ρ := by
    rw [hμ0, hmapf, hmapf]; exact multivariateGaussian_eq_withDensity_ratio hS0 hS1
  have hae := trimLR_comap_ae_eq (P := gaussianField P.μ0) hf hρ hQ
  filter_upwards [hae] with y hy
  have hc := congrFun (trimLR_congr (P := gaussianField P.μ0) (Q := P.Qf η)
    hσ (GaussianLean.fieldSigma_le _) hf.comap_le) y
  have key : (P.expE K x hx).L n 0 η (f y) = Real.log ((ρ (f y)).toReal) := by
    have hnn : 0 ≤ mvGaussianPDFReal (Cd.Sig n 0 η) (f y) / mvGaussianPDFReal (Cd.Sig n 0 Cd.η₀) (f y) :=
      div_nonneg (mvGaussianPDFReal_pos hS1 _).le (mvGaussianPDFReal_pos hS0 _).le
    simp only [ρ]
    rw [ENNReal.toReal_ofReal hnn]
    rfl
  rw [key]
  show _ = Real.log (trimLR _ _ _ y)
  exact congrArg Real.log (hc.trans hy).symm

/-- **The field objects with the field log-likelihood in the version `Lc`** (as `fieldO`, `etaConv` read with `Lc`). -/
noncomputable def fieldOc (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → Ed) (hx : ∀ n, Function.Injective (x n))
    (Dset : Set Ed) (Lc : N → (Ed → ℝ) → ℝ) : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N where
  indep := P1FieldIndep P.μ0 (P.expE K x hx) x Dset
  expConv H := P1FieldExpConv P.μ0 (P.expE K x hx) x Dset P.Qf H
  etaConv H₁ S := P1FieldEtaConv (q := q) P.μ0 x Lc H₁ S

/-- **`P1FieldLink` for the model with the field objects `fieldOc … Lc`**, `Lc` any version of the field
log-likelihood: every field derived. -/
theorem fieldLink {Θ : Set (Fin q → ℝ)} {Dset : Set Ed} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (hK : ∀ n, 1 ≤ K n) (hxD : ∀ n j, x n j ∈ Dset) {Lc : N → (Ed → ℝ) → ℝ}
    (hver : ∀ η, Lc η =ᵐ[gaussianField P.μ0] fieldLogLik P.μ0 Dset (P.Qf η)) :
    P1FieldLink P.μ0 (P.model K x hx Θ Dset (P.fieldOc K x hx Dset Lc) trE2 kl₁ kl₂) Dset x P.Qf Lc where
  law0 := P.law0 K x hx
  lawη := P.lawη hx
  Qf_prob := P.Qf_prob
  L_eq := P.L_eq_field hx
  version := hver
  dense := fun hd => P1ScoreFamily.dense_of hK hxD hd
  equiv := fun _ he η hη => he η hη
  indep := id
  expConv := fun _ => id
  etaConv := fun _ _ => id

/-- **The field objects with (iv) left open** (`etaConv := True`): (ii), (iii) as in `fieldO`. Used only to run the
non-dense part of `thm:genmle`(b), whose conclusion does not mention the field objects. -/
noncomputable def fieldOt (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → Ed) (hx : ∀ n, Function.Injective (x n))
    (Dset : Set Ed) : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N where
  indep := P1FieldIndep P.μ0 (P.expE K x hx) x Dset
  expConv H := P1FieldExpConv P.μ0 (P.expE K x hx) x Dset P.Qf H
  etaConv _ _ := True

section FieldThmT

variable {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **`FieldThm` for `fieldOt`** ((ii), (iii) derived exactly as in `fieldThm_of_iv`; (iv) is `True`). -/
theorem fieldThm_t (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂)) :
    FieldThm (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂).E
      (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂).R
      (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂).O
      (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂).Dense
      (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂).Equiv := by
  set M := P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂
  have hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink M := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, (M.I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ M.Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hη0H : {P.η0} ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  have I := P.symbInputs M K x (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U) hΔ0 (le_max_left _ _)
    (le_max_right _ _) (fun _ _ hu => hu) hη0H hballs hL2
    (P1ScoreFamily.nuis_base_mono (M := M) rfl (fun _ => subset_rfl) hη0H)
  have g0 := gaussCond0_of_symb (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) I (mem_singleton _) (P.hdr _) (P.hC2 K x _) P.measurable_m
    hnorm.2.1 (P.hdens K x _ hD hx hxD) (l2Rep_HW P.γ'_gt _)
    (fun η hη => P.hN1seg K x _ hΔ0 (le_max_right _ _) (by rw [mem_singleton_iff.1 hη]; exact P.η0_mem))
    (P.hdom K x _)
  have hX := CovData.isCovExper_toExper
    ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx)))
  exact ⟨fun hd _ => p1FieldIndep_of_gc hX g0 (P.law0 K x hx) (P1ScoreFamily.dense_of hK hxD hd).subset,
    fun H hd he _ => p1FieldExpConv_of_gc hX g0 (P.law0 K x hx) (P1ScoreFamily.dense_of hK hxD hd) P.Qf_prob he,
    fun _ _ _ _ _ _ _ _ _ => trivial⟩

end FieldThmT

section FieldIv

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`thm:lk-field`(iv) on the Part 1 model** (see the module docstring): for every admissible `(U,𝒰,H,H₁)` with
`int H ≠ ∅`, dense design and `Equiv H`, the field log-likelihood `L(η) = log dP_{ϑ₀,η}|_{𝓕_D}/dP₀|_{𝓕_D}` has a version
`Lc` with measurable marginals and continuous paths on `H`, and every maximiser selection over `U × H₁` has
`infDist(η̂ₙ, argmax_{H₁} Lc) → 0` in `P₀`-probability (on the path space of the field). -/
theorem fieldIv_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp (𝓜g).E (𝓜g).R U 𝒰 H H₁) (hd : (𝓜g).Dense)
    (he : (𝓜g).Equiv H) (hHi : (interior H).Nonempty ∨ H.Subsingleton) :
    ∃ Lc : N → (Ed → ℝ) → ℝ, (∀ η, Lc η =ᵐ[gaussianField P.μ0] fieldLogLik P.μ0 Dset (P.Qf η)) ∧
      MLEJets.FieldRegular Lc H ∧
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N, MaxSel (𝓜g).E.L (Pb (𝓜g).E (𝓜g).E.η₀) U H₁ S →
        P1FieldEtaConv (q := q) P.μ0 x Lc H₁ S := by
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hEq : AsymptoticStats.AsymEquicontInProb (Pb (𝓜g).E (𝓜g).E.η₀) (fun n η ω => (𝓜g).E.L n 0 η ω) H := by
    rcases hHi with hHi | hHs
    · exact P.asymEquicont_L_model hx hJ hD hxD hAll hHi
    · intro ε hε γ _
      refine ⟨1, one_pos, Eventually.of_forall fun n => le_of_eq_of_le ?_ bot_le⟩
      refine measure_mono_null (fun ω hω => ?_) measure_empty
      obtain ⟨η, hη, η', hη', -, hle⟩ := hω
      rw [hHs hη hη', sub_self, abs_zero] at hle
      exact absurd hle (not_le.2 hε)
  have hy : ∀ n, Measurable (fieldData x n) := measurable_fieldData x
  have hlaw : ∀ n, (gaussianField P.μ0).map (fieldData x n) = Pb (𝓜g).E (𝓜g).E.η₀ n := P.law0 K x hx
  have hEqF : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => Ed → ℝ) (fun _ => gaussianField P.μ0)
      (fun n η y => (𝓜g).E.L n 0 η (fieldData x n y)) H := by
    intro ε hε γ hγ
    obtain ⟨δ, hδ, hK'⟩ := hEq ε hε γ hγ
    exact ⟨δ, hδ, hK'.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |(𝓜g).E.L n 0 η ω - (𝓜g).E.L n 0 η' ω|}).trans hn⟩
  have hfd := P1ScoreFamily.dense_of hK hxD hd
  have hpt : ∀ η ∈ H, TendstoInMeasure (gaussianField P.μ0) (fun n y => (𝓜g).E.L n 0 η (fieldData x n y)) atTop
      (fieldLogLik P.μ0 Dset (P.Qf η)) := by
    intro η hη
    have := P.Qf_prob η
    exact (AsymptoticStats.field_lk_i P.μ0 Dset (fun n => fieldDesign (x n)) hfd.subset hfd.2 (P.Qf η)
      (he η hη)).congr_left fun n => (P.L_eq_field hx n η).symm
  have hmeas : ∀ η ∈ H, Measurable (fieldLogLik P.μ0 Dset (P.Qf η)) :=
    fun η _ => AsymptoticStats.measurable_fieldLogLik _ _ _
  obtain ⟨Lc, hae, hm, hc⟩ := hEqF.exists_continuous_version hpt hmeas
  refine ⟨Lc, hae, ⟨hm, hc⟩, fun S hS => ?_⟩
  set M' := P.model K x hx Θ Dset (P.fieldOc K x hx Dset Lc) (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
  have hL : P1FieldLink P.μ0 M' Dset x P.Qf Lc := P.fieldLink hx hK hxD hae
  have hinfo' : InfoAss M' := hinfo
  have hΓ : GammaLink M' := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hnorm : Norming M' := info_norming M' hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    (P.Jm_tendsto hKt hγd) hinfo'
  have hd3 : LkD3 M'.E M'.R := P.lkD3_model hx hJ hD hxD hK hUn hKt hγd hinfo'
  have hrate : LkRate M'.E M'.R := P.lkRate_model hx hJ hD hxD hK hUn hKt hγd hinfo'
    (P.contig_model hx hD hxD hK hΘ hΘU hnorm)
  exact p1FieldEtaConv_at (M := M') hL hd3 hrate hd he hAll hEq ⟨hm, hc⟩ S hS

end FieldIv

end P1ScoreFamily

/-! ### `thm:genmle`(b) with nothing named -/

section GenmleF5

open Matrix

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

local notation "𝓜t" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldOt (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:genmle`(b) (`sections/part1.tex`, maximum-likelihood clause) for `P : P1ScoreLocal'`, the paper's `Θ`,
with no named input.** Hypotheses, each the paper's (as in `genmle_paper_F4`, without `hiv`):
* `P : P1ScoreLocal'`, `hC2 : P.ScoreC2` — `ass:ellip` (truth) and `ass:score`(a) on `U × H'` (with the `C²` clause);
* `hD`, `hxD`, `hx`, `hK`, `hKt` — the design; `hγd` — `2γ_a ≤ d`; `hinfo` — `ass:info`;
* `hid`, `hH`, `hHR`, `hΘc`, `hΘcv`, `hΘU`, `hΘ` — `ass:ident` for `Θ × H`.
Conclusions: (1) for `H₁ = {η*}` (nuisance fixed) and `H₁ = H` (maximised jointly), every maximiser selection over
`Θ × H₁` has `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`, the expansion holds under every `P_{ϑ₀,η}`, `η ∈ H`, and
`ϑ̂` attains the minimax bound there (`ExpandsUnder`, `AttainsAt`); (2) `thm:lk-field`(iv), joint case with dense
design points and `H` with nonempty interior or a single point (`ass:ident`: "`H` a compact convex set with nonempty
interior (or a single point)"): the
field log-likelihood has a version `Lc` with measurable marginals and continuous paths on `H`, and
`infDist(η̂ₙ, argmax_H Lc) → 0` in `P₀`-probability. -/
theorem genmle_paper_F5 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η) ∧
    ((𝓜).Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] fieldLogLik (Pe).μ0 Dset ((Pe).Qf η)) ∧ MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
          MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hinfo' : InfoAss (𝓜t) := hinfo
  have hsig := (Pe).sigC1Hyp_model hx hJ hD hxD hK hU hKt hγd hinfo'
  have htail := (Pe).lkTailHS_model hx hJ hD hxD hK hU hKt hγd hinfo'
  have hF := (Pe).fieldThm_t hx hD hxD hK hΘ hΘU' hKt hγd hinfo'
  have hH' : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  have h1 := genmle_P1Score_model (Pe) hx hD hxD hK hΘ hΘU' hF hKt hγd hinfo'
    ⟨hsig, P1ScoreFamily.lkKLMat_model (Pe) K x hx hD hxD, htail⟩
    (P1ScoreFamily.klComparable_model (Pe) K x hx Θ Dset _) hid hH' hηs
  refine ⟨h1.1, fun hd hHi => ?_⟩
  have hΓ : GammaLink (𝓜) := fun n => (Pe).info_scale K x hx ((Pe).Δn K x hx) n (Pe).η0
  have hnorm : Norming (𝓜) := info_norming (𝓜) hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    ((Pe).Jm_tendsto hKt hγd) hinfo
  have hV := (Pe).verifyLemma_model hx (O := (Pe).fieldO K x hx Dset) (trE2 := (Pe).trG K x hx)
    (kl₁ := (Pe).klG K x hx) (kl₂ := (Pe).klM' K x hx) hD hxD hK hΘ hΘU'
  have hKL := P1ScoreFamily.klComparable_model (Pe) K x hx Θ Dset ((Pe).fieldO K x hx Dset)
  have hAll := allHyp_of_verify (𝓜) hV hKL hid hH' subset_rfl hid.2.1.isClosed ⟨_, hid.2.2.2.1⟩ (Pe).ellipP
    (Pe).scoreP hnorm
  exact (Pe).fieldIv_model hx hJ hD hxD hK hΘ hΘU' hKt hγd hinfo hAll hd
    (fun η hη => (Pe).fieldEquiv hD (hH' hη)) hHi

/-- The laws of the Part 1 model are probability measures (Gaussian). -/
lemma model_isProbabilityMeasure_ret (n : ℕ) (u : Fin q → ℝ) (η : N) : IsProbabilityMeasure ((𝓜).E.P n u η) :=
  (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u η

/-- **The efficiency clause of `genmle_paper_F5` with the premises of `AttainsAt` discharged** for a maximiser
selection whose `ϑ`-component is measurable (an estimator is a measurable statistic): the laws `P_{u,η}` are
probability measures (Gaussian), so for every `η ∈ H`, `ϑ̂` expands under `P_{ϑ₀,η}` and attains the local asymptotic
minimax bound (`AttainsBound`) along every subsequence with `Γ_{φk}(η) → Γ ≻ 0`. -/
theorem genmle_paper_F5_attains (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) {H₁ : Set N} (hH₁ : H₁ ∈ ({{ηs}, H} : Set (Set N)))
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S) (hSm : ∀ n, Measurable fun ω => (S n ω).1) :
    ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
        Tendsto (fun k => (𝓜).E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
        @AsymptoticStats.AttainsBound q (fun k => EuclideanSpace ℝ (Fin (K (φ k)))) _
          (fun h k => (𝓜).E.P (φ k) h.ofLp η)
          (fun h k => model_isProbabilityMeasure_ret P hR hx hΘc hΘcv hΘU hΘ (φ k) h.ofLp η)
          (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) Γ := by
  intro η hη
  obtain ⟨-, h2⟩ := (genmle_paper_F5 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo hid hH hHR hηs).1
    H₁ hH₁ S hS
  obtain ⟨he, ha⟩ := h2 η hη
  exact ⟨he, ha (fun n u => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u η)
    (fun n => (hSm n).aemeasurable)⟩

end GenmleF5

end MLEJets.Bridge
