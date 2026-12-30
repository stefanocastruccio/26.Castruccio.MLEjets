import MLEJets.Bridge.SemiparNoisyPostWorking_52q
import MLEJets.Bridge.SemiparNoisyPostReml_52l

/-!
# `thm:semipar`(c), measurement error, unknown mean: the restricted posterior of the WORKING family

The unknown-mean companion of `SemiparNoisyPostWorking_52q` (the clause of `thm:bvm` "with an unknown mean, for the
restricted likelihood or a flat prior on `ξ`", which `thm:semipar`(c) inherits through "under the conditions of
Corollary `bvm`"). Data `Xξ + Y`, `Y` with spectral density `f⋆ = f_{ϑ₀,η₀}(1+h*)` plus measurement error, for every
`ξ`: the restricted (REML) posterior and the flat-prior marginal posterior of the WORKING family (working contrast
likelihood, nuisance prior on `H₁ ⊆ H`, prior density of the working local parameter on `Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²))`) are
`N(Γₙ⁻¹Zₙ(y − Xξ), Γₙ⁻¹)` up to `o_P(1)` in total variation, with mean `Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)`, `Γₙ`, `Zₙ` the
working family's at `(ϑ₀,η₀)` in its natural norming.

Route: `semipar_noisy_post_reml_52l` (augmented experiment, `h*`-scale) → `bvmLik'_rescale_52q` under `P_ξ` (the
centring transfers through the noise map, `convP_noise_of_zero_52q`, `MeanData.bddP_noise_of_zero`) →
`bvmLik'_comp_embedding_add_52q` (`working_LA_eq_52q`: the working contrast log-likelihood ratio is the augmented one on
the slice, up to a term free of the parameters).

* `convP_noise_of_zero_52q`, `working_LA_eq_52q`, `semipar_noisy_post_working_reml_52q`;
* **`semipar_noisy_post_working_reml_ii_52q`**, **`semipar_noisy_post_working_reml_iii_52q`**.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- `Zₙ(y − Mξ) = o_P(1)` under `P_ξ` from `Zₙ(Y) = o_P(1)` under `P₀` (translation). -/
lemma convP_noise_of_zero_52q {m : ℕ → ℕ} {q : ℕ} {N : Type*} {r₀ : ℕ} (D : MeanData m q N r₀) {ξ : Fin r₀ → ℝ}
    {f : ∀ n, EuclideanSpace ℝ (Fin (m n)) → ℝ} (h : AsymptoticStats.ConvP (fun n => D.Pξ n 0) f) :
    AsymptoticStats.ConvP (fun n => D.Pξ n ξ) (fun n y => f n (D.meanExt.noise n ξ y)) := by
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  simp only
  rw [D.Pξ_eq_map n ξ, MeasurableEquiv.map_apply]
  congr 1
  ext Y
  simp only [mem_ofPred_eq, mem_preimage, MeanData.meanExt_noise, MeanData.shift_apply, add_sub_cancel_left]

/-- **Restricted log-likelihood ratios of two covariance data with the same design and contrasts**: if
`Σ₁(u,e) = Σ₂(u',η)`, the REML log-likelihood ratios differ by a term free of the parameters (the reference points). -/
lemma meanDataOfSpan_LA_congr_52q {m k : ℕ → ℕ} {q : ℕ} {N N' : Type*} {r₀ : ℕ} (C1 : CovData m q N)
    (C2 : CovData m q N') (Xr : ∀ n, Matrix (Fin (m n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = m n)
    (n : ℕ) (u u' : Fin q → ℝ) (e : N) (η : N') (y : EuclideanSpace ℝ (Fin (m n)))
    (hS : C1.Sig n u e = C2.Sig n u' η) :
    (meanDataOfSpan C2 Xr hXr Ac hspan hk).LA n u' η y = (meanDataOfSpan C1 Xr hXr Ac hspan hk).LA n u e y +
      (Real.log (GaussianLean.Density.mvGaussianPDFReal
          ((meanDataOfSpan C1 Xr hXr Ac hspan hk).contrastCov.Sig n 0 C1.η₀)
          ((meanDataOfSpan C1 Xr hXr Ac hspan hk).contr n y)) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal
          ((meanDataOfSpan C2 Xr hXr Ac hspan hk).contrastCov.Sig n 0 C2.η₀)
          ((meanDataOfSpan C2 Xr hXr Ac hspan hk).contr n y))) := by
  set D1 := meanDataOfSpan C1 Xr hXr Ac hspan hk
  set D2 := meanDataOfSpan C2 Xr hXr Ac hspan hk
  have hlog : Real.log (GaussianLean.Density.mvGaussianPDFReal (D1.contrastCov.Sig n u e) (D1.contr n y)) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal (D2.contrastCov.Sig n u' η) (D2.contr n y)) := by
    show Real.log (GaussianLean.Density.mvGaussianPDFReal ((Ac n)ᵀ * C1.Sig n u e * Ac n) (D1.contr n y)) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal ((Ac n)ᵀ * C2.Sig n u' η * Ac n) (D1.contr n y))
    rw [hS]
  have p1 := GaussianLean.Density.mvGaussianPDFReal_pos (D2.contrastCov.Sig_pd n u' η) (D2.contr n y)
  have p2 := GaussianLean.Density.mvGaussianPDFReal_pos (D2.contrastCov.Sig_pd n 0 C2.η₀) (D2.contr n y)
  have p3 := GaussianLean.Density.mvGaussianPDFReal_pos (D1.contrastCov.Sig_pd n 0 C1.η₀) (D1.contr n y)
  have p4 := GaussianLean.Density.mvGaussianPDFReal_pos (D1.contrastCov.Sig_pd n u e) (D1.contr n y)
  have l1 := Real.log_div p1.ne' p2.ne'
  have l2 := Real.log_div p4.ne' p3.ne'
  show Real.log (GaussianLean.Density.mvGaussianPDFReal (D2.contrastCov.Sig n u' η) (D2.contr n y) /
      GaussianLean.Density.mvGaussianPDFReal (D2.contrastCov.Sig n 0 C2.η₀) (D2.contr n y)) =
    Real.log (GaussianLean.Density.mvGaussianPDFReal (D1.contrastCov.Sig n u e) (D1.contr n y) /
      GaussianLean.Density.mvGaussianPDFReal (D1.contrastCov.Sig n 0 C1.η₀) (D1.contr n y)) +
    (Real.log (GaussianLean.Density.mvGaussianPDFReal (D1.contrastCov.Sig n 0 C1.η₀) (D1.contr n y)) -
      Real.log (GaussianLean.Density.mvGaussianPDFReal (D2.contrastCov.Sig n 0 C2.η₀) (D2.contr n y)))
  linarith

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- On the slice, the augmented covariance at the rescaled local parameter is the working covariance. -/
lemma working_Sig_eq_52q (n : ℕ) (v : Fin (q + 1) → ℝ) (η : P2Vec r) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) (A.ι (η, 0)))
      ((Cw).covData.Sig n (noisyLinG (Δw) σ0sq n v) η) :=
  @Eq.trans (Matrix (Fin (K n)) (Fin (K n)) ℝ) _
    ((P.noisyCov K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n
      (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) η) _
    (P.augN_noisyCov_Sig_slice A hs K x _ _ σ0sq hσ n _ η)
    (P.noisyCov_Sig_linG_rescale_52q K x σ0sq hσ _ _ _ _ n v η)

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), restricted posterior of the WORKING family, measurement error, unknown mean** (from
`ass:infoeps` of the working family, `hjet`, and of the `h*`-model, `hjetA`): hypotheses of
`semipar_noisy_post_working_52q`, a design `Xr` (injective) and contrasts `Ac` spanning `ker Xrᵀ`. For every `H₁ ⊆ H`
carrying the working nuisance prior, every admissible prior density of the working local parameter on
`Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²))` and every `ξ`: under `P_ξ` (data `Xr ξ + Y`, `Y` from `f⋆` plus noise), the working family's
restricted posterior (REML) and its flat-prior marginal posterior are `N(Γₙ⁻¹Zₙ(y − Xr ξ), Γₙ⁻¹)` up to `o_P(1)` in
total variation, with posterior mean `Γₙ⁻¹Zₙ(y − Xr ξ) + o_P(1)`; `Γₙ`, `Zₙ` the working family's at `(ϑ₀,η₀)`. -/
theorem semipar_noisy_post_working_reml_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.JetInfoLower K x σ0sq)
    (hjetA : (PA).JetInfoLower K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (m := K) (CA).covData Xr hXr Ac hspan hk
    let Dw := meanDataOfSpan (m := K) (Cw).covData Xr hXr Ac hspan hk
    ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dw.meanExt.LA n (noisyLinG (Δw) σ0sq n v) η y)
          (fun n y => Dw.C.toExper.Z n Dw.C.toExper.η₀ (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
          (fun n => Dw.C.toExper.Γ n Dw.C.toExper.η₀) (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ ∧
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dw.LFlat n (noisyLinG (Δw) σ0sq n v) η y)
          (fun n y => Dw.C.toExper.Z n Dw.C.toExper.η₀ (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
          (fun n => Dw.C.toExper.Γ n Dw.C.toExper.η₀) (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ := by
  intro Dm Dw H₁ hH₁ ξ
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set X := (CA).covData.toExper with hX_def
  set Xw := (Cw).covData.toExper with hXw_def
  have hsub : A.ι '' (H₁ ×ˢ {(0 : ℝ)}) ⊆ semiparHA A H :=
    (image_mono (prod_mono hH₁ subset_rfl)).trans (slice_sub_semiparHA_52l A H)
  have h52 := P.semipar_noisy_post_reml_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA hJ hHc hHv hη₀ hH hΘc hΘ hΘU
    hSc hSpos hS0 hkl Xr hXr Ac hspan hk _ hsub ξ
  have hA : BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
      (fun n y => X.Z n (PA).η0 (Dm.meanExt.noise n ξ y)) (fun n => X.Γ n (PA).η0)
      ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) (A.ι '' (H₁ ×ˢ {(0 : ℝ)})) := h52.1
  obtain ⟨hHAc, -, -, hHA⟩ := P.semiparHA_props A hs hHc hHv hη₀ hH
  have hΘe : Θ ⊆ (PA).U := by
    obtain ⟨ε, hε, hm⟩ := hΘU
    exact fun θ hθ => hm θ hθ θ (by simpa using hε)
  have hprop : ∀ p πH, BvMPrior ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) (A.ι '' (H₁ ×ˢ {(0 : ℝ)})) p πH →
      ∀ n y, Integrable fun u => margPost (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
        p πH n u y := by
    intro p πH hp n y
    obtain ⟨Kc, hKc, hsubK, hc⟩ := (PA).noisy_lin_contOn K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ hΘc hΘe hSc
      hSpos hHA n
    have hc' : ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r' =>
        Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n z.1) z.2 y) (Kc ×ˢ semiparHA A H) :=
      Dm.continuousOn_LA_comp hc y
    exact (margPost_integrable_of_contOn (L := fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
      hHAc hsub hp hKc hsubK y hc').1
  -- the two scales
  have hρpos : ∀ n a, 0 < (ΔA) n a / (Δw) n a := fun n a =>
    div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)
  have hρ1 : ∀ a, Tendsto (fun n => (ΔA) n a / (Δw) n a) atTop (𝓝 1) := fun a =>
    P.augN_natΔ_ratio_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet a
  have hc1 := P.augN_c1_raw_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet
  have eA : ∀ n a b, X.Γ n (PA).η0 a b = (ΔA) n a * (ΔA) n b * (PA).rawInfo K x σ0sq n a b :=
    fun n a b => by
      have h := (CA).covData_info (P2Atoms.triv (q + 1) r' K) n a b
      rw [(PA).noisy_info_eq K x σ0sq hσ _ _ (P2Atoms.triv (q + 1) r' K) n] at h
      exact h
  have eP : ∀ n a b, Xw.Γ n P.η0 a b = (Δw) n a * (Δw) n b * P.rawInfo K x σ0sq n a b :=
    fun n a b => by
      have h := (Cw).covData_info (P2Atoms.triv (q + 1) r K) n a b
      rw [P.noisy_info_eq K x σ0sq hσ _ _ (P2Atoms.triv (q + 1) r K) n] at h
      exact h
  have hΓ : ∀ a b, Tendsto (fun n => ((ΔA) n a / (Δw) n a)⁻¹ * ((ΔA) n b / (Δw) n b)⁻¹ * X.Γ n (PA).η0 a b -
      Xw.Γ n P.η0 a b) atTop (𝓝 0) := fun a b => by
    refine (hc1 a b).congr fun n => ?_
    rw [eA, eP]
    have h1 := ((PA).natΔ_pos K x σ0sq n a).ne'
    have h2 := ((PA).natΔ_pos K x σ0sq n b).ne'
    have h3 := (P.natΔ_pos K x σ0sq n a).ne'
    have h4 := (P.natΔ_pos K x σ0sq n b).ne'
    field_simp
  -- eigenvalue bounds and symmetry
  have hEigw : EigBdd (fun n => Xw.Γ n P.η0) :=
    P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  have hEigA : EigBdd (fun n => X.Γ n (PA).η0) :=
    (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  have hEig1 : EigBdd (fun n => Matrix.of fun a b =>
      ((ΔA) n a / (Δw) n a)⁻¹ * ((ΔA) n b / (Δw) n b)⁻¹ * X.Γ n (PA).η0 a b) :=
    MLEJets.MeanE.eigBdd_of_tendsto_sub hEigw (fun a b => by simpa only [of_apply] using hΓ a b)
  obtain ⟨c₁, C₁, hc₁, hev₁⟩ := hEig1
  obtain ⟨c₂, C₂, hc₂, hev₂⟩ := hEigw
  have hxx : ∀ v : Fin (q + 1) → ℝ, 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg_52q
  have h1 : ∀ᶠ n in atTop, (Matrix.of fun a b =>
      ((ΔA) n a / (Δw) n a)⁻¹ * ((ΔA) n b / (Δw) n b)⁻¹ * X.Γ n (PA).η0 a b).IsSymm ∧
      ∀ v, min c₁ c₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of fun a b =>
        ((ΔA) n a / (Δw) n a)⁻¹ * ((ΔA) n b / (Δw) n b)⁻¹ * X.Γ n (PA).η0 a b) *ᵥ v ∧
      v ⬝ᵥ (Matrix.of fun a b =>
        ((ΔA) n a / (Δw) n a)⁻¹ * ((ΔA) n b / (Δw) n b)⁻¹ * X.Γ n (PA).η0 a b) *ᵥ v ≤ max C₁ C₂ * (v ⬝ᵥ v) := by
    refine hev₁.mono fun n hn => ⟨?_, fun v => ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hxx v))
      (hn v).1, le_trans (hn v).2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (hxx v))⟩⟩
    have hS := covData_info_isSymm_52q (CA).covData n (PA).η0
    refine Matrix.IsSymm.ext fun a b => ?_
    simp only [of_apply]
    rw [show X.Γ n (PA).η0 a b = X.Γ n (PA).η0 b a from (hS.apply a b).symm]
    ring
  have h2 : ∀ᶠ n in atTop, (Xw.Γ n P.η0).IsSymm ∧
      ∀ v, min c₁ c₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ Xw.Γ n P.η0 *ᵥ v ∧ v ⬝ᵥ Xw.Γ n P.η0 *ᵥ v ≤ max C₁ C₂ * (v ⬝ᵥ v) :=
    hev₂.mono fun n hn => ⟨covData_info_isSymm_52q (Cw).covData n P.η0, fun v =>
      ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hxx v)) (hn v).1,
        le_trans (hn v).2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (hxx v))⟩⟩
  -- the scores
  obtain ⟨cA, CA', hcA, hevA⟩ := hEigA
  have hZb := bddP_score_of_cov (CovData.isCovExper_toExper (CA).covData) (K := CA')
    (hevA.mono fun n hn v => (hn v).2)
  have hZs := (P.semipar_noisy_score_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA P.η0_mem).1
  have hev2 : ∀ᶠ n in atTop, ∀ a, ((ΔA) n a / (Δw) n a)⁻¹ ≤ 2 := eventually_all.2 fun a => by
    have := (hρ1 a).inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hZ : AsymptoticStats.ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (X.Z n (PA).η0 ω) - Xw.Z n P.η0 ω‖) := by
    refine AsymptoticStats.ConvP.of_abs_le_ae (AsymptoticStats.ConvP.const_mul hZs 2)
      (hev2.mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [abs_norm, abs_mul, abs_two, abs_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hs := congrFun (P.augN_slice_score_52q K x σ0sq hσ A hs n P.η0 ω) a
    have hpa := hρpos n a
    have hw : Xw.Z n P.η0 ω a = ((ΔA) n a / (Δw) n a)⁻¹ * X.Z n (A.ι (P.η0, 0)) ω a := by
      rw [hs, ← mul_assoc, inv_mul_cancel₀ hpa.ne', one_mul]
    simp only [dscale_52q, Pi.sub_apply, Real.norm_eq_abs]
    rw [hw, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hpa)]
    have hc := (norm_le_pi_norm (X.Z n (A.ι (P.η0, 0)) ω - X.Z n (PA).η0 ω) a)
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] at hc
    exact mul_le_mul (hn a) hc (abs_nonneg _) (by norm_num)
  have e0 : (fun n => Dm.Pξ n 0) = Pb X (PA).η0 := funext fun n => by rw [Dm.Pξ_zero]; rfl
  have hZbξ : AsymptoticStats.BddP (fun n => Dm.meanExt.Pξ n ξ)
      (fun n y => ‖X.Z n (PA).η0 (Dm.meanExt.noise n ξ y)‖) :=
    Dm.bddP_noise_of_zero (f := fun n y => ‖X.Z n (PA).η0 y‖) (by rw [e0]; exact hZb)
  have hZξ : AsymptoticStats.ConvP (fun n => Dm.meanExt.Pξ n ξ) (fun n y =>
      ‖dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (X.Z n (PA).η0 (Dm.meanExt.noise n ξ y)) -
        Xw.Z n P.η0 (y - WithLp.toLp 2 (Xr n *ᵥ ξ))‖) :=
    convP_noise_of_zero_52q Dm (f := fun n y => ‖dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (X.Z n (PA).η0 y) -
      Xw.Z n P.η0 y‖) (by rw [e0]; exact hZ)
  have hR := bvmLik'_rescale_52q (P := fun n => Dm.meanExt.Pξ n ξ)
    (Z' := fun n y => Xw.Z n P.η0 (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
    (Γ' := fun n => Xw.Γ n P.η0) (fun n a => (ΔA) n a / (Δw) n a) hρpos hρ1 hA hprop (lt_min hc₁ hc₂) h1 h2 hΓ
    hZbξ hZξ
  have hE := bvmLik'_comp_embedding_add_52q (measurableEmbedding_slice_52q A) (H₁' := H₁)
    (H₁ := A.ι '' (H₁ ×ˢ {(0 : ℝ)}))
    (L' := fun n v η y => Dw.meanExt.LA n (noisyLinG (Δw) σ0sq n v) η y)
    (fun η hη => (⟨(η, 0), ⟨hη, Set.mem_singleton _⟩, rfl⟩ : A.ι (η, 0) ∈ A.ι '' (H₁ ×ˢ {(0 : ℝ)})))
    (fun n y => Real.log (GaussianLean.Density.mvGaussianPDFReal (Dm.contrastCov.Sig n 0 (CA).covData.η₀)
          (Dm.contr n y)) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (Dw.contrastCov.Sig n 0 (Cw).covData.η₀) (Dw.contr n y)))
    (fun n v η y => meanDataOfSpan_LA_congr_52q (m := K) (CA).covData (Cw).covData Xr hXr Ac hspan hk n _ _ _ η y
      (P.working_Sig_eq_52q K x σ0sq hσ A hs n v η)) hR
  have eU : (fun n => {v | dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v ∈
      (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n}) = P.noisyLinSet (Δw) σ0sq Θ Sσ := by
    funext n
    exact P.noisyLinSet_rescale_52q σ0sq A hs (ΔA) (Δw) ((PA).natΔ_pos K x σ0sq) (P.natΔ_pos K x σ0sq) Θ Sσ n
  rw [eU] at hE
  refine ⟨hE, ?_⟩
  rw [show Dw.LFlat = Dw.meanExt.LA from Dw.LFlat_eq_LA]
  exact hE

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), restricted posterior of the working family, branch (ii)** (unknown mean; `ass:infoeps` of the
working family in the paper's form): the conclusion of `semipar_noisy_post_working_reml_52q`. -/
theorem semipar_noisy_post_working_reml_ii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (m := K) (CA).covData Xr hXr Ac hspan hk
    let Dw := meanDataOfSpan (m := K) (Cw).covData Xr hXr Ac hspan hk
    ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dw.meanExt.LA n (noisyLinG (Δw) σ0sq n v) η y)
          (fun n y => Dw.C.toExper.Z n Dw.C.toExper.η₀ (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
          (fun n => Dw.C.toExper.Γ n Dw.C.toExper.η₀) (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ ∧
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dw.LFlat n (noisyLinG (Δw) σ0sq n v) η y)
          (fun n y => Dw.C.toExper.Z n Dw.C.toExper.η₀ (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
          (fun n => Dw.C.toExper.Γ n Dw.C.toExper.η₀) (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  exact P.semipar_noisy_post_working_reml_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet'
    (P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet') hJ hHc hHv hη₀ hH hΘc hΘ hΘU hSc
    hSpos hS0 hkl Xr hXr Ac hspan hk

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), restricted posterior of the working family, branch (iii)** (unknown mean; designs without
large gaps, `ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_post_working_reml_52q`. -/
theorem semipar_noisy_post_working_reml_iii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (m := K) (CA).covData Xr hXr Ac hspan hk
    let Dw := meanDataOfSpan (m := K) (Cw).covData Xr hXr Ac hspan hk
    ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dw.meanExt.LA n (noisyLinG (Δw) σ0sq n v) η y)
          (fun n y => Dw.C.toExper.Z n Dw.C.toExper.η₀ (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
          (fun n => Dw.C.toExper.Γ n Dw.C.toExper.η₀) (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ ∧
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dw.LFlat n (noisyLinG (Δw) σ0sq n v) η y)
          (fun n y => Dw.C.toExper.Z n Dw.C.toExper.η₀ (y - WithLp.toLp 2 (Xr n *ᵥ ξ)))
          (fun n => Dw.C.toExper.Γ n Dw.C.toExper.η₀) (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  exact P.semipar_noisy_post_working_reml_52q K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet'
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hJ hHc hHv hη₀ hH hΘc hΘ hΘU hSc hSpos hS0 hkl
    Xr hXr Ac hspan hk

end P1ScoreFamily

end

end MLEJets.Bridge
