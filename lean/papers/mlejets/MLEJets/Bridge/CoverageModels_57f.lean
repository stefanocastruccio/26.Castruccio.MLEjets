import MLEJets.Bridge.CoverageExper_57f
import MLEJets.Bridge.InfoUnifP1_57f
import MLEJets.Bridge.InfoUnifNoisy_57f
import MLEJets.Bridge.P1FieldIvModel
import MLEJets.Bridge.Main1cRaw_56n
import MLEJets.Bridge.ThmPart2Lin_55i

/-!
# `thm:efficiency`(b), last sentence ("Standard errors from the Fisher information at the estimate are asymptotically correct, so
the confidence intervals have the nominal coverage"), in the settings where it was missing

* (i) general designs without noise, smoothness known: **`genlan_secov_57f`** (any efficient estimator), `genlan_onestep_secov_57f` (the one-step
  estimator, hypotheses of `genlan_paper_LAM'`), `genmle_secov_57f` (maximum likelihood, hypotheses of `genmle_paper_F5_attains`);
* (ii) the same with the smoothness unknown: **`main1c_secov_paper_57f`** (hypotheses of `main1c_raw`);
* (iii) measurement error, smoothness known: `P1ScoreFamily.part2_b_secov_57f` in `CoverageNoisy_57f.lean`.

The conclusion is `SECov_57f` (`CoverageExper_57f.lean`) each time.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## (i) General designs, no noise, smoothness known -/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK ProbabilityTheory
open WithLp (toLp)

section Known

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} (Θ : Set (Fin q → ℝ))

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- The normalising matrices `diag Δ_n` are invertible for large `n`. -/
lemma diag_unit_57f (hinfo : InfoAss (𝓜)) : ∀ᶠ n in atTop, IsUnit (diagonal ((𝓜).Δ n)).det := by
  obtain ⟨-, ⟨c, hc, h⟩, -⟩ := hinfo
  filter_upwards [h] with n hn
  rw [det_diagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun a _ h0 => ?_
  have h1 := hn (Pi.single a 1)
  have hΓ : (𝓜).E.Γ n (𝓜).E.η₀ = diagonal ((𝓜).Δ n) * (𝓜).I n * diagonal ((𝓜).Δ n) :=
    (P.toLocal.extend R hR).info_scale K x hx ((P.toLocal.extend R hR).Δn K x hx) n (P.toLocal.extend R hR).η0
  have h2 : quad ((𝓜).E.Γ n (𝓜).E.η₀) (Pi.single a 1) = 0 := by
    rw [hΓ]; unfold quad
    rw [mulVec_single_one, single_one_dotProduct, col_apply, mul_diagonal, diagonal_mul, h0]; ring
  rw [h2] at h1
  simp at h1
  linarith

/-- **Setting (i), any efficient estimator.** Hypotheses of `thm:genlan`; `T_n = Δ_n⁻¹(ϑ̂-ϑ₀)` measurable, attaining the bound under
`P_{ϑ₀,η}` (as the one-step and the maximum likelihood estimators do). For every `η*`, `η ∈ H₂`. -/
theorem genlan_secov_57f (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) {ηs : N} (hηs : ηs ∈ H₂) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {η : N} (hη : η ∈ H₂) {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : AttainsAt (𝓜).E T η) :
    SECov_57f (𝓜).E T ηs η ∧
    ∀ (a : Fin q) (z : ℝ), Tendsto (fun n => Pb (𝓜).E η n {ω | |(P.θ0 a + (𝓜).Δ n a * T n ω a) - P.θ0 a| ≤
      z * Real.sqrt (((diagonal ((𝓜).Δ n))⁻¹ᵀ * (𝓜).E.I n (T n ω) ηs * (diagonal ((𝓜).Δ n))⁻¹)⁻¹ a a)}) atTop
      (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  have hP : ∀ n u, IsProbabilityMeasure ((𝓜).E.P n u η) := fun n u => model_isProbabilityMeasure P hR hx Θ n u η
  have := hP
  have hP0 : ∀ n, IsProbabilityMeasure (Pb (𝓜).E η n) := fun n => hP n 0
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := (P.toLocal.extend R hR).Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => (P.toLocal.extend R hR).info_scale K x hx ((P.toLocal.extend R hR).Δn K x hx) n _
  have hnorm := info_norming (𝓜) hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _) hJ hinfo
  have hF := genlan_paper_F P hR hx Θ (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) hD hxD hK hKt hγd hHc hHcR hη₀ hinfo
  have hI := infoUnif_paper_F_57f P hR hx Θ (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) hD hxD hK hKt hγd hHc hHcR hη₀ hinfo hηs hD2c
  have h := secov_of_57f (X := (𝓜).E) (η := η) (ηs := ηs) (fun n => (CovData.info_posSemidef _ n _).isHermitian) hnorm.1 (hF.2.1 η hη).1 hI
    (T := T) fun φ Γ hφ hΓ hpd => law_of_attains_57f (X := (𝓜).E) (hT hP (fun n => (hTm n).aemeasurable) φ Γ hφ hΓ hpd)
  refine ⟨h, fun a z => (h.coord (fun n => diagonal ((𝓜).Δ n)) (diag_unit_57f P hR hx Θ hinfo) a z).congr fun n => ?_⟩
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, mulVec_diagonal, add_sub_cancel_left]

/-- **Setting (i), the one-step estimator** (hypotheses of `genlan_paper_LAM'`): standard errors from the information at the one-step
estimate itself. -/
theorem genlan_onestep_secov_57f (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) {ηs : N} (hηs : ηs ∈ H₂) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) ηs i j)) :
    ∀ η ∈ H₂, SECov_57f (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) ηs η := fun η hη =>
  (genlan_secov_57f P hR hx Θ hD hxD hK hKt hγd hHc hHcR hη₀ hinfo hηs hD2c hη
    ((P.toLocal.extend R hR).measurable_oneStepEst_model hx hTm hIm)
    (genmle_a_paper_F P hR hx Θ hD hxD hK hKt hγd hHc hHcR hη₀ hinfo hηs hD2c hT hadm η hη).2).1

end Known

section KnownMle

open Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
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

/-- **Setting (i), maximum likelihood** (hypotheses of `genmle_paper_F5_attains`): `ϑ̂` maximises the likelihood over `Θ × {η*}` or
`Θ × H`; standard errors from the information at `ϑ̂` with the nuisance held at any `ηe ∈ H`; every `P_{ϑ₀,η}`, `η ∈ H`. -/
theorem genmle_secov_57f (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) {H₁ : Set N} (hH₁ : H₁ ∈ ({{ηs}, H} : Set (Set N)))
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S) (hSm : ∀ n, Measurable fun ω => (S n ω).1)
    {ηe : N} (hηe : ηe ∈ H) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηe ω) P.U) :
    ∀ η ∈ H, SECov_57f (𝓜).E (fun n ω => (S n ω).1) ηe η := by
  intro η hη
  have hP : ∀ n u, IsProbabilityMeasure ((𝓜).E.P n u η) := fun n u => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u η
  have := hP
  have hP0 : ∀ n, IsProbabilityMeasure (Pb (𝓜).E η n) := fun n => hP n 0
  have hinfo' : InfoAss (𝓜t) := hinfo
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hH' : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  have hHc : IsCompact H ∧ Convex ℝ H ∧ H ⊆ H ∧ H ⊆ (Pe).H' := ⟨hid.2.1, hid.2.2.1, subset_rfl, hH'⟩
  have hη₀ : (Pe).η0 ∈ H := hid.2.2.2.1
  have hF := (Pe).fieldThm_t hx hD hxD hK hΘ hΘU' hKt hγd hinfo'
  have hG := genlan_P1Score_model (Pe) hx hD hxD hK hΘ hΘU' hF hKt hγd hinfo' hHc hη₀
  have hW : (Pe).U ∈ 𝓝 (Pe).θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU'
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h => hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hηR : ηe ∈ P.toLocal.HR R := ⟨hH hηe, hHR hηe⟩
  have hI : (𝓜t).E.InfoUnif ηe := infoUnif_P1Score_model_57f (Pe) hx hD hxD hK hΘ hΘU' hKt hγd hinfo' hHc hη₀ hηe hW
    fun a ω => ((hD2c a ω).mono fun θ hθ => Dr.W_sub hθ).congr fun θ hθ => Dr.D2ℓe_eq R hR hθ hηR a ω
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := (Pe).Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => (Pe).info_scale K x hx ((Pe).Δn K x hx) n _
  have hnorm := info_norming (𝓜) hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _) hJ hinfo
  exact secov_of_57f (X := (𝓜).E) (η := η) (ηs := ηe) (fun n => (CovData.info_posSemidef _ n _).isHermitian) hnorm.1 (hG.2.1 η hη).1 hI
    fun φ Γ hφ hΓ hpd => law_of_attains_57f (X := (𝓜).E) (η := η) (T := fun n ω => (S n ω).1) (φ := φ) (Γ := Γ)
      ((genmle_paper_F5_attains P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo hid hH hHR hηs hH₁ hS hSm η hη).2 φ Γ hφ hΓ hpd)

end KnownMle

end MLEJets.Bridge

/-! ## (ii) General designs, no noise, smoothness unknown -/

namespace MLEJets.NlBeta.RevS

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK MLEJets.Bridge ProbabilityTheory
open GaussianLean.R1 (wP)

variable {d q r : ℕ}

/-- The matrix of the change from local to raw coordinates: `ϑ = ϑ₀ + B_nu`, `B_n = (1 + 2Lsc e_τe_βᵀ)diag(Δ_n)`. -/
def rawB_57f (ℓ0 : EuclideanSpace ℝ (Fin d) → ℝ) (s0 : EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (iτ iβ : Fin q) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.transvection iτ iβ (2 * (Real.log (Kd n) / d)) * diagonal fun a => 1 / √(rawInfo ℓ0 s0 iβ Kd x n a a)

lemma rawParam_eq_57f (ℓ0 : EuclideanSpace ℝ (Fin d) → ℝ) (s0 : EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (ϑ0 : Fin q → ℝ)
    (iτ iβ : Fin q) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d)) (n : ℕ) (u : Fin q → ℝ) :
    rawParam ℓ0 s0 ϑ0 iτ iβ Kd x n u = ϑ0 + rawB_57f ℓ0 s0 iτ iβ Kd x n *ᵥ u := by
  funext i
  simp only [rawParam, uncentre, rawB_57f, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    Matrix.transvection, add_mulVec, one_mulVec]
  have e : (Matrix.single iτ iβ (2 * (Real.log (Kd n) / d)) *ᵥ ((diagonal fun a => 1 / √(rawInfo ℓ0 s0 iβ Kd x n a a)) *ᵥ u)) i =
      (Pi.single iτ (1 : ℝ) : Fin q → ℝ) i * (2 * (Real.log (Kd n) / d) * (1 / √(rawInfo ℓ0 s0 iβ Kd x n iβ iβ) * u iβ)) := by
    simp only [mulVec, dotProduct, Matrix.single_apply, diagonal_apply]
    by_cases h : i = iτ
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e]; ring

variable {ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ℝ} {Dℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {ϑ0 : Fin q → ℝ} {η0 : P2Vec r}
  {iτ iβ : Fin q} {U : Set (Fin q → ℝ)} {H' : Set (P2Vec r)} {γ : Fin q → ℝ} {γ' C c0 C0 : ℝ}

/-- **Setting (ii)** (`thm:main1`(c), any design, no noise, smoothness unknown): the hypotheses of `main1c_raw`, its conclusions, and, for the
same experiment, for every estimator efficient at `(ϑ₀,η)` (`EffAt_56p`, as the one-step estimator is by `Main1c_56p`), every `η* ∈ H'` for the
standard errors and every `η ∈ H'` for the data: `SECov_57f` in the local (centred, normed) coordinates, and the coverage of
`ϑ̂_a ± z(I_n(ϑ̂,η*)⁻¹)_{aa}^{1/2}` in the raw coordinates, for every coordinate (`ϑ̂ = rawParam … T_n`, information `B_n^{-T}I_nB_n^{-1}`). -/
theorem main1c_secov_paper_57f (h : RawAss ℓ Dℓ D2ℓ ϑ0 η0 iτ iβ U H' γ γ' C c0 C0) (hd : 1 ≤ d) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hI : RawInfoAss (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iτ iβ γ Kd x) :
    ∃ Cv : CovData Kd q (P2Vec r), Cv.η₀ = η0 ∧ Cv.IsDeriv ∧
      (∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
        rawParam (ℓ ϑ0 η0) (Dℓ ϑ0 η0) ϑ0 iτ iβ Kd x n u ∈ U ∧ ∀ η ∈ H', Cv.Sig n u η = specCov volume (x n) fun ω =>
          Real.exp (ℓ (rawParam (ℓ ϑ0 η0) (Dℓ ϑ0 η0) ϑ0 iτ iβ Kd x n u) η ω)) ∧
      (∀ n, Cv.info n η0 = diagonal (fun a => 1 / √(rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n a a)) *
        rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n *
        diagonal (fun a => 1 / √(rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n a a))) ∧
      NlBetaFamily.Main1c_56p Cv.toExper H' ∧
      ∀ ηs ∈ H', ∀ η ∈ H', ∀ T : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → Fin q → ℝ, NlBetaFamily.EffAt_56p Cv.toExper T η →
        SECov_57f Cv.toExper T ηs η ∧
        ∀ (a : Fin q) (z : ℝ), Tendsto (fun n => Pb Cv.toExper η n
          {ω | |rawParam (ℓ ϑ0 η0) (Dℓ ϑ0 η0) ϑ0 iτ iβ Kd x n (T n ω) a - ϑ0 a| ≤
            z * Real.sqrt ((((rawB_57f (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iτ iβ Kd x n)⁻¹ᵀ * Cv.toExper.I n (T n ω) ηs *
              (rawB_57f (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iτ iβ Kd x n)⁻¹)⁻¹) a a)}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  classical
  obtain ⟨Cv, h1, h2, h3, h4, h5⟩ := main1c_raw h hd Kd x hx hK1 hK hDb hxD hI
  refine ⟨Cv, h1, h2, h3, h4, h5, fun ηs hηs η hη T hT => ?_⟩
  have hP : ∀ n u, IsProbabilityMeasure (Cv.toExper.P n u η) := fun n u => h5.prob n u η
  have hP0 : ∀ n, IsProbabilityMeasure (Pb Cv.toExper η n) := fun n => hP n 0
  have hS : SECov_57f Cv.toExper T ηs η :=
    secov_of_57f (fun n => (CovData.info_posSemidef _ n _).isHermitian) h5.eig (h5.nuis η hη).2.1 (h5.infoUnif ηs hηs)
      fun φ Γ hφ hΓ hpd => law_of_attains_57f (X := Cv.toExper) (hT.2.2 hP φ Γ hφ hΓ hpd)
  refine ⟨hS, fun a z => ?_⟩
  have hne : iτ ≠ iβ := h.τβ
  have hB : ∀ᶠ n in atTop, IsUnit (rawB_57f (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iτ iβ Kd x n).det := by
    obtain ⟨c, C1, hc, hE⟩ := h5.eig
    filter_upwards [hE] with n hn
    unfold rawB_57f
    rw [det_mul, det_transvection_of_ne _ _ hne, one_mul, det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.2 fun a _ h0 => ?_
    have h6 := (hn (Pi.single a 1)).1
    have h7 : quad (Cv.toExper.Γ n Cv.toExper.η₀) (Pi.single a 1) = 0 := by
      have e : Cv.toExper.Γ n Cv.toExper.η₀ = Cv.info n η0 := by show Cv.info n Cv.η₀ = _; rw [h1]
      rw [e, h4]; unfold quad
      rw [mulVec_single_one, single_one_dotProduct, col_apply, mul_diagonal, diagonal_mul, h0]; ring
    rw [h7] at h6
    simp at h6
    linarith
  refine (hS.coord _ hB a z).congr fun n => ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  rw [rawParam_eq_57f, Pi.add_apply, add_sub_cancel_left]

end MLEJets.NlBeta.RevS
