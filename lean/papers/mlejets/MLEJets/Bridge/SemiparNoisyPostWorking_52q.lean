import MLEJets.Bridge.SemiparNoisyCentre_52q
import MLEJets.Bridge.SemiparNoisyPost_52l

/-!
# `thm:semipar`(c), measurement error, branches (ii), (iii): the posterior of the WORKING family

`supp/semipar.tex` l.27–28: "with the smoothness known and under the conditions of Corollary `bvm`, the posterior
distribution of the working family ... behave[s] as if the working family were correct"; proof of (c): "Theorem
`lk-main`(f) applies with `π_H` the image of the nuisance prior on `H × {0}`".

 (`semipar_noisy_post_{ii,iii}_52l`) gave the Bernstein–von Mises statement for the augmented experiment
(likelihood ratio relative to the truth `ι(η₀,1)`, nuisance prior on `ι(H × {0})`), on the scale `Δ⋆` of the
`h*`-model, centred at `Γ⋆ₙ⁻¹Z⋆ₙ`. Here the same is stated for the WORKING experiment `Xw` (the working family's noisy
Gaussian experiment, its natural norming `Δₙ`, its likelihood ratio relative to `(ϑ₀,η₀)`):

* the likelihood is the working likelihood `Xw.L` at `(ϑ₀ + Δₙv, σ₀² + Δₙ,ε vₑ, η)` (`σ_ε²` in the paper's linear
  local coordinate), the nuisance prior is any prior on `H₁ ⊆ H` (`H₁ = H`, or `{η*}`: nuisance fixed);
* the prior density is any admissible prior density of the local parameter `v = Δₙ⁻¹(ϑ^ε − ϑ^ε₀)` on
  `Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²))` (the working family's scale);
* the posterior is `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` up to `o_P(1)` in total variation and its mean is `Γₙ⁻¹Zₙ + o_P(1)`, with
  `Γₙ`, `Zₙ` the working family's information and score at `(ϑ₀,η₀)`, under the law `P⋆` of the data (`f⋆` plus noise).

Route: the augmented statement (52l) → `bvmLik'_rescale_52q` (scale `Δ⋆ → Δ`, `Δ⋆/Δ → 1` by `augN_natΔ_ratio_52f`;
centring `Γ⋆⁻¹Z⋆ → Γ⁻¹Z` by (c1) `augN_c1_raw_52f` and (c2) `semipar_noisy_score_52l`; the two Gaussians are
`o_P(1)`-close in total variation, `convP_densDist_gauss_52q`) → `bvmLik'_comp_embedding_add_52q` (nuisance prior pushed
along `η ↦ ι(η,0)`; the likelihood ratios of the two experiments differ by a term free of the parameters, the
reference points being `ι(η₀,1)` and `(ϑ₀,η₀)`; on the slice the covariances are the working ones at the same actual
parameter, `noisyCov_Sig_linG_rescale_52q`).

* `measurableEmbedding_slice_52q`, `noisyCov_Sig_linG_rescale_52q`, `noisyLinSet_rescale_52q`,
  `working_logLik_eq_52q`, `semipar_noisy_post_working_52q` (from `ass:infoeps` of both models);
* **`semipar_noisy_post_working_ii_52q`**, **`semipar_noisy_post_working_iii_52q`**.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- `η ↦ ι(η,0)` is a measurable embedding. -/
lemma measurableEmbedding_slice_52q {r r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) :
    MeasurableEmbedding (fun η : P2Vec r => A.ι (η, 0)) :=
  (Function.LeftInverse.isClosedEmbedding (f := A.π₁) (g := fun η : P2Vec r => A.ι (η, 0))
    (fun η => by rw [A.π₁_ι]) A.π₁.continuous
    (A.ι.continuous.comp (continuous_id.prodMk continuous_const))).measurableEmbedding

/-- The information of covariance data is symmetric (trace cyclicity). -/
lemma covData_info_isSymm_52q {m : ℕ → ℕ} {k : ℕ} {N : Type*} (C : CovData m k N) (n : ℕ) (η : N) :
    (C.info n η).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  simp only [CovData.info, of_apply]
  congr 1
  rw [Matrix.mul_assoc _ (C.Sig n 0 η)⁻¹ (C.dSig n η a), Matrix.mul_assoc _ (C.Sig n 0 η)⁻¹ (C.dSig n η b),
    Matrix.trace_mul_comm]

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The noisy covariance depends on the local coordinate only through the actual parameter**: at the paper's
local parameter `v` on the scale `Δ'` (`noisyLinG`) and at the rescaled `(Δ'/Δ) ⊙ v` on the scale `Δ` the covariances
agree. -/
lemma noisyCov_Sig_linG_rescale_52q (Δ Δ' : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ' : ∀ n a, 0 < Δ' n a) (n : ℕ) (v : Fin (q + 1) → ℝ) (η : P2Vec r) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n
        (noisyLinG Δ σ0sq n (dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) v)) η)
      ((P.noisyCov K x Δ' hΔ' σ0sq hσ).covData.Sig n (noisyLinG Δ' σ0sq n v) η) := by
  have hj : ∀ i : Fin q, Δ n (Fin.castSucc i) * (Δ n (Fin.castSucc i) / Δ' n (Fin.castSucc i))⁻¹ =
      Δ' n (Fin.castSucc i) := fun i => by
    have h1 := (hΔ n (Fin.castSucc i)).ne'
    have h2 := (hΔ' n (Fin.castSucc i)).ne'
    field_simp
  have he : Δ n (Fin.last q) * (Δ n (Fin.last q) / Δ' n (Fin.last q))⁻¹ = Δ' n (Fin.last q) := by
    have h1 := (hΔ n (Fin.last q)).ne'
    have h2 := (hΔ' n (Fin.last q)).ne'
    field_simp
  have hp : p3Loc P.θ0 (jetΔ Δ n) (fun i => noisyLinG Δ σ0sq n (dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) v)
      (Fin.castSucc i)) = p3Loc P.θ0 (jetΔ Δ' n) (fun i => noisyLinG Δ' σ0sq n v (Fin.castSucc i)) := by
    unfold p3Loc
    congr 1
    funext i
    simp only [jetΔ, noisyLinG_castSucc, dscale_52q]
    rw [← mul_assoc, hj i]
  have hn : Δ n (Fin.last q) * noisyLinG Δ σ0sq n (dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) v) (Fin.last q) =
      Δ' n (Fin.last q) * noisyLinG Δ' σ0sq n v (Fin.last q) := by
    have h1 := (hΔ n (Fin.last q)).ne'
    have h2 := (hΔ' n (Fin.last q)).ne'
    rw [noisyLinG_last, noisyLinG_last]
    simp only [dscale_52q]
    rw [← mul_assoc, he]
    field_simp
  show (P.noisyCov K x Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 _) η = (P.noisyCov K x Δ' hΔ' σ0sq hσ).Sig n
    (WithLp.toLp 2 _) η
  simp only [P2CovData.Sig, noisyCov, PiLp.toLp_apply]
  rw [hp, hn]
  rfl

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- The paper's parameter set on the `h*`-model's scale, pulled back to the working scale, is the paper's parameter
set on the working scale: `{v | (Δ⋆/Δ)⁻¹ ⊙ v ∈ Δ⋆⁻¹(Θ × S − (ϑ₀,σ₀²))} = Δ⁻¹(Θ × S − (ϑ₀,σ₀²))` (any normings). -/
lemma noisyLinSet_rescale_52q (Δ Δ' : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (hΔ' : ∀ n a, 0 < Δ' n a)
    (Θ : Set (Fin q → ℝ)) (Sσ : Set ℝ) (n : ℕ) :
    {v | dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) v ∈ (PA).noisyLinSet Δ σ0sq Θ Sσ n} =
      P.noisyLinSet Δ' σ0sq Θ Sσ n := by
  have hk : ∀ a, Δ n a * (Δ n a / Δ' n a)⁻¹ = Δ' n a := fun a => by
    have h1 := (hΔ n a).ne'
    have h2 := (hΔ' n a).ne'
    field_simp
  ext v
  simp only [mem_ofPred_eq, noisyLinSet]
  have e1 : p3Loc (PA).θ0 (jetΔ Δ n) (jetRest q (dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) v)) =
      p3Loc P.θ0 (jetΔ Δ' n) (jetRest q v) := by
    rw [show (PA).θ0 = P.θ0 from rfl]
    unfold p3Loc
    congr 1
    funext i
    simp only [jetΔ, jetRest_apply, dscale_52q]
    rw [← mul_assoc, hk]
  have e2 : σ0sq + Δ n (Fin.last q) * dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) v (Fin.last q) =
      σ0sq + Δ' n (Fin.last q) * v (Fin.last q) := by
    simp only [dscale_52q]; rw [← mul_assoc, hk]
  rw [e1, e2]

/-- **The working log-likelihood ratio is the augmented one on the slice, up to a term free of the parameters**:
`Lw(v, η) = L⋆((Δ⋆/Δ)⁻¹ ⊙ v, ι(η,0)) + cₙ`, `cₙ = log φ_{Σ(ι(η₀,1))} − log φ_{Σ(η₀)}` (the two reference points). -/
lemma working_logLik_eq_52q (n : ℕ) (v : Fin (q + 1) → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin (K n))) :
    (Cw).covData.toExper.L n (noisyLinG (Δw) σ0sq n v) η ω =
      (CA).covData.toExper.L n (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v))
        (A.ι (η, 0)) ω +
      (Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω)) := by
  have hS : @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) (A.ι (η, 0)))
      ((Cw).covData.Sig n (noisyLinG (Δw) σ0sq n v) η) :=
    @Eq.trans (Matrix (Fin (K n)) (Fin (K n)) ℝ) _
      ((P.noisyCov K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n
        (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) η) _
      (P.augN_noisyCov_Sig_slice A hs K x _ _ σ0sq hσ n _ η)
      (P.noisyCov_Sig_linG_rescale_52q K x σ0sq hσ _ _ _ _ n v η)
  show Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n (noisyLinG (Δw) σ0sq n v) η) ω /
      GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω) =
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n
      (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) (A.ι (η, 0))) ω /
      GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) +
    (Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) -
      Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω))
  have p1 := GaussianLean.Density.mvGaussianPDFReal_pos ((Cw).covData.Sig_pd n (noisyLinG (Δw) σ0sq n v) η) ω
  have p2 := GaussianLean.Density.mvGaussianPDFReal_pos ((Cw).covData.Sig_pd n 0 P.η0) ω
  have p3 := GaussianLean.Density.mvGaussianPDFReal_pos ((CA).covData.Sig_pd n 0 (PA).η0) ω
  have p4 := GaussianLean.Density.mvGaussianPDFReal_pos ((CA).covData.Sig_pd n
    (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) (A.ι (η, 0))) ω
  have hpdf : Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n
      (noisyLinG (ΔA) σ0sq n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v)) (A.ι (η, 0))) ω) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n (noisyLinG (Δw) σ0sq n v) η) ω) :=
    congrArg (fun S : Matrix (Fin (K n)) (Fin (K n)) ℝ => Real.log (GaussianLean.Density.mvGaussianPDFReal S ω)) hS
  have l1 := Real.log_div p1.ne' p2.ne'
  have l2 := Real.log_div p4.ne' p3.ne'
  linarith

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), posterior of the WORKING family, measurement error** (from `ass:infoeps` of the working family,
`hjet`, and of the `h*`-model, `hjetA`, at the truth): under the conditions of `thm:bvm` (`Θ` compact, `S` compact in
`(0,∞)`, `JointC2`, `H` compact convex with `η₀ ∈ H ⊆ H'`) and `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` in the
paper's direction (`hkl`): for every `H₁ ⊆ H` carrying the nuisance prior of the working family (`H₁ = H`, or `{η*}`)
and every admissible prior density of the working local parameter `v = Δₙ⁻¹(ϑ^ε − ϑ^ε₀)` on
`Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²))`, the posterior of the working experiment (working likelihood `Xw.L`) is, under `P⋆`,
`N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` up to `o_P(1)` in total variation, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)`; `Δₙ`, `Γₙ`, `Zₙ` the working
family's natural norming, information and score at `(ϑ₀,η₀)`. -/
theorem semipar_noisy_post_working_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ⊆ H,
      BvMLik' (Pb X (PA).η0)
        (fun n v η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n (noisyLinG (Δw) σ0sq n v) η ω)
        (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.Z n P.η0 ω) (fun n => Xw.Γ n P.η0)
        (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ := by
  intro X Xw H₁ hH₁
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  -- the augmented statement (52l), nuisance prior on `ι(H₁ × {0})`
  have hsub : A.ι '' (H₁ ×ˢ {(0 : ℝ)}) ⊆ semiparHA A H :=
    (image_mono (prod_mono hH₁ subset_rfl)).trans (slice_sub_semiparHA_52l A H)
  have hA := P.semipar_noisy_post_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA hJ hHc hHv hη₀ hH hΘc hΘ hΘU
    hSc hSpos hS0 hkl _ hsub
  obtain ⟨hHAc, -, -, hHA⟩ := P.semiparHA_props A hs hHc hHv hη₀ hH
  have hΘe : Θ ⊆ (PA).U := by
    obtain ⟨ε, hε, hm⟩ := hΘU
    exact fun θ hθ => hm θ hθ θ (by simpa using hε)
  have hprop : ∀ p πH, BvMPrior ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) (A.ι '' (H₁ ×ˢ {(0 : ℝ)})) p πH →
      ∀ n ω, Integrable fun u => margPost (fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω) p πH n u ω := by
    intro p πH hp n ω
    obtain ⟨Kc, hKc, hsubK, hc⟩ := (PA).noisy_lin_contOn K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ hΘc hΘe hSc
      hSpos hHA n
    have hc' : ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r' =>
        X.L n (noisyLinG (ΔA) σ0sq n z.1) z.2 ω) (Kc ×ˢ semiparHA A H) :=
      (CA).covData.continuousOn_logLik_comp hc ω
    exact (margPost_integrable_of_contOn (L := fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω)
      hHAc hsub hp hKc hsubK ω hc').1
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
  -- rescale and pull back the nuisance prior
  have hR := bvmLik'_rescale_52q (Z' := fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.Z n P.η0 ω)
    (Γ' := fun n => Xw.Γ n P.η0) (fun n a => (ΔA) n a / (Δw) n a) hρpos hρ1 hA hprop (lt_min hc₁ hc₂) h1 h2 hΓ
    hZb hZ
  have hE := bvmLik'_comp_embedding_add_52q (measurableEmbedding_slice_52q A) (H₁' := H₁)
    (H₁ := A.ι '' (H₁ ×ˢ {(0 : ℝ)}))
    (L' := fun n v η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n (noisyLinG (Δw) σ0sq n v) η ω)
    (fun η hη => (⟨(η, 0), ⟨hη, Set.mem_singleton _⟩, rfl⟩ : A.ι (η, 0) ∈ A.ι '' (H₁ ×ˢ {(0 : ℝ)})))
    (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω))
    (fun n v η ω => P.working_logLik_eq_52q K x σ0sq hσ A hs n v η ω) hR
  have eU : (fun n => {v | dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) v ∈
      (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n}) = P.noisyLinSet (Δw) σ0sq Θ Sσ := by
    funext n
    exact P.noisyLinSet_rescale_52q σ0sq A hs (ΔA) (Δw) ((PA).natΔ_pos K x σ0sq) (P.natΔ_pos K x σ0sq) Θ Sσ n
  rw [eU] at hE
  exact hE

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior of the working family, branch (ii)** (measurement error, `thm:part2`(b)
hypotheses, `ass:infoeps` of the working family in the paper's form `InfoEpsJet`; `ass:infoeps` of the `h*`-model at
the truth is derived by (c1), `augN_jetInfoLower_of_c1_52f`): the conclusion of `semipar_noisy_post_working_52q`. -/
theorem semipar_noisy_post_working_ii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ⊆ H,
      BvMLik' (Pb X (PA).η0)
        (fun n v η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n (noisyLinG (Δw) σ0sq n v) η ω)
        (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.Z n P.η0 ω) (fun n => Xw.Γ n P.η0)
        (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet'
  exact P.semipar_noisy_post_working_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet' hjetA hJ hHc hHv hη₀ hH hΘc
    hΘ hΘU hSc hSpos hS0 hkl

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior of the working family, branch (iii)** (measurement error, designs without large
gaps, the first part of `thm:part2`(a)(iii): `ass:nlnondeg` at the truth, `QuasiUnifK2`; `ass:infoeps` of both models
derived): the conclusion of `semipar_noisy_post_working_52q`. -/
theorem semipar_noisy_post_working_iii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ⊆ H,
      BvMLik' (Pb X (PA).η0)
        (fun n v η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n (noisyLinG (Δw) σ0sq n v) η ω)
        (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.Z n P.η0 ω) (fun n => Xw.Γ n P.η0)
        (P.noisyLinSet (Δw) σ0sq Θ Sσ) H₁ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  exact P.semipar_noisy_post_working_52q K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet' hjetA hJ hHc hHv hη₀ hH hΘc
    hΘ hΘU hSc hSpos hS0 hkl

end P1ScoreFamily

end

end MLEJets.Bridge
