import MLEJets.Bridge.SemiparNoisyPostWorking_52q
import MLEJets.Bridge.SemiparNoisyLaw_52q
import MLEJets.Bridge.NoisyRemlSPaper_52b

/-!
# `thm:semipar`(c), measurement error: the maximum likelihood estimator of the WORKING experiment

`thm:semipar`(c): "the maximum likelihood estimator of the working family, with the nuisance fixed at any `η* ∈ H` or
maximised over `H` ... behave[s] as if the working family were correct"; proof: "the maximiser of the augmented
likelihood over `Θ × H₁` with `H₁ = {(η*,0)}` or `H₁ = H × {0}`". The 52f/52l/52q ML clauses are stated for maximisers
of the augmented likelihood (local parameter on the `h*`-model's scale `Δ⋆`). Here the maximiser is that of the
WORKING experiment `Xw` (its likelihood, its local parameter on its own scale `Δₙ`, `σ_ε² ∈ S`, nuisance `η* ∈ H` fixed
or maximised over `H`), and the conclusion is in the working family's terms:
`Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability (`Γₙ`, `Zₙ` the working family's at `(ϑ₀,η₀)`), and
`Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` under `P⋆` along every subsequence on which the working `Γₙ → Γ`.

Route: a maximiser of the working likelihood, rescaled by `(Δ⋆/Δ)⁻¹` and with nuisance `ι(η,0)`, maximises the
augmented likelihood (`maxSel_working_to_aug_52q`: the two log-likelihood ratios differ by a term free of the
parameters, `working_logLik_eq_ml_52q`, and the parameter sets correspond, `noisyLocSetS_rescale_52q`); then
`semipar_noisy_expand_centred_{ii,iii}_52q` and `semipar_noisy_law_working_{ii,iii}_52q`.

(The noise coordinate of the local parameter is the logarithmic one of `noisyLocSetS`,
`σ_ε² = σ₀² exp(Δₙ,ε uₑ/σ₀²)`, as in all ML clauses.)

* `noisyCov_Sig_rescale_52q`, `noisyLocSetS_rescale_52q`, `working_logLik_eq_ml_52q`, `maxSel_working_to_aug_52q`,
  `semipar_noisy_ml_working_52q`;
* **`semipar_noisy_ml_working_ii_52q`**, **`semipar_noisy_ml_working_iii_52q`**.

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

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The noisy covariance at the local coordinate `u` on the scale `Δ'` equals that at `(Δ'/Δ) ⊙ u` on the scale `Δ`
(same actual parameter). -/
lemma noisyCov_Sig_rescale_52q (Δ Δ' : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ' : ∀ n a, 0 < Δ' n a) (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n (dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) u) η)
      ((P.noisyCov K x Δ' hΔ' σ0sq hσ).covData.Sig n u η) := by
  have hk : ∀ a, Δ n a * (Δ n a / Δ' n a)⁻¹ = Δ' n a := fun a => by
    have h1 := (hΔ n a).ne'
    have h2 := (hΔ' n a).ne'
    field_simp
  have hp : p3Loc P.θ0 (jetΔ Δ n) (fun i => dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) u (Fin.castSucc i)) =
      p3Loc P.θ0 (jetΔ Δ' n) (fun i => u (Fin.castSucc i)) := by
    unfold p3Loc
    congr 1
    funext i
    simp only [jetΔ, dscale_52q]
    rw [← mul_assoc, hk]
  have hn : Δ n (Fin.last q) * dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) u (Fin.last q) =
      Δ' n (Fin.last q) * u (Fin.last q) := by
    simp only [dscale_52q]; rw [← mul_assoc, hk]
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

/-- The ML parameter sets (logarithmic noise coordinate) on the two scales correspond. -/
lemma noisyLocSetS_rescale_52q (Δ Δ' : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (hΔ' : ∀ n a, 0 < Δ' n a)
    (Θ : Set (Fin q → ℝ)) (Sσ : Set ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) :
    dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) u ∈ (PA).noisyLocSetS Δ σ0sq Θ Sσ n ↔
      u ∈ P.noisyLocSetS Δ' σ0sq Θ Sσ n := by
  have hk : ∀ a, Δ n a * (Δ n a / Δ' n a)⁻¹ = Δ' n a := fun a => by
    have h1 := (hΔ n a).ne'
    have h2 := (hΔ' n a).ne'
    field_simp
  simp only [noisyLocSetS, mem_ofPred_eq]
  have e1 : p3Loc (PA).θ0 (jetΔ Δ n) (jetRest q (dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) u)) =
      p3Loc P.θ0 (jetΔ Δ' n) (jetRest q u) := by
    rw [show (PA).θ0 = P.θ0 from rfl]
    unfold p3Loc
    congr 1
    funext i
    simp only [jetΔ, jetRest_apply, dscale_52q]
    rw [← mul_assoc, hk]
  have e2 : Δ n (Fin.last q) * dscale_52q (fun a => (Δ n a / Δ' n a)⁻¹) u (Fin.last q) =
      Δ' n (Fin.last q) * u (Fin.last q) := by
    simp only [dscale_52q]; rw [← mul_assoc, hk]
  rw [e1, e2]

/-- **The working log-likelihood ratio (ML coordinates) is the augmented one on the slice, up to a term free of the
parameters.** -/
lemma working_logLik_eq_ml_52q (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin (K n))) :
    (Cw).covData.toExper.L n u η ω =
      (CA).covData.toExper.L n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0)) ω +
      (Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω)) := by
  have hS : @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((CA).covData.Sig n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0)))
      ((Cw).covData.Sig n u η) :=
    @Eq.trans (Matrix (Fin (K n)) (Fin (K n)) ℝ) _
      ((P.noisyCov K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n
        (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) η) _
      (P.augN_noisyCov_Sig_slice A hs K x _ _ σ0sq hσ n _ η)
      (P.noisyCov_Sig_rescale_52q K x σ0sq hσ _ _ _ _ n u η)
  have p1 := GaussianLean.Density.mvGaussianPDFReal_pos ((Cw).covData.Sig_pd n u η) ω
  have p2 := GaussianLean.Density.mvGaussianPDFReal_pos ((Cw).covData.Sig_pd n 0 P.η0) ω
  have p3 := GaussianLean.Density.mvGaussianPDFReal_pos ((CA).covData.Sig_pd n 0 (PA).η0) ω
  have p4 := GaussianLean.Density.mvGaussianPDFReal_pos ((CA).covData.Sig_pd n
    (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0))) ω
  have hpdf : Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n
      (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0))) ω) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n u η) ω) :=
    congrArg (fun S : Matrix (Fin (K n)) (Fin (K n)) ℝ => Real.log (GaussianLean.Density.mvGaussianPDFReal S ω)) hS
  have l1 := Real.log_div p1.ne' p2.ne'
  have l2 := Real.log_div p4.ne' p3.ne'
  show Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n u η) ω /
      GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω) =
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n
      (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0))) ω /
      GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) +
    (Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) -
      Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω))
  linarith

/-- **A maximiser of the working likelihood is (rescaled) a maximiser of the augmented likelihood** over the slice:
if `Sw` maximises `Xw.L` over `Δ⁻¹(Θ × S − ·) × H₁` (outer probability → 1 under `P⋆`), then
`((Δ⋆/Δ)⁻¹ ⊙ Sw.1, ι(Sw.2, 0))` maximises `X.L` over `Δ⋆⁻¹(Θ × S − ·) × ι(H₁ × {0})`. -/
lemma maxSel_working_to_aug_52q (Θ : Set (Fin q → ℝ)) (Sσ : Set ℝ) (H₁ : Set (P2Vec r))
    (Sw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r)
    (hS : MaxSel (fun n u η (ω : EuclideanSpace ℝ (Fin (K n))) => (Cw).covData.toExper.L n u η ω)
      (Pb (CA).covData.toExper (PA).η0) (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ Sw) :
    MaxSel (CA).covData.toExper.L (Pb (CA).covData.toExper (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ)
      (A.ι '' (H₁ ×ˢ {(0 : ℝ)}))
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Sw n ω).1, A.ι ((Sw n ω).2, 0))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  intro hmax
  apply hω
  obtain ⟨hu, hη, hle⟩ := hmax
  have hρ0 : ∀ a, (ΔA) n a / (Δw) n a ≠ 0 := fun a =>
    (div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)).ne'
  refine ⟨(P.noisyLocSetS_rescale_52q σ0sq A hs (ΔA) (Δw) ((PA).natΔ_pos K x σ0sq) (P.natΔ_pos K x σ0sq) Θ Sσ n
    _).2 hu, ⟨((Sw n ω).2, 0), ⟨hη, Set.mem_singleton _⟩, rfl⟩, ?_⟩
  rintro u hu' _ ⟨⟨η', t⟩, ⟨hη', ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst ht0
  have hu'' : dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (dscale_52q (fun a => (ΔA) n a / (Δw) n a) u) ∈
      (PA).noisyLocSetS (ΔA) σ0sq Θ Sσ n := by
    rw [dscale_inv_dscale_52q _ hρ0]; exact hu'
  have hw := hle _ ((P.noisyLocSetS_rescale_52q σ0sq A hs (ΔA) (Δw) ((PA).natΔ_pos K x σ0sq)
    (P.natΔ_pos K x σ0sq) Θ Sσ n _).1 hu'') η' hη'
  have e1 := P.working_logLik_eq_ml_52q K x σ0sq hσ A hs n (dscale_52q (fun a => (ΔA) n a / (Δw) n a) u) η' ω
  have e2 := P.working_logLik_eq_ml_52q K x σ0sq hσ A hs n (Sw n ω).1 (Sw n ω).2 ω
  rw [dscale_inv_dscale_52q _ hρ0] at e1
  simp only at hw ⊢
  linarith

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii): the maximum likelihood estimator of the WORKING experiment** (nuisance fixed at
`η* ∈ H` or maximised over `H`, `σ_ε² ∈ S`, local parameter on the working scale `Δₙ`): `Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⁻¹Zₙ → 0`
in `P⋆`-probability, and `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` under `P⋆` along every subsequence with the working `Γₙ → Γ`
(measurable `ϑ̂`); `Γₙ`, `Zₙ` the working family's at `(ϑ₀,η₀)`. Hypotheses of `semipar_noisy_ii_klfwd_52l`. -/
theorem semipar_noisy_ml_working_ii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set (P2Vec r))),
      ∀ Sw : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
      MaxSel (fun n u η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n u η ω) (Pb X (PA).η0)
        (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ Sw →
      ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖(Sw n ω).1 - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) ∧
      ((∀ n, Measurable fun ω => (Sw n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Xw.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((Sw (φ k) ω).1))
            atTop id (fun k => Pb (CA).covData.toExper (PA).η0 (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X Xw H₁ hH₁ Sw hSw
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hρ0 : ∀ n a, (ΔA) n a / (Δw) n a ≠ 0 := fun n a =>
    (div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)).ne'
  have hSA := P.maxSel_working_to_aug_52q K x σ0sq hσ A hs Θ Sσ H₁ Sw hSw
  have hmem : A.ι '' (H₁ ×ˢ {(0 : ℝ)}) ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))) := by
    rcases hH₁ with h | h
    · left; rw [h, Set.singleton_prod_singleton, Set.image_singleton]
    · right; rw [Set.mem_singleton_iff.1 h]; exact Set.mem_singleton _
  have key : ∀ n (ω : EuclideanSpace ℝ (Fin ((CA).K n))),
      (fun a => (ΔA) n a / (Δw) n a * dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Sw n ω).1 a) =
        (Sw n ω).1 := fun n ω => dscale_dscale_inv_52q _ (hρ0 n) _
  have hexp := P.semipar_noisy_expand_centred_ii_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hJ hHc hHv hη₀
    hH hηs hΘ hΘU hSc hSpos hS0 hkl _ hmem _ hSA
  refine ⟨convP_congr_ev (Eventually.of_forall fun n => funext fun ω => ?_) hexp, fun hm φ Γ hφ hΓ => ?_⟩
  · exact congrArg (fun v => ‖v - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) (key n ω)
  · have hl := P.semipar_noisy_law_working_ii_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hJ hHc hHv hη₀ hH hηs
      hΘ hΘU hSc hSpos hS0 hkl _ hmem _ hSA
      (fun n => (continuous_dscale_52q _).measurable.comp (hm n)) φ Γ hφ hΓ
    dsimp only at hl
    have e : (fun k (ω : EuclideanSpace ℝ (Fin ((CA).K (φ k)))) => WithLp.toLp 2 (fun a => (ΔA) (φ k) a / (Δw) (φ k) a *
        dscale_52q (fun a => ((ΔA) (φ k) a / (Δw) (φ k) a)⁻¹) (Sw (φ k) ω).1 a)) =
        fun k ω => WithLp.toLp 2 ((Sw (φ k) ω).1) := by
      funext k ω; exact congrArg (WithLp.toLp 2) (key (φ k) ω)
    rw [e] at hl
    exact hl

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii): the maximum likelihood estimator of the WORKING experiment** (designs without
large gaps, `ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_ml_working_ii_52q`. -/
theorem semipar_noisy_ml_working_iii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set (P2Vec r))),
      ∀ Sw : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
      MaxSel (fun n u η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n u η ω) (Pb X (PA).η0)
        (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ Sw →
      ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖(Sw n ω).1 - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) ∧
      ((∀ n, Measurable fun ω => (Sw n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Xw.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((Sw (φ k) ω).1))
            atTop id (fun k => Pb (CA).covData.toExper (PA).η0 (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X Xw H₁ hH₁ Sw hSw
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hρ0 : ∀ n a, (ΔA) n a / (Δw) n a ≠ 0 := fun n a =>
    (div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)).ne'
  have hSA := P.maxSel_working_to_aug_52q K x σ0sq hσ A hs Θ Sσ H₁ Sw hSw
  have hmem : A.ι '' (H₁ ×ˢ {(0 : ℝ)}) ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))) := by
    rcases hH₁ with h | h
    · left; rw [h, Set.singleton_prod_singleton, Set.image_singleton]
    · right; rw [Set.mem_singleton_iff.1 h]; exact Set.mem_singleton _
  have key : ∀ n (ω : EuclideanSpace ℝ (Fin ((CA).K n))),
      (fun a => (ΔA) n a / (Δw) n a * dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Sw n ω).1 a) =
        (Sw n ω).1 := fun n ω => dscale_dscale_inv_52q _ (hρ0 n) _
  have hexp := P.semipar_noisy_expand_centred_iii_52q K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hJ hHc hHv hη₀
    hH hηs hΘ hΘU hSc hSpos hS0 hkl _ hmem _ hSA
  refine ⟨convP_congr_ev (Eventually.of_forall fun n => funext fun ω => ?_) hexp, fun hm φ Γ hφ hΓ => ?_⟩
  · exact congrArg (fun v => ‖v - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) (key n ω)
  · have hl := P.semipar_noisy_law_working_iii_52q K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hJ hHc hHv hη₀ hH hηs
      hΘ hΘU hSc hSpos hS0 hkl _ hmem _ hSA
      (fun n => (continuous_dscale_52q _).measurable.comp (hm n)) φ Γ hφ hΓ
    dsimp only at hl
    have e : (fun k (ω : EuclideanSpace ℝ (Fin ((CA).K (φ k)))) => WithLp.toLp 2 (fun a => (ΔA) (φ k) a / (Δw) (φ k) a *
        dscale_52q (fun a => ((ΔA) (φ k) a / (Δw) (φ k) a)⁻¹) (Sw (φ k) ω).1 a)) =
        fun k ω => WithLp.toLp 2 ((Sw (φ k) ω).1) := by
      funext k ω; exact congrArg (WithLp.toLp 2) (key (φ k) ω)
    rw [e] at hl
    exact hl

end P1ScoreFamily

end

end MLEJets.Bridge
