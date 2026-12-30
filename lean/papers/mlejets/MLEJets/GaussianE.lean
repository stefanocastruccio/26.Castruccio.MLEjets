import MLEJets.Bridge.ComposeLikThm
import MLEJets.GaussianEAbstract
import MLEJets.Skeleton.Part2
import MLEJets.Skeleton.Part3
import AsymptoticStats.Profile
import MLEJets.RemlFin

/-!
# Part (e) of the likelihood theorem: REML and profile likelihood under an unknown mean

`thm:lk-main`(e) of `source/tool_lik.tex` (proof in `sec:lk-proofe`): with data `Mξ + Y`, every maximizer over
`Uₙ × H₁` of the restricted (REML) log-likelihood, or of the profile one, satisfies `û = Γₙ⁻¹Zₙ + o_P(1)` under every
`ξ`, `Zₙ`, `Γₙ` the score and information of the model with known mean.

## The argument formalized

1. **REML is the likelihood of a Gaussian experiment.** The REML log-likelihood is the log-likelihood of the contrasts
   `w = Aᵀy`, `AᵀM = 0`, whose law under `N(Mξ, Σ)` is `N(0, AᵀΣA)` *for every* `ξ`
   (`AsymptoticStats.map_contrast_multivariateGaussian`; pointwise `Aᵀ(Mξ + y) = Aᵀy`, `contrast_add_mean`). So it is the
   covariance experiment `MeanData.contrastCov` (`Σᴬ = AᵀΣA`, `Σ'ᴬ = AᵀΣ'A`) and the (d1) machinery
   (`d1_of_unifQuadApproxOn`, argmax theorem) applies to it; its hypotheses ((d3), score tightness) are stated for the
   contrast experiment under its own law `N(0, AᵀΣ₀A)` and **transported to every `ξ`** along the contrast map
   (`AsymptoticStats.UnifQuadApproxOn.comp_of_map`, `BddP.comp_of_map`); the score tightness is proved
   (`bddP_score_of_cov`).
2. **Back to the known-mean centering.** `lem:remlfin` gives `Γᴬₙ - Γₙ → 0` and `Zᴬₙ - Zₙ = o_P(1)`; then
   `(Γᴬₙ)⁻¹Zᴬₙ - Γₙ⁻¹Zₙ = o_P(1)` (`AsymptoticStats.convP_inv_mulVec_sub`) and `Γᴬₙ` inherits the coercivity of `Γₙ`
   (`AsymptoticStats.coercive_of_tendsto_sub`).
3. **Profile likelihood.** By the GLS minimum and Harville's identity (`AsymptoticStats.isGreatest_meanLogLik`), the
   profile log-likelihood is the REML one plus `½ log det(MᵀΣ⁻¹M)` up to a constant; relative to the truth,
   `Lpr = LA + Dpr`, `Dpr(u,η) = ½(log det MᵀΣ(u,η)⁻¹M - log det MᵀΣ₀⁻¹M)` (`MeanData.Lpr_eq`, proved). With `Dpr`
   admissible, (d1) for REML with `D = Dpr` concludes.

## Main results

* `expand_of_contrast` (in `MLEJets.GaussianEAbstract`): abstract (any spaces): (d1) for `LA + D` under `P`, plus
  `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)`, gives `û = Γ⁻¹Z + o_P(1)`.
* `ContrastHyp`, `likThmMean_of_contrastHyp`: the skeleton's `LikThmMeanCentred` (field `e`) from named residual
  hypotheses (score hypothesis centred at the noise `X.noise`).
* `MeanData` (covariance data, design `Mₙ`, contrasts `Aₙ`), `MeanData.meanExt` (REML = contrast log-likelihood ratio,
  profile = genuine `sup_ξ` log-likelihood ratio, `Pξ = N(Mξ, Σ₀)`), `MeanData.law_contrast`, `MeanData.Lpr_eq`,
  `likThmMean_gaussian`: `LikThmMeanCentred E R D.meanExt` (score of the noise `y - Mξ`) from the residual hypotheses
  (d3) of the contrast experiment (under its own law), the rate, `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)` under `P₀` only
  (transported to every `ξ` by translation, `convP_centred_of_zero`), and admissibility of `Dpr`.
* `likThmMean_gaussian_of_remlOpCond`: the same for the known-mean experiment `E = D.C.toExper`, with `Γᴬ - Γ → 0`
  and `Zᴬ - Z = o_P(1)` **derived** (`lem:remlfin`, `MLEJets.RemlFin.contrInfo_sub_tendsto`,
  `MLEJets.RemlFin.convP_contrScore_sub`) from the matrix condition `RemlOpCond D.C` (`‖Σ^{-1/2}Σ'ₐΣ^{-1/2}‖_op → 0`).
* `P2_lkMain_e`, `P3_lkMain_e` (in `MLEJets.GaussianEAbstract`; `P3_thm_mle_paper` now derives their inputs
  (d3), `Zᴬ = O_P(1)`, rate for the contrast data, `MLEJets.DeriveP3Reml.p3Reml_inputs`, and calls `expand_euclid`): the fields `P2LkMain.e`, `P3LkMain.e` from named residual hypotheses on the REML
  criterion `M.Lreml` (uniform expansion with a REML score/information, rate, `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge
open AsymptoticStats (quadCrit UnifQuadApproxOn matCLM)

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*}


/-! ### The skeleton field `LikThmMeanCentred.e` from named residual hypotheses -/

section Skeleton

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}


/-- **Named residual hypotheses for `thm:lk-main`(e)** for the known-mean experiment `E` and the unknown-mean data `X`,
with a REML score `ZA` and REML information `ΓA` (the score and information of the contrast experiment) and the
profile correction `Dpr`. All are stated under `AllHyp E R U 𝒰 H H₁` and, where random, under every `Pξ`:

* `prof`: `Lpr = LA + Dpr` (proved for Gaussian data in `MeanData.Lpr_eq`, by Harville's identity);
* `dadm`: `Dpr` is admissible (paper: `|Dpr| ≤ (r₀/2)max(log C₁, log 1/c₁)` by (F1), `|∂_u Dpr| ≤ C r₀ σ(∂R) → 0` by (F2));
* `d3`: (d3) for the REML criterion on `H₁` with `ZA`, `ΓA` (the paper: (d) applies to the contrasts, the hypotheses
  being inherited by `(V_A, Π_A)`); `scoreBdd`: `ZA = O_P(1)`; `rate`: maximizers of `LA + D` are `O_P(1)`;
* `symm`: `ΓA` eventually symmetric; `info`: `ΓA - Γ → 0` (`lem:remlfin` with (F2)); `score`: `ZA - Z = o_P(1)`
  under `Pξ`, with `Z` the known-mean score of the noise `X.noise n ξ ω` (`lem:remlfin`: the difference is a centred
  quadratic form of rank `≤ 2r₀` and norm `→ 0`). -/
structure ContrastHyp (E : Exper Ω q N) (R : Rep q N d) {r₀ : ℕ} (X : MeanExt Ω q N r₀)
    (ZA : ∀ n, Ω n → (Fin q → ℝ)) (ΓA : ℕ → Matrix (Fin q) (Fin q) ℝ) (Dpr : ℕ → (Fin q → ℝ) → N → ℝ) : Prop where
  prof : ∀ n u η ω, X.Lpr n u η ω = X.LA n u η ω + Dpr n u η
  dadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → DAdm Dpr U H
  d3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
    UnifQuadApproxOn (fun n => X.Pξ n ξ) (fun n u η ω => X.LA n u η ω - X.LA n 0 η ω) ZA ΓA H₁
  scoreBdd : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
    AsymptoticStats.BddP (fun n => X.Pξ n ξ) (fun n ω => ‖ZA n ω‖)
  rate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
    ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => X.LA n u η ω + D n u η) (fun n => X.Pξ n ξ) U H₁ S →
      AsymptoticStats.BddP (fun n => X.Pξ n ξ) (fun n ω => ‖(S n ω).1‖)
  symm : ∀ᶠ n in atTop, (ΓA n).IsSymm
  info : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∀ i j, Tendsto (fun n => ΓA n i j - E.Γ n E.η₀ i j) atTop (𝓝 0)
  score : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
    AsymptoticStats.ConvP (fun n => X.Pξ n ξ) (fun n ω => ‖ZA n ω - E.Z n E.η₀ (X.noise n ξ ω)‖)

/-- **`thm:lk-main`(e), the skeleton field `LikThmMeanCentred.e`**, from the residual hypotheses `ContrastHyp`: for `G = LA`
(with `D = 0`) and `G = Lpr = LA + Dpr` (with `D = Dpr`), `expand_of_contrast` applies under every `Pξ`. -/
theorem likThmMean_of_contrastHyp {E : Exper Ω q N} {R : Rep q N d} {r₀ : ℕ} {X : MeanExt Ω q N r₀}
    {ZA : ∀ n, Ω n → (Fin q → ℝ)} {ΓA : ℕ → Matrix (Fin q) (Fin q) ℝ} {Dpr : ℕ → (Fin q → ℝ) → N → ℝ}
    (h : ContrastHyp E R X ZA ΓA Dpr) : LikThmMeanCentred E R X := by
  refine ⟨fun U 𝒰 H H₁ hAll ξ G hG S hS => ?_⟩
  have hP := hAll.1
  have hH₁ : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hU := hP.2.2.1
  have hEig : EigBdd (fun n => E.Γ n E.η₀) := hAll.2.2.2.2.1.1
  have key : ∀ D, DAdm D U H → MaxSel (fun n u η ω => X.LA n u η ω + D n u η) (fun n => X.Pξ n ξ) U H₁ S →
      ConvP (fun n => X.Pξ n ξ)
        (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ (X.noise n ξ ω)‖) := fun D hD hS' =>
    expand_of_contrast (Z := fun n ω => E.Z n E.η₀ (X.noise n ξ ω)) E.η₀ hH₁ hU hD hS' (h.d3 U 𝒰 H H₁ hAll ξ) (h.scoreBdd U 𝒰 H H₁ hAll ξ)
      (h.rate U 𝒰 H H₁ hAll ξ D hD S hS') h.symm hEig (h.info U 𝒰 H H₁ hAll) (h.score U 𝒰 H H₁ hAll ξ)
  rcases hG with rfl | hG
  · exact key _ (dAdm_zero U H) (by simpa using hS)
  · rw [Set.mem_singleton_iff] at hG
    subst hG
    have e : (fun n u η ω => X.Lpr n u η ω) = fun n u η ω => X.LA n u η ω + Dpr n u η :=
      funext fun n => funext fun u => funext fun η => funext fun ω => h.prof n u η ω
    exact key Dpr (h.dadm U 𝒰 H H₁ hAll) (by rw [← e]; exact hS)

end Skeleton

/-! ### Gaussian data with an unknown mean -/

section Gaussian

open GaussianLean.Density

/-- **Gaussian data with an unknown mean** `Mₙξ + Y`, `Y ~ N(0, Σₙ(u,η))` (`C : CovData`): a design `Mₙ`
(`mₙ × r₀`, injective) and contrasts `Aₙ` (`mₙ × kₙ`, injective, `AₙᵀMₙ = 0`, `kₙ + r₀ = mₙ`). -/
structure MeanData (m : ℕ → ℕ) (q : ℕ) (N : Type*) (r₀ : ℕ) where
  C : CovData m q N
  k : ℕ → ℕ
  Mx : ∀ n, Matrix (Fin (m n)) (Fin r₀) ℝ
  A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ
  AM : ∀ n, (A n)ᵀ * Mx n = 0
  A_inj : ∀ n, Function.Injective (A n).mulVec
  M_inj : ∀ n, Function.Injective (Mx n).mulVec
  card : ∀ n, k n + r₀ = m n

namespace MeanData

variable {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀)

lemma card' (n : ℕ) : Fintype.card (Fin (D.k n)) + Fintype.card (Fin r₀) = Fintype.card (Fin (m n)) := by
  simp [D.card n]

/-- **The REML experiment**: the covariance data of the contrasts, `Σᴬₙ(u,η) = AₙᵀΣₙ(u,η)Aₙ`,
`Σ'ᴬ = AₙᵀΣ'Aₙ`. -/
noncomputable def contrastCov : CovData D.k q N where
  Sig n u η := (D.A n)ᵀ * D.C.Sig n u η * D.A n
  dSig n η a := (D.A n)ᵀ * D.C.dSig n η a * D.A n
  η₀ := D.C.η₀
  Sig_pd n u η := AsymptoticStats.posDef_AtSA (D.C.Sig_pd n u η) (D.A_inj n)
  dSig_symm n η a := by simp [transpose_mul, D.C.dSig_symm, Matrix.mul_assoc]

/-- The contrast map `y ↦ Aₙᵀy`. -/
noncomputable def contr (n : ℕ) : EuclideanSpace ℝ (Fin (m n)) →L[ℝ] EuclideanSpace ℝ (Fin (D.k n)) :=
  matCLM (D.A n)ᵀ

/-- The law of the data under mean coefficient `ξ`: `N(Mₙξ, Σₙ(0,η₀))`. -/
noncomputable def Pξ (n : ℕ) (ξ : Fin r₀ → ℝ) : Measure (EuclideanSpace ℝ (Fin (m n))) :=
  multivariateGaussian (WithLp.toLp 2 (D.Mx n *ᵥ ξ)) (D.C.Sig n 0 D.C.η₀)

/-- REML log-likelihood ratio: the contrast log-likelihood ratio `log(φ_{Σᴬ(u,η)}(Aᵀy)/φ_{Σᴬ(0,η₀)}(Aᵀy))`. -/
noncomputable def LA (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : ℝ :=
  D.contrastCov.logLik n u η (D.contr n y)

/-- Profile log-likelihood ratio: `sup_ξ ℓ(u,η,ξ; y) - sup_ξ ℓ(0,η₀,ξ; y)`, `ℓ` the Gaussian log-likelihood with mean
`Mξ` (`AsymptoticStats.meanLogLik`). -/
noncomputable def Lpr (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : ℝ :=
  sSup (Set.range (AsymptoticStats.meanLogLik (D.C.Sig n u η) (D.Mx n) y.ofLp)) -
    sSup (Set.range (AsymptoticStats.meanLogLik (D.C.Sig n 0 D.C.η₀) (D.Mx n) y.ofLp))

/-- The profile correction `Dprₙ(u,η) = ½(log det MᵀΣₙ(u,η)⁻¹M - log det MᵀΣₙ(0,η₀)⁻¹M)`. -/
noncomputable def Dpr (n : ℕ) (u : Fin q → ℝ) (η : N) : ℝ :=
  (1 / 2) * (Real.log ((D.Mx n)ᵀ * (D.C.Sig n u η)⁻¹ * D.Mx n).det -
    Real.log ((D.Mx n)ᵀ * (D.C.Sig n 0 D.C.η₀)⁻¹ * D.Mx n).det)

/-- The mean vector `Mₙξ`. -/
noncomputable def meanVec (n : ℕ) (ξ : Fin r₀ → ℝ) : EuclideanSpace ℝ (Fin (m n)) := WithLp.toLp 2 (D.Mx n *ᵥ ξ)

/-- The unknown-mean data of the skeleton: REML `LA`, profile `Lpr`, laws `Pξ`, noise map `y ↦ y - Mₙξ`. -/
noncomputable def meanExt : MeanExt (fun n => EuclideanSpace ℝ (Fin (m n))) q N r₀ where
  LA := D.LA
  Lpr := D.Lpr
  Pξ := D.Pξ
  noise n ξ y := y - D.meanVec n ξ

/-- The noise map of `meanExt`: `y ↦ y - Mₙξ`. -/
lemma meanExt_noise (n : ℕ) (ξ : Fin r₀ → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.meanExt.noise n ξ y = y - D.meanVec n ξ := rfl

/-- The translation `Y ↦ Mₙξ + Y` (noise to data), a measurable equivalence. -/
noncomputable def shift (n : ℕ) (ξ : Fin r₀ → ℝ) : EuclideanSpace ℝ (Fin (m n)) ≃ᵐ EuclideanSpace ℝ (Fin (m n)) :=
  (Homeomorph.addLeft (D.meanVec n ξ)).toMeasurableEquiv

lemma shift_apply (n : ℕ) (ξ : Fin r₀ → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.shift n ξ y = D.meanVec n ξ + y := rfl

/-- `P₀ = N(0, Σ₀)`. -/
lemma Pξ_zero (n : ℕ) : D.Pξ n 0 = multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀) := by
  simp [Pξ]

/-- **`Pξ` is the image of `P₀` under the translation by `Mξ`.** -/
lemma Pξ_eq_map (n : ℕ) (ξ : Fin r₀ → ℝ) : D.Pξ n ξ = (D.Pξ n 0).map (D.shift n ξ) := by
  rw [Pξ_zero]
  simp only [Pξ, multivariateGaussian]
  rw [Measure.map_map (g := D.shift n ξ) (D.shift n ξ).measurable (Continuous.measurable (by fun_prop))]
  congr 1
  funext x
  simp [shift_apply, meanVec]

/-- **Transport by translation**: convergence in probability under `P₀` of `f(Y)` gives convergence in probability
under `Pξ` of `g(y)` whenever `g(Mξ + Y) = f(Y)`. -/
lemma convP_of_zero {ξ : Fin r₀ → ℝ} {f g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → ℝ}
    (hfg : ∀ n Y, g n (D.shift n ξ Y) = f n Y) (h : AsymptoticStats.ConvP (fun n => D.Pξ n 0) f) :
    AsymptoticStats.ConvP (fun n => D.Pξ n ξ) g := by
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  simp only
  rw [D.Pξ_eq_map n ξ, MeasurableEquiv.map_apply]
  congr 1
  ext Y
  simp only [mem_ofPred_eq, mem_preimage, hfg]

/-- **The law of the contrasts does not depend on `ξ`**: under `N(Mξ, Σ₀)`, `Aᵀy ~ N(0, AᵀΣ₀A)`, the base law of the
REML experiment. -/
theorem law_contrast (n : ℕ) (ξ : Fin r₀ → ℝ) :
    (D.Pξ n ξ).map (D.contr n) = multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀) :=
  AsymptoticStats.map_contrast_multivariateGaussian (D.AM n) ξ (D.C.Sig_pd n 0 D.C.η₀).posSemidef

/-- Pointwise: the REML criterion is invariant under the mean, `LA(Mξ + y) = LA(y)`. -/
theorem LA_add_mean (n : ℕ) (u : Fin q → ℝ) (η : N) (ξ : Fin r₀ → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.LA n u η (WithLp.toLp 2 (D.Mx n *ᵥ ξ) + y) = D.LA n u η y := by
  have : D.contr n (WithLp.toLp 2 (D.Mx n *ᵥ ξ) + y) = D.contr n y := by
    ext i
    simp only [contr, AsymptoticStats.matCLM_ofLp]
    exact congrFun (AsymptoticStats.contrast_add_mean (D.AM n) ξ y.ofLp) i
  simp only [LA, this]

/-- The REML log-likelihood ratio as a difference of `remlLogLik`. -/
lemma LA_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.LA n u η y = AsymptoticStats.remlLogLik (D.C.Sig n u η) (D.A n) y.ofLp -
      AsymptoticStats.remlLogLik (D.C.Sig n 0 D.C.η₀) (D.A n) y.ofLp := by
  have h1 := D.contrastCov.Sig_pd n u η
  have h0 := D.contrastCov.Sig_pd n 0 D.contrastCov.η₀
  simp only [LA, CovData.logLik]
  rw [Real.log_div (mvGaussianPDFReal_pos h1 _).ne' (mvGaussianPDFReal_pos h0 _).ne',
    log_mvGaussianPDFReal h1, log_mvGaussianPDFReal h0]
  simp only [AsymptoticStats.remlLogLik, contr, AsymptoticStats.matCLM_ofLp, contrastCov]
  ring

/-- **Profile = REML + `Dpr`** (Harville's identity and the GLS minimum, `AsymptoticStats.isGreatest_meanLogLik`):
`Lprₙ(u,η) = LAₙ(u,η) + Dprₙ(u,η)` everywhere. -/
theorem Lpr_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.Lpr n u η y = D.LA n u η y + D.Dpr n u η := by
  have g := fun (u : Fin q → ℝ) (η : N) => (AsymptoticStats.isGreatest_meanLogLik (D.C.Sig_pd n u η) (D.AM n)
    (D.A_inj n) (D.M_inj n) (D.card' n) y.ofLp).csSup_eq
  rw [Lpr, g u η, g 0 D.C.η₀, LA_eq, Dpr]
  ring

/-- `tr(SXSY) = tr(SYSX)`. -/
lemma trace_swap {k : ℕ} (S X Y : Matrix (Fin k) (Fin k) ℝ) : (S * X * S * Y).trace = (S * Y * S * X).trace := by
  rw [show S * X * S * Y = (S * X) * (S * Y) by simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `Γᴬ` is symmetric. -/
lemma info_symm (n : ℕ) : (D.contrastCov.info n D.contrastCov.η₀).IsSymm :=
  Matrix.IsSymm.ext fun a b => by simp only [CovData.info, of_apply]; rw [trace_swap]

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`thm:lk-main`(e) for Gaussian data with an unknown mean**: the skeleton's `LikThmMeanCentred E R D.meanExt` (REML
and profile maximizers satisfy `û = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)` under every `ξ`, `Zₙ` the known-mean score of the noise),
where `E` is any experiment on the data space (the
known-mean model; `Zₙ = E.Z`, `Γₙ = E.Γ`), from the named residual hypotheses, all under `AllHyp E R U 𝒰 H H₁`:

* `hd3`: (d3) for the **contrast experiment under its own law** `N(0, AᵀΣ₀A)` (no `ξ`: transported to every `ξ` by
  `law_contrast`);
* `hrate`: maximizers of `LA + D` (`D` admissible) are `O_P(1)` under each `Pξ`;
* `hinfo`: `Γᴬₙ - Γₙ → 0` (`lem:remlfin`, (F2));
* `hscore`: `Zᴬₙ(Aᵀy) - Zₙ(y) = o_P(1)` under `P₀` only (`lem:remlfin`; transported to the noise-centred statement
  under every `Pξ` by translation, `convP_of_zero`, since `Aᵀ(Mξ + Y) = AᵀY`);
* `hdadm`: `Dpr` admissible on `Uₙ × H` ((F1), (F2)).

Proved here: the law of the contrasts (every `ξ`), the transport of (d3) and of the score tightness
(`bddP_score_of_cov`, from `EigBdd Γᴬ`, itself from `EigBdd Γ` and `hinfo`), the symmetry of `Γᴬ`, `Lpr = LA + Dpr`. -/
theorem likThmMean_gaussian (E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d)
    (hd3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁)
    (hrate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
      ∀ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n ξ) U H₁ S →
        AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n ω => ‖(S n ω).1‖))
    (hinfo : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∀ i j, Tendsto (fun n => D.contrastCov.info n D.contrastCov.η₀ i j - E.Γ n E.η₀ i j) atTop (𝓝 0))
    (hscore : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      AsymptoticStats.ConvP (fun n => D.Pξ n 0)
        (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y) - E.Z n E.η₀ y‖))
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → DAdm D.Dpr U H) :
    LikThmMeanCentred E R D.meanExt := by
  have hmeas : ∀ ξ n, AEMeasurable (D.contr n) (D.Pξ n ξ) := fun _ n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : ∀ ξ, (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)) =
      fun n => (D.Pξ n ξ).map (D.contr n) := fun ξ => funext fun n => (D.law_contrast n ξ).symm
  refine likThmMean_of_contrastHyp (ZA := fun n y => D.contrastCov.score n D.contrastCov.η₀ (D.contr n y))
    (ΓA := fun n => D.contrastCov.info n D.contrastCov.η₀) (Dpr := D.Dpr) ⟨D.Lpr_eq, hdadm, ?_, ?_, hrate,
      Eventually.of_forall fun n => D.info_symm n, hinfo, ?_⟩
  · intro U 𝒰 H H₁ hAll ξ
    have h := hd3 U 𝒰 H H₁ hAll
    rw [hlaw ξ] at h
    exact h.comp_of_map (hmeas ξ)
  · intro U 𝒰 H H₁ hAll ξ
    have hEig := eigBdd_of_tendsto_sub hAll.2.2.2.2.1.1 (hinfo U 𝒰 H H₁ hAll)
    obtain ⟨c, K, _, hev⟩ := hEig
    have h := bddP_score_of_cov (X := D.contrastCov.toExper) D.contrastCov.isCovExper_toExper (K := K)
      (hev.mono fun n hn x => (hn x).2)
    have h' : AsymptoticStats.BddP (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n w => ‖D.contrastCov.score n D.contrastCov.η₀ w‖) := h
    rw [hlaw ξ] at h'
    exact h'.comp_of_map (hmeas ξ)
  · intro U 𝒰 H H₁ hAll ξ
    refine D.convP_of_zero (fun n Y => ?_) (hscore U 𝒰 H H₁ hAll)
    have hc : D.contr n (D.shift n ξ Y) = D.contr n Y := by
      ext i
      simp only [shift_apply, meanVec, contr, AsymptoticStats.matCLM_ofLp]
      exact congrFun (AsymptoticStats.contrast_add_mean (D.AM n) ξ Y.ofLp) i
    show ‖_ - E.Z n E.η₀ (D.shift n ξ Y - D.meanVec n ξ)‖ = _
    rw [hc, shift_apply, add_sub_cancel_left]


/-- `Γᴬ` of `contrastCov` is `MLEJets.RemlFin.contrInfo` of the contrasts. -/
lemma contrastCov_info_eq (n : ℕ) :
    D.contrastCov.info n D.contrastCov.η₀ = MLEJets.RemlFin.contrInfo D.C D.A n D.C.η₀ := rfl

/-- **`thm:lk-main`(e) for Gaussian data with an unknown mean, known-mean experiment `D.C.toExper`**:
`likThmMean_gaussian` with the hypotheses `Γᴬₙ - Γₙ → 0` and `Zᴬₙ - Zₙ = o_P(1)` (under `P₀`) **derived** from
`lem:remlfin` (`MLEJets.RemlFin.contrInfo_sub_tendsto`, `MLEJets.RemlFin.convP_contrScore_sub`) under the matrix condition `hop : RemlOpCond D.C` (whitened derivatives
`‖B⁻ᵀΣ'ₐB⁻¹‖_op ≤ εₙ → 0` for a factor `Σₙ(0,η₀) = BᵀB`; contrasts of codimension `r₀`). The other named hypotheses
(`hd3`, `hrate`, `hdadm`) are those of `likThmMean_gaussian`. -/
theorem likThmMean_gaussian_of_remlOpCond (R : Rep q N d)
    (hd3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp D.C.toExper R U 𝒰 H H₁ →
      UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁)
    (hrate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp D.C.toExper R U 𝒰 H H₁ →
      ∀ ξ : Fin r₀ → ℝ, ∀ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n ξ) U H₁ S →
        AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n ω => ‖(S n ω).1‖))
    (hop : MLEJets.RemlFin.RemlOpCond D.C)
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp D.C.toExper R U 𝒰 H H₁ → DAdm D.Dpr U H) :
    LikThmMeanCentred D.C.toExper R D.meanExt :=
  D.likThmMean_gaussian D.C.toExper R hd3 hrate
    (fun _ _ _ _ _ i j => MLEJets.RemlFin.contrInfo_sub_tendsto D.C D.A_inj D.card hop i j)
    (fun _ _ _ _ _ => by
      rw [funext D.Pξ_zero]
      exact MLEJets.RemlFin.convP_contrScore_sub D.C D.A_inj D.card hop) hdadm

end MeanData

end Gaussian


end MLEJets.MeanE
