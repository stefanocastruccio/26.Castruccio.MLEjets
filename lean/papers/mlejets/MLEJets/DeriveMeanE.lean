import MLEJets.GaussianE
import MLEJets.DeriveP3RemlKL
import MLEJets.DeriveP23Tail
import MLEJets.Bridge.ConditionsInputs

/-!
# `thm:lk-main`(e) for Gaussian data with an unknown mean: the centring of the score, and the inputs derived

## What the paper claims under `Pξ`

`thm:lk-main`(e) (`source/tool_lik.tex`): with data `y = Mξ + Y`, `Y ~ N(0,Σ₀)`, every REML / profile maximizer
satisfies `û = Γₙ⁻¹Zₙ + o_P(1)` under every `ξ`, **where `Zₙ` is the score of the model with the mean known (not a
statistic, but with the same law for every `ξ`)**: `Zₙ = Zₙ(Y) = Zₙ(y - Mξ)`, the known-mean score of the *noise*.
The proof (`sec:lk-proofe`) works with `Zᴬ(Aᵀy) = Zᴬ(AᵀY)` and `Zᴬ - Z = o_P(1)`, both functions of `Y`; "the law of
`Aᵀ(data)` does not depend on `ξ`".

## The former mismatch in the skeleton (fixed)

The former skeleton hypothesis `LikThmMean E R X` (now removed) concluded `‖ûₙ - Γₙ⁻¹ E.Z n E.η₀ ω‖ → 0` under
`X.Pξ n ξ`, with `ω` the sample. For `MeanData.meanExt` the sample is the data `y` (law `N(Mξ,Σ₀)`), so that centring
was `Zₙ(y) = Zₙ(Y + Mξ)`, not the paper's `Zₙ(Y)`. For `ξ ≠ 0` these differ by (`score_add_sub`)
`Zₙ(Y + m)ₐ - Zₙ(Y)ₐ = mᵀKₐY + ½ mᵀKₐm`, `Kₐ = Σ⁻¹Σ'ₐΣ⁻¹`, `m = Mξ`,
which need not vanish: e.g. i.i.d. `N(μ, σ²)`, `σ² = 1 + Δu`, `Δ = √(2/n)`, `M = 𝟙`: `Kₐ = Δ I` and
`½ mᵀKm = √(n/2) μ² → ∞`. So that statement was false for `ξ ≠ 0`. The skeleton now carries the noise map
`MeanExt.noise` (`y ↦ y - Mξ` for `meanExt`, `MeanData.meanExt_noise`) and states (e) as `LikThmMeanCentred`, centred
at `Zₙ(noise n ξ y)`, as in the paper.

## The proof of the corrected statement

* `likThmMeanCentred_of_zero`: `LikThmMeanCentred X R D.meanExt` follows from the statement at `ξ = 0` alone
  (`LikThmMeanCentred X R D.meanExt0`, laws `P₀`, noise map `id`), by translation: `LA`, `Lpr` are invariant under
  `y ↦ Mξ + y` (`LA_add_mean`, `Lpr_add_mean`), and `Pξ` is the image of `P₀` under this measurable equivalence
  (`Pξ_eq_map`, `convP_of_zero`).
* At `ξ = 0`, `Zᴬ - Z = o_P(1)` and `Γᴬ - Γ → 0` are `lem:remlfin` (`RemlFin.convP_contrScore_sub`,
  `RemlFin.contrInfo_sub_tendsto`) under `RemlOpCond`, itself from (F2) (`remlOpCond_of_paperHyp0`).
* (d3) for the contrast experiment (`hd3_of_paperHyps`): the contrast data are represented by the compressed
  representation (`paperHyp0_contr`), whose finite hypotheses follow from those of `F` (`SpecOn.contr`, `HF3.contr`;
  (F4), (F5), (E), (N), `C²` unchanged), so `lkSupMatWithin_fin` applies.
* The rate (`hrate_of_paperHyps`), under every `Pξ` directly on the data space: `bddP_of_maxSel_far` with
  feasibility at `η₁ ∈ H₁` (contiguity of the contrast laws, the image of (c3) for the full laws,
  `Contig.map`), the Kullback–Leibler lower bound for the contrasts (`klM_contr_lower`: (K) of the full data
  (`lkKLMat_of_paperHyps`) and `klPart_compress_ge`, then `klM_lower_of_fin`), and the far-region chaos bound
  (`lkTailHS_fin`, `farChaos_of_tailHSBody`), transported along `y ↦ Aᵀy` (law `N(0,AᵀΣ₀A)` for every `ξ`).
* `likThmMean_paper`: `LikThmMeanCentred X R D.meanExt` from the structural links `IsCovExper X D.C`, `PaperHyp0`,
  `RepMatches`, `AllMatches` and the one remaining hypothesis `hdadm` (`Dpr` admissible on `Uₙ × H`, a deterministic
  matrix statement: `|Dpr| ≤ (r₀/2)max(log C₁, log 1/c₁)` by (F1), `|∂ᵤDpr| ≤ C r₀ σ(∂R) → 0` by (F2)).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ### Contiguity is preserved by measurable maps -/

section ContigMap

variable {Ω β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]

/-- `Q ◁ P` gives `f_*Q ◁ f_*P` for measurable `fₙ` (all sets: measurable hulls). -/
lemma Contig.map {P Q : ∀ n, Measure (Ω n)} (h : Contig P Q) {f : ∀ n, Ω n → β n} (hf : ∀ n, Measurable (f n)) :
    Contig (fun n => (P n).map (f n)) (fun n => (Q n).map (f n)) := by
  intro A hA
  set B : ∀ n, Set (β n) := fun n => toMeasurable ((P n).map (f n)) (A n) with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => measurableSet_toMeasurable _ _
  have h1 : Tendsto (fun n => P n (f n ⁻¹' B n)) atTop (𝓝 0) := by
    refine hA.congr fun n => ?_
    rw [← Measure.map_apply (hf n) (hBm n), hB, measure_toMeasurable]
  have h2 := h (fun n => f n ⁻¹' B n) h1
  have h3 : Tendsto (fun n => (Q n).map (f n) (B n)) atTop (𝓝 0) :=
    h2.congr fun n => (Measure.map_apply (hf n) (hBm n)).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => measure_mono (subset_toMeasurable ((P n).map (f n)) (A n))

end ContigMap

namespace MeanData

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {r₀ : ℕ} (D : MeanData m q N r₀)

/-! ### The mean, the translation, and the invariance of the criteria -/

/-- The profile criterion is invariant under the mean too (`Lpr = LA + Dpr`). -/
lemma Lpr_add_mean (n : ℕ) (u : Fin q → ℝ) (η : N) (ξ : Fin r₀ → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.Lpr n u η (WithLp.toLp 2 (D.Mx n *ᵥ ξ) + y) = D.Lpr n u η y := by
  rw [Lpr_eq, Lpr_eq, LA_add_mean]

/-- Both criteria are invariant under the translation. -/
lemma crit_shift {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    (hG : G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)))
    (n : ℕ) (u : Fin q → ℝ) (η : N) (ξ : Fin r₀ → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    G n u η (D.shift n ξ y) = G n u η y := by
  rcases hG with rfl | hG
  · exact D.LA_add_mean n u η ξ y
  · rw [Set.mem_singleton_iff] at hG
    subst hG
    exact D.Lpr_add_mean n u η ξ y

/-- **The score shift** (why the centring matters): `Zₙ(Y + m)ₐ - Zₙ(Y)ₐ = mᵀKₐY + ½ mᵀKₐm`,
`Kₐ = Σ⁻¹Σ'ₐΣ⁻¹` (`Σ = Σₙ(0,η)`): a Gaussian linear term plus a deterministic term, which need not vanish. -/
lemma score_add_sub (n : ℕ) (η : N) (y v : EuclideanSpace ℝ (Fin (m n))) (a : Fin q) :
    D.C.score n η (v + y) a - D.C.score n η y a =
      v.ofLp ⬝ᵥ ((D.C.Sig n 0 η)⁻¹ * D.C.dSig n η a * (D.C.Sig n 0 η)⁻¹) *ᵥ y.ofLp +
        (1 / 2) * quadForm ((D.C.Sig n 0 η)⁻¹ * D.C.dSig n η a * (D.C.Sig n 0 η)⁻¹) v := by
  set K := (D.C.Sig n 0 η)⁻¹ * D.C.dSig n η a * (D.C.Sig n 0 η)⁻¹ with hK
  have hSt : (D.C.Sig n 0 η)ᵀ = D.C.Sig n 0 η := D.C.Sig_symm n 0 η
  have hKt : Kᵀ = K := by
    rw [hK, transpose_mul, transpose_mul, transpose_nonsing_inv, hSt, D.C.dSig_symm, Matrix.mul_assoc]
  have hsym : y.ofLp ⬝ᵥ K *ᵥ v.ofLp = v.ofLp ⬝ᵥ K *ᵥ y.ofLp := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hKt, dotProduct_comm]
  simp only [CovData.score, ← hK, quadForm, WithLp.ofLp_add, mulVec_add, add_dotProduct, dotProduct_add]
  rw [hsym]
  ring

/-! ### The corrected statement and the reduction to `ξ = 0` -/

/-- The unknown-mean data under the base law `P₀` only (`Pξ := P₀` for every `ξ`): the skeleton field
`LikThmMeanCentred E R D.meanExt0` is `thm:lk-main`(e) at `ξ = 0`, where the data are the noise (noise map `id`). -/
noncomputable def meanExt0 : MeanExt (fun n => EuclideanSpace ℝ (Fin (m n))) q N r₀ where
  LA := D.LA
  Lpr := D.Lpr
  Pξ n _ := D.Pξ n 0
  noise _ _ y := y

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Reduction to `ξ = 0`, by translation**: `thm:lk-main`(e) at `ξ = 0` (the skeleton field for `meanExt0`) gives
it for every `ξ` (`LikThmMeanCentred E R D.meanExt`: `ûₙ = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)` under `Pξ`, the score
centred at the noise). A maximizer `S` of `G` under `Pξ` gives the maximizer
`Y ↦ S(Mξ + Y)` under `P₀` (`G` invariant, `Pξ = τ_*P₀`, `τ` a measurable equivalence, so outer probabilities
transfer exactly). -/
theorem likThmMeanCentred_of_zero {E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d}
    (h : LikThmMeanCentred E R D.meanExt0) : LikThmMeanCentred E R D.meanExt := by
  constructor
  intro U 𝒰 H H₁ hAll ξ G hG S hS
  replace hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S := hS
  replace hG : G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)) := hG
  have hS' : MaxSel G (fun n => D.Pξ n 0) U H₁ (fun n Y => S n (D.shift n ξ Y)) := by
    refine hS.congr fun n => ?_
    simp only
    rw [D.Pξ_eq_map n ξ, MeasurableEquiv.map_apply]
    congr 1
    ext Y
    simp only [mem_ofPred_eq, mem_preimage]
    have e : (fun u η => G n u η (D.shift n ξ Y)) = fun u η => G n u η Y :=
      funext fun u => funext fun η => D.crit_shift hG n u η ξ Y
    rw [e]
  have hc := h.e U 𝒰 H H₁ hAll ξ G hG _ hS'
  refine D.convP_of_zero (fun n Y => ?_) hc
  show ‖_ - _ *ᵥ E.Z n E.η₀ (D.shift n ξ Y - D.meanVec n ξ)‖ = ‖_ - _ *ᵥ E.Z n E.η₀ Y‖
  rw [shift_apply, add_sub_cancel_left]

/-! ### `thm:lk-main`(e) at `ξ = 0` from named inputs (any known-mean experiment `E`) -/

/-- **`thm:lk-main`(e) at `ξ = 0`** (`LikThmMeanCentred E R D.meanExt0`): `likThmMean_gaussian` with every random input
stated under `P₀` only. The inputs: (d3) of the contrast experiment under its own law; the rate of maximizers of
`LA + D'` under `P₀`; `Γᴬ - Γ → 0`; `Zᴬ(Aᵀy) - Zₙ(y) = o_P(1)` under `P₀` (true: `lem:remlfin`); `Dpr` admissible. -/
theorem likThmMean0_gaussian (E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d)
    (hd3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁)
    (hrate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∀ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n 0) U H₁ S →
        AsymptoticStats.BddP (fun n => D.Pξ n 0) (fun n ω => ‖(S n ω).1‖))
    (hinfo : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∀ i j, Tendsto (fun n => D.contrastCov.info n D.contrastCov.η₀ i j - E.Γ n E.η₀ i j) atTop (𝓝 0))
    (hscore : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      AsymptoticStats.ConvP (fun n => D.Pξ n 0)
        (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y) - E.Z n E.η₀ y‖))
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → DAdm D.Dpr U H) :
    LikThmMeanCentred E R D.meanExt0 := by
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n 0) := fun n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)) =
      fun n => (D.Pξ n 0).map (D.contr n) := funext fun n => (D.law_contrast n 0).symm
  refine likThmMean_of_contrastHyp (X := D.meanExt0)
    (ZA := fun n y => D.contrastCov.score n D.contrastCov.η₀ (D.contr n y))
    (ΓA := fun n => D.contrastCov.info n D.contrastCov.η₀) (Dpr := D.Dpr) ⟨D.Lpr_eq, hdadm, ?_, ?_,
      fun U 𝒰 H H₁ hAll _ => hrate U 𝒰 H H₁ hAll, Eventually.of_forall fun n => D.info_symm n, hinfo,
      fun U 𝒰 H H₁ hAll _ => hscore U 𝒰 H H₁ hAll⟩
  · intro U 𝒰 H H₁ hAll _
    have h := hd3 U 𝒰 H H₁ hAll
    rw [hlaw] at h
    exact h.comp_of_map hmeas
  · intro U 𝒰 H H₁ hAll _
    have hEig := eigBdd_of_tendsto_sub hAll.2.2.2.2.1.1 (hinfo U 𝒰 H H₁ hAll)
    obtain ⟨c, K, _, hev⟩ := hEig
    have h := bddP_score_of_cov (X := D.contrastCov.toExper) D.contrastCov.isCovExper_toExper (K := K)
      (hev.mono fun n hn x => (hn x).2)
    have h' : AsymptoticStats.BddP (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n w => ‖D.contrastCov.score n D.contrastCov.η₀ w‖) := h
    rw [hlaw] at h'
    exact h'.comp_of_map hmeas

/-! ### The inputs derived from the paper's hypotheses (structural links) -/

section Paper

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d} {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The REML experiment of `MeanData` is the generic contrast covariance data. -/
lemma contrastCov_eq : D.contrastCov = contrCov D.C D.A D.A_inj := rfl

/-- **`Zᴬ(Aᵀy) - Zₙ(y) = o_P(1)` under `P₀`** (`lem:remlfin`, `RemlFin.convP_contrScore_sub`), with `RemlOpCond`
from (F2) at `η₀` (`remlOpCond_of_paperHyp0`). -/
theorem hscore0_of_paperHyp0 (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) :
    AsymptoticStats.ConvP (fun n => D.Pξ n 0)
      (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y) - X.Z n X.η₀ y‖) := by
  have h := MLEJets.RemlFin.convP_contrScore_sub D.C D.A_inj D.card (remlOpCond_of_paperHyp0 h0)
  have e : (fun n => D.Pξ n 0) = fun n => multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀) := funext D.Pξ_zero
  rw [e, hX.Z_eq, hX.η₀_eq]
  exact h

/-- **`Γᴬ - Γ → 0`** (`lem:remlfin`, `RemlFin.contrInfo_sub_tendsto`, `RemlOpCond` from (F2)). -/
theorem hinfo_of_paperHyp0 (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) (i j : Fin q) :
    Tendsto (fun n => D.contrastCov.info n D.contrastCov.η₀ i j - X.Γ n X.η₀ i j) atTop (𝓝 0) := by
  have h := MLEJets.RemlFin.contrInfo_sub_tendsto D.C D.A_inj D.card (remlOpCond_of_paperHyp0 h0) i j
  rw [hX.Γ_eq, hX.η₀_eq]
  exact h

/-- **(d3) for the contrast experiment** under its own law, from the paper's hypotheses: the compressed
representation (`paperHyp0_contr`) inherits (F1) on `𝒰ₙ × H` (`SpecOn.contr`), (F3) (`HF3.contr`), and (F4), (F5),
(E), (N), the joint `C²` verbatim, so `lkSupMatWithin_fin` and `unifQuadApproxOn_of_lkSupMatCondWithin_comp` apply. -/
theorem hd3_of_paperHyps (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) (hM : RepMatches X R D.C F)
    (hA : AllMatches X R D.C F) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R U 𝒰 H H₁) :
    UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
      (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
      (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁ := by
  have h0A := paperHyp0_contr D.C D.A D.A_inj h0
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN1, hN2, -, -⟩ := hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1', hE', hC2, hmix, -⟩ := hA.reg 𝒰 H h5 hE hN1 hN2
  have hspec : F.SpecOn 𝒰 H c₁ C₁ := hF1.mono fun n hn u hu η hη => hA.f1 c₁ C₁ n u η (hn u hu η hη)
  have h3' : F.HF3 := h3.mono fun n hn => hM.bessel n hn
  have hηC : D.C.η₀ ∈ H := hX.η₀_eq ▸ hP.2.2.2.2.2.2.1
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := lkSupMatWithin_fin h0A hP.1 hP.2.1 hP.2.2.2.2.2.1
    hP.2.2.2.2.1 hηC hP.2.2.2.2.2.2.2.2.1 hc₁ hspec.contr h3'.contr (hM.hf4 h4) h5' hw hN1' hE' hC2 hmix
  exact unifQuadApproxOn_of_lkSupMatCondWithin_comp (contrCov D.C D.A D.A_inj).isCovExper_toExper _ (by simp)
    hH₁ hs

/-- **(K) at `η₀` for the contrasts**: `𝒦ᴬₙ(u,η₀) ≥ c‖u‖² - C'` on `Uₙ`, from (K) for the full data in matrix form
(`lkKLMat_of_paperHyps`) and the interlacing bound `klPart_compress_ge` (`𝒦ᴬ ≥ 𝒦 - r₀((min c₁ 1)⁻¹ + max C₁ 1)`;
the Part 1 analogue of `p3RemlKL_of_paperHyps`). -/
theorem klM_contr_lower (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) (hM : RepMatches X R D.C F)
    (hA : AllMatches X R D.C F) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R U 𝒰 H H₁) :
    ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - CK ≤ (contrCov D.C D.A D.A_inj).klM n u D.C.η₀ := by
  have h0A := paperHyp0_contr D.C D.A D.A_inj h0
  obtain ⟨c, C₀, hc0, hK⟩ := lkKLMat_of_paperHyps hX h0 hM hA U 𝒰 H H₁ hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -⟩ := id hAll
  have hspec : F.SpecOn 𝒰 H c₁ C₁ := hF1.mono fun n hn u hu η hη => hA.f1 c₁ C₁ n u η (hn u hu η hη)
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := hP.2.2.2.1.mono fun n hn => (GaussianLean.Skeleton.LK.subset_cubeHull (U n)).trans hn
  have hηC : D.C.η₀ ∈ H := hX.η₀_eq ▸ hP.2.2.2.2.2.2.1
  have h0H : F.η₀ ∈ H := h0.η₀_eq ▸ hηC
  refine ⟨c, C₀ + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hc0, ?_⟩
  filter_upwards [hK, hspec, hU] with n hKn hspn hUn u hu
  have hfull := hKn u hu D.C.η₀ hηC
  have hS := symMat_isHermitian (F.Φ n) (F.r n u F.η₀)
  have hcmp := klPart_compress_ge (D.card n) hS
    (contrQ_mul_transpose D.C D.A D.A_inj h0.whitens h0.η₀_eq n) hc₁ fun i =>
      ⟨(hspn _ (hUn hu) _ h0H i).1, (hspn _ (hUn hu) _ h0H i).2⟩
  have e1 : D.C.klM n u D.C.η₀ = klPart (symMat (F.Φ n) (F.r n u F.η₀)) := by
    rw [D.C.klM_eq_klPart_symMat h0.whitens h0.η₀_eq, h0.η₀_eq]
  have e2 : (contrCov D.C D.A D.A_inj).klM n u D.C.η₀ =
      klPart (contrQ D.C D.A D.A_inj V n * symMat (F.Φ n) (F.r n u F.η₀) *
        (contrQ D.C D.A D.A_inj V n)ᵀ) := by
    rw [show D.C.η₀ = (contrCov D.C D.A D.A_inj).η₀ from rfl,
      (contrCov D.C D.A D.A_inj).klM_eq_klPart_symMat h0A.whitens h0A.η₀_eq, ← h0A.η₀_eq]
    exact congrArg klPart (symMat_contr _ _ _)
  rw [e2]
  rw [e1] at hfull
  linarith

/-- **The rate of REML maximizers under every `Pξ`** (`hrate` of `likThmMean_gaussian`), from the paper's
hypotheses: Steps 1–2 of the proof of (d) for the contrast data `w = Aᵀy`, whose law is `N(0,AᵀΣ₀A)` for every
`ξ`, run directly on the data space (`bddP_of_maxSel_far`): feasibility at `η₁ ∈ H₁` (contiguity of the contrast
laws, the image under `y ↦ Aᵀy` of (c3) for the full laws, `Contig.map`; Markov bound `pb_logLik_lt_le`), and the
far region: `LA = 𝒱ᴬ - 𝒦ᴬ` (`logLik_eq_chaos_sub_kl`), `𝒦ᴬ ≥ c‖u‖² - C` on `Uₙ × H` (`klM_contr_lower`,
`klM_lower_of_fin`), the far-region chaos bound of the contrasts (`lkTailHS_fin`, `farChaos_of_tailHSBody`). -/
theorem hrate_of_paperHyps (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) (hM : RepMatches X R D.C F)
    (hA : AllMatches X R D.C F) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R U 𝒰 H H₁)
    (ξ : Fin r₀ → ℝ) {D' : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D' U H)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n ξ) U H₁ S) :
    AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n ω => ‖(S n ω).1‖) := by
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have h0A := paperHyp0_contr D.C D.A D.A_inj h0
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN1, hN2, -, -⟩ := id hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1', hE', hC2, hmix, -⟩ := hA.reg 𝒰 H h5 hE hN1 hN2
  have hspec : F.SpecOn 𝒰 H c₁ C₁ := hF1.mono fun n hn u hu η hη => hA.f1 c₁ C₁ n u η (hn u hu η hη)
  have h3' : F.HF3 := h3.mono fun n hn => hM.bessel n hn
  have hηC : D.C.η₀ ∈ H := hX.η₀_eq ▸ hP.2.2.2.2.2.2.1
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  obtain ⟨η₁, hη₁⟩ : H₁.Nonempty := hP.2.2.2.2.2.2.2.2.2.2
  -- the contrast map and the law of the contrasts
  have hmeas : ∀ n, Measurable (D.contr n) := fun n => (D.contr n).continuous.measurable
  have hle : ∀ n (s : Set (EuclideanSpace ℝ (Fin (D.k n)))),
      D.Pξ n ξ (D.contr n ⁻¹' s) ≤ multivariateGaussian 0 (CA.Sig n 0 CA.η₀) s := fun n s => by
    have h := Measure.le_map_apply (hmeas n).aemeasurable (μ := D.Pξ n ξ) s
    rwa [D.law_contrast n ξ] at h
  have hLA : ∀ n u η y, D.LA n u η y = CA.logLik n u η (D.contr n y) := fun _ _ _ _ => rfl
  -- contiguity of the contrast laws at `η₁`, the image of (c3)
  have hC1 : HypC X R η₁ := hAll.hypC (hH₁H hη₁)
  have hcf : Contig (Pb X η₁) (Pb X X.η₀) := (c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0
    (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η₁ hC1))).2
  have hmapη : ∀ η n, (Pb X η n).map (D.contr n) = multivariateGaussian 0 (CA.Sig n 0 η) := fun η n => by
    simp only [Pb, hX.P_eq]
    rw [show D.contr n = matCLM (D.A n)ᵀ from rfl,
      AsymptoticStats.map_multivariateGaussian_rect _ _ (D.C.Sig_pd n 0 η).posSemidef, map_zero,
      transpose_transpose]
    rfl
  have hcA : Contig (Pb CA.toExper η₁) (Pb CA.toExper CA.toExper.η₀) := by
    have h := Contig.map hcf hmeas
    have e1 : (fun n => (Pb X η₁ n).map (D.contr n)) = Pb CA.toExper η₁ := funext fun n => hmapη η₁ n
    have e2 : (fun n => (Pb X X.η₀ n).map (D.contr n)) = Pb CA.toExper CA.toExper.η₀ := funext fun n => by
      rw [hmapη, hX.η₀_eq]; rfl
    rwa [e1, e2] at h
  have hfeasA : BddBelowP (Pb CA.toExper CA.toExper.η₀) (fun n w => CA.toExper.L n 0 η₁ w) :=
    bddBelowP_of_contig hcA (pb_logLik_lt_le hXA η₁)
  obtain ⟨CD, hCD⟩ := hD.1
  have h0U : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  refine bddP_of_maxSel_far h0U hη₁ ?_ ?_ hS
  · intro ε hε
    obtain ⟨M, hM'⟩ := hfeasA ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM', h0U] with n hn hn0
    refine le_trans ?_ hn
    refine le_trans ?_ (hle n _)
    refine measure_mono fun y hy => ?_
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    have := (abs_le.1 (hCD n 0 hn0 η₁ (hH₁H hη₁))).1
    rw [hLA] at hy
    show CA.logLik n 0 η₁ (D.contr n y) < -M
    linarith
  · intro M ε hε
    obtain ⟨cK, CK, hcK, hK⟩ := D.klM_contr_lower hX h0 hM hA hAll
    have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := hP.2.2.2.1.mono fun n hn => (GaussianLean.Skeleton.LK.subset_cubeHull (U n)).trans hn
    obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.2.2.2.2.1.isBounded
    have hDF : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
      (norm_sub_le _ _).trans (by linarith [hDb η hη])
    have h0H : F.η₀ ∈ H := h0.η₀_eq ▸ hηC
    obtain ⟨cL, CL, hcL, hevL⟩ := klM_lower_of_fin h0A.whitens h0A.η₀_eq hU hP.2.2.2.2.2.1 h0H hDF hc₁
      hspec.contr ⟨cK, CK, hcK, hK⟩ h3'.contr h5' hw hN1'
    have ht := lkTailHS_fin h0A hP.1 hP.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1 hηC hH₁H hc₁ hspec.contr
      h3'.contr (hM.hf4 h4) h5' hw hN1' hE' hC2
    obtain ⟨T, hT⟩ := farChaos_of_tailHSBody ht (half_pos hcL) hε
    refine ⟨max T (Real.sqrt (2 * (M + CD + CL) / cL)), ?_⟩
    filter_upwards [hT, hevL] with n hn hkn
    refine le_trans ?_ hn
    refine le_trans ?_ (hle n _)
    refine measure_mono fun y hy => ?_
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hy
    refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
    have hsq := (le_max_right _ _).trans_lt hTu
    have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
    have hsq' : 2 * (M + CD + CL) / cL < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
    have hsq'' : 2 * (M + CD + CL) < cL * ‖u‖ ^ 2 := by
      rw [div_lt_iff₀ hcL] at hsq'; linarith
    have hL := CA.logLik_eq_chaos_sub_kl n u η (D.contr n y)
    rw [hLA] at hMu
    have hk := hkn u hu η (hH₁H hη)
    have hDb' := (abs_le.1 (hCD n u hu η (hH₁H hη))).2
    refine le_trans ?_ (le_abs_self _)
    nlinarith

/-- **`thm:lk-main`(e) at `ξ = 0` from the paper's hypotheses**: every input of `likThmMean0_gaussian` derived from
the structural links (`IsCovExper X D.C`, `PaperHyp0`, `RepMatches`, `AllMatches`), except `hdadm`. -/
theorem likThmMean0_paper (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) (hM : RepMatches X R D.C F)
    (hA : AllMatches X R D.C F)
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → DAdm D.Dpr U H) :
    LikThmMeanCentred X R D.meanExt0 :=
  D.likThmMean0_gaussian X R (fun _ _ _ _ hAll => D.hd3_of_paperHyps hX h0 hM hA hAll)
    (fun _ _ _ _ hAll _ hD _ hS => D.hrate_of_paperHyps hX h0 hM hA hAll 0 hD hS)
    (fun _ _ _ _ _ => D.hinfo_of_paperHyp0 hX h0) (fun _ _ _ _ _ => D.hscore0_of_paperHyp0 hX h0) hdadm

/-- **`thm:lk-main`(e) for Gaussian data with an unknown mean, as stated in the paper** (`LikThmMeanCentred X R
D.meanExt`: under
every `Pξ`, `û = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)` for every REML and every profile maximizer), from the structural links
`IsCovExper X D.C`, `PaperHyp0 D.C F V`, `RepMatches X R D.C F`, `AllMatches X R D.C F` and the one remaining
deterministic hypothesis `hdadm` (the profile correction `Dpr` is admissible on `Uₙ × H`). -/
theorem likThmMean_paper (hX : IsCovExper X D.C) (h0 : PaperHyp0 D.C F V) (hM : RepMatches X R D.C F)
    (hA : AllMatches X R D.C F)
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → DAdm D.Dpr U H) :
    LikThmMeanCentred X R D.meanExt :=
  D.likThmMeanCentred_of_zero (D.likThmMean0_paper hX h0 hM hA hdadm)

end Paper

end MeanData

end MLEJets.MeanE
