import MLEJets.Bridge.ComposeCore
import MLEJets.GaussianPartCEigen
import MLEJets.GaussianD1
import MLEJets.GaussianB
import MLEJets.GaussianF

/-!
# Composition of the two bridges for `thm:lk-main` (the `Exper` skeleton)

**Spectral and `W`-invariant conditions** (goal 1). `NuisCond` (`IdentifyLikThm`) asks for `‖WₙWₙᵀ - I‖_op ≤ ½` and
`tr((D'ₐ - Dₐ)²) → 0`, which the paper's hypotheses do not give (`E_{0,η}` is bounded in Hilbert–Schmidt norm, not small
in operator norm; `D'` depends on the choice of the whitening). `NuisCondEigen C η` replaces them by the paper's
spectral condition `c₁ xᵀx ≤ xᵀWₙWₙᵀx ≤ C₁ xᵀx` with `tr((WₙWₙᵀ - I)²)` bounded, and by the `W`-invariant
information condition `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` (`S = WWᵀ`, `B = WD'Wᵀ`); `likThm_of_gaussian_eigen` is
`likThm_of_gaussian` with these conditions (through `likThm_c1_of_gaussian_inv`, `likThm_c4_of_gaussian_eigen`,
`likThm_c5_of_gaussian_eigen`, `IsGaussianExperAt.mutContig_of_eigen`).

**End to end** (goal 2). The paper's hypotheses in bridge 1's finite whitened form, tied to the covariance data:
* `PaperHyp0 C F V`: `F : FinRep q N m` represents `C` in the whitened coordinates of a square root `Vₙ` of
  `Σₙ(0,η₀)` (`F.WhitensCov C.Sig V`, i.e. `Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ`, `sec:lk-setting`),
  `F.η₀ = C.η₀`, `Σ'ₐ` is the derivative of `t ↦ Σₙ(teₐ,η)` (`C.IsDeriv`), and the local hypotheses (F2)–(F4), (E) at
  `η₀` hold in matrix form (`F.LocalM`);
* `PaperHypNuis C F η`: the hypotheses of `thm:lk-main`(c) at `η` in matrix form (`F.HypCM`: (F5), the nuisance
  envelope, the spectrum of `I + E_{0,η}` in `[c₁, C₁]`, (N) on `[η₀, η]`), (E) at `(0,η)` (differentiability of
  `u ↦ r_{u,η}` at `0`, envelope bounds), and (B) at `η`: a representation `F'` of the family whitened at `η`
  (`F'.η₀ = η`, `F'.WhitensCov C.Sig V'`) with `F'.LocalM`.

The **consistency identity** relating `B_a(η)` (bridge 1, coordinates of `Vₙ`) and `D'ₙₐ = Σ_η^{-1/2}Σ'ₐΣ_η^{-1/2}`
(bridge 2) is *proved*, not assumed: `FinRep.beta_eq_of_deriv` gives `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)` from the
representation identity, `C.IsDeriv` and (E) at `(0,η)`; the two coordinate systems differ by the orthogonal
`Qₙ = Σₙ(0,η₀)^{-1/2}Vₙ` (`ComposeCore`).

**Link to the skeleton's representation.** The skeleton's `Rep` is abstract (opaque predicates `F1pt`, `Bessel`, `Ept`,
`N1pt`, `Bpt`, a spectral measure on `ℝ^d`), so `HypC X R η` cannot by itself give `PaperHypNuis C F η`. The structure
`RepMatches X R C F` states what each skeleton hypothesis means for the finite representation `F` (mostly pointwise:
`σ(∂R)`, (F3), (E), (F1) at a point; aggregated for (F4), (F5)+(N), (B)), and `hcond_of_repMatches` derives
`∀ η, HypC X R η → PaperHypNuis C F η` from it.

**The field `d1`** (`thm:lk-main`(d1), maximizers) is derived (`lkD1_of_cov`) from `likThm_d1_field_of_gaussian`'s
argument (`MLEJets.GaussianD1`, `d1_of_unifQuadApproxOn`) and its two named hypotheses, stated for `X` itself:
`LkD3 X R` ((d3), the uniform expansion on compacts uniformly in `η ∈ H₁`, `UnifQuadApproxOn`; in cube form through
`AsymptoticStats.unifQuadApproxOn_of_cube_envelope`) and `LkRate X R` (`ûₙ = O_P(1)` for every selection of
maximizers of `Lₙ + Dₙ`), both under `AllHyp`. The tightness of the score `Zₙ(η₀)` is transported from the whitened
experiment (`bddP_score_of_cov`, through `IsCovExper.isGaussianExper` and `bddP_score_of_gaussian`); (d3) and the rate
are not transported, since `MaxSel` of `Lₙ + Dₙ` is not invariant under rebasing.

Results: `gaussCond0_of_paperHyps`, `nuisCondEigen_of_paperHyps`, `hcond_of_repMatches`, `lkD1_of_cov`,
`lkB_of_paperHyps`, `likThm_of_gaussian_eigen` (`LikThm` from `NuisCondEigen` and the fields `d1`, `b`, `f`, `f_far`).
The fields `f`, `f_far` (concrete Bernstein–von Mises) for the Gaussian experiment: `bvmAt_of_cov`,
`bvmAtTV_of_cov_far`, `lkF_of_cov`, `lkFFar_of_cov` (from `LkD3`, `LkD2`, `LkNuisBdd`; the generic argument is in
`MLEJets.GaussianF`, where `LkD3` is now defined). `LikThm` from the paper's hypotheses alone
(`likThm_of_paperHyps`, every field derived) and the downstream `_paper` theorems are in
`MLEJets.Bridge.ComposePart1`.

**The field `b`** (`thm:lk-main`(b), the concrete one-step estimator `oneStepEst`) is derived (`lkB_of_cov`) from
`MLEJets.GaussianB` and three named residual hypotheses: the score remainder on cubes at `η*` in whitened Gaussian form
(`Exper.ScoreCubeGaussian` for `whitened X C`, transported by `unifScoreApprox_whitened_iff`), the uniform information
approximation (`Exper.InfoUnif`) and the transfer (c5) from `η₀`; the latter is derived from `HypC X R X.η₀`
(`lkB_of_paperHyps`). All class 1 relative to the listed skeleton hypotheses (no `sorry`,
no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (gRem)
open scoped Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-! ### Goal 1: spectral and `W`-invariant conditions -/

/-- **Conditions at a nuisance value `η`, spectral and `W`-invariant form**, with `Wₙ = C.W n η`, `E'ₙ = C.Ew n η`,
`D'ₙ = C.Dw n η`, `Dₙ = C.Dw n η₀`: `lan` (H1)–(H3) for `E'`, `D'` (c4); `hspec`, `htrF`: for some `c₁ > 0`, `C₁`,
`C'`, eventually `c₁xᵀx ≤ xᵀWₙWₙᵀx ≤ C₁xᵀx` and `tr((WₙWₙᵀ - I)²) ≤ C'` (c3; `WₙWₙᵀ = Σ₀^{-1/2}Σₙ(0,η)Σ₀^{-1/2}`);
`htrM`, `hshift`: the score conditions of `NuisCond` (c2; already invariant under `W ↦ WO`); `hΔinv`: with
`S = WWᵀ`, `Bₐ = WD'ₐWᵀ` (`= Σ₀^{-1/2}Σ'ₐ(η)Σ₀^{-1/2}`), `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` (c1); `hlind`:
`‖D'ₙₐ‖_op → 0` (score CLT at `η`; attainment of the bound at `(ϑ₀,η)`, c5). -/
structure NuisCondEigen (C : CovData m q N) (η : N) : Prop where
  lan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a)
  hspec : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
    c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((C.W n η * (C.W n η)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((C.W n η * (C.W n η)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)
  htrF : ∃ C' : ℝ, ∀ᶠ n in atTop, ((C.W n η * (C.W n η)ᵀ - 1) * (C.W n η * (C.W n η)ᵀ - 1)).trace ≤ C'
  htrM : ∀ a, Tendsto (fun n => ((((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹ - C.Dw n C.η₀ a) *
    (((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹ - C.Dw n C.η₀ a)).trace) atTop (𝓝 0)
  hshift : ∀ a, Tendsto (fun n => (C.Dw n η a).trace - (((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹).trace)
    atTop (𝓝 0)
  hΔinv : ∀ a, Tendsto (fun n =>
    (((C.W n η * (C.W n η)ᵀ)⁻¹ * (C.W n η * C.Dw n η a * (C.W n η)ᵀ) - C.Dw n C.η₀ a)ᵀ *
      ((C.W n η * (C.W n η)ᵀ)⁻¹ * (C.W n η * C.Dw n η a * (C.W n η)ᵀ) - C.Dw n C.η₀ a)).trace) atTop (𝓝 0)
  hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)

section FieldsEigen

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **Part (c1)**, `W`-invariant form. -/
theorem c1_of_cov_eigen (hX : IsCovExper X C) (h0 : GaussCond0 C) {η : N} (hη : NuisCondEigen C η)
    (R : Rep q N d) (hH : HypC X R η) :
    ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) :=
  likThm_c1_of_gaussian_inv hX.isGaussianExper (hX.isGaussianExperAt η) (fun n => C.W n η * (C.W n η)ᵀ)
    (fun n a => C.W n η * C.Dw n η a * (C.W n η)ᵀ) (fun _ => rfl) (fun _ _ => rfl) hη.hΔinv h0.lan.h3 R hH

/-- **Part (c2)**. -/
theorem c2_of_cov_eigen (hX : IsCovExper X C) {η : N} (hη : NuisCondEigen C η) (R : Rep q N d)
    (hH : HypC X R η) : ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) :=
  (convP_score_sub_experMap_iff X C.gEquiv η X.η₀ X.η₀).1
    (likThm_c2_of_gaussianAt hX.isGaussianExper (hX.isGaussianExperAt η) hη.htrM hη.hshift R hH)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Part (c3)** under the spectral condition. -/
theorem c3_of_cov_eigen (hX : IsCovExper X C) {η : N} (hη : NuisCondEigen C η) :
    MutContig (Pb X X.η₀) (Pb X η) := by
  obtain ⟨C', hC'⟩ := hη.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hη.hspec
  exact mutContig_of_experMap X C.gEquiv
    ((hX.isGaussianExperAt η).mutContig_of_eigen hX.isGaussianExper.pb_eq hc₁ hspec hC')

/-- **Part (c4)** under the spectral condition. -/
theorem c4_of_cov_eigen (hX : IsCovExper X C) {η : N} (hη : NuisCondEigen C η) (R : Rep q N d)
    (hH : HypC X R η) : LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  obtain ⟨C', hC'⟩ := hη.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hη.hspec
  have h := likThm_c4_of_gaussian_eigen hX.isGaussianExper (hX.isGaussianExperAt η) hη.lan.h1 hη.lan.h2
    hη.lan.h3 hc₁ hspec hC' hη.htrM hη.hshift R hH
  exact ⟨(lanAt_experMap_iff X C.gEquiv η).1 ((lanAt_rebase_iff _ _).1 h.1),
    (convP_score_sub_experMap_iff X C.gEquiv η X.η₀ η).1 h.2⟩

/-- **Part (c5), first conjunct** under the spectral condition. -/
theorem c5_of_cov_eigen (hX : IsCovExper X C) {ηs η : N} (hηs : NuisCondEigen C ηs) (hη : NuisCondEigen C η)
    (R : Rep q N d) (hHs : HypC X R ηs) (hH : HypC X R η) (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ)
    (hT : ExpandsUnder X T ηs ηs) : ExpandsUnder X T η η := by
  obtain ⟨Cs, hCs⟩ := hηs.htrF
  obtain ⟨cs, Cs₁, hcs, hspecs⟩ := hηs.hspec
  obtain ⟨C', hC'⟩ := hη.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hη.hspec
  have hT' := (expandsUnder_experMap_iff X C.gEquiv T ηs ηs).2 hT
  exact (expandsUnder_experMap_iff X C.gEquiv T η η).1
    (likThm_c5_of_gaussian_eigen hX.isGaussianExper (hX.isGaussianExperAt ηs) hcs hspecs hCs hηs.htrM
      hηs.hshift (hX.isGaussianExperAt η) hc₁ hspec hC' hη.htrM hη.hshift R hHs hH _ hT')

/-- **Part (c5), second conjunct** under the spectral condition: an estimator with `ExpandsUnder X T η η` attains
the bound at `(ϑ₀,η)` (`attainsAt_of_cov`, with `c1` from `c1_of_cov_eigen`). -/
theorem c5_attains_of_cov_eigen (hX : IsCovExper X C) (h0 : GaussCond0 C) {η : N} (hη : NuisCondEigen C η)
    (R : Rep q N d) (hH : HypC X R η) {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ}
    (hT : ExpandsUnder X T η η) : AttainsAt X T η :=
  attainsAt_of_cov hX hη.lan hη.hlind (c1_of_cov_eigen hX h0 hη R hH) hT

/-- **`LikThm` for the Gaussian experiment, spectral and `W`-invariant conditions** (goal 1): as
`likThm_of_gaussian`, with `NuisCond` replaced by `NuisCondEigen`. -/
theorem likThm_of_gaussian_eigen [MeasurableSpace N] (hX : IsCovExper X C) (h0 : GaussCond0 C) {R : Rep q N d}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hcond : ∀ η, HypC X R η → NuisCondEigen C η)
    (hd1 : LkD1 X R) (hb : LkB X R) (hf : LkF X R) (hfar : LkFFar X R) : LikThm X R O where
  a _ := partA_of_cov hX h0
  a_lam _ := lamAt_η₀_of_cov hX h0
  b := hb
  c1 η hH := c1_of_cov_eigen hX h0 (hcond η hH) R hH
  c2 η hH := c2_of_cov_eigen hX (hcond η hH) R hH
  c3 η hH := c3_of_cov_eigen hX (hcond η hH)
  c4 η hH := c4_of_cov_eigen hX (hcond η hH) R hH
  c5 ηs η hHs hH T hT :=
    have hT' := c5_of_cov_eigen hX (hcond ηs hHs) (hcond η hH) R hHs hH T hT
    ⟨hT', c5_attains_of_cov_eigen hX h0 (hcond η hH) R hH hT'⟩
  d1 := hd1
  f := hf
  f_far := hfar

end FieldsEigen

/-! ### The field `d1` from (d3) and the rate -/

section FieldD1

/-- `O_P(1)` along a change of coordinates (arbitrary statistics): `Fₙ = O_P(1)` under the image laws `gₙ(Pₙ)` iff
`Fₙ ∘ gₙ = O_P(1)` under `Pₙ`. -/
lemma bddP_map_iff {Ω β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]
    {P : ∀ n, Measure (Ω n)} (g : ∀ n, Ω n ≃ᵐ β n) {F : ∀ n, β n → ℝ} :
    AsymptoticStats.BddP (fun n => (P n).map (g n)) F ↔ AsymptoticStats.BddP P (fun n ω => F n (g n ω)) := by
  unfold AsymptoticStats.BddP
  simp only [MeasurableEquiv.map_apply, Set.preimage_ofPred_eq]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Named hypothesis `hrate`** (Step 2 of the proof of (d); paper-side analysis): under `AllHyp`, for admissible
`D` and every selection `S = (ûₙ, η̂ₙ)` of maximizers of `Lₙ + Dₙ` over `Uₙ × H₁`, `ûₙ = O_P(1)` under `P₀`. Exactly
the hypothesis `hrate` of `likThm_d1_field_of_gaussian`. -/
def LkRate (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      AsymptoticStats.BddP (Pb E E.η₀) (fun n ω => ‖(S n ω).1‖)

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Tightness of the score** for the Gaussian experiment of `C`: if `quad Γₙ(η₀) x ≤ K xᵀx` eventually, then
`‖Zₙ(η₀)‖ = O_P(1)` under `P₀ = N(0,Σₙ(0,η₀))` (`bddP_score_of_gaussian` for the whitened experiment, transported
back along the whitening `gEquiv`). -/
theorem bddP_score_of_cov (hX : IsCovExper X C) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, quad (X.Γ n X.η₀) x ≤ K * (x ⬝ᵥ x)) :
    AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
  have h : AsymptoticStats.BddP (fun n => (Pb X X.η₀ n).map (C.gEquiv n))
      (fun n ω => ‖X.Z n X.η₀ ((C.gEquiv n).symm ω)‖) := bddP_score_of_gaussian hX.isGaussianExper hK
  rw [bddP_map_iff] at h
  simpa using h

/-- **The field `d1` for the Gaussian experiment of `C`**, from the two named hypotheses of
`likThm_d1_field_of_gaussian`: (d3) uniformly in `η ∈ H₁` (`LkD3`) and the rate (`LkRate`). The score tightness
(`bddP_score_of_cov`, from `EigBdd` in `AllHyp`) and the symmetry of `Γₙ(η₀) = gInfo` are proved; the argmax step is
`d1_of_unifQuadApproxOn` (Step 4 of the proof of (d)). -/
theorem lkD1_of_cov (hX : IsCovExper X C) {R : Rep q N d} (hd3 : LkD3 X R) (hrate : LkRate X R) : LkD1 X R := by
  intro U 𝒰 H H₁ hAll D hD S hS
  have hP := hAll.1
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hAll.2.2.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show X.Γ n X.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  exact d1_of_unifQuadApproxOn hP.2.2.2.2.2.2.2.2.1 hP.2.2.1 hD hS (hd3 U 𝒰 H H₁ hAll) hZ
    (hrate U 𝒰 H H₁ hAll D hD S hS) hEig hsymm

/-! ### The field `b` (one-step estimator) from named residual hypotheses -/

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **The uniform score expansion transfers along the whitening**: for the whitened experiment
`whitened X C = rebase (experMap X C.gEquiv)` (score field composed with `gₙ⁻¹`, laws pushed forward by `gₙ`), the
uniform score expansion at `η*` under `P₀` holds iff it holds for `X`. -/
theorem unifScoreApprox_whitened_iff {ηs : N} :
    AsymptoticStats.UnifScoreApprox (Pb (whitened X C) X.η₀) (fun n u ω => (whitened X C).sc n u ηs ω)
      (fun n => (whitened X C).Z n X.η₀) (fun n => X.Γ n X.η₀) ↔
    AsymptoticStats.UnifScoreApprox (Pb X X.η₀) (fun n u ω => X.sc n u ηs ω) (fun n => X.Z n X.η₀)
      (fun n => X.Γ n X.η₀) := by
  unfold AsymptoticStats.UnifScoreApprox
  refine forall_congr' fun T => forall_congr' fun ε => imp_congr_right fun _ => ?_
  refine iff_of_eq (congrArg (fun f => Tendsto f atTop (𝓝 0)) (funext fun n => ?_))
  change (Pb X X.η₀ n).map (C.gEquiv n) _ = _
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext ω
  simp [whitened, rebase, experMap]

/-- **The field `b` for the Gaussian experiment of `C`** (`LkB X R`, the concrete one-step estimator `oneStepEst`),
from three named residual hypotheses at the nuisance values satisfying the hypotheses of (c):
* `hscore`: the score remainder on cubes at `η*`, Gaussian form, in the whitened coordinates of `η₀`
  (`(whitened X C).ScoreCubeGaussian Dₙ η*`, `Dₙₐ = Σ₀^{-1/2}Σ'ₐ(η₀)Σ₀^{-1/2}`; paper: `sec:lk-proofab`, "Score");
* `hinfo`: the uniform information approximation at `η*` (`X.InfoUnif η*`; paper: (b) at `(ϑ₀,η*)` and (c1));
* `htransfer`: (c5) from `η₀` to `η` (`ExpandsUnder X T η₀ η₀ → ExpandsUnder X T η η`).
The eigenvalue bounds of `Γₙ(η₀)` come from (F4) in `HypC`, the tightness of `Zₙ(η₀)` is `bddP_score_of_cov`, and the
expansion under `P₀` is `expandsUnder_oneStepEst_of_unif` (`AsymptoticStats.oneStep_expansion`). -/
theorem lkB_of_cov (hX : IsCovExper X C) {R : Rep q N d}
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreCubeGaussian (fun n a => C.Dw n C.η₀ a) ηs)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs)
    (htransfer : ∀ η, HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ExpandsUnder X T X.η₀ X.η₀ → ExpandsUnder X T η η) : LkB X R := by
  intro ηs η hs hη T hT Ihat hadm
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hs.1.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsw := (hscore ηs hs).unifScoreApprox hX.isGaussianExper
  have hsX := unifScoreApprox_whitened_iff.1 hsw
  exact htransfer η hη _ (expandsUnder_oneStepEst_of_unif hEig hZ hsX (hinfo ηs hs) hT hadm)

end FieldD1

/-! ### Goal 2: the paper's hypotheses, finite form, tied to the covariance data -/

/-- **The paper's hypotheses at the truth, finite whitened form, tied to `C`**: `F` represents `C` in the coordinates
of a square root `Vₙ` of `Σₙ(0,η₀)` (`F.WhitensCov C.Sig V`), with `F.η₀ = C.η₀`; `Σ'ₐ(η) = ∂_{u_a}Σₙ(u,η)|_{u=0}`
(`C.IsDeriv`, the definition of `Σ'` in `lk-scorep`); and the local hypotheses (F2)–(F4) (envelope part), (E) at
`η₀` hold in matrix form (`F.LocalM`, `sec:lk-hyp`). -/
structure PaperHyp0 (C : CovData m q N) (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  η₀_eq : F.η₀ = C.η₀
  whitens : F.WhitensCov C.Sig V
  deriv : C.IsDeriv
  loc : F.LocalM

/-- **The paper's hypotheses of `thm:lk-main`(c) at `η`, finite whitened form**: `F.HypCM` ((F5), nuisance envelope,
spectrum of `I + E_{0,η}` in `[c₁, C₁]`, (N) on `{0} × [η₀, η]`, with the local hypotheses); (E) at `(0, η)`
(`F.Ept n 0 η` for large `n`: part of (E) on `𝒰ₙ × H`, `η ∈ H`); and (B) at `η`: a representation `F'` of the
family whitened at `η` (`F'.η₀ = η`, `F'.WhitensCov C.Sig V'`) satisfying the local hypotheses `F'.LocalM`. -/
structure PaperHypNuis [NormedAddCommGroup N] [NormedSpace ℝ N] (C : CovData m q N) (F : FinRep q N m) (η : N) :
    Prop where
  hypC : ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ), F.HypCM lam w C₀ d η
  envE : ∀ᶠ n in atTop, F.Ept n 0 η
  repB : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ),
    F'.η₀ = η ∧ F'.WhitensCov C.Sig V' ∧ F'.LocalM

/-- **The skeleton's representation atoms mean the finite matrix-form conditions** (the link between the abstract
`Rep` of `MLEJets.Skeleton.Tools` and the finite representation `F` of the covariance data `C`). The skeleton's
`Rep` carries opaque predicates (`F1pt`, `Bessel`, `Ept`, `N1pt`, `Bpt`) and objects of a different type (a spectral
measure on `ℝ^d` and envelopes on `ℝ^d`, where `F` has finitely many frequencies), so `HypC X R η` cannot imply the
matrix conditions without such a link. Each field reads one skeleton hypothesis as its finite matrix form:
* `sigDR_eq`: `σ(∂_{u_a}R_{u,η})` is the restricted norm `‖diag(∂_{u_a}r_{u,η})Φ‖` ((F2), pointwise);
* `bessel`: (F3) at `n` is the Bessel bound for `F` (pointwise in `n`);
* `hf4`: (F4) for `R` gives (F4), envelope part, for `F` (the integrals against `μ` become sums against `F.μ`);
* `ept`: (E) at a point is `F.Ept` at that point (pointwise);
* `f1`: (F1) at `(0,η)` with constants `c, C` gives the spectrum of `I + E_{0,η}` in `[c, C]` (pointwise);
* `nuis`: (F5) and the first-order bounds of (N) on `{0} × [η₀,η]` give their finite forms `F.HF5`, `F.HN1seg` with
  a nuisance envelope `w` satisfying `F.HW` (the integrability `2γ' > d` of `w' = w_{γ'}`, implicit in the skeleton);
* `bpt`: (B) at `η` (by its docstring, (F2)–(F4) and (E) at the base point `(ϑ₀,η)`) gives (E) at `(0,η)` for `F`
  and a representation `F'` of the covariances whitened at `η` with `F'.LocalM` and, since (E) makes the symbols
  `C²` in `(u,η)` on `𝒰ₙ × H` (`r_{u,η}` twice *continuously* differentiable; `Ept` records only the derivatives and
  their bounds), continuous second `u`-derivatives `D2r` of `F'` at the base point on every ball `‖u‖ ≤ T`
  (eventually in `n`; what `RepC2At` needs).
The only non-pointwise reading beyond the change of integration measure is that `(E)` at `(0,η)` in `F`'s
coordinates is taken from (B) at `η`: the skeleton's `HypC` states (E) only at `η₀`. -/
structure RepMatches {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N)
    (F : FinRep q N m) : Prop where
  sigDR_eq : ∀ n a u η, R.sigDR n a u η = sig (F.Φ n) (F.dr n a u η)
  bessel : ∀ n, R.Bessel n → ∀ g : Fin (F.K n) → ℝ,
    ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
    (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j
  hf4 : HF4 R (fun n => X.Γ n X.η₀) → F.HF4
  ept : ∀ n u η, R.Ept n u η → F.Ept n u η
  f1 : ∀ (c C' : ℝ) n η, R.F1pt c C' n 0 η → ∀ i,
    c ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η)).eigenvalues i ≤ C'
  nuis : ∀ η, HF5 R → HN1 R (fun _ => {0}) (segment ℝ X.η₀ η) →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ), F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1seg w η
  bpt : ∀ η, R.Bpt η → (∀ᶠ n in atTop, F.Ept n 0 η) ∧
    ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ),
      F'.η₀ = η ∧ F'.WhitensCov C.Sig V' ∧ F'.LocalM ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)

/-- **`hcond` is proved**: under the link `RepMatches X R C F` (and `F.η₀ = X.η₀`), the skeleton's hypotheses of
`thm:lk-main`(c) at `η` (`HypC X R η`) give the paper's hypotheses of (c) in finite form (`PaperHypNuis C F η`). -/
theorem hcond_of_repMatches {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d} {C : CovData m q N} {F : FinRep q N m}
    (hM : RepMatches X R C F) (hη₀ : F.η₀ = X.η₀) : ∀ η, HypC X R η → PaperHypNuis C F η := by
  rintro η ⟨⟨h2, h3, h4, hE⟩, h5, ⟨c, C', hc, hF1⟩, hN, hB⟩
  obtain ⟨lam, w, C₀, d', h5', hW, hN'⟩ := hM.nuis η h5 hN
  obtain ⟨hEη, F', V', hF'η, hWh, hL', -⟩ := hM.bpt η hB
  have hloc : F.LocalM := by
    refine ⟨fun T ε hε => ?_, h3.mono fun n hn => hM.bessel n hn, hM.hf4 h4, fun T => ?_⟩
    · filter_upwards [h2 T ε hε] with n hn u hu η' hη' a
      rw [← hM.sigDR_eq]
      exact hn u hu η' (by rwa [hη₀] at hη') a
    · filter_upwards [hE T] with n hn u hu η' hη'
      exact hM.ept n u η' (hn u hu η' (by rwa [hη₀] at hη'))
  exact ⟨⟨lam, w, C₀, d', hloc, h5', hW, ⟨c, C', hc, hF1.mono fun n hn => hM.f1 c C' n η hn⟩, hN'⟩, hEη,
    ⟨F', V', hF'η, hWh, hL'⟩⟩

section Paper

variable [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Part (a) at a base point, from a representation**: if `F` represents `C` at the base point `F.η₀`
(`F.WhitensCov C.Sig V`), `C.IsDeriv` and `F.LocalM`, then the `F.η₀`-whitened perturbations and derivative
matrices of bridge 2 satisfy (H1)–(H3) and `‖D‖ → 0`. -/
theorem lanCond_of_rep (hW : F.WhitensCov C.Sig V) (hd : C.IsDeriv) (hL : F.LocalM) :
    LANCond (fun n u => C.Ew n F.η₀ u) (fun n a => C.Dw n F.η₀ a) ∧
      ∀ a, Tendsto (fun n => ‖C.Dw n F.η₀ a‖) atTop (𝓝 0) := by
  have hQ : ∀ n, IsOrth (C.wh n F.η₀ * V n) := fun n => isOrth_whiten (C.wh_whiten n F.η₀) (hW n).2.1
  have hE0 : ∀ᶠ n in atTop, F.Ept n 0 F.η₀ := by
    filter_upwards [hL.2.2.2 0] with n hn
    exact hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl
  have hB := F.beta_eq_of_deriv (η := F.η₀) C.Sig C.dSig V (fun n u => (hW n).2.2 u F.η₀)
    (fun n a => hd n F.η₀ a) hE0
  refine lanCond_of_conj F hL (fun n => C.wh n F.η₀ * V n) hQ (fun n u => ?_) ?_
  · rw [F.E_eq_of_whitens hW, cj_sub, cj_one (hQ n), cj, conj_cancel (hW n).1, CovData.Ew]
  · filter_upwards [hB] with n hn a
    show C.wh n F.η₀ * C.dSig n F.η₀ a * (C.wh n F.η₀)ᵀ = _
    rw [show F.D n a = F.Beta n a F.η₀ from rfl, ← hn a, cj, conj_cancel (hW n).1]

/-- **`GaussCond0` from the paper's local hypotheses** (part (a) conditions, end to end). -/
theorem gaussCond0_of_paperHyps (h : PaperHyp0 C F V) : GaussCond0 C := by
  have := lanCond_of_rep h.whitens h.deriv h.loc
  rw [h.η₀_eq] at this
  exact ⟨this.1, this.2⟩

/-- **`NuisCondEigen` from the paper's hypotheses of (c)** (end to end): `lan` from (B) at `η` (`lanCond_of_rep` for
`F'`); the spectral, trace, score and `W`-invariant information conditions from `F.HypCM` through
`nuisConds_of_conj`, with `Qₙ = Σ₀^{-1/2}Vₙ`, `WₙWₙᵀ = Σ₀^{-1/2}Σₙ(0,η)Σ₀^{-1/2} = Qₙ(I + E_{0,η})Qₙᵀ` and
`WₙD'ₙₐWₙᵀ = Σ₀^{-1/2}Σ'ₐ(η)Σ₀^{-1/2} = QₙB_a(η)Qₙᵀ` (the consistency identity, `FinRep.beta_eq_of_deriv`). -/
theorem nuisCondEigen_of_paperHyps (h0 : PaperHyp0 C F V) {η : N} (h : PaperHypNuis C F η) :
    NuisCondEigen C η := by
  obtain ⟨lam, w, C₀, d, hC⟩ := h.hypC
  obtain ⟨F', V', hη', hW', hL'⟩ := h.repB
  have hlan := lanCond_of_rep hW' h0.deriv hL'
  rw [hη'] at hlan
  have hW := h0.whitens
  have hQ : ∀ n, IsOrth (C.wh n C.η₀ * V n) := fun n => by
    have := (hW n).2.1; rw [h0.η₀_eq] at this
    exact isOrth_whiten (C.wh_whiten n C.η₀) this
  have hBη := F.beta_eq_of_deriv (η := η) C.Sig C.dSig V (fun n u => (hW n).2.2 u η)
    (fun n a => h0.deriv n η a) h.envE
  have hB0 := F.beta_eq_of_deriv (η := F.η₀) C.Sig C.dSig V (fun n u => (hW n).2.2 u F.η₀)
    (fun n a => h0.deriv n F.η₀ a) (by
      filter_upwards [h0.loc.2.2.2 0] with n hn
      exact hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl)
  have hS : ∀ n, C.W n η * (C.W n η)ᵀ = cj (C.wh n C.η₀ * V n) (1 + F.Eeta n η) := fun n => by
    rw [C.W_mul_transpose, FinRep.Eeta, ← (hW n).2.2 0 η, cj, conj_cancel (hW n).1]
  have hWD : ∀ n a, C.W n η * C.Dw n η a * (C.W n η)ᵀ = C.wh n C.η₀ * C.dSig n η a * (C.wh n C.η₀)ᵀ :=
    fun n a => by
      have hu := C.isUnit_det_wh n η
      have hu' : IsUnit ((C.wh n η)⁻¹).det := by rw [det_nonsing_inv]; exact hu.ringInverse
      have e : C.Dw n η a = ((C.wh n η)⁻¹)⁻¹ * C.dSig n η a * (((C.wh n η)⁻¹)⁻¹)ᵀ := by
        rw [nonsing_inv_nonsing_inv _ hu]; rfl
      rw [e, CovData.W, conj_cancel hu']
  obtain ⟨hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_conj F hC (fun n => C.wh n C.η₀ * V n) hQ
    (fun n => C.W n η) (fun n a => C.Dw n η a) (fun n a => C.Dw n C.η₀ a) (fun n => C.isUnit_det_W n η) hS
    (by
      filter_upwards [hBη] with n hn a
      rw [hWD, ← hn a, cj, conj_cancel (hW n).1])
    (by
      filter_upwards [hB0] with n hn a
      show C.wh n C.η₀ * C.dSig n C.η₀ a * (C.wh n C.η₀)ᵀ = _
      rw [show F.D n a = F.Beta n a F.η₀ from rfl, ← hn a, cj, conj_cancel (hW n).1, h0.η₀_eq])
  exact ⟨hlan.1, hspec, htrF, htrM, hshift, hΔ, hlan.2⟩

/-- **The field `b` from the paper's hypotheses** and the two named residual hypotheses `hscore` (score remainder on
cubes, whitened Gaussian form) and `hinfo` (uniform information approximation) at every `η*` with `HypC`: the
transfer (c5) from `η₀` is derived (`c5_of_cov_eigen`) when the hypotheses of (c) hold at `η₀` (`hC0`). -/
theorem lkB_of_paperHyps {d : ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hX : IsCovExper X C)
    (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F) (hC0 : HypC X R X.η₀)
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreCubeGaussian (fun n a => C.Dw n C.η₀ a) ηs)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs) : LkB X R :=
  have hcond : ∀ η, HypC X R η → NuisCondEigen C η := fun η hH => nuisCondEigen_of_paperHyps h0
    (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η hH)
  lkB_of_cov hX hscore hinfo fun η hη T hT => c5_of_cov_eigen hX (hcond _ hC0) (hcond η hη) R hC0 hη T hT

end Paper

/-! ### Bernstein–von Mises (`thm:lk-main`(f)) for the Gaussian experiment (`MLEJets.GaussianF`) -/

section Gaussian

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [MeasurableSpace N] {d : ℕ}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {R : Rep q N d}

omit [MeasurableSpace N] in
/-- Symmetry of `Γₙ(η₀)` and tightness of the score for the Gaussian experiment of `C` under `AllHyp`. -/
lemma symm_bddP_of_cov (hX : IsCovExper X C) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hAll : AllHyp X R U 𝒰 H H₁) :
    (∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm) ∧ AsymptoticStats.BddP (Pb X X.η₀) fun n ω => ‖X.Z n X.η₀ ω‖ := by
  refine ⟨Eventually.of_forall fun n => ?_, ?_⟩
  · rw [show X.Γ n X.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  · obtain ⟨c, K, _, hev⟩ := hAll.2.2.2.2.1.1
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)

/-- **`thm:lk-main`(f) for the Gaussian experiment of `C`** (concrete `f`): from the named residual hypotheses
(d3) (`LkD3`, `LkNuisBdd`) and (d2) (`LkD2`). -/
theorem bvmAt_of_cov (hX : IsCovExper X C) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hAll : AllHyp X R U 𝒰 H H₁) (hd3 : LkD3 X R) (hd2 : LkD2 X R) (hnuis : LkNuisBdd X R) :
    BvMAt X U H₁ :=
  bvmAt_of_lk hAll hd3 hd2 hnuis (symm_bddP_of_cov hX hAll).1 (symm_bddP_of_cov hX hAll).2

/-- **`thm:lk-main`(f), far-region statement, for the Gaussian experiment of `C`** (concrete `f_far`). -/
theorem bvmAtTV_of_cov_far (hX : IsCovExper X C) {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    {t logdet : ℕ → ℝ} (hAll : AllHyp X R Unear 𝒰 H H₁)
    (hfar : Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ X.L n u η ω}) atTop (𝓝 0))
    (ht : Tendsto (fun n => t n + logdet n) atTop atTop)
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hvol : ∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n)))
    (hd3 : LkD3 X R) (hd2 : LkD2 X R) (hnuis : LkNuisBdd X R) : BvMAtTV X U H₁ :=
  bvmAtTV_of_lk_far hAll hfar ht hUm hUnm hvol hd3 hd2 hnuis (symm_bddP_of_cov hX hAll).1
    (symm_bddP_of_cov hX hAll).2

/-- **The field `LikThm.f` for the Gaussian experiment** (`LkF`), from `LkD3`, `LkD2`, `LkNuisBdd`. -/
theorem lkF_of_cov (hX : IsCovExper X C) (hd3 : LkD3 X R) (hd2 : LkD2 X R) (hnuis : LkNuisBdd X R) : LkF X R :=
  fun _ _ _ _ hAll => bvmAt_of_cov hX hAll hd3 hd2 hnuis

/-- **The field `LikThm.f_far` for the Gaussian experiment** (`LkFFar`), from `LkD3`, `LkD2`, `LkNuisBdd`. -/
theorem lkFFar_of_cov (hX : IsCovExper X C) (hd3 : LkD3 X R) (hd2 : LkD2 X R) (hnuis : LkNuisBdd X R) :
    LkFFar X R :=
  fun _ _ _ _ _ _ _ hAll _ hfar ht hUm hUnm hvol => bvmAtTV_of_cov_far hX hAll hfar ht hUm hUnm hvol hd3 hd2 hnuis

end Gaussian

end MLEJets.Bridge
