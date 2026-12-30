import MLEJets.Bridge.ConcreteMean
import MLEJets.Bridge.P1L2Mle

/-!
# `thm:lk-main`(e) (REML and profile likelihood, unknown mean) from contrast-data inputs, without a finite representation

`MLEJets.MeanE.MeanData.likThmMean_paper` derives `thm:lk-main`(e) (`LikThmMeanCentred X R D.meanExt`: every REML and
every profile maximiser satisfies `û = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)` under every `Pξ`) from the finite structural links
(`PaperHyp0`, `RepMatches`, `AllMatches`). The `L²` route (Part 1) has no finite representation; here the same
conclusion is obtained from inputs stated on the covariance data only, so that it applies to the Part 1 model:

* `hd3_of_sigC1Contr`: (d3) of the contrast experiment from `ContrSigC1 X R Cᴬ` (`Cᴬ = AᵀΣA`, `contrCov`): the
  maximum-likelihood input `SigC1Hyp` for the contrast data (as `lkSupMatWithin_of_sigC1Hyp`, whose only use of
  `IsCovExper` was `η₀ ∈ H`);
* `hrate_of_contrInputs`: the rate of the REML (+ admissible correction) maximisers under every `Pξ`, from contiguity
  at one point of `H₁` (the image of (c3)), the Kullback–Leibler lower bound `ContrKL X R Cᴬ` and the Hilbert–Schmidt
  far bound `ContrTailHS X R Cᴬ` of the contrast data (the argument of `hrate_of_paperHyps` with the finite derivations
  of those two bounds replaced by the inputs);
* `hscore0_of_opCond`, `hinfo_of_opCond`: `Zᴬ - Z = o_P(1)`, `Γᴬ - Γ → 0` (`lem:remlfin`) from `RemlOpCond`;
* `likThmMean_of_contrInputs`: `LikThmMeanCentred X R D.meanExt` from the above and the eventual admissibility of
  the profile correction `Dpr` (input of the profile part only).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*}

namespace MeanData

/-! ### The contrast-data inputs (the maximum-likelihood inputs, stated for covariance data of another dimension)

`SigC1Hyp X R C`, `LkKLMat X R C`, `LkTailHS X R C` tie the dimension of `C` to that of the experiment `X` (their
quantifier is over `AllHyp X R`). For the contrasts `Cᴬ` (dimension `kₙ = mₙ - r₀`) the same statements are needed
under `AllHyp` of the full experiment; these are the following predicates, literally the bodies of the three
(`contrSigC1_of_sigC1Hyp` etc.: for `k = m` they are the same propositions). -/

/-- `SigC1Hyp` with the covariance data of any dimension. -/
def ContrSigC1 {k : ℕ → ℕ} {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData k q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∀ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N), AffParam H C.η₀ L →
      ∃ S' S0' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (k n) → Fin (k n) →
          ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ,
        SigC1Within (C.comp (fun p => L p + C.η₀) 0) (parSet L C.η₀ H) S' S0' ∧
          ResUnifSmall (C.comp (fun p => L p + C.η₀) 0) (stdBasis q r) (parSet L C.η₀ H)
            (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0') (resC' (C.comp (fun p => L p + C.η₀) 0) S' S0')

/-- `LkKLMat` with the covariance data of any dimension. -/
def ContrKL {k : ℕ → ℕ} {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData k q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η

/-- `LkTailHS` with the covariance data of any dimension. -/
def ContrTailHS {k : ℕ → ℕ} {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData k q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → TailHSBody C U H₁

lemma contrSigC1_of_sigC1Hyp {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d} {C : CovData m q N}
    (h : SigC1Hyp X R C) : ContrSigC1 X R C := h

lemma contrKL_of_lkKLMat {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d} {C : CovData m q N}
    (h : LkKLMat X R C) : ContrKL X R C := h

lemma contrTailHS_of_lkTailHS {d : ℕ} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d} {C : CovData m q N}
    (h : LkTailHS X R C) : ContrTailHS X R C := h

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀)
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d}

/-- **`Zᴬ(Aᵀy) - Zₙ(y) = o_P(1)` under `P₀`** (`lem:remlfin`) from `RemlOpCond`. -/
theorem hscore0_of_opCond (hX : IsCovExper X D.C) (hop : MLEJets.RemlFin.RemlOpCond D.C) :
    AsymptoticStats.ConvP (fun n => D.Pξ n 0)
      (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y) - X.Z n X.η₀ y‖) := by
  have h := MLEJets.RemlFin.convP_contrScore_sub D.C D.A_inj D.card hop
  have e : (fun n => D.Pξ n 0) = fun n => multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀) := funext D.Pξ_zero
  rw [e, hX.Z_eq, hX.η₀_eq]
  exact h

/-- **`Γᴬ - Γ → 0`** (`lem:remlfin`) from `RemlOpCond`. -/
theorem hinfo_of_opCond (hX : IsCovExper X D.C) (hop : MLEJets.RemlFin.RemlOpCond D.C) (i j : Fin q) :
    Tendsto (fun n => D.contrastCov.info n D.contrastCov.η₀ i j - X.Γ n X.η₀ i j) atTop (𝓝 0) := by
  have h := MLEJets.RemlFin.contrInfo_sub_tendsto D.C D.A_inj D.card hop i j
  rw [hX.Γ_eq, hX.η₀_eq]
  exact h

/-- **(d3) for the contrast experiment from `SigC1Hyp` of the contrast data** (`lkSupMatWithin_of_sigC1Hyp`, then
`unifQuadApproxOn_of_lkSupMatCondWithin_comp` for the Gaussian experiment of `Cᴬ`). -/
theorem hd3_of_sigC1Contr [FiniteDimensional ℝ N] (hη : D.C.η₀ = X.η₀)
    (hS : ContrSigC1 X R (contrCov D.C D.A D.A_inj)) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hAll : AllHyp X R U 𝒰 H H₁) :
    UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
      (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
      (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁ := by
  have hU := hS U 𝒰 H H₁ hAll
  obtain ⟨hP, -⟩ := hAll
  obtain ⟨-, -, -, -, hcpt, hconv, hη₀, -, hsub, -, -⟩ := hP
  have hC0 : (contrCov D.C D.A D.A_inj).η₀ ∈ H := by
    show D.C.η₀ ∈ H
    rw [hη]; exact hη₀
  obtain ⟨r, L, hL⟩ := exists_affParam hconv hcpt hC0
  obtain ⟨S', S0', hS', hU'⟩ := hU r L hL
  have hs := lkSupMatCondWithin_of_unif volume (stdBasis q r)
    (fun p (hp : p ∈ (fun p => L p + (contrCov D.C D.A D.A_inj).η₀) ⁻¹' H₁) => hsub hp) hL.convex hL.compact
    hL.interior_nonempty hS' hU'
  refine unifQuadApproxOn_of_lkSupMatCondWithin_comp (contrCov D.C D.A D.A_inj).isCovExper_toExper _ (by simp)
    ?_ hs
  intro η hη1
  obtain ⟨p, hp⟩ := hL.onto η (hsub hη1)
  exact ⟨p, by simpa [hp] using hη1, hp⟩

/-- **The rate of REML maximisers under every `Pξ` from contrast-data inputs** (the argument of
`hrate_of_paperHyps`): feasibility at `η₁ ∈ H₁` from contiguity of the full laws (`Contig.map`), the far region from
the Kullback–Leibler lower bound `ContrKL X R Cᴬ` and the Hilbert–Schmidt far bound `ContrTailHS X R Cᴬ`
(`farChaos_of_tailHSBody`) of the contrast data, transported along `y ↦ Aᵀy` (law `N(0,AᵀΣ₀A)` for every `ξ`). -/
theorem hrate_of_contrInputs (hX : IsCovExper X D.C) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hAll : AllHyp X R U 𝒰 H H₁) {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcf : Contig (Pb X η₁) (Pb X X.η₀))
    (hklA : ContrKL X R (contrCov D.C D.A D.A_inj)) (htailA : ContrTailHS X R (contrCov D.C D.A D.A_inj))
    (ξ : Fin r₀ → ℝ) {D' : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D' U H)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n ξ) U H₁ S) :
    AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n ω => ‖(S n ω).1‖) := by
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  obtain ⟨hP, -⟩ := id hAll
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  -- the contrast map and the law of the contrasts
  have hmeas : ∀ n, Measurable (D.contr n) := fun n => (D.contr n).continuous.measurable
  have hle : ∀ n (s : Set (EuclideanSpace ℝ (Fin (D.k n)))),
      D.Pξ n ξ (D.contr n ⁻¹' s) ≤ multivariateGaussian 0 (CA.Sig n 0 CA.η₀) s := fun n s => by
    have h := Measure.le_map_apply (hmeas n).aemeasurable (μ := D.Pξ n ξ) s
    rwa [D.law_contrast n ξ] at h
  have hLA : ∀ n u η y, D.LA n u η y = CA.logLik n u η (D.contr n y) := fun _ _ _ _ => rfl
  -- contiguity of the contrast laws at `η₁`, the image of (c3)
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
    obtain ⟨cL, CL, hcL, hevL⟩ := hklA U 𝒰 H H₁ hAll
    have ht : TailHSBody CA U H₁ := htailA U 𝒰 H H₁ hAll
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


/-- **`thm:lk-main`(e) (REML and profile, every `ξ`, centred at the noise) from contrast-data inputs**:
`likThmMean0_gaussian_ev` with (d3) from `ContrSigC1 X R Cᴬ`, the rate from contiguity, `ContrKL X R Cᴬ` and
`ContrTailHS X R Cᴬ`, `lem:remlfin` from `RemlOpCond`, and the eventual admissibility of `Dpr`; then the translation
`likThmMeanCentred_of_zero`. -/
theorem likThmMean_of_contrInputs [FiniteDimensional ℝ N] (hX : IsCovExper X D.C)
    (hop : MLEJets.RemlFin.RemlOpCond D.C)
    (hsigA : ContrSigC1 X R (contrCov D.C D.A D.A_inj)) (hklA : ContrKL X R (contrCov D.C D.A D.A_inj))
    (htailA : ContrTailHS X R (contrCov D.C D.A D.A_inj))
    (hcontig : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∃ η₁ ∈ H₁, Contig (Pb X η₁) (Pb X X.η₀))
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n) :
    LikThmMeanCentred X R D.meanExt :=
  D.likThmMeanCentred_of_zero (D.likThmMean0_gaussian_ev X R
    (fun _ _ _ _ hAll => D.hd3_of_sigC1Contr hX.η₀_eq.symm hsigA hAll)
    (fun U 𝒰 H H₁ hAll _ hD _ hS => by
      obtain ⟨η₁, hη₁, hc⟩ := hcontig U 𝒰 H H₁ hAll
      exact D.hrate_of_contrInputs hX hAll hη₁ hc hklA htailA 0 hD hS)
    (fun _ _ _ _ _ => D.hinfo_of_opCond hX hop) (fun _ _ _ _ _ => D.hscore0_of_opCond hX hop) hdadm)

end MeanData

end MLEJets.MeanE
