import MLEJets.Bridge.P1L2Hyp

/-!
# Part 1: `thm:genmle`(b) on the `L²` route without `LikThm`

`genmle_b_P1L2` kept the whole named theorem `LikThm` (fields `d1`, `c5` used). Here:

* `lkSupMatWithin_of_resUnif_sig` (no `FinRep`): `LkResUnif` and the `C¹` regularity of `Σₙ` along every affine
  parametrization of `H` (`SigC1Hyp`, the `L²` replacement of `AllMatches.reg` + the whitening of `PaperHyp0`) give
  `LkSupMatWithin`, hence (d3).
* `P1LkL2`: the `L²` analogue of `AllMatches` for the maximum-likelihood part: `LkResUnif`, `SigC1Hyp`, `LkKLMat`,
  `LkTailHS` (statements about the covariance data `C`, the experiment and the skeleton's `R`; no `FinRep`).
* `genmle_b_of_norming_L2`, `genmle_b_L2`: `thm:genmle`(b) for the Gaussian experiment of `C` from `P1PaperHyp0L2`,
  `P1PaperHypNuisL2` at every `η ∈ H` and `P1LkL2`: (d1) by `lkD1_of_cov` (d3 above, rate `lkRate_of_cov_far` with
  contiguity from `NuisCondEigen`), (c5) by `c5_of_cov_eigen`, efficiency by `c5_attains_of_cov_eigen`.
* `genmle_b_P1L2F`: the same on the concrete Part 1 model (`C.toCovData`, `C.l2Rep`), with `pa-lem:verify` derived
  (`verifyLemma_p1L2`) and the `L²` hypotheses of (a), (c) (`HypCM`, `BaseB`) as in `genlan_P1L2`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.DeriveSup MLEJets.HSAnalysis

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`C¹` regularity of `Σₙ` along affine parametrizations of `H`** (the regularity side of (E): `Σₙ(u,ψ p)` has
continuous derivative fields within every `K_T = [-T,T]^q × ψ⁻¹(H)`): for every admissible `(U,𝒰,H,H₁)` and every
affine parametrization `ψ p = L p + η₀` of `H`, there are `C¹` derivative fields (`SigC1Within`). -/
def SigC1Hyp (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∀ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N), AffParam H C.η₀ L →
      ∃ S' S0' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
          ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ,
        SigC1Within (C.comp (fun p => L p + C.η₀) 0) (parSet L C.η₀ H) S' S0' ∧
          ResUnifSmall (C.comp (fun p => L p + C.η₀) 0) (stdBasis q r) (parSet L C.η₀ H)
            (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0') (resC' (C.comp (fun p => L p + C.η₀) 0) S' S0')

/-- **`LkResUnif` and `C¹` fields give `SigC1Hyp`** (the residual estimate holds for every pair of `C¹` fields). -/
theorem sigC1Hyp_of_resUnif {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d}
    {C : CovData m q N} (hres : LkResUnif X R C)
    (hS : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∀ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N), AffParam H C.η₀ L →
        ∃ S' S0' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
            ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ,
          SigC1Within (C.comp (fun p => L p + C.η₀) 0) (parSet L C.η₀ H) S' S0') : SigC1Hyp X R C := by
  intro U 𝒰 H H₁ hAll r L hL
  obtain ⟨S', S0', h⟩ := hS U 𝒰 H H₁ hAll r L hL
  exact ⟨S', S0', h, hres U 𝒰 H H₁ hAll r L hL S' S0' h⟩

/-- **`LkSupMatWithin` from `SigC1Hyp`** (no `FinRep`; as `lkSupMatWithin_of_resUnif`, with the regularity of
`AllMatches.reg` and the whitening of `PaperHyp0` replaced by `SigC1Hyp`). -/
theorem lkSupMatWithin_of_sigC1Hyp [FiniteDimensional ℝ N] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} {R : Rep q N d} (hX : IsCovExper X C) (hS : SigC1Hyp X R C) : LkSupMatWithin X R C := by
  intro U 𝒰 H H₁ hAll
  have hU := hS U 𝒰 H H₁ hAll
  obtain ⟨hP, -⟩ := hAll
  obtain ⟨-, -, -, -, hcpt, hconv, hη₀, -, hsub, -, -⟩ := hP
  have hC0 : C.η₀ ∈ H := hX.η₀_eq ▸ hη₀
  obtain ⟨r, L, hL⟩ := exists_affParam hconv hcpt hC0
  obtain ⟨S', S0', hS', hU'⟩ := hU r L hL
  refine ⟨r, L, (fun p => L p + C.η₀) ⁻¹' H₁, parSet L C.η₀ H, _, _, _, ?_,
    lkSupMatCondWithin_of_unif volume (stdBasis q r) (fun p hp => hsub hp) hL.convex hL.compact
      hL.interior_nonempty hS' hU'⟩
  intro η hη1
  obtain ⟨p, hp⟩ := hL.onto η (hsub hη1)
  exact ⟨p, by simpa [hp] using hη1, hp⟩

/-- **The `L²` analogue of `AllMatches` for maximum likelihood** (statements about `C`, `X`, `R` only): the
residual estimate with `C¹` fields (`SigC1Hyp`, from `LkResUnif`, `sigC1Hyp_of_resUnif`), the Kullback–Leibler lower
bound (`LkKLMat`), the Hilbert–Schmidt growth and lattice tail (`LkTailHS`). -/
structure P1LkL2 (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) :
    Prop where
  sig : SigC1Hyp X R C
  kl : LkKLMat X R C
  tail : LkTailHS X R C

variable {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {H₀ : Set N}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **The rate with contiguity at one point of `H₁`** (`lkRate_of_cov_far`, whose proof uses contiguity only at a
chosen `η₁ ∈ H₁`, stated pointwise). -/
theorem bddP_maxSel_of_cov_far_at {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} [NormedAddCommGroup N]
    [NormedSpace ℝ N] {R : Rep q N d} (hX : IsCovExper X C) (hkl : LkKLMat X R C) (hfar : LkFarChaos X R C)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R U 𝒰 H H₁) {η₁ : N} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (Pb X η₁) (Pb X X.η₀)) {D : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D U H)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S) :
    AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖(S n ω).1‖) := by
  have hP := hAll.1
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hfeasL : BddBelowP (Pb X X.η₀) (fun n ω => X.L n 0 η₁ ω) :=
    bddBelowP_of_contig hcontig (pb_logLik_lt_le hX η₁)
  obtain ⟨CD, hCD⟩ := hD.1
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hPb : ∀ n, Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := fun n => by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  refine bddP_of_maxSel_far h0 hη₁ ?_ ?_ hS
  · intro ε hε
    obtain ⟨M, hM⟩ := hfeasL ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM, h0] with n hn hn0
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have := (abs_le.1 (hCD n 0 hn0 η₁ (hH₁H hη₁))).1
    linarith
  · intro M ε hε
    obtain ⟨c, C₀, hc, hkl'⟩ := hkl U 𝒰 H H₁ hAll
    obtain ⟨T, hT⟩ := hfar U 𝒰 H H₁ hAll (c / 2) (half_pos hc) ε hε
    refine ⟨max T (Real.sqrt (2 * (M + CD + C₀) / c)), ?_⟩
    filter_upwards [hT, hkl'] with n hn hkn
    rw [hPb]
    refine le_trans (measure_mono fun y hy => ?_) hn
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hy
    refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
    have hsq := (le_max_right _ _).trans_lt hTu
    have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
    have hsq' : 2 * (M + CD + C₀) / c < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
    have hsq'' : 2 * (M + CD + C₀) < c * ‖u‖ ^ 2 := by
      rw [div_lt_iff₀ hc] at hsq'; linarith
    have hL := C.logLik_eq_chaos_sub_kl n u η y
    rw [hX.L_eq] at hMu
    have hk := hkn u hu η (hH₁H hη)
    have hDb := (abs_le.1 (hCD n u hu η (hH₁H hη))).2
    refine le_trans ?_ (le_abs_self _)
    nlinarith

/-- **`thm:genmle`(b) with `Norming` supplied, `L²` route, no `LikThm`**: as `genmle_b_of_norming_paper`, with
`PaperHyp0`, `RepMatches`, `AllMatches` replaced by `P1PaperHyp0L2`, `P1PaperHypNuisL2` at every `η ∈ H` and
`P1LkL2`. (d1): `d1_of_unifQuadApproxOn` with (d3) from `SigC1Hyp` and the rate from `LkKLMat`, `LkTailHS` and
contiguity at a point of `H₁` (`NuisCondEigen`); (c5) `c5_of_cov_eigen`; efficiency `c5_attains_of_cov_eigen`. -/
theorem genmle_b_of_norming_L2 [FiniteDimensional ℝ N] [MeasurableSpace N] (hX : IsCovExper M.E C)
    (h0 : P1PaperHyp0L2 C V E D Eη B H₀) (hL : P1LkL2 M.E M.R C)
    {H : Set N} (hcond : ∀ η ∈ H, P1PaperHypNuisL2 C V Eη B H₀ η)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hAllH := allHyp_of_verify M hV hKL hid hH' subset_rfl hid.2.1.isClosed ⟨_, hη₀⟩ hel hsc hnorm
  refine ⟨fun H₁ hH₁ S hS => ?_, fun hd S hS => hF.iv _ _ H H hd (hFH hel hsc) hAllH S hS⟩
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  have hAll := allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm
  have hS' : MaxSel (fun n u η ω => M.E.L n u η ω + (fun _ _ _ => (0 : ℝ)) n u η) (Pb M.E M.E.η₀) M.Uθ H₁ S := by
    simpa using hS
  obtain ⟨η₁, hη₁⟩ := hsub.2.2
  have hcontig : Contig (Pb M.E η₁) (Pb M.E M.E.η₀) :=
    (c3_of_cov_eigen hX (nuisCondEigen_of_repMatL2 h0 (hcond η₁ (hsub.1 hη₁)))).2
  have hrate := bddP_maxSel_of_cov_far_at hX hL.kl (lkFarChaos_of_lkTailHS hL.tail) hAll hη₁ hcontig
    (dAdm_zero _ _) hS'
  have hd3 := lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_sigC1Hyp hX hL.sig)
  have hEig : EigBdd (fun n => M.E.Γ n M.E.η₀) := hAll.2.2.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n M.E.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (M.E.Γ n M.E.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show M.E.Γ n M.E.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  have hexp := d1_of_unifQuadApproxOn hAll.1.2.2.2.2.2.2.2.2.1 hAll.1.2.2.1 (dAdm_zero _ _) hS'
    (hd3 _ _ H H₁ hAll) hZ hrate hEig hsymm
  refine ⟨hexp, fun η hη => ?_⟩
  have hc0 := hAll.hypC hη₀
  have hcη := hAll.hypC hη
  have hη' := nuisCondEigen_of_repMatL2 h0 (hcond η hη)
  have hT := c5_of_cov_eigen hX (nuisCondEigen_of_repMatL2 h0 (hcond _ hη₀)) hη' M.R hc0 hcη _ hexp
  exact ⟨hT, c5_attains_of_cov_eigen hX (gaussCond0_of_repMatL2 h0) hη' M.R hcη hT⟩

/-- **`thm:genmle`(b), `L²` route, no `LikThm`** (`ass:info` gives `Norming`, `info_norming`). -/
theorem genmle_b_L2 [FiniteDimensional ℝ N] [MeasurableSpace N] (hX : IsCovExper M.E C)
    (h0 : P1PaperHyp0L2 C V E D Eη B H₀) (hL : P1LkL2 M.E M.R C)
    {H : Set N} (hcond : ∀ η ∈ H, P1PaperHypNuisL2 C V Eη B H₀ η)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_of_norming_L2 M hX h0 hL hcond hV hKL hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hid hH' hFH hηs

end Generic

/-! ### The concrete Part 1 model -/

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- **`thm:genmle`(b) for the Part 1 model on an arbitrary design, `L²` route, without `LikThm`** (replaces
`genmle_b_P1L2`): `pa-lem:verify` derived (`verifyLemma_p1L2`), the hypotheses of (a), (c) in `L²` form for
`C.l2Rep` (`HypCM` and (B) at every `η ∈ H`), and the maximum-likelihood inputs `P1LkL2` (`SigC1Hyp`, `LkKLMat`,
`LkTailHS`) in place of `LikThm`. -/
theorem genmle_b_P1L2F [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ} {H : Set N}
    (hC : ∀ η ∈ H, (C.l2Rep Wh DrE D2rE Me).HypCM w C₀ d' η) (hBase : ∀ η ∈ H, BaseB C DrE D2rE η)
    (hL : P1LkL2 M.E M.R (C.toCovData hx hpos DrE))
    (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hc0 := hC _ hid.2.2.2.1
  exact genmle_b_L2 M hX (paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC) hL
    (fun η hη => paperHypNuisL2_of_l2Rep Wh hdrm hdri hη (hBase η hη))
    (verifyLemma_p1L2 hR hdr hC2 hdens hmain hglob) hKL hF hΓ hΔ hpsd hJ hel hsc hinfo hid hH' hFH hηs

/-- **`thm:genmle`(b) for the Part 1 model, `HypCM`, (B) and the integrability derived** (as `genlan_P1L2_wN`, on the
nuisance set `H` of `ass:ident`, with `Hc := H`): `HypCM` on `H` from the symbolic inputs (`l2Rep_hypCM`, nuisance
envelope `w_{γ'}`, `2γ' > d`), (B) on `H` from `f_{ϑ₀,η}` independent of `n` (`baseB_of_symb`), the integrability of
`f₀∂_{u_a}r_{0,η}` from the local domination (`integrable_dSig_of_dom`). Remaining likelihood inputs: `P1LkL2`,
`KLComparable`, (N) `HN1seg` on `H`. -/
theorem genmle_b_P1L2_wN [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') {H : Set N}
    (hN : ∀ η ∈ H, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg (wN γ') η)
    (hFη : ∀ η ∈ H, ∀ n, C.F n 0 η = C.F 0 0 η)
    (hL : P1LkL2 M.E M.R (C.toCovData hx hpos DrE))
    (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have I := hmain H hid.2.1 hid.2.2.1 hη₀ hH' hel hsc hnorm
  have hC0 : C.η0 ∈ H := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hη₀
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens (l2Rep_HW hγ' _) hN
  exact genmle_b_P1L2F M hR hX hdr hC2 hdens hmain hglob
    (integrable_dSig_of_dom DrE (fun n η a => hdr n a 0 η) hdom) hC
    (fun η hη => baseB_of_symb hx hpos I hη (hFη η hη) hdr hC2 hmm hnorm.2.1) hL hKL hF hΓ hΔ hpsd hJ hel hsc
    hinfo hid hH' hFH hηs

end Main

end MLEJets.Bridge
