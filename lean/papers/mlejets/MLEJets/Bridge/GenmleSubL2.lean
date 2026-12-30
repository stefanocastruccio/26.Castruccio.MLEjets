import MLEJets.Bridge.P1FieldIvModel

/-!
# `thm:genmle`(b) / `thm:lk-main`(d1) for an arbitrary closed nuisance set `H₁ ⊆ H` (Part 1, `L²` route)

The chain `genmle_b_of_norming_L2 → … → genmle_paper_F5` states the maximum-likelihood clause for
`H₁ ∈ {{η*}, H}` only. `thm:lk-main`(d1) holds for every closed nonempty `H₁ ⊆ H` (the proof compares with
`Lₙ(0,η₁)` at one `η₁ ∈ H₁`, `O_P(1)` by contiguity); `thm:semipar`(c) needs `H₁ = H × {0}`, which does not
contain the truth. This file re-runs the chain with a general `H₁` (proofs as there; the field clause, the only user
of `FieldThm`, is dropped, so `FieldThm` is not an input).

* `genmle_sub_of_norming_L2` (generic experiment), `genmle_sub_P1L2F`, `genmle_sub_P1L2_wN`,
  `P1ScoreFamily.genmle_sub_P1Score`, `genmle_sub_P1Score_model`;
* **`genmle_sub_paper_F5`**: for `P : P1ScoreLocal'` with the hypotheses of `genmle_paper_F5`, every closed nonempty
  `H₁ ⊆ H` and every maximiser selection over `Θ × H₁`: `Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, `ExpandsUnder` and `AttainsAt`
  at every `η ∈ H`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.DeriveSup MLEJets.HSAnalysis

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {H₀ : Set N}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d)

/-- **(d1) + (c5) + efficiency for any closed nonempty `H₁ ⊆ H`** (`genmle_b_of_norming_L2` with general `H₁`). -/
theorem genmle_sub_of_norming_L2 [FiniteDimensional ℝ N] [MeasurableSpace N] (hX : IsCovExper M.E C)
    (h0 : P1PaperHyp0L2 C V E D Eη B H₀) (hL : P1LkL2 M.E M.R C)
    {H : Set N} (hcond : ∀ η ∈ H, P1PaperHypNuisL2 C V Eη B H₀ η)
    (hV : VerifyLemma M) (hKL : KLComparable M)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η := by
  intro H₁ hsub1 hsub2 hsub3 S hS
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hAll := allHyp_of_verify M hV hKL hid hH' hsub1 hsub2 hsub3 hel hsc hnorm
  have hS' : MaxSel (fun n u η ω => M.E.L n u η ω + (fun _ _ _ => (0 : ℝ)) n u η) (Pb M.E M.E.η₀) M.Uθ H₁ S := by
    simpa using hS
  obtain ⟨η₁, hη₁⟩ := hsub3
  have hcontig : Contig (Pb M.E η₁) (Pb M.E M.E.η₀) :=
    (c3_of_cov_eigen hX (nuisCondEigen_of_repMatL2 h0 (hcond η₁ (hsub1 hη₁)))).2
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

end Generic

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- `genmle_b_P1L2F` with general `H₁` (no `FieldThm`). -/
theorem genmle_sub_P1L2F [FiniteDimensional ℝ N] [MeasurableSpace N]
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
    (hKL : KLComparable M)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η := by
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hc0 := hC _ hid.2.2.2.1
  exact genmle_sub_of_norming_L2 M hX
    (paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC) hL
    (fun η hη => paperHypNuisL2_of_l2Rep Wh hdrm hdri hη (hBase η hη))
    (verifyLemma_p1L2 hR hdr hC2 hdens hmain hglob) hKL hel hsc hnorm hid hH'

/-- `genmle_b_P1L2_wN` with general `H₁` (no `FieldThm`). -/
theorem genmle_sub_P1L2_wN [FiniteDimensional ℝ N] [MeasurableSpace N]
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
    (hKL : KLComparable M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hid : IdentAss M H) (hH' : H ⊆ M.H') :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have I := hmain H hid.2.1 hid.2.2.1 hη₀ hH' hel hsc hnorm
  have hC0 : C.η0 ∈ H := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hη₀
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens (l2Rep_HW hγ' _) hN
  exact genmle_sub_P1L2F M hR hX hdr hC2 hdens hmain hglob
    (integrable_dSig_of_dom DrE (fun n η a => hdr n a 0 η) hdom) hC
    (fun η hη => baseB_of_symb hx hpos I hη (hFη η hη) hdr hC2 hmm hnorm.2.1) hL hKL hel hsc hnorm hid hH'

end Main


namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {hx : ∀ n, Function.Injective (x n)}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
  {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- `genmle_P1Score` with general `H₁` (no `FieldThm`). -/
theorem genmle_sub_P1Score [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hR : M.R = (P.cov K x M.Δ).toRep Wh (P.DrE M.Δ) (P.D2rE M.Δ) M.Δ P.m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hR𝒰 : ∀ n, M.𝒰 n ⊆ 𝒰 n ∧ M.𝒰θ n ⊆ 𝒰 n) (hRH : M.H' ⊆ Hs) (hH' : M.H' ⊆ P.H')
    (h𝒰 : ∀ n, ∀ u ∈ M.𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U) (h𝒰θ : ∀ n, ∀ u ∈ M.𝒰θ n, p3Loc P.θ0 (M.Δ n) u ∈ P.U)
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n)
    (hballsθ : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰θ n)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    (hP : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀)
    (hL : P1LkL2 M.E M.R ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    (hKL : KLComparable M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH : H ⊆ M.H') :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).1) (hHcH.trans hRH))
  have hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧
        P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰θ H :=
    fun H H₁ h1 h2 h3 h4 h5 h6 h7 h8 => ⟨hP H H₁ h1 h2 h3 h4 h5 h6 h7 h8,
      P.symbInputs M K x hΔ0 hCs1 hCs h𝒰θ (h2.trans hH') hballsθ hL2
        (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).2) (h2.trans hRH))⟩
  have hN : ∀ η ∈ H, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hH hη))
  have hFη : ∀ η ∈ H, ∀ n, (P.cov K x M.Δ).F n 0 η = (P.cov K x M.Δ).F 0 0 η :=
    fun η _ n => P.hFη K x M.Δ η n
  exact genmle_sub_P1L2_wN (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hR hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain hglob (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN hFη hL hKL hΓ hΔ hpsd hJ
    hel hsc hinfo hid hH

end P1ScoreFamily

section GenmleModel

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- `genmle_P1Score_model` with general `H₁` (no `FieldThm`). -/
theorem genmle_sub_P1Score_model [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hL : P1LkL2 (𝓜).E (𝓜).R ((P.cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (𝓜).Δ)))
    (hKL : KLComparable (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hP : ∀ H H₁ : Set N, IdentAss (𝓜) H → H ⊆ (𝓜).H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → (𝓜).Ellip →
      (𝓜).ScoreA → Norming (𝓜) → HypP (𝓜).Uθ (𝓜).𝒰θ H H₁ (𝓜).E.η₀ :=
    fun H H₁ hI _ h1 h2 h3 _ _ hN => ⟨P.locSet_convex _ P.U_convex, P.balls_locSet hN.2.1 hUn,
      P.balls_locSet hN.2.1 hΘ, P.cubeHull_locSet hN.2.1 hΘU, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
      h1, h2, h3⟩
  exact P.genmle_sub_P1Score (𝓜) (K := K) (x := x) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => ⟨subset_rfl, subset_rfl⟩) subset_rfl subset_rfl (fun _ _ hu => hu) (fun _ _ hu => hu) hballs hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hP hL hKL hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo hid hH

end GenmleModel

section GenmleSubF5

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

/-- **`thm:lk-main`(d1) + (c5) + efficiency for `P : P1ScoreLocal'`, the paper's assumptions, any closed nonempty
`H₁ ⊆ H`** (the hypotheses of `genmle_paper_F5`): every maximiser selection over `Θ × H₁` has
`Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`, expands under every `P_{ϑ₀,η}`, `η ∈ H`, and attains the bound there. -/
theorem genmle_sub_paper_F5 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hinfo' : InfoAss (𝓜t) := hinfo
  have hsig := (Pe).sigC1Hyp_model hx hJ hD hxD hK hU hKt hγd hinfo'
  have htail := (Pe).lkTailHS_model hx hJ hD hxD hK hU hKt hγd hinfo'
  have hH' : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  exact genmle_sub_P1Score_model (Pe) hx hD hxD hK hΘ hΘU' hKt hγd hinfo
    ⟨hsig, P1ScoreFamily.lkKLMat_model (Pe) K x hx hD hxD, htail⟩
    (P1ScoreFamily.klComparable_model (Pe) K x hx Θ Dset _) hid hH'

end GenmleSubF5

end MLEJets.Bridge
