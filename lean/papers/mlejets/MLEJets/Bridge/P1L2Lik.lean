import MLEJets.Bridge.RepMatEntry
import MLEJets.Bridge.ComposePart1
import MLEJets.Bridge.P1L2VerifyLink

/-!
# Part 1: the `L²` likelihood route (gap L1) and `thm:genlan` without `LikThm`

The Part 1 analogue of the Part 3 `L²` route (`P3PaperHyp0L2`, `RepMatConcl`, `p3GaussCond0_of_repMat`,
`nuisCondEigen_of_repMat`):

* `P1PaperHyp0L2 C V E D Eη B H`: the paper's hypotheses at the truth for covariance data `C : CovData`, with the
  matrix conclusions of (a), (c) recorded as `RepMatConcl` (no `FinRep`); `gaussCond0_of_repMatL2`.
* `P1PaperHypNuisL2 C V Eη B H η`: those of (c) at `η` (with (B) at `η`); `nuisCondEigen_of_repMatL2`.
* `genlan_of_norming_L2`, `genlan_L2`: the conclusions of `thm:genlan` for the Gaussian experiment of `C`, with
  `LikThm` replaced by these two (Hájek–Le Cam `a_lam` derived, `lamAt_η₀_of_cov`).
* Concrete Part 1 data on an arbitrary design (`P1CovData`, `L²(f₀dω)` representation `C.l2Rep`):
  `P1CovData.toCovData` (`Σₙ(u,η) = ∫cos⟨ω,x_s−x_t⟩f_{u,η}`, positive definite on distinct points,
  `Σ'ₐ(η) = ∫cos⟨ω,x_s−x_t⟩ f₀∂_{u_a}r_{0,η}`), `P1CovData.rebase` (the data re-based at `η`, for (B)),
  `paperHyp0L2_of_l2Rep` and `paperHypNuisL2_of_l2Rep` (from the `L²` forms `LocalM`, `Reg`, `HypCM` of
  `sec:lk-hyp` for `C.l2Rep`), `P1CovData.model` (the model whose experiment is the Gaussian experiment of `C` and
  whose representation is `C.toRep`).
* `genlan_P1L2`: `thm:genlan` on that model, `pa-lem:verify` derived (`verifyLemma_p1L2`), no `LikThm`;
  `genmle_b_P1L2`: `thm:genmle`(b) on that model, `pa-lem:verify` derived, `LikThm` kept.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### Generic: the paper's hypotheses in `RepMatConcl` form for `CovData` -/

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- **`PaperHyp0` with `FinRep` replaced by `RepMatConcl`** (Part 1 analogue of `P3PaperHyp0L2`): `Vₙ` whitens
`Σₙ(0,η₀)`, `Vₙ⁻¹Σₙ(u,η₀)Vₙ⁻ᵀ = I + Eₙ(u)`, eventually `Vₙ⁻¹Σ'ₐ(η₀)Vₙ⁻ᵀ = Dₙₐ`, and the matrix-level
conclusions `RepMatConcl E D Eη B H` of (a) and (c). -/
structure P1PaperHyp0L2 (C : CovData m q N) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ) (B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (H : Set N) : Prop where
  whitens : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = C.Sig n 0 C.η₀
  rep : ∀ n u, (V n)⁻¹ * C.Sig n u C.η₀ * ((V n)⁻¹)ᵀ = 1 + E n u
  repD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n C.η₀ a * ((V n)⁻¹)ᵀ = D n a
  concl : RepMatConcl E D Eη B H

/-- **`PaperHypNuis` with `FinRep` replaced by `RepMatConcl`** at `η` (Part 1 analogue of `P3PaperHypNuisL2`):
`η ∈ H`; `Vₙ⁻¹Σₙ(0,η)Vₙ⁻ᵀ = I + E_{0,η}`, eventually `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)`; and (B) at `η`: a whitening `V'`
of `Σₙ(0,η)` in whose coordinates `E'`, `D'` satisfy the (a)-part of `RepMatConcl`. -/
structure P1PaperHypNuisL2 (C : CovData m q N) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ) (B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (H : Set N) (η : N) : Prop where
  mem : η ∈ H
  repη : ∀ n, (V n)⁻¹ * C.Sig n 0 η * ((V n)⁻¹)ᵀ = 1 + Eη n η
  repB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n η a * ((V n)⁻¹)ᵀ = B n a η
  lanη : ∃ (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Eη' : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (B' : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = C.Sig n 0 η) ∧
    (∀ n u, (V' n)⁻¹ * C.Sig n u η * ((V' n)⁻¹)ᵀ = 1 + E' n u) ∧
    (∀ᶠ n in atTop, ∀ a, (V' n)⁻¹ * C.dSig n η a * ((V' n)⁻¹)ᵀ = D' n a) ∧
    RepMatConcl E' D' Eη' B' ∅

variable {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {H : Set N}

/-- **`GaussCond0` from `RepMatConcl`** (as `gaussCond0_of_paperHyps`, no `FinRep`). -/
theorem gaussCond0_of_repMatL2 (h : P1PaperHyp0L2 C V E D Eη B H) : GaussCond0 C := by
  obtain ⟨hlan, hn⟩ := lanCond_of_rep_rm h.concl (fun n u => C.Sig n u C.η₀) (fun n a => C.dSig n C.η₀ a) V
    (fun n => C.wh n C.η₀) h.whitens h.rep h.repD (fun n => C.wh_whiten n C.η₀)
  exact ⟨hlan, hn⟩

/-- **`NuisCondEigen` from `RepMatConcl`** (as `nuisCondEigen_of_paperHyps`, no `FinRep`). -/
theorem nuisCondEigen_of_repMatL2 (h0 : P1PaperHyp0L2 C V E D Eη B H) {η : N}
    (hη : P1PaperHypNuisL2 C V Eη B H η) : NuisCondEigen C η := by
  obtain ⟨E', D', V', Eη', B', hV', hrep', hrepD', hR'⟩ := hη.lanη
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_rm hR' (fun n u => C.Sig n u η) (fun n a => C.dSig n η a) V'
    (fun n => C.wh n η) hV' hrep' hrepD' (fun n => C.wh_whiten n η)
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_rm h0.concl hη.mem (fun n => C.Sig n 0 C.η₀)
    (fun n => C.Sig n 0 η) (fun n a => C.dSig n C.η₀ a) (fun n a => C.dSig n η a) V
    (fun n => C.wh n C.η₀) (fun n => C.wh n η) h0.whitens hη.repη h0.repD hη.repB
    (fun n => C.wh_whiten n C.η₀) (fun n => C.wh_whiten n η)
    (fun n => C.W n η) (fun n a => C.Dw n η a) (fun n a => C.Dw n C.η₀ a) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  exact ⟨hlan, hspec, htrF, htrM, hshift, hΔ, hnD⟩

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d)

/-- **`thm:genlan` chain with `Norming` supplied, `L²` route**: as `genlan_of_norming_paper`, with `PaperHyp0`,
`RepMatches` replaced by `P1PaperHyp0L2` and `P1PaperHypNuisL2` at every `η ∈ H`. No `LikThm`. -/
theorem genlan_of_norming_L2 (hX : IsCovExper M.E C) (h0 : P1PaperHyp0L2 C V E D Eη B H)
    {H₂ Hc : Set N} (hcond : ∀ η ∈ H₂, P1PaperHypNuisL2 C V Eη B H η)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) := by
  have hc := hypC_of_verify M hV hel hsc hnorm hHc hη₀
  have hloc : Local M.E M.R := (hc _ hη₀).1
  have g0 := gaussCond0_of_repMatL2 h0
  have hA := partA_of_cov hX g0
  refine ⟨⟨hA.1, hA.2.1, hA.2.2, lamAt_η₀_of_cov hX g0⟩,
    fun η hη => ⟨c1_of_cov_eigen hX g0 (nuisCondEigen_of_repMatL2 h0 (hcond η hη)) M.R (hc η hη),
      c2_of_cov_eigen hX (nuisCondEigen_of_repMatL2 h0 (hcond η hη)) M.R (hc η hη),
      c3_of_cov_eigen hX (nuisCondEigen_of_repMatL2 h0 (hcond η hη))⟩,
    fun hd => ⟨hF.ii hd hloc, hF.iii H₂ hd (hFH hel hsc) hc⟩⟩

/-- **`thm:genlan`, `L²` route**: as `genlan_paper`, with `ass:info` giving `Norming` (`info_norming`). -/
theorem genlan_L2 (hX : IsCovExper M.E C) (h0 : P1PaperHyp0L2 C V E D Eη B H)
    {H₂ Hc : Set N} (hcond : ∀ η ∈ H₂, P1PaperHypNuisL2 C V Eη B H η)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) :=
  genlan_of_norming_L2 M hX h0 hcond hV hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hHc hη₀ hFH

end Generic

/-! ### Concrete: Part 1 covariance data on an arbitrary design, `L²(f₀dω)` representation -/

section Concrete

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1CovData

variable (C : P1CovData q N d)

/-- `Σ'ₐ(η) = (∫cos⟨ω,x_s−x_t⟩ ∂_{u_a}r_{0,η}(ω) f₀(ω) dω)_{st}`: the `u_a`-derivative of `Σₙ(u,η)` at `u = 0`
(`f_{u,η} = f₀(1 + r_{u,η})`). -/
noncomputable def dSigE (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ)
    (η : N) (a : Fin q) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  specCov volume (C.x n) (fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)

/-- **The covariance data of the Gaussian experiment on the design**: `Σₙ(u,η) = C.Sig`, positive definite on
distinct points (`specCov_posDef`), `Σ'ₐ = C.dSigE`, `η₀ = C.η0`. -/
noncomputable def toCovData (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) : CovData C.K q N where
  Sig := C.Sig
  dSig := C.dSigE DrE
  η₀ := C.η0
  Sig_pd n u η := specCov_posDef (hx n) (C.F_int n u η) (hpos n u η)
  dSig_symm _ _ _ := specCov_symm _ _

/-- **The data re-based at `η`** (for (B) at `η`): the same design and family, base point `(ϑ₀,η)`,
`f_{ϑ₀,η} = fη`. -/
abbrev rebase (η : N) (fη : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ∀ n, C.F n 0 η = fη) (hpos : ∀ ω, 0 < fη ω)
    (hm : Measurable fη) : P1CovData q N d :=
  { C with η0 := η, f0 := fη, F_zero := hF, f0_pos := hpos, f0_meas := hm }

/-- The derivative fields in the coordinates re-based at `η`: `r' = f_{u,η'}/fη − 1 = (f₀/fη)(1 + r) − 1`, so
`∂r' = (f₀/fη)∂r`. -/
noncomputable def scaleD {X Y : Type*} (f0 fη : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dr : X → Y → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) :
    X → Y → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ) :=
  fun z y ω => (f0 ω / fη ω) • Dr z y ω

/-- **(B) at `η`, `L²` form**: `f_{ϑ₀,η} = fη` (independent of `n`, positive, measurable), a whitening of
`Σₙ(0,η)`, and the local hypotheses `LocalM` and the regularity `Reg` of the re-based representation. -/
def BaseB (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (η : N) : Prop :=
  ∃ (fη : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ∀ n, C.F n 0 η = fη) (hpos : ∀ ω, 0 < fη ω) (hm : Measurable fη)
    (Wh' : (C.rebase η fη hF hpos hm).Whitening) (Me' : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ),
    ((C.rebase η fη hF hpos hm).l2Rep Wh' (fun n => scaleD C.f0 fη (DrE n))
      (fun n a => scaleD C.f0 fη (D2rE n a)) Me').LocalM ∧
    ((C.rebase η fη hF hpos hm).l2Rep Wh' (fun n => scaleD C.f0 fη (DrE n))
      (fun n a => scaleD C.f0 fη (D2rE n a)) Me').Reg

variable {C}
variable {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ}

/-- `W⁻¹Σ'ₐ(η)W⁻ᵀ = Π∂_{u_a}R_{0,η}Π` in the coordinates of `C.l2Rep` (`l2Mat_csBasis`). -/
theorem whiten_dSigE (Wh : C.Whitening)
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (n : ℕ) (η : N) (a : Fin q) :
    (Wh.W n)⁻¹ * C.dSigE DrE n η a * ((Wh.W n)⁻¹)ᵀ = (C.l2Rep Wh DrE D2rE Me).Beta n a η :=
  (l2Mat_csBasis (fun ω => (C.f0_pos ω).le) C.f0_meas (hdrm n η a).aestronglyMeasurable (hdri n η a) (C.x n)
    (Wh.W n)⁻¹).symm

/-- **`P1PaperHyp0L2` for the Part 1 data on the design**, from the `L²` local hypotheses `LocalM`, the regularity
`Reg` and the hypotheses of (c) `HypCM` at every `η ∈ H` of `C.l2Rep` (`L2Rep.repMatConcl`); the whitening equations
are proved (`l2Rep_whitens`, `whiten_dSigE`). -/
theorem paperHyp0L2_of_l2Rep (Wh : C.Whitening)
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ} {H : Set N}
    (hL : (C.l2Rep Wh DrE D2rE Me).LocalM) (hR : (C.l2Rep Wh DrE D2rE Me).Reg)
    (hC : ∀ η ∈ H, (C.l2Rep Wh DrE D2rE Me).HypCM w C₀ d' η) :
    P1PaperHyp0L2 (C.toCovData hx hpos DrE) Wh.W (C.l2Rep Wh DrE D2rE Me).E (C.l2Rep Wh DrE D2rE Me).D
      (C.l2Rep Wh DrE D2rE Me).Eeta (C.l2Rep Wh DrE D2rE Me).Beta H where
  whitens n := ⟨Wh.unit n, Wh.eq n⟩
  rep n u := ((l2Rep_whitens (Wh := Wh) DrE D2rE Me) n).2.2 u C.η0
  repD := Eventually.of_forall fun n a => whiten_dSigE Wh hdrm hdri n C.η0 a
  concl := L2Rep.repMatConcl _ hL hR hC

/-- **`P1PaperHypNuisL2` at `η ∈ H` for the Part 1 data on the design**: the whitening equations at `η` are proved,
and (B) at `η` (`BaseB`: the re-based representation with `LocalM`, `Reg`) gives `lanη`
(`L2Rep.repMatConcl` with `H = ∅`). -/
theorem paperHypNuisL2_of_l2Rep (Wh : C.Whitening)
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {H : Set N} {η : N} (hη : η ∈ H) (hB : BaseB C DrE D2rE η) :
    P1PaperHypNuisL2 (C.toCovData hx hpos DrE) Wh.W (C.l2Rep Wh DrE D2rE Me).Eeta
      (C.l2Rep Wh DrE D2rE Me).Beta H η := by
  obtain ⟨fη, hF, hp, hm, Wh', Me', hL', hR'⟩ := hB
  have hgw : ∀ n a, (fun ω => ((C.f0 ω / fη ω) • DrE n 0 η ω) (Pi.single a 1) * fη ω) =
      fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω := fun n a => by
    funext ω
    show C.f0 ω / fη ω * DrE n 0 η ω (Pi.single a 1) * fη ω = _
    field_simp [(hp ω).ne']
  refine ⟨hη, fun n => ((l2Rep_whitens (Wh := Wh) DrE D2rE Me) n).2.2 0 η,
    Eventually.of_forall fun n a => whiten_dSigE Wh hdrm hdri n η a, ?_⟩
  let R' := (C.rebase η fη hF hp hm).l2Rep Wh' (fun n => scaleD C.f0 fη (DrE n))
    (fun n a => scaleD C.f0 fη (D2rE n a)) Me'
  have hrep : ∀ n u, (Wh'.W n)⁻¹ * C.Sig n u η * ((Wh'.W n)⁻¹)ᵀ = 1 + R'.E n u := fun n u =>
    ((l2Rep_whitens (Wh := Wh') (fun n => scaleD C.f0 fη (DrE n)) (fun n a => scaleD C.f0 fη (D2rE n a)) Me')
      n).2.2 u η
  have hD : ∀ n a, (Wh'.W n)⁻¹ * C.dSigE DrE n η a * ((Wh'.W n)⁻¹)ᵀ = R'.D n a := fun n a => by
    have hl := l2Mat_csBasis (μ := volume) (fun ω => (hp ω).le) hm
      (g := fun ω => ((C.f0 ω / fη ω) • DrE n 0 η ω) (Pi.single a 1))
      (((C.f0_meas.div hm).mul (hdrm n η a)).aestronglyMeasurable :)
      (by rw [hgw]; exact hdri n η a) (C.x n) (Wh'.W n)⁻¹
    rw [hgw] at hl
    exact hl.symm
  have hR := L2Rep.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := 0) (H := (∅ : Set N)) R' hL' hR'
    (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim)
  exact ⟨R'.E, R'.D, Wh'.W, R'.Eeta, R'.Beta, fun n => ⟨Wh'.unit n, Wh'.eq n⟩, hrep,
    Eventually.of_forall hD, hR⟩

end P1CovData

open P1CovData

/-- **The concrete Part 1 model on the design**: the experiment is the Gaussian experiment of `C.toCovData`
(`P_{u,η} = N(0,Σₙ(u,η))`) and the representation is `C.toRep`; the other data (information, norming, sets,
assumption predicates) are those of `M₀`. -/
noncomputable def P1CovData.model (C : P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Wh : C.Whitening) (m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ))
    (Hs : Set N) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) (M₀ : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d) :
    Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d :=
  { M₀ with E := (C.toCovData hx hpos DrE).toExper, R := C.toRep Wh DrE D2rE M₀.Δ m Cs 𝒰 Hs kl₁ kl₂ }

section ModelLemmas

variable {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)}
  {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} {M₀ : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d}

lemma P1CovData.model_isCov :
    IsCovExper (C.model hx hpos DrE D2rE Wh m Cs 𝒰 Hs kl₁ kl₂ M₀).E (C.toCovData hx hpos DrE) :=
  (C.toCovData hx hpos DrE).isCovExper_toExper

lemma P1CovData.model_R : (C.model hx hpos DrE D2rE Wh m Cs 𝒰 Hs kl₁ kl₂ M₀).R =
    C.toRep Wh DrE D2rE (C.model hx hpos DrE D2rE Wh m Cs 𝒰 Hs kl₁ kl₂ M₀).Δ m Cs 𝒰 Hs kl₁ kl₂ := rfl

end ModelLemmas

end Concrete

/-! ### `thm:genlan`, `thm:genmle`(b) on the concrete Part 1 model -/

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- **`thm:genlan` for the Part 1 model on an arbitrary design, `L²` route, without `LikThm`**: `M.E` is the
Gaussian experiment of `C.toCovData` and `M.R = C.toRep` (both hold for `C.model … M₀`, `model_isCov`, `model_R`).
`pa-lem:verify` is derived (`verifyLemma_p1L2`, inputs `hdr`, `hC2`, `hdens`, `hmain`, `hglob`); `thm:lk-main`(a),
(c1)–(c3) are derived from the `L²` hypotheses of (a), (c) for `C.l2Rep` (`HypCM` at every `η ∈ H`, which contains
`LocalM`, `Reg`), the integrability `hdri` of `f₀∂_{u_a}r_{0,η}`, and (B) at every `η ∈ H₂` (`BaseB`). -/
theorem genlan_P1L2 (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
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
    (hC : ∀ η ∈ H, (C.l2Rep Wh DrE D2rE Me).HypCM w C₀ d' η)
    {H₂ Hc : Set N} (hH₂ : H₂ ⊆ H) (hBase : ∀ η ∈ H₂, BaseB C DrE D2rE η)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) := by
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hc0 := hC _ (hH₂ hη₀)
  exact genlan_L2 M hX (paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC)
    (fun η hη => paperHypNuisL2_of_l2Rep Wh hdrm hdri (hH₂ hη) (hBase η hη))
    (verifyLemma_p1L2 hR hdr hC2 hdens hmain hglob) hF hΓ hΔ hpsd hJ hel hsc hinfo hHc hη₀ hFH

/-- **`thm:genmle`(b) for the Part 1 model on an arbitrary design**: `pa-lem:verify` derived (`verifyLemma_p1L2`);
`LikThm` (fields `b`, `c5`, `d1` are used) kept. -/
theorem genmle_b_P1L2 [MeasurableSpace N] (hLK : LikThm M.E M.R M.O)
    (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b M hLK (verifyLemma_p1L2 hR hdr hC2 hdens hmain hglob) hKL hF hΓ hΔ hpsd hJ hel hsc hinfo hid hH' hFH
    hηs

end Main

end MLEJets.Bridge
