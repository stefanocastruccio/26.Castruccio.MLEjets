import MLEJets.Bridge.P2L2Lan
import MLEJets.Bridge.P2NoContPaper

/-!
# Part 2: the hypotheses of `thm:lk-main`(c) at `η ≠ η₀` in `RepMatConcl` form (no `FinRep`)

Paper: supplement `supp/part2.tex`, Section `sec:nuggetlan`, proof of `thm:part2`(b): "(c1)–(c4) give
`Γₙ(η) - Γₙ(η₀) → 0`, `Zₙ(η) - Zₙ(η₀) → 0`, contiguity, and local asymptotic normality at every `η ∈ H`".

The Part 2 copies of the Part 3 `L²` entry points of `RepMatEntry.lean`:
* `P2PaperHypNuisL2`: the copy of `P3PaperHypNuisL2` (the hypotheses at `η` in the coordinates `Vₙ` of `η₀`, and
  (B) at `η` with its own whitening, all through `RepMatConcl`);
* `p2GaussianCAtEigen_of_repMat`: the copy of `p3GaussianNearEigen_of_repMat` (the conditions `GaussianCAtEigen`
  of field `c` at `η`), through `nuisConds_of_rep_rm` and `lanCond_of_rep_rm`;
* **`p2LkMain_c_noCont_of_repMat`**: field `c` of `P2LkMain` (first five conjuncts: `Γₙ(η) - Γₙ(η₀) → 0`,
  `Zₙ(η) - Zₙ(η₀) → 0` under `P₀` and under `P_{ϑ₀,η}`, mutual contiguity of the data laws, LAN at `η`) from
  `RepMatConcl`, with no `FinRep` and no contiguity hypothesis (the `L²` analogue of
  `p2LkMain_c_noCont_of_paperHyps`).

All class 1 (no `sorry`, no `axiom`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton

/-- **`P2PaperHypNuis` with `FinRep` replaced by `RepMatConcl`** at `η` (the copy of `P3PaperHypNuisL2`): `η ∈ H`;
in the coordinates `Vₙ` of `η₀`, `Vₙ⁻¹Σₙ(0,η)Vₙ⁻ᵀ = I + E_{0,η}` and (eventually) `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)`;
`Σₙ(0,η)` positive definite; `Σ'ₐ(η)` the `u_a`-derivative; and (B) at `η`: a whitening `V'` of `Σₙ(0,η)` in whose
coordinates the matrices `E'`, `D'` satisfy the (a)-part of `RepMatConcl` (`H = ∅`). -/
structure P2PaperHypNuisL2 {q r : ℕ} (M : P2Model q r)
    (SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    {N : Type*} (Eη : ∀ n, N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (B : ∀ n, Fin q → N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (H : Set N) (ι : P2Vec r → N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (η : P2Vec r) : Prop where
  mem : ι η ∈ H
  repη : ∀ n, (V n)⁻¹ * SigN n 0 η * ((V n)⁻¹)ᵀ = 1 + Eη n (ι η)
  repB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dSigN n η a * ((V n)⁻¹)ᵀ = B n a (ι η)
  pd : ∀ n, (SigN n 0 η).PosDef
  lanη : ∃ (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (V' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (Eη' : ∀ n, N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (B' : ∀ n, Fin q → N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = SigN n 0 η) ∧
    (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ = 1 + E' n u) ∧
    (∀ᶠ n in atTop, ∀ a, (V' n)⁻¹ * dSigN n η a * ((V' n)⁻¹)ᵀ = D' n a) ∧
    RepMatConcl E' D' Eη' B' ∅

section P2Main

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {N : Type*} {Eη : ∀ n, N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {B : ∀ n, Fin q → N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {H : Set N} {ι : P2Vec r → N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **The conditions of `P2LkMain.c` at `η` from `RepMatConcl`** (the copy of `p3GaussianNearEigen_of_repMat`):
`Vₙ` whitens `Σₙ(0)`, `Vₙ⁻¹(ΔₐΣ'ₐ)Vₙ⁻ᵀ = Dₙₐ` eventually, `RepMatConcl` at `η₀`, and `P2PaperHypNuisL2` at `η`. -/
theorem p2GaussianCAtEigen_of_repMat (hc : P2IsCovAt M Sig dSig) (hR : RepMatConcl E D Eη B H)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (M.Δ n a • dSig n a) * ((V n)⁻¹)ᵀ = D n a)
    {η : P2Vec r} (hη : P2PaperHypNuisL2 M SigN dSigN Eη B H ι V η) (hI : P2IdentAt M Sig dSig SigN dSigN η) :
    M.GaussianCAtEigen (p2CovZ M Sig) (p2CovD M Sig dSig) η (p2W M Sig SigN η) (p2E' M SigN η)
      (p2D' M SigN dSigN η) := by
  obtain ⟨E', D', V', Eη', B', hV', hrep', hrepD', hR'⟩ := hη.lanη
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_rm hR' (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => dSigN n η a) V'
    (fun n => invSqrt (SigN n 0 η)) hV' hrep' hrepD' (fun n => invSqrt_whiten (hη.pd n))
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_rm hR hη.mem (fun n => Sig n 0)
    (fun n => SigN n 0 η) (fun n a => M.Δ n a • dSig n a) (fun n a => dSigN n η a) V
    (fun n => invSqrt (Sig n 0)) (fun n => invSqrt (SigN n 0 η)) hV hη.repη hrepD hη.repB
    (fun n => invSqrt_whiten (hc.Sig_pd n 0)) (fun n => invSqrt_whiten (hη.pd n))
    (p2W M Sig SigN η) (p2D' M SigN dSigN η) (p2CovD M Sig dSig) (fun _ => rfl) (fun _ _ => rfl)
    (fun n a => p2CovD_eq n a)
  refine ⟨hI.1, ⟨p2G M Sig, measurable_p2G, fun n => Eventually.of_forall fun ω => (p2G_p2CovZ hc n ω).symm,
    fun n => Eventually.of_forall fun ω => (p2G_p2CovZ hc n ω).symm⟩, hI.2.1, hI.2.2, hlan.h1, hlan.h2, hlan.h3,
    hnD, ⟨_, _, fun _ => rfl, fun _ _ => rfl, hΔ⟩, hspec, htrF, htrM, hshift⟩

/-- **Field `c` of `P2LkMain` (first five conjuncts) from `RepMatConcl`, without `FinRep` and without any contiguity
hypothesis** (the `L²` analogue of `p2LkMain_c_noCont_of_paperHyps`): for every `η` with `HypC`, the hypotheses
`P2PaperHypNuisL2` at `η` give `Γₙ(η) - Γₙ(η₀) → 0`, `Zₙ(η) - Zₙ(η₀) → 0` under `P₀`, mutual contiguity of the data
laws, LAN at `η`, and `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`. -/
theorem p2LkMain_c_noCont_of_repMat (hc : P2IsCovModel M Sig dSig SigN dSigN) (hR : RepMatConcl E D Eη B H)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0)
    (hrep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * Sig n (WithLp.toLp 2 u) * ((V n)⁻¹)ᵀ = 1 + E n u)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (M.Δ n a • dSig n a) * ((V n)⁻¹)ᵀ = D n a)
    {nobs : ℕ → ℝ} (hcond : ∀ η, M.HypC nobs η → P2PaperHypNuisL2 M SigN dSigN Eη B H ι V η) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  p2LkMain_c_noCont_of_gaussian_eigen hc.toP2IsCovAt.isGaussian
    (p2GaussCond0_of_repMat hc.toP2IsCovAt hR V hV hrep hrepD).lan.h3 nobs
    (fun η => p2W M Sig SigN η) (fun η => p2E' M SigN η) (fun η => p2D' M SigN dSigN η)
    (fun η hH => p2GaussianCAtEigen_of_repMat hc.toP2IsCovAt hR hV hrepD (hcond η hH) (hc.identAt η))

end P2Main

end MLEJets.Bridge
