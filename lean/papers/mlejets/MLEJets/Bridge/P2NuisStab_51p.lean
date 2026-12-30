import MLEJets.Bridge.P2NuisL2
import MLEJets.Bridge.P2L2LanLog
import MLEJets.Bridge.L2NuisCL4_51p

/-!
# `thm:lk-main`(c1)–(c3), (c5) for Part 2 Gaussian models from `RepMatConcl`, without LAN at `η`

Paper: `supp/part2.tex` l.570–571 (`prop:nlbeta`(b): stability in the nuisance, `thm:lk-main` (c1)–(c3)), l.69–72
(sec:nuggetlan: "(c1)–(c4) give `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0`, contiguity, and local asymptotic
normality at every `η ∈ H`").

`p2LkMain_c_noCont_of_repMat` derives the five conjuncts of `P2LkMain.c` at `η` from `RepMatConcl` and
`P2PaperHypNuisL2`, whose field `lanη` (LAN in the coordinates of `η`) is used ONLY for the LAN conjunct. Here:

* **`p2_stab_of_repMat`**: from `RepMatConcl` at `η₀` and the whitening equations at `η` (no `lanη`):
  `Γₙ(η) − Γₙ(η₀) → 0` (c1), `Zₙ(η) − Zₙ(η₀) → 0` under `P₀` (c2) and under `P_{ϑ₀,η}` (c4/c5 form), mutual contiguity
  of the data laws (c3). No `HypC` hypothesis.
* `P2CovData.dSymbη`, **`P2CovData.l2Rep_repD_int_eta`**: `W⁻¹(ΔₐΣ'ₐ(η))W⁻ᵀ = Π(∂ₐR_{0,η})Π` in the noisy basis
  (the derivative symbol at `η`, `∂_{u_a}f_{0,η}/f₀ ⊕ Δₑ1_{a=e}/σ₀²`), the `η`-version of `l2Rep_repD_int`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Noisy GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option autoImplicit false

section Generic

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {N : Type*} {Eη : ∀ n, N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {B : ∀ n, Fin q → N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {H : Set N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:lk-main`(c1), (c2), (c3) and the score transfer under `P_{ϑ₀,η}`, from `RepMatConcl`** at a nuisance value
`η` represented by `e ∈ H` (`Vₙ⁻¹Σₙ(0,η)Vₙ⁻ᵀ = I + E_{0,e}`, `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(e)` eventually), with `Vₙ` the
whitening of `Σₙ(0,η₀)` in which `RepMatConcl` holds. No LAN at `η` is needed. -/
theorem p2_stab_of_repMat (hc : P2IsCovModel M Sig dSig SigN dSigN) (hR : RepMatConcl E D Eη B H)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0)
    (hrep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * Sig n (WithLp.toLp 2 u) * ((V n)⁻¹)ᵀ = 1 + E n u)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (M.Δ n a • dSig n a) * ((V n)⁻¹)ᵀ = D n a)
    {η : P2Vec r} {e : N} (he : e ∈ H)
    (hrepη : ∀ n, (V n)⁻¹ * SigN n 0 η * ((V n)⁻¹)ᵀ = 1 + Eη n e)
    (hrepB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dSigN n η a * ((V n)⁻¹)ᵀ = B n a e) :
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have hc0 := hc.toP2IsCovAt
  have hG := hc0.isGaussian
  have h0 := p2GaussCond0_of_repMat hc0 hR V hV hrep hrepD
  have hI := hc.identAt η
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_rm hR he (fun n => Sig n 0)
    (fun n => SigN n 0 η) (fun n a => M.Δ n a • dSig n a) (fun n a => dSigN n η a) V
    (fun n => invSqrt (Sig n 0)) (fun n => invSqrt (SigN n 0 η)) hV hrepη hrepD hrepB
    (fun n => invSqrt_whiten (hc0.Sig_pd n 0)) (fun n => invSqrt_whiten (hc.SigN_pd n 0 η))
    (p2W M Sig SigN η) (p2D' M SigN dSigN η) (p2CovD M Sig dSig) (fun _ => rfl) (fun _ _ => rfl)
    (fun n a => p2CovD_eq n a)
  obtain ⟨Cf, hCf⟩ := htrF
  obtain ⟨c₁, C₁, hc₁, hsp⟩ := hspec
  refine ⟨hI.1.tendsto_Γn_sub_inv hG _ _ (fun _ => rfl) (fun _ _ => rfl) hΔ h0.lan.h3,
    hI.1.tendstoInMeasure_score_sub_base hG hI.2.1 htrM hshift,
    hI.1.p2MutContig_of_eigen hG (p2G M Sig) measurable_p2G
      (fun n => Eventually.of_forall fun ω => (p2G_p2CovZ hc0 n ω).symm)
      (fun n => Eventually.of_forall fun ω => (p2G_p2CovZ hc0 n ω).symm) hc₁ hsp hCf,
    hI.1.tendstoInMeasure_score_sub_of_eigen hG hI.2.2 htrM hshift hc₁ hsp hCf⟩

end Generic

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- The noisy symbol derivative at `(0,η)`: `∂_{u_a}f_{0,η}/f₀ ⊕ Δₑ1_{a=e}/σ₀²`. -/
noncomputable def dSymbη (Bs : C.RepBase) (η : P2Vec r) (n : ℕ) (a : Fin q) :
    (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => C.dF n η a p.1 / Bs.f0 p.1) fun _ => (if a = C.e then C.Δ n C.e else 0) / C.σ0sq

/-- **`W⁻¹(ΔₐΣ'ₐ(η))W⁻ᵀ = Π(∂ₐR_{0,η})Π`** (`∂_{u_a}f_{0,η}` measurable and integrable). -/
theorem l2Rep_repD_int_eta (Bs : C.RepBase) (η : P2Vec r) (n : ℕ) (a : Fin q) (hdm : Measurable (C.dF n η a))
    (hdi : Integrable (C.dF n η a)) :
    (Bs.W n)⁻¹ * (C.Δ n a • C.dSig n η a) * ((Bs.W n)⁻¹)ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq) (dSymbη Bs η n a) := by
  have hgm : Measurable fun ω => C.dF n η a ω / Bs.f0 ω := hdm.div Bs.f0_meas
  have hgf : (fun ω => C.dF n η a ω / Bs.f0 ω * Bs.f0 ω) = C.dF n η a := by
    funext ω; have := (Bs.f0_pos ω).ne'; field_simp
  have hgi : Integrable (fun ω => C.dF n η a ω / Bs.f0 ω * Bs.f0 ω) := by rw [hgf]; exact hdi
  rw [dSymbη, l2Mat_noisyBasisN (fun ω => (Bs.f0_pos ω).le) Bs.f0_meas hgm.aestronglyMeasurable hgi (C.x n) _
    C.σ0sq_pos.le, hgf, dSig, smul_smul, mul_inv_cancel₀ (C.Δ_pos n a).ne', one_smul,
    div_mul_cancel₀ _ C.σ0sq_pos.ne']

end P2CovData

end MLEJets.Bridge
