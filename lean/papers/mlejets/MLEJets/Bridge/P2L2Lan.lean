import MLEJets.Bridge.P2NoisyCov
import MLEJets.Bridge.RepMatEntry
import MLEJets.Bridge.RepMatConcl

/-!
# Part 2, `L²` route: local asymptotic normality on the concrete noisy model (`thm:part2`(b), LAN part)

The Part 2 analogue of `p3GaussCond0_of_repMat` / `gaussCond0_of_repMatL2`, with no `FinRep`:

* `p2GaussCond0_of_repMat`: `P2GaussCond0` (the matrix conditions (H1)–(H3) and `‖Dₙₐ‖ → 0` at the truth) from
  `RepMatConcl` and the whitening identities `VVᵀ = Σₙ(0)`, `V⁻¹Σₙ(u)V⁻ᵀ = I + Eₙ(u)`, `V⁻¹ΔₐΣ'ₐV⁻ᵀ = Dₙₐ`.
* On the concrete noisy model `P2CovData` with its `L²` representation `C.l2Rep` (`ℋ = L²(f₀) ⊕ ℓ²(Tₙ)`):
  `P2CovData.l2Rep_repD`: `W⁻¹(ΔₐΣ'ₐ)W⁻ᵀ = Π(∂ₐR)Π` for the noisy symbol derivative
  `∂ₐR = (∂_{u_a}f/f₀) ⊕ 1_{a=e}Δₑ/σ₀²` (`DrE` at `(0,η₀)` is this symbol: `Dr0`);
  **`P2CovData.lan_of_l2Rep`**: `M.LAN η₀` (the LAN part of `thm:part2`(b) and `thm:efficiency`'s premise) on the
  concrete model from the `L²` forms `LocalM`, `Reg` of `sec:lk-hyp` for `C.l2Rep` (no `FinRep`, no `LikThm`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Noisy GaussianLean.L2Compression

section Gen

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {N : Type*} {Eη : ∀ n, N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {B : ∀ n, Fin q → N → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {H : Set N}

/-- **`P2GaussCond0` from `RepMatConcl`** (the Part 2 analogue of `p3GaussCond0_of_repMat`; no `FinRep`). -/
theorem p2GaussCond0_of_repMat (hc : P2IsCovAt M Sig dSig) (hR : RepMatConcl E D Eη B H)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0)
    (hrep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * Sig n (WithLp.toLp 2 u) * ((V n)⁻¹)ᵀ = 1 + E n u)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (M.Δ n a • dSig n a) * ((V n)⁻¹)ᵀ = D n a) :
    P2GaussCond0 M Sig dSig := by
  obtain ⟨hlan, hn⟩ := lanCond_of_rep_rm hR (fun n u => Sig n (WithLp.toLp 2 u))
    (fun n a => M.Δ n a • dSig n a) V (fun n => invSqrt (Sig n 0)) hV hrep hrepD
    (fun n => invSqrt_whiten (hc.Sig_pd n 0))
  have e : (fun n a => invSqrt (Sig n 0) * (M.Δ n a • dSig n a) * (invSqrt (Sig n 0))ᵀ) = p2CovD M Sig dSig := by
    funext n a; rw [p2CovD_eq]
  rw [e] at hlan
  exact ⟨hlan, fun a => (hn a).congr fun n => by rw [p2CovD_eq]⟩

end Gen

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- The noisy symbol derivative at the truth: `∂ₐR = (∂_{u_a}f/f₀) ⊕ 1_{a=e}Δₑ/σ₀²`. -/
def dSymb (Bs : C.RepBase) (n : ℕ) (a : Fin q) : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => C.dF n C.η0 a p.1 / Bs.f0 p.1) fun _ => (if a = C.e then C.Δ n C.e else 0) / C.σ0sq

/-- **`W⁻¹(ΔₐΣ'ₐ)W⁻ᵀ = Π(∂ₐR)Π`** in the noisy basis (`∂_{u_a}f` measurable with `|∂_{u_a}f| ≤ Kf₀`). -/
theorem l2Rep_repD (Bs : C.RepBase) (n : ℕ) (a : Fin q) (hdm : Measurable (C.dF n C.η0 a)) {K : ℝ}
    (hK : ∀ ω, |C.dF n C.η0 a ω| ≤ K * Bs.f0 ω) :
    (Bs.W n)⁻¹ * (C.Δ n a • C.dSig n C.η0 a) * ((Bs.W n)⁻¹)ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq) (dSymb Bs n a) := by
  have hgm : Measurable fun ω => C.dF n C.η0 a ω / Bs.f0 ω := hdm.div Bs.f0_meas
  have hgf : (fun ω => C.dF n C.η0 a ω / Bs.f0 ω * Bs.f0 ω) = C.dF n C.η0 a := by
    funext ω; have := (Bs.f0_pos ω).ne'; field_simp
  have hgi : Integrable (fun ω => C.dF n C.η0 a ω / Bs.f0 ω * Bs.f0 ω) := by
    rw [hgf]
    refine Integrable.mono' (Bs.f0_int.const_mul K) hdm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hK ω
  rw [dSymb, l2Mat_noisyBasisN (fun ω => (Bs.f0_pos ω).le) Bs.f0_meas hgm.aestronglyMeasurable hgi (C.x n) _
    C.σ0sq_pos.le, hgf, dSig, smul_smul, mul_inv_cancel₀ (C.Δ_pos n a).ne', one_smul,
    div_mul_cancel₀ _ C.σ0sq_pos.ne']

/-- **`thm:part2`(b), LAN part, on the concrete noisy model** (`L²` route, no `FinRep`): if the symbol derivative
`DrE` of `C.l2Rep` at `(0,η₀)` is the noisy symbol derivative `dSymb` (`Dr0`), `∂_{u_a}f` is measurable and
dominated by `Kf₀`, and the `L²` forms `LocalM`, `Reg` of `sec:lk-hyp` hold for `C.l2Rep`, then the concrete model
is LAN at `η₀`. -/
theorem lan_of_l2Rep (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)
    (Dr0 : ∀ n a z, DrE n 0 C.η0 z (Pi.single a 1) = dSymb Bs n a z)
    (hdm : ∀ n a, Measurable (C.dF n C.η0 a)) (K : ℝ) (hK : ∀ n a ω, |C.dF n C.η0 a ω| ≤ K * Bs.f0 ω)
    (hL : (C.l2Rep Bs DrE D2rE Me).LocalM) (hR : (C.l2Rep Bs DrE D2rE Me).Reg) :
    (C.toModel A).LAN (C.toModel A).η0 := by
  set R := C.l2Rep Bs DrE D2rE Me
  have hRM : RepMatConcl R.E R.D R.Eeta R.Beta (∅ : Set (P2Vec r)) :=
    R.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := 0) hL hR (fun η hη => absurd hη (Set.notMem_empty η))
  have hc := (C.isCovModel A).toP2IsCovAt
  have hW := C.l2Rep_whitens Bs DrE D2rE Me
  have h0 := p2GaussCond0_of_repMat (M := C.toModel A) (Sig := fun n u => C.Sig n u C.η0)
    (dSig := fun n a => C.dSig n C.η0 a) hc hRM Bs.W (fun n => ⟨Bs.unit n, Bs.eq n⟩)
    (fun n u => (hW n).2.2 u C.η0)
    (Eventually.of_forall fun n a => by
      have e : R.D n a = l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq)
          (dSymb Bs n a) := by
        simp only [L2Rep.D, L2Rep.dr]
        congr 1
        funext z
        exact Dr0 n a z
      rw [e, ← l2Rep_repD Bs n a (hdm n a) (hK n a)]
      rfl)
  exact hc.lan h0

/-- **`Reg` for the noisy representation `C.l2Rep`** from measurability of the densities and of the symbol
derivative, and measurable envelopes bounded at each `n`. -/
theorem l2Rep_Reg (Bs : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)
    (Dr0 : ∀ n a z, DrE n 0 C.η0 z (Pi.single a 1) = dSymb Bs n a z)
    (hFm : ∀ n u, Measurable (C.F n u C.η0)) (hdm : ∀ n a, Measurable (C.dF n C.η0 a))
    (hMm : ∀ n a, Measurable (Me n a)) (hMb : ∀ n a, ∃ B, ∀ z, |Me n a z| ≤ B) :
    (C.l2Rep Bs DrE D2rE Me).Reg := by
  set R := C.l2Rep Bs DrE D2rE Me
  have hdr : ∀ n a, R.dr n a 0 R.η₀ = dSymb Bs n a := fun n a => funext fun z => Dr0 n a z
  refine ⟨fun n u => ?_, fun n a => ?_, Eventually.of_forall fun n a => ?_⟩
  · exact (Measurable.sumElim ((((hFm n _).div Bs.f0_meas).sub_const 1).comp measurable_fst)
      measurable_const).aestronglyMeasurable
  · rw [hdr]
    exact (Measurable.sumElim (((hdm n a).div Bs.f0_meas).comp measurable_fst) measurable_const).aestronglyMeasurable
  · obtain ⟨B, hB⟩ := hMb n a
    refine ⟨⟨B, fun z => (le_abs_self _).trans (hB z)⟩, ?_, ?_⟩
    · refine integrable_bdd_mul_chrW (R.ortho n) (B := B ^ 2) ⟨((hMm n a).pow_const 2).aestronglyMeasurable,
        ae_of_all _ fun z => ?_⟩
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
    · refine integrable_bdd_mul_chrW (R.ortho n) (B := B ^ 4) ⟨((hMm n a).pow_const 4).aestronglyMeasurable,
        ae_of_all _ fun z => ?_⟩
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 4

/-- **`thm:part2`(b), LAN part, with `Reg` derived**: as `lan_of_l2Rep`, the only `L²` input left is `LocalM`
((F2), (F4), (E) at `η₀`). -/
theorem lan_of_l2Rep_localM (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)
    (Dr0 : ∀ n a z, DrE n 0 C.η0 z (Pi.single a 1) = dSymb Bs n a z)
    (hFm : ∀ n u, Measurable (C.F n u C.η0)) (hdm : ∀ n a, Measurable (C.dF n C.η0 a))
    (K : ℝ) (hK : ∀ n a ω, |C.dF n C.η0 a ω| ≤ K * Bs.f0 ω)
    (hMm : ∀ n a, Measurable (Me n a)) (hMb : ∀ n a, ∃ B, ∀ z, |Me n a z| ≤ B)
    (hL : (C.l2Rep Bs DrE D2rE Me).LocalM) :
    (C.toModel A).LAN (C.toModel A).η0 :=
  lan_of_l2Rep A Bs DrE D2rE Me Dr0 hdm K hK hL (l2Rep_Reg Bs DrE D2rE Me Dr0 hFm hdm hMm hMb)

end P2CovData

end MLEJets.Bridge
