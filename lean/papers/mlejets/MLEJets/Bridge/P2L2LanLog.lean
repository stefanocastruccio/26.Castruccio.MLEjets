import MLEJets.Bridge.P2L2Lan
import MLEJets.Bridge.L2LogEnvelope

/-!
# Part 2, `L²` route with unbounded scores: LAN on the concrete noisy model

`P2CovData.lan_of_l2Rep` needs `|∂_{u_a}f| ≤ Kf₀` (bounded scores) and `L2Rep.Reg` (bounded envelopes at each `n`).
For a log score (`∂_βℓ = -log(a+|ω|²)` for the Matérn smoothness) both fail. Here:

* `P2CovData.l2Rep_repD_int`: `W⁻¹(ΔₐΣ'ₐ)W⁻ᵀ = Π(∂ₐR)Π` with `∂_{u_a}f ∈ L¹` only;
* **`P2CovData.lan_of_l2Rep_L4`**: LAN at `η₀` from `LocalM` and `RegL4` (`L2LogEnvelope`), with `∂_{u_a}f ∈ L¹`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Noisy GaussianLean.L2Compression

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- **`W⁻¹(ΔₐΣ'ₐ)W⁻ᵀ = Π(∂ₐR)Π`** with `∂_{u_a}f` measurable and integrable (no domination by `f₀`). -/
theorem l2Rep_repD_int (Bs : C.RepBase) (n : ℕ) (a : Fin q) (hdm : Measurable (C.dF n C.η0 a))
    (hdi : Integrable (C.dF n C.η0 a)) :
    (Bs.W n)⁻¹ * (C.Δ n a • C.dSig n C.η0 a) * ((Bs.W n)⁻¹)ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq) (dSymb Bs n a) := by
  have hgm : Measurable fun ω => C.dF n C.η0 a ω / Bs.f0 ω := hdm.div Bs.f0_meas
  have hgf : (fun ω => C.dF n C.η0 a ω / Bs.f0 ω * Bs.f0 ω) = C.dF n C.η0 a := by
    funext ω; have := (Bs.f0_pos ω).ne'; field_simp
  have hgi : Integrable (fun ω => C.dF n C.η0 a ω / Bs.f0 ω * Bs.f0 ω) := by rw [hgf]; exact hdi
  rw [dSymb, l2Mat_noisyBasisN (fun ω => (Bs.f0_pos ω).le) Bs.f0_meas hgm.aestronglyMeasurable hgi (C.x n) _
    C.σ0sq_pos.le, hgf, dSig, smul_smul, mul_inv_cancel₀ (C.Δ_pos n a).ne', one_smul,
    div_mul_cancel₀ _ C.σ0sq_pos.ne']

/-- **`thm:part2`(b), LAN part, unbounded scores** (`L²` route): as `lan_of_l2Rep`, with `∂_{u_a}f ∈ L¹` in place of
`|∂_{u_a}f| ≤ Kf₀` and `RegL4` (square- and fourth-power-integrable envelopes, no per-`n` bound) in place of `Reg`. -/
theorem lan_of_l2Rep_L4 (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)
    (Dr0 : ∀ n a z, DrE n 0 C.η0 z (Pi.single a 1) = dSymb Bs n a z)
    (hdm : ∀ n a, Measurable (C.dF n C.η0 a)) (hdi : ∀ n a, Integrable (C.dF n C.η0 a))
    (hL : (C.l2Rep Bs DrE D2rE Me).LocalM) (hR : (C.l2Rep Bs DrE D2rE Me).RegL4) :
    (C.toModel A).LAN (C.toModel A).η0 := by
  set R := C.l2Rep Bs DrE D2rE Me
  have hRM : RepMatConcl R.E R.D R.Eeta R.Beta (∅ : Set (P2Vec r)) :=
    R.repMatConcl_L4 (w := fun _ => 0) (C₀ := 0) (d := 0) hL hR (fun η hη => absurd hη (Set.notMem_empty η))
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
      rw [e, ← l2Rep_repD_int Bs n a (hdm n a) (hdi n a)]
      rfl)
  exact hc.lan h0

end P2CovData

end MLEJets.Bridge
