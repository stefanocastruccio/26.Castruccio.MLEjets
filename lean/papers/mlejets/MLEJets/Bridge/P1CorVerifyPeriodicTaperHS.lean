import MLEJets.Bridge.P1CorVerifyPeriodicGpLower
import MLEJets.Bridge.P1CorVerifyPeriodicComplexHS

/-!
# `cor:verify`(b), periodic designs, part 37: the taper test with the paper's constant (no realification loss)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-478). Parts 32-33 used the realified test
(`trace_info_ge_test_complex_op'`), which with the Hermitian Gram bound alone gives `(Re tr)²/(g²·2tr𝔅²)`: a factor `2`
below the paper's Cauchy--Schwarz bound in the complex HS inner product when `K` covers the whole cell. With
`trace_info_ge_test_complex_op_sharp` (part 36):

* **`taperCols_info_ge'`**: `(Re tr(𝔅U^*Σ̇U))²/(g²·Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`;
* **`taperCols_info_ge_sharp'`**: the same with `g = sharpG` (`taperGram_sharp_op`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The taper test, complex HS form** (no factor `2`): under the block Gram bound of `taperCols_op_le`,
`(Re tr(𝔅U^*Σ̇U))²/(g²·Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem taperCols_info_ge' (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {Sg Sd : Matrix (Fin n) (Fin n) ℝ}
    (hSg : Sg.PosDef) (hSd : Sdᵀ = Sd) {g : ℝ} (hg0 : 0 < g)
    (hG : ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') * (Sg j j' : ℂ)).re ≤
        g * ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re)
    {M : ℕ} (e : Fin M ≃ K × Fin p) {Bc : Matrix (Fin M) (Fin M) ℂ} (hB : Bc.IsHermitian)
    (hBt : 0 < (Bc * Bc).trace.re) :
    (Bc * ((P.taperCols h χ L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
        P.taperCols h χ L rr lam K S e)).trace.re ^ 2 / (g ^ 2 * (Bc * Bc).trace.re) ≤
      (Sg⁻¹ * Sd * Sg⁻¹ * Sd).trace :=
  MLEJets.Periodic.Lower.trace_info_ge_test_complex_op_sharp hSg hSd _ hB hg0
    (P.taperCols_op_le h χ L rr lam K S Sg hG e) hBt

/-- **The lower half of `thm:gdperiodic` at fixed `h`, paper's constant**: as `taperCols_info_ge_sharp` with
denominator `sharpG²·Re tr(𝔅²)` (no factor `2`). -/
theorem taperCols_info_ge_sharp' {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, ‖lat L m‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p) {Sd : Matrix (Fin n) (Fin n) ℝ},
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef → Sdᵀ = Sd →
      ∀ {Bc : Matrix (Fin M) (Fin M) ℂ}, Bc.IsHermitian → 0 < (Bc * Bc).trace.re →
      0 < P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c →
      (Bc * ((P.taperCols h (cplx χ) L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
          P.taperCols h (cplx χ) L rr lam K S e)).trace.re ^ 2 /
          (P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c ^ 2 * (Bc * Bc).trace.re) ≤
        ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd).trace := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_op hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK hKρ {c} hc0 S hS hA {M} e {Sd} hSg hSd {Bc} hBh hBt
    hg0 => ?_⟩
  exact P.taperCols_info_ge' h (cplx χ) L rr lam K S hSg hSd hg0
    (fun z => hρ hh hh1 hs hsa rr lam hcov hinj K hK hKρ hc0 S hS hA z) e hBh hBt

end MLEJets.Periodic.PerPattern
