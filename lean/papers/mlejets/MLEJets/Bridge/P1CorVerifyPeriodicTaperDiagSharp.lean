import MLEJets.Bridge.P1CorVerifyPeriodicTaperDiagInfo

/-!
# `cor:verify`(b), periodic designs, part 51: the sharp taper bound with the diagonal-block constant

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478). The global constant
`sharpGS ≈ (L^dB²/∫χ²)(2π)^d∫χ²A^{-2}` (Schur, `taperGram_sharp_op_sep`) enters once, the one-block constant
`sharpG1 ≈ (1+η)(2π)^d∫χ²A^{-2}` (`taperGram_sharp_op_le1`) once, instead of `sharpGS²`: the bound keeps
`∫χ²/sup χ²` (`→ |D|` for `χ ↑ 1_D`, any domain `D` in the cube of side `L`).

* `sharpG1`; **`taperCols_info_ge_sharp_diag`**:
  `(Re tr(𝔅U^*Σ̇U))²/(sharpGS·sharpG1·Σ_mRe tr𝔅_m²) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `𝔅 = ⊕_m𝔅_m`, blocks `KIn h t k_m`.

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

/-- The one-block constant `(1+η)(2π)^dIχA^{-2} + qKapS·If·p/c`. -/
def sharpG1 (h r N Cχ Iχ η If c t : ℝ) : ℝ :=
  (1 + η) * ((2 * π) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 + P.qKapS h r N Cχ t * If * (p / c)

/-- **The sharp taper bound with the diagonal-block constant** (fixed `h`). -/
theorem taperCols_info_ge_sharp_diag {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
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
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p) {Sd : Matrix (Fin n) (Fin n) ℝ},
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef → Sdᵀ = Sd →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ), (∀ m, (Bm m).IsHermitian) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      (blkSym K e Bm * ((P.taperCols h (cplx χ) L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
          P.taperCols h (cplx χ) L rr lam K S e)).trace.re ^ 2 /
          (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
            (P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t * ∑ m ∈ K, (Bm m * Bm m).trace.re)) ≤
        ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd).trace := by
  intro η hη
  obtain ⟨ρ₁, hρ₁⟩ := P.taperGram_sharp_op_sep hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.taperGram_sharp_op_le1 hf hii hfm hfi hfe hχ hne L hr hrN hc hN hg hCχ hF η hη
  refine ⟨max ρ₁ ρ₂, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hA {M} e {Sd} hSg
    hSd Bm hBm hT hg0 hg1 => ?_⟩
  have hsum : P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t * ∑ m ∈ K, (Bm m * Bm m).trace.re =
      ∑ m ∈ K, (fun _ => P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t) m * (Bm m * Bm m).trace.re :=
    Finset.mul_sum _ _ _
  rw [hsum]
  refine P.taperCols_info_ge_diag h (cplx χ) L rr lam K S hSg hSd hg0.le
    (fun z => hρ₁ hh hh1 hs hsa rr lam hcov hinj K ht (fun m hm => (hK m hm).1)
      (fun q m hm => (le_max_left _ _).trans (hKρ q m hm)) hc0 S hS hA z) _ (fun m hm y => ?_) e Bm hBm
    (by rw [← hsum]; positivity)
  have hm1 : ∀ m' ∈ ({m} : Finset (Fin d → ℤ)), m' = m := fun m' h' => Finset.mem_singleton.1 h'
  have H := hρ₂ hh hh1 hs hsa rr lam hcov hinj {m} (by simp) ht
    (fun m' h' => by rw [hm1 m' h']; exact (hK m hm).1)
    (fun q m' h' => by rw [hm1 m' h']; exact (le_max_right _ _).trans (hKρ q m hm)) hc0 S
    (fun m' h' => by rw [hm1 m' h']; exact hS m hm) (fun m' h' => by rw [hm1 m' h']; exact hA m hm)
    (fun _ => y)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at H
  refine H.trans (le_of_eq ?_)
  simp only [sharpG1, qKapS]

end MLEJets.Periodic.PerPattern
