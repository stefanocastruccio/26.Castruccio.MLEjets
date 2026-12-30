import MLEJets.Bridge.P1CorVerifyPeriodicTaperSchur
import MLEJets.Bridge.P1CorVerifyPeriodicUpperFam
import MLEJets.Bridge.P1CorVerifyPeriodicTaperBlock

/-!
# `cor:verify`(b), periodic designs, part 26: the test-matrix numerator, `f = s_v f₀`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-476): `⟨S ũ_{k,j}, ũ_{k,j'}⟩` is computed by
the same `q = 0` cell-form approximation as the Gram blocks, with the score-weighted density `s_v f₀ = Σ_a v_a g_a`
(`P.gv v`) in place of `f₀`. `taperQuad_approx` is generic in `f`; here its hypotheses are discharged for `P.gv v`:
* `gv_even`: `g_v(-ξ) = g_v(ξ)`;
* **`taperQuad_gv`**: `Re(v_y^*Σ[s_vf₀]v_y) = ∫_C A^{-2}|𝓕χ(k-ω)|²·Re(y'^*G'_h[s_vf₀](ω)y') ± err`, with the same `err`
  as for `f₀` times `∫|g_v|`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Matrix Set GaussianLean MLEJets.Periodic GaussianLean.Taper GaussianLean.Poisson

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The score-weighted density `g_v = Σ_a v_a g_a` is even. -/
lemma gv_even (v : Fin q → ℝ) (ξ : Fin d → ℝ) : P.gv v (-ξ) = P.gv v ξ := by
  unfold gv
  exact Finset.sum_congr rfl fun a _ => by rw [P.g0R_even]

/-- **The numerator blocks** (l.474-476): `taperQuad_approx` with `f = s_vf₀ = P.gv v`:
`|Re(v_y^*Σ[g_v]v_y) - ∫_C A^{-2}|𝓕χ(k-ω)|²Re(y'^*G'_h[g_v](ω)y')| ≤ err·∫|g_v|`, `err = O(h^{N-r})`. -/
theorem taperQuad_gv (Pat : PerPattern d p) (v : Fin q → ℝ)
    {h r Nd Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ Nd)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < Nd)
    (hg : Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h) (y : Fin p → ℂ) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam y j) * Pat.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω)) j j' : ℂ)).re -
      ∫ ω in Pat.cell h, (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h (P.gv v) ω *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re| ≤
      (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) + PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) * (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |P.gv v ω| := by
  have hgR : Integrable (P.gv v) := P.integrable_R (P.measurable_gv v) (P.gv_le v)
  have hsga : ∀ ω, Summable fun l => |P.gv v (Pat.als h ω l)| := fun ω =>
    Pat.summable_als hh P.s_gt (g := fun ξ => |P.gv v ξ|) (fun ξ => by rw [abs_abs]; exact P.gv_le v ξ) ω
  exact Pat.taperQuad_approx hh hh1 hr hrN rr lam (P.measurable_gv v) hgR (P.gv_even v) hsga hc hN hg hFc hCχ hF
    hcov hinj hk y

end MLEJets.Bridge.P1ScoreFamily
