import MLEJets.Bridge.P1CorVerifyPeriodicUpperFam
import MLEJets.Bridge.P1CorVerifyA

/-!
# `cor:verify`(b), periodic designs, part 10: the upper half for the Fisher information `Iθ`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *upper bound* (l.458-466): for the design
`T_h = {h(x_r + Bλ)} ∩ D` (any finite family of distinct points of the periodic design in `D`),
`vᵀI_hv ≤ (1+ε)vᵀĨ^per_hv + ½C₀p∫_{C_{h,Λ}∩B(0,ρ)}(C_ℓm̄_v)²`, the excluded-frequency remainder being
`o(|Δ_h⁻¹v|²)`-controlled by `excluded_shell`/Assumption C.

Paper-specific (`P1ScoreFamily`):
* `specCov_gv`: `Σ[s_vf₀] = Σ_av_aΣ[s_af₀]` (`specCov_finsetSum`);
* `quad_Iθ`: `vᵀI_nv = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `Σ̇ = Σ[s_vf₀]` (`trace_info_finsetSum`, `Iθ_eq`);
* **`upper_half_Iθ`**: the upper half of the information part of `thm:gdperiodic` for `P.Iθ`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Module
open scoped ENNReal ComplexOrder

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma gv_ofLp (v : Fin q → ℝ) (ω : E) :
    P.gv v (WithLp.ofLp ω) = ∑ a, v a * (P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
  simp only [gv, g0R, f0R, WithLp.toLp_ofLp]

lemma f0R_ofLp (ω : E) : P.f0R (WithLp.ofLp ω) = Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  simp only [f0R, WithLp.toLp_ofLp]

/-- `Σ[s_vf₀] = Σ_av_aΣ[s_af₀]`. -/
lemma specCov_gv {n : ℕ} (x : Fin n → E) (v : Fin q → ℝ) :
    specCov volume x (fun ω => P.gv v (WithLp.ofLp ω)) =
      ∑ a, v a • specCov volume x (fun ω => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
  simp only [P.gv_ofLp]
  exact specCov_finsetSum _ x v _ fun a _ => P.integrable_sc_mul a

/-- **`vᵀI_nv = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`**, `Σ̇ = Σ[s_vf₀]`. -/
lemma quad_Iθ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (v : Fin q → ℝ) :
    ∑ a, ∑ b, v a * v b * P.Iθ K x hx n a b =
      ((specCov volume (x n) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (x n) (fun ω => P.gv v (WithLp.ofLp ω)) *
        (specCov volume (x n) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (x n) (fun ω => P.gv v (WithLp.ofLp ω))).trace / 2 := by
  simp only [P.f0R_ofLp]
  have h := trace_info_finsetSum (specCov volume (x n) fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹
    (fun a => specCov volume (x n) (fun ω => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)))
    (Matrix.of fun (a : Fin q) (_ : Unit) => v a) (fun _ => specCov volume (x n) fun ω => P.gv v (WithLp.ofLp ω))
    (fun _ => by rw [P.specCov_gv]; rfl) () ()
  rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, P.Iθ_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The upper half of the information part of `thm:gdperiodic`** for the Fisher information `I_n = P.Iθ`: for a
design `x_n` whose points are distinct points `h(x_{r_j} + Bλ_j) ∈ D` of the periodic design,
`vᵀI_nv ≤ (1+ε)vᵀĨ^per_hv + ½C₀p∫_{C_{h,Λ}∩B(0,ρ)}(C_ℓm̄_v)²`. -/
theorem upper_half_Iθ (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd)
    (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε > 0, ∃ ρ R : ℝ, 0 ≤ R ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob Pat.Bᵀ)) →
      ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
      (r : Fin (K n) → Fin p) (lam : Fin (K n) → Fin d → ℤ),
      (∀ j, x n j = WithLp.toLp 2 (Pat.tpt h (r j) (lam j))) → (∀ j, x n j ∈ Dd) → ∀ v : Fin q → ℝ,
      ∑ a, ∑ b, v a * v b * P.Iθ K x hx n a b ≤
        (1 + ε) * ∑ a, ∑ b, v a * v b * Pat.Iper (volume (closure Dd)).toReal h P.f0R P.g0R a b +
        C₀ * p / 2 * ∫ ω in {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} ∩ Pat.cell h,
          (P.Cℓ * P.mbar v ω) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := P.upper_half_Iper Pat hD hDb hD0 hslow
  refine ⟨C₀, hC₀, fun ε hε => ?_⟩
  obtain ⟨ρ, R, hR, H'⟩ := H ε hε
  refine ⟨ρ, R, hR, fun h hh hh1 hRh K x hx n r lam hxe hxD v => ?_⟩
  have hxf : x n = fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E) := funext hxe
  rw [P.quad_Iθ K x hx n v, hxf]
  exact H' h hh hh1 hRh r lam (fun j => hxe j ▸ hxD j) (hxf ▸ hx n) v

end MLEJets.Bridge.P1ScoreFamily
