import MLEJets.Bridge.GridMaternBandK
/-!
# Toward `ass:K`(iii) for the Matérn `(τ, β)` jet (`ex:globalmatern`): first steps

Paper: `supp/part3.tex`, `ex:globalmatern`, "For (iii), on the near region `ℓ = log(f_{ϑ,h}/f_{ϑ₀,h})` is bounded, so
`(e^ℓ - 1)² ≥ cℓ²`; and ... `ℓ(w/h) = (τᶜ - τᶜ₀) + (β - β₀){Λ̄(w) + ...}`".

* `foldSum_nL_cent_ratio`: in centred coordinates, `f_{A_hv,h}(ω)/f_{ϑ₀,h}(ω) = e^{τᶜ-τ₀} rPS(ah²,β,hω)/rPS(ah²,β₀,hω)`
  (exact; the factor `h^{2β}` of `foldE_nL` is absorbed by the centring);
* `exp_sub_one_sq_ge`: `(e^ℓ - 1)² ≥ e^{-2M}ℓ²` for `|ℓ| ≤ M`.

No `sorry`, no `axiom`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **The centred Matérn spectral ratio** (exact): with `ϑ = A_hv` (`τ = τᶜ + 2(β-β₀)log(1/h)`),
`f_{ϑ,h}(ω)/f_{ϑ₀,h}(ω) = e^{τᶜ-τ₀}·rPS(ah², β, hω)/rPS(ah², β₀, hω)`. -/
theorem foldSum_nL_cent_ratio {e : P3Vec 1} (ha : 0 < e.ofLp 0) {h : ℝ} (hh : 0 < h) (τ₀ β₀ : ℝ)
    (v : P3Vec (0 + 2)) (ω : Fin d → ℝ) :
    foldSum h (fun ξ => Real.exp (nL (d := d) e (cent β₀ h v) ξ)) ω /
        foldSum h (fun ξ => Real.exp (nL (d := d) e (nX0 τ₀ β₀) ξ)) ω =
      Real.exp ((jetOf v).1 - τ₀) * (rPS (e.ofLp 0 * h ^ 2) (jetOf v).2.2 (h • WithLp.toLp 2 ω) /
        rPS (e.ofLp 0 * h ^ 2) β₀ (h • WithLp.toLp 2 ω)) := by
  have hw : h⁻¹ • (h • WithLp.toLp 2 ω : Freq d) = WithLp.toLp 2 ω := by
    rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have key : ∀ x : Jet 0, foldSum h (fun ξ => Real.exp (nL (d := d) e x ξ)) ω =
      Real.exp x.1 * h ^ (2 * x.2.2) * rPS (e.ofLp 0 * h ^ 2) x.2.2 (h • WithLp.toLp 2 ω) := by
    intro x
    have := foldE_nL (d := d) ha hh x (h • WithLp.toLp 2 ω)
    rw [hw] at this
    exact this
  rw [key, key, mul_div_mul_comm]
  congr 1
  simp only [cent, nX0]
  rw [Real.rpow_def_of_pos hh, Real.rpow_def_of_pos hh, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub,
    one_div, Real.log_inv]
  congr 1
  ring

/-- `(e^ℓ - 1)² ≥ e^{-2M}ℓ²` for `|ℓ| ≤ M`. -/
lemma exp_sub_one_sq_ge {l M : ℝ} (hl : |l| ≤ M) : Real.exp (-(2 * M)) * l ^ 2 ≤ (Real.exp l - 1) ^ 2 := by
  have hM : Real.exp (-M) ≤ Real.exp l := Real.exp_le_exp.2 (neg_le_of_abs_le hl)
  have h1 : Real.exp (-M) * |l| ≤ |Real.exp l - 1| := by
    rcases le_total 0 l with h0 | h0
    · have : l + 1 ≤ Real.exp l := Real.add_one_le_exp l
      have hle : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg l])
      rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      nlinarith
    · -- `1 - e^l = e^l(e^{-l} - 1) ≥ e^l(-l)`
      have h2 : -l + 1 ≤ Real.exp (-l) := Real.add_one_le_exp (-l)
      have h3 : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
      have hel : Real.exp l ≤ 1 := Real.exp_le_one_iff.2 h0
      rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)]
      have : Real.exp l * (-l) ≤ 1 - Real.exp l := by nlinarith [Real.exp_pos l]
      nlinarith
  have h0 : 0 ≤ Real.exp (-M) * |l| := by positivity
  have := pow_le_pow_left₀ h0 h1 2
  rw [mul_pow, sq_abs, sq_abs, ← exp_natCast_mul] at this
  convert this using 2; push_cast; ring_nf

end MLEJets.Bridge.MaternNuisD3
