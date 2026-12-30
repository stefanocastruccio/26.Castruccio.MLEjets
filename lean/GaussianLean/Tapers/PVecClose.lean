import GaussianLean.Tapers.PVecWave
import GaussianLean.Tapers.CloseCoefficients

/-!
# `gd-lem:close`(b) in `L²(f)`: the combination `∑_n c_n (p_n − q_n)/‖q_n‖` is `𝓜g − 𝓕g`

`norm_sum_pVec_sub_qVec_sq`: for (W1)–(W4) weights and a taper `χ` supported in `K₁`,
`‖∑_{n∈S} c_n ‖q_n‖⁻¹(p_n − q_n)‖²_{L²(f)} = ∫ f |𝓜g − 𝓕g|²` with `g = χ∑_n c_n e^{-i⟨(2π/L)n,·⟩}/‖q_n‖`
(`tvComb`, `tvCoef`), i.e. exactly the left side of `close_b_tv`. So `close_b_tv` bounds the Lp combination
(the hypothesis `hgram` of `ModelClose.epsU_le`).
-/

open MeasureTheory GaussianLean.WeightedL2

namespace GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem norm_sum_pVec_sub_qVec_sq {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E}
    {h CW κ : ℝ} {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {f : E → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ : E → ℝ} (hχ : IsTaper χ)
    (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (L : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ENNReal.ofReal (‖∑ n ∈ S, c n • (((‖qVec f χ (lat L n)‖ : ℂ))⁻¹ •
        (pVec f χ t u (lat L n) - qVec f χ (lat L n)))‖ ^ 2) =
      ∫⁻ ω, ENNReal.ofReal (f ω) *
        ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 := by
  refine ofReal_norm_sq hf.meas _ ?_
  have hall : ∀ᵐ ω ∂(wμ volume f), ∀ n : Fin d → ℤ,
      (c n • (((‖qVec f χ (lat L n)‖ : ℂ))⁻¹ • (pVec f χ t u (lat L n) - qVec f χ (lat L n)))) ω =
        tvCoef f χ L c n * (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω) :=
    ae_all_iff.2 fun n => by
      filter_upwards [Lp.coeFn_smul (c n) (((‖qVec f χ (lat L n)‖ : ℂ))⁻¹ •
          (pVec f χ t u (lat L n) - qVec f χ (lat L n))),
        Lp.coeFn_smul (((‖qVec f χ (lat L n)‖ : ℂ))⁻¹) (pVec f χ t u (lat L n) - qVec f χ (lat L n)),
        Lp.coeFn_sub (pVec f χ t u (lat L n)) (qVec f χ (lat L n)),
        coeFn_vec (memLp_p hfi χ t u (lat L n)), coeFn_vec (memLp_q hfi hχ (lat L n))] with ω h1 h2 h3 h4 h5
      rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, TaperGrid.norm_qVec hf hfi hχ]
      simp only [pVec, qVec] at h4 h5 ⊢
      rw [h4, h5, angFT_modul, tvCoef, smul_eq_mul, smul_eq_mul]
      ring
  filter_upwards [coeFn_finset_sum S fun n => c n • (((‖qVec f χ (lat L n)‖ : ℂ))⁻¹ •
      (pVec f χ t u (lat L n) - qVec f χ (lat L n))), hall] with ω h1 h2
  rw [h1, lprM_sub_angFT_tvComb hW hχ.smooth.continuous hχ.compact hK₁ L S (tvCoef f χ L c) ω]
  exact Finset.sum_congr rfl fun n _ => h2 n

end GaussianLean.Taper
