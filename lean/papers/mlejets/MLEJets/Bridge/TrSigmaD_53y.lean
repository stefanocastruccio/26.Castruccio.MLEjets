import MLEJets.QuordersSep
import MLEJets.QuFarFR1
import MLEJets.Christoffel

/-!
# `lem:tr-sigma`(d) for the actual `Σ₀`

Paper: `supp/tool_trace.tex` l.183-200 (`lem:tr-sigma`(d)): "Without noise, let `c(1+|ω|)^{-2β₀} ≤ f₀ ≤
C(1+|ω|)^{-2β₀}`, `2β₀ > d`, and the points of `T_n` be at least `ϱ ≤ 1` apart. Then `λ_min(Σ₀) ≥ cϱ^{2β₀-d}` and
`ϰ = sup k_T ≤ nλ_min(Σ₀)⁻¹ ≤ Cnϱ^{d-2β₀}`; if `ϱ ≥ n^{-C₀}`, then `λ_min(Σ₀) ≥ n^{-C}` and `ϰ ≤ n^{C₁}`."

`Σ₀` is the covariance matrix of the observations, whose quadratic form is `c ↦ ∫ f₀|∑_t c_te^{i⟨t,ω⟩}|²`
(complex `c`, `trig`) or `gramForm` (real `b`). `ϰ = sup k_T` is expressed through the density
`christDens f₀ T = k_Tf₀` of the design measure: `k_T ≤ K` is `christDens f₀ T ≤ Kf₀`.

* `christDens_le_of_eig_53y`: `k_T ≤ n λ⁻¹` for every lower bound `λ` of the quadratic form of `Σ₀` (in particular
  for `λ = λ_min(Σ₀)`), by Cauchy–Schwarz.
* **`tr_sigma_d_53y`**: (d) assembled: `λ_min(Σ₀) ≥ c_Wc₀ϱ^{2β₀-d}` (complex and real forms, from `wendland_gauss`,
  as in `QuFar.hypMinEig_sep`), `k_T ≤ nλ⁻¹ ≤ (c_Wc₀)⁻¹nϱ^{d-2β₀}` (as `Wendland.christDens_le_sep`), and under
  `ϱ ≥ n^{-C₀}` the polynomial bounds (`R1.gdsigma_poly` with `hWend` discharged).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.TrSigmaR53y

open MeasureTheory Filter Set Complex GaussianLean GaussianLean.Christoffel MLEJets.Wendland
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The points of a finite design `T`, enumerated. -/
def ptsT_53y (T : Finset E) : Fin T.card → E := fun i => (T.equivFin.symm i : E)

/-- **`ϰ ≤ nλ⁻¹`**: if `λ|c|² ≤ c*Σ₀c` for all `c` (`λ > 0`), then `k_T ≤ #T/λ`, i.e.
`christDens F T ≤ F · #T/λ`. -/
theorem christDens_le_of_eig_53y {F : E → ℝ} (hF : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) (T : Finset E)
    (lam : ℝ) (hlam : 0 < lam)
    (heig : ∀ c : Fin T.card → ℂ, lam * ∑ j, ‖c j‖ ^ 2 ≤ ∫ ω, F ω * ‖trig (ptsT_53y T) c ω‖ ^ 2) (ω : E) :
    christDens F T ω ≤ ENNReal.ofReal (F ω * (T.card / lam)) := by
  refine christDens_le_of fun a ha => ?_
  set x : Fin T.card → E := ptsT_53y T
  set c : Fin T.card → ℂ := fun i => a (T.equivFin.symm i)
  have hW' := heig c
  have hp : ∀ ω, trigPoly T a ω = trig x c ω := trigPoly_eq_trig T a
  have hint := integrable_mul_norm_trig_sq x c hF
  have hle1 : ∫ ω, F ω * ‖trig x c ω‖ ^ 2 ≤ 1 := by
    have h1 : ENNReal.ofReal (∫ ω, F ω * ‖trig x c ω‖ ^ 2) = wnorm F (trigPoly T a) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
        have := hF0 ω; positivity)]
      unfold wnorm
      refine lintegral_congr fun ω => ?_
      rw [hp, ENNReal.ofReal_mul (hF0 ω), mul_comm, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have h2 := h1.le.trans ha
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h2
  have hS : ∑ j, ‖c j‖ ^ 2 ≤ 1 / lam := by
    rw [le_div_iff₀ hlam]; linarith
  have hpt : ‖trig x c ω‖ ^ 2 ≤ T.card * ∑ j, ‖c j‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_trig_le x c ω) 2).trans ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T.card))) (f := fun j => ‖c j‖)
    simpa using this
  rw [hp, mul_one]
  refine mul_le_mul_of_nonneg_left (hpt.trans ?_) (hF0 ω)
  rw [div_eq_mul_one_div (T.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)

/-- Integrability of `f₀` from the upper power bound (`2β > d`). -/
lemma integrable_of_powBound_53y {β Cf : ℝ} (hβd : (d : ℝ) < 2 * β) {f : E → ℝ} (hfm : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) : Integrable f := by
  have hfin : (Module.finrank ℝ E : ℝ) < 2 * β := by simpa using hβd
  have hI : Integrable (fun ω : E => Cf * (1 + ‖ω‖) ^ (-(2 * β))) :=
    (integrable_one_add_norm hfin).const_mul Cf
  refine hI.mono' hfm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]; exact hf ω

/-- **`lem:tr-sigma`(d)** for the actual covariance matrix `Σ₀` of a `ϱ`-separated design without noise. There is
`c_W > 0` (depending only on `d`, `β₀`) such that for every measurable `f₀` with
`c₀(1+|ω|)^{-2β₀} ≤ f₀ ≤ C_f(1+|ω|)^{-2β₀}` (`2β₀ > d`, `c₀ > 0`), `0 < ϱ ≤ 1` and every `ϱ`-separated `T`
(`n = #T`), with `λ = c_Wc₀ϱ^{2β₀-d}`:
1. `λ_min(Σ₀) ≥ λ` (complex form `∫f₀|∑c_te^{i⟨t,ω⟩}|² ≥ λ|c|²`, and the real `gramForm`);
2. `k_T ≤ nλ'⁻¹` for every lower bound `λ'` of `Σ₀` (so `ϰ ≤ nλ_min(Σ₀)⁻¹`), and `k_T ≤ (c_Wc₀)⁻¹nϱ^{d-2β₀}`;
3. if `n ≥ 1` and `ϱ ≥ n^{-C₀}`: `λ_min(Σ₀) ≥ c_Wc₀n^{-C₀(2β₀-d)}` and `k_T ≤ (c_Wc₀)⁻¹n^{1+C₀(2β₀-d)}`. -/
theorem tr_sigma_d_53y [Nontrivial E] {β : ℝ} (hβd : (d : ℝ) < 2 * β) :
    ∃ cW > (0 : ℝ), ∀ (f₀ : E → ℝ), Measurable f₀ → ∀ c0 Cf : ℝ, 0 < c0 →
      (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ 1 → ∀ T : Finset E, (∀ t ∈ T, ∀ s ∈ T, t ≠ s → ϱ ≤ dist t s) →
        -- (i) `λ_min(Σ₀) ≥ c ϱ^{2β₀-d}`
        ((∀ c : Fin T.card → ℂ, cW * c0 * ϱ ^ (2 * β - d) * ∑ j, ‖c j‖ ^ 2 ≤
            ∫ ω, f₀ ω * ‖trig (ptsT_53y T) c ω‖ ^ 2) ∧
         (∀ b : Fin T.card → ℝ, cW * c0 * ϱ ^ (2 * β - d) * ∑ j, b j ^ 2 ≤
            gramForm volume (innerSL ℝ) (ptsT_53y T) f₀ b)) ∧
        -- (ii) `ϰ = sup k_T ≤ nλ_min⁻¹ ≤ Cnϱ^{d-2β₀}`
        ((∀ lam : ℝ, 0 < lam →
            (∀ c : Fin T.card → ℂ, lam * ∑ j, ‖c j‖ ^ 2 ≤ ∫ ω, f₀ ω * ‖trig (ptsT_53y T) c ω‖ ^ 2) →
            ∀ ω, christDens f₀ T ω ≤ ENNReal.ofReal (f₀ ω * (T.card / lam))) ∧
         (∀ ω, christDens f₀ T ω ≤
            ENNReal.ofReal (f₀ ω * ((cW * c0)⁻¹ * T.card * ϱ ^ ((d : ℝ) - 2 * β))))) ∧
        -- (iii) polynomial separation
        (∀ C₀ : ℝ, 1 ≤ (T.card : ℝ) → (T.card : ℝ) ^ (-C₀) ≤ ϱ →
          cW * c0 * (T.card : ℝ) ^ (-(C₀ * (2 * β - d))) ≤ cW * c0 * ϱ ^ (2 * β - d) ∧
          ∀ ω, christDens f₀ T ω ≤
            ENNReal.ofReal (f₀ ω * ((cW * c0)⁻¹ * (T.card : ℝ) ^ (1 + C₀ * (2 * β - d))))) := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hs : 0 ≤ 2 * β - d := by linarith
  obtain ⟨cW, hcW, hW⟩ := wendland_gauss (d := d) hβ
  refine ⟨cW, hcW, fun f₀ hfm c0 Cf hc0 hlo hup ϱ hϱ hϱ1 T hsep => ?_⟩
  have hf0 : ∀ ω, 0 ≤ f₀ ω := fun ω => le_trans (by positivity) (hlo ω)
  have hI : Integrable f₀ := integrable_of_powBound_53y hβd hfm hf0 hup
  have hxsep : ∀ j k, j ≠ k → ϱ ≤ dist (ptsT_53y T j) (ptsT_53y T k) := by
    intro j k hjk
    refine hsep _ (T.equivFin.symm j).2 _ (T.equivFin.symm k).2 fun h => hjk ?_
    exact T.equivFin.symm.injective (Subtype.ext h)
  have hcx : ∀ c : Fin T.card → ℂ, cW * c0 * ϱ ^ (2 * β - d) * ∑ j, ‖c j‖ ^ 2 ≤
      ∫ ω, f₀ ω * ‖trig (ptsT_53y T) c ω‖ ^ 2 :=
    fun c => hW f₀ hI c0 hc0.le hlo ϱ hϱ hϱ1 T.card _ hxsep c
  have hlam : 0 < cW * c0 * ϱ ^ (2 * β - d) := by positivity
  have hii : ∀ lam : ℝ, 0 < lam →
      (∀ c : Fin T.card → ℂ, lam * ∑ j, ‖c j‖ ^ 2 ≤ ∫ ω, f₀ ω * ‖trig (ptsT_53y T) c ω‖ ^ 2) →
      ∀ ω, christDens f₀ T ω ≤ ENNReal.ofReal (f₀ ω * (T.card / lam)) :=
    fun lam hl he ω => christDens_le_of_eig_53y hI hf0 T lam hl he ω
  refine ⟨⟨hcx, fun b => ?_⟩, ⟨hii, fun ω => ?_⟩, fun C₀ hn hϱn => ?_⟩
  · have h := hcx (fun j => (b j : ℂ))
    have e1 : ∑ j, ‖((b j : ℝ) : ℂ)‖ ^ 2 = ∑ j, b j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    unfold gramForm
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [MLEJets.QuFar.bhatSq_eq_norm_trig]
  · refine (hii _ hlam hcx ω).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hf0 ω)
    rw [show (d : ℝ) - 2 * β = -(2 * β - d) by ring, Real.rpow_neg hϱ.le]
    field_simp
  · have hcc : 0 < cW * c0 := mul_pos hcW hc0
    obtain ⟨h1, h2⟩ := GaussianLean.R1.gdsigma_poly (n := T.card) (cW * c0 * ϱ ^ (2 * β - d)) (cW * c0) ϱ
      (2 * β - d) C₀ hcc hs hn hϱn le_rfl
    refine ⟨h1, fun ω => (hii _ hlam hcx ω).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_left h2 (hf0 ω)

end MLEJets.TrSigmaR53y
