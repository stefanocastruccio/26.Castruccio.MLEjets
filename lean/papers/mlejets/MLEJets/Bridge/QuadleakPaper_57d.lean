import Mathlib
import MLEJets.Bridge.QuadleakLowerII_57d
import MLEJets.Bridge.QuadleakGamma_57d
import MLEJets.Bridge.QuadleakPieces_57d
import MLEJets.Bridge.CorQuadStratFull_53i

/-!
# `lem:quadleak` on the concrete field, both designs, all clauses

Paper: `supp/part1.tex`, Lemma `lem:quadleak`. Bundle: **`quadleak_paper_57d`**. No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace MLEJets.QuadleakR57d

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.QuadCoupR53e
open MLEJets.StratInfoR53i AsymptoticStats.RandomDesign MLEJets.ContPathBridgeR52x

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **`lem:quadleak`** (`supp/part1.tex`). `f` is the spectral density with `c₁(1+|ω|)^{-2β} ≤ f ≤ c₂(1+|ω|)^{-2β}`, `2β > d`
(Assumption A), even; `χ ∈ C_c^∞(D°)`, `χ ≠ 0`; `D` bounded. A continuous version `Y'` exists, and for every
continuous version, with `X_k = ∫χ e^{-ik·t}Y'` (`pathCoeff_52s`), `v_k = E|X_k|²`, `E_k = X^T_k - X_k`, `σ_Y² = Var Y'(0)`,
`Γ = gammaQ_57d` with its `ℓ²` operator norm, `δ_Y(h) = sup_{|x| ≤ √d h}E{Y'(x) - Y'(0)}²` (`deltaYsup_57d`):

0. `‖Γ‖ ≤ C` uniformly over finite sets of lattice frequencies;
1. design (I) (`n` i.i.d. points with density `p ≥ p₀ > 0` where `χ ≠ 0`, weights `1/(n p)`), every `n ≥ 1`:
   `E(E_k | Y) = 0` (for every path, and as a conditional expectation); `e_k² = n⁻¹(σ_Y²∫χ²/p - v_k)`; the cross-term
   bound with `η = 3σ_Y²‖Γ‖n⁻¹∫χ²/p`, for every finite set of lattice frequencies and all complex `(c_k)`;
2. design (II) (one uniform point in each cube `Q_j ⊆ D`, weights `h^d`), with constants `C, c, h₀` and every
   `0 < h < h₀`: `E(E_k | Y) = 0`; `e_k² ≤ Ch^d{min(1, h²|k|²) + h² + δ_Y(h)}`; the cross-term bound with
   `η_N = Ch^d{h²N² + h² + δ_Y(h)}` for finite sets in `|k| ≤ N`; `δ_Y(h) ≤ Ch^s{1 + log(1/h)}^{1{2β-d=2}}`,
   `s = min(2β-d, 2)`; and `e_k² ≥ ch^d{min(1, h²|k|²) + h^{2β-d}}` for `2 ≤ |k| ≤ 1/(2h)`.

The cell sizes are given by any family `hs : ι → ℝ` (`StratSpace_53i`: the designs of all sizes on one space); `e_k²`
is an expectation over field and design. -/
theorem quadleak_paper_57d {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)] (hd : 0 < d)
    {c₁ c₂ β : ℝ} (hβd : (d : ℝ) < 2 * β) (hfm : Measurable f) (heven : ∀ ω, f (-ω) = f ω) (hc₁ : 0 < c₁)
    (hA : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)))
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {L : ℝ} (hL : 0 < L)
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D) :
    (∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    ∀ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) → (∀ t, Measurable (Y' t)) →
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) →
      let P := gaussianField (specMeasure_52s f)
      let v : Freq d → ℝ := fun k => ∫ ω, ‖pathCoeff_52s volume χ Y' k ω‖ ^ 2 ∂P
      let σ2 := Var[Y' 0; P]
      -- `‖Γ‖ ≤ C`
      (∃ G : ℝ, ∀ Ks : Finset (Fin d → ℤ), ‖gammaQ_57d f χ Y' L Ks‖ ≤ G) ∧
      -- (I)
      (∀ (ρ : Measure (Freq d)) [IsProbabilityMeasure ρ] (p : Freq d → ℝ≥0) (p₀ : ℝ), DesignI volume ρ p χ p₀ →
        ∀ n : ℕ, 0 < n →
        let PD := P.prod (Measure.infinitePi fun _ : ℕ => ρ)
        (∀ k, (∀ y, ∫ Θ, quadErrI_53e n p Y' χ k (y, Θ) ∂(Measure.infinitePi fun _ : ℕ => ρ) = 0) ∧
          PD[quadErrI_53e n p Y' χ k | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PD] 0) ∧
        (∀ k, ∫ ω, ‖quadErrI_53e n p Y' χ k ω‖ ^ 2 ∂PD = (n : ℝ)⁻¹ * (σ2 * (∫ t, χ t ^ 2 / p t) - v k)) ∧
        ∀ (Ks : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
          ∫ ω, ‖∑ k ∈ Ks, c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) *
              quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2 ∂PD ≤
            3 * σ2 * ‖gammaQ_57d f χ Y' L Ks‖ * (n : ℝ)⁻¹ * (∫ t, χ t ^ 2 / p t) *
              ∑ k ∈ Ks, ‖c k‖ ^ 2 * v (freqPt L k)) ∧
      -- (II)
      ∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ ∀ {ι : Type} (hs : ι → ℝ) (i : ι), 0 < hs i → hs i < h₀ →
        let PD := P.prod (stratLaw_53i D hs)
        let h := hs i
        (∀ k, (∀ y, ∫ Θ, quadErrII_53i (D := D) (hs := hs) i Y' χ k (y, Θ) ∂(stratLaw_53i D hs) = 0) ∧
          PD[quadErrII_53i (D := D) (hs := hs) i Y' χ k | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PD] 0) ∧
        (∀ k, ∫ ω, ‖quadErrII_53i (D := D) (hs := hs) i Y' χ k ω‖ ^ 2 ∂PD ≤
          C * h ^ d * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ 2 + deltaYsup_57d f Y' h)) ∧
        (∀ (N : ℝ) (Ks : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), (∀ k ∈ Ks, ‖freqPt L k‖ ≤ N) →
          ∫ ω, ‖∑ k ∈ Ks, c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) *
              quadErrII_53i (D := D) (hs := hs) i Y' χ (freqPt L k) ω‖ ^ 2 ∂PD ≤
            C * h ^ d * (h ^ 2 * N ^ 2 + h ^ 2 + deltaYsup_57d f Y' h) * ∑ k ∈ Ks, ‖c k‖ ^ 2 * v (freqPt L k)) ∧
        deltaYsup_57d f Y' h ≤ C * h ^ min (2 * β - d) 2 * (1 + Real.log (1 / h)) ^ (if 2 * β - d = 2 then 1 else 0) ∧
        ∀ k, 2 ≤ ‖k‖ → ‖k‖ ≤ 1 / (2 * h) →
          c * h ^ d * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ (2 * β - d)) ≤
            ∫ ω, ‖quadErrII_53i (D := D) (hs := hs) i Y' χ k ω‖ ^ 2 ∂PD := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hlow := fun ω => (hA ω).1
  have hup := fun ω => (hA ω).2
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hlow ω)
  have hc₂ : 0 ≤ c₂ := by
    have h1 := (hA 0).1.trans (hA 0).2
    simp only [norm_zero, add_zero, one_rpow, mul_one] at h1
    linarith
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  refine ⟨GaussianLean.ContPathR52x.exists_contMod_specMeasure_52x hd hβd hup hf0 hfm, fun Y' hYcont hm hmod => ?_⟩
  intro P v σ2
  have hσ : σ2 = spectralCov (specMeasure_52s f) 0 := variance_eq_57d hYcont hm hmod 0
  obtain ⟨⟨G, hG0, hG⟩, hΓ⟩ := norm_gammaQ_le_57d (f := f) (χ := χ) hc₁ hlow hup hβ hfm heven hχC hsC
    (paperFT_ne_zero_52x hχ hχ0) hχi hχc.measurable hYcont hm hmod hL
  refine ⟨⟨G, hG⟩, ?_, ?_⟩
  · intro ρ _ p p₀ hD n hn PD
    refine ⟨fun k => quadErrI_centred_57d hD hn hYcont hm hmod k, fun k => ?_, fun Ks c => ?_⟩
    · rw [hσ]; exact integral_quadErrI_sq_eq_57d hD hn hYcont hm hmod k
    · have h := quadErrI_cross_53e hD hn hYcont hm hmod hL Ks c (norm_nonneg (gammaQ_57d f χ Y' L Ks)) (hΓ Ks)
      have hvI : ∀ k, ∫ ω, ‖pathCoeff_52s volume χ Y' k ω.1‖ ^ 2 ∂PD = v k := fun k => by
        rw [integral_fun_fst (fun ω => ‖pathCoeff_52s volume χ Y' k ω‖ ^ 2), probReal_univ, one_smul]
      simp only [PD, P] at hvI
      simp only [hvI] at h
      rw [hσ]; exact h
  · obtain ⟨Lc, Mc, h₁, hLc, hh₁, hDII⟩ := designII_cellsF_53i hχ hDb hsupp
    obtain ⟨c, hc, h₂, hh₂, hlowII⟩ := quadleakII_lower_57d hfm hc₁ hβ hlow heven hχ hχ0 hYcont hm hmod hDb hsupp
      (κ₀ := 2) two_pos
    obtain ⟨Cδ, hCδ⟩ := deltaII_rate_53i (l := 𝓝[>] (0 : ℝ)) (h := fun h : ℝ => h) hd hβd hc₂ hfm hup tendsto_id
    obtain ⟨h₃, hh₃, hh₃'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCδ
    set A := (volume (closure D)).toReal
    have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
    set C₁ := quadIIConstE A Lc Mc (Real.sqrt d) (spectralCov (specMeasure_52s f) 0)
    set C₂ := quadIIConstEta A Lc Mc (Real.sqrt d) (spectralCov (specMeasure_52s f) 0) G
    have hC₁ : 0 ≤ C₁ := quadIIConstE_nonneg_53i hA0
    have hC₂ : 0 ≤ C₂ := quadIIConstEta_nonneg_53i hA0 hG0
    refine ⟨C₁ + C₂ + |Cδ| + 1, c, min (min h₁ h₂) (min h₃ 1), by positivity, hc,
      lt_min (lt_min hh₁ hh₂) (lt_min hh₃ one_pos), ?_⟩
    intro ι hs i hh hi PD h
    have hi1 : h < h₁ := hi.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hi2 : h < h₂ := hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hi3 : h < h₃ := hi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hi4 : h < 1 := hi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hDh := hDII h hh hi1
    have hAi : (Fintype.card ↥(cellsF_53i D (hs i)) : ℝ) * hs i ^ d ≤ A := by
      rw [Fintype.card_coe]; exact card_cellsF_mul_le_53i hDb hh
    obtain ⟨hδ0, hδ1, hδ2⟩ := deltaYsup_facts_57d (f := f) hYcont hm hmod (h := h) (le_of_lt hh)
    have hhd : 0 < h ^ d := pow_pos hh d
    have hCC₁ : C₁ ≤ C₁ + C₂ + |Cδ| + 1 := by linarith [abs_nonneg Cδ]
    have hCC₂ : C₂ ≤ C₁ + C₂ + |Cδ| + 1 := by linarith [abs_nonneg Cδ]
    have hCC₃ : Cδ ≤ C₁ + C₂ + |Cδ| + 1 := by linarith [le_abs_self Cδ]
    refine ⟨fun k => quadErrII_centred_57d i hDh hYcont hm hmod k, fun k => ?_, fun N Ks w hN => ?_, ?_,
      fun k hk1 hk2 => hlowII hs i hh hi2 k hk1 hk2⟩
    · refine (integral_quadErrII_sq_le_57d i hDh hLc (le_of_lt hh) hAi hδ0 hδ2 hYcont hm hmod k).trans ?_
      have h0 : 0 ≤ min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ 2 + deltaYsup_57d f Y' h := by
        have : 0 ≤ min 1 (h ^ 2 * ‖k‖ ^ 2) := le_min zero_le_one (by positivity)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      rw [mul_comm (hs i ^ d)]
      exact mul_le_mul_of_nonneg_right hCC₁ hhd.le
    · have hb := quadErrII_cross_57d i hDh hLc hAi hδ0 hδ2 hYcont hm hmod hL Ks w hG0
        (fun w => (hΓ Ks w).trans (mul_le_mul_of_nonneg_right (hG Ks) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)))) hN
      have hvII : ∀ k, ∫ ω, ‖pathCoeff_52s volume χ Y' k ω.1‖ ^ 2 ∂PD = v k := fun k => by
        rw [integral_fun_fst (fun ω => ‖pathCoeff_52s volume χ Y' k ω‖ ^ 2), probReal_univ, one_smul]
      simp only [PD, P] at hvII
      simp only [hvII] at hb
      have hN0 : 0 ≤ h ^ 2 * N ^ 2 + h ^ 2 + deltaYsup_57d f Y' h := by positivity
      refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0)
        (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)))
      rw [mul_comm (hs i ^ d)]
      exact mul_le_mul_of_nonneg_right hCC₂ hhd.le
    · have h5 : deltaII_53i f h ≤ Cδ * h ^ MLEJets.Quad.sQ β d *
          (1 + Real.log (1 / h)) ^ (if 2 * β - d = 2 then 1 else 0) := hh₃' ⟨hh, hi3⟩
      refine hδ1.trans (h5.trans ?_)
      have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
      have e : MLEJets.Quad.sQ β d = min (2 * β - d) 2 := rfl
      rw [e]
      gcongr

end MLEJets.QuadleakR57d
