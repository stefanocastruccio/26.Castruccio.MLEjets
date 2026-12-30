import MLEJets.Bridge.PropKlIDPaper_57b
import MLEJets.Bridge.LemTvSumPaper_57b
noncomputable section
namespace MLEJets.TV57b
open MeasureTheory Set GaussianLean.Taper GaussianLean GaussianLean.R1
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {d : ℕ}
theorem kappa_unif_L {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hii : SlowVar f) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) :
    0 ≤ (2 + 2 / √(L ^ d * (⨆ x, χ x ^ 2) / (∫ x, χ x ^ 2))) ∧ ∀ η > 0, ∃ ρ₀ : ℝ, ∀ ρ Kb : ℝ, ρ₀ ≤ ρ → (annIdx d (2 * Real.pi / L) ρ Kb).Nonempty →
      ∀ εW εU : ℝ, 0 ≤ εW → 0 ≤ εU →
      (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * ⨆ x, χ x ^ 2) * (1 - (2 + 2 / √(L ^ d * (⨆ x, χ x ^ 2) / (∫ x, χ x ^ 2))) * (εU + εW) - η) ≤
        kappaU εW εU ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖ *
          ((2 * Real.pi / L) ^ d)⁻¹ := by
  -- `S₂ = sup χ²`
  have hbd : BddAbove (Set.range fun x => χ x ^ 2) := by
    obtain ⟨C, hC⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
    refine ⟨C ^ 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hC x; rw [Real.norm_eq_abs] at this
    simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  set S2 := ⨆ x, χ x ^ 2 with hS2def
  have hle : ∀ x, χ x ^ 2 ≤ S2 := fun x => le_ciSup hbd x
  obtain ⟨x0, hx0⟩ := id hne
  have hS2 : 0 < S2 := lt_of_lt_of_le (by positivity) (hle x0)
  have hB : ∀ x, |χ x| ≤ √S2 := fun x => Real.abs_le_sqrt (hle x)
  have hBsq : √S2 ^ 2 = S2 := Real.sq_sqrt hS2.le
  have hI2 : 0 < ∫ x, χ x ^ 2 := by
    have hN0 := GaussianLean.TaperGrid.integral_norm_sq_chiHat_pos hχ hne
    rw [GaussianLean.TaperGrid.integral_norm_sq_chiHat hχ] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  set I2 := ∫ x, χ x ^ 2
  set γ0 := L ^ d * S2 / I2
  have hγ0 : 0 < γ0 := by positivity
  have hs : 0 < √γ0 := Real.sqrt_pos.2 hγ0
  refine ⟨by positivity, fun η hη => ?_⟩
  -- `η' = (η√γ₀/2)²`
  set η' := (η * √γ0 / 2) ^ 2
  have hη' : 0 < η' := by positivity
  have hsq : 2 * √η' / √γ0 = η := by
    rw [Real.sqrt_sq (by positivity)]; field_simp
  obtain ⟨ρ₀, hρ₀⟩ := gram_qL_57b hf hχ hne hii a hL hsupp hB η' hη'
  rw [hBsq] at hρ₀
  refine ⟨ρ₀, fun ρ Kb hρ hKne εW εU hW hU => ?_⟩
  have ha0 : 0 < 2 * Real.pi / L := by positivity
  have hG := hρ₀ (annIdx d (2 * Real.pi / L) ρ Kb) fun n hn => hρ.trans ((mem_annIdx ha0 n).1 hn).1
  set G := ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖
  -- `‖G̃‖ ≥ 1`
  have hG1 : 1 ≤ G := by
    obtain ⟨n0, hn0⟩ := hKne
    have h1 := gramOp_entry_57b (fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)) ⟨n0, hn0⟩ ⟨n0, hn0⟩
    rw [inner_self_eq_norm_sq_to_K, norm_qL_57b hf hχ hne] at h1
    have h2 := (gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)).le_opNorm
      (EuclideanSpace.single ⟨n0, hn0⟩ 1)
    have h3 := PiLp.norm_apply_le (gramOp_57b (fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) =>
      qL_57b f χ (lcPt d (2 * Real.pi / L) k)) (EuclideanSpace.single ⟨n0, hn0⟩ 1)) ⟨n0, hn0⟩
    rw [h1] at h3
    simp at h2 h3
    exact h3.trans h2
  -- `κ_U` is decreasing in `‖G̃‖`
  have hmono : kappaU εW εU (γ0 + η') ≤ kappaU εW εU G := by
    unfold kappaU
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 0 < √G := Real.sqrt_pos.2 (by linarith)
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := Real.sqrt_le_sqrt hG
    linarith
  have hϖ : 0 ≤ ((2 * Real.pi / L) ^ d)⁻¹ := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmono hϖ)
  rw [kappaU_div_cell (d := d) hL hI2 hS2 εW εU (γ0 + η')]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_or_gt εW 1 with hW1 | hW1
  · have := kappaU_ratio_ge hγ0 hη'.le hU hW hW1
    rw [hsq] at this; exact this
  · have h1 : 0 ≤ 2 / √γ0 := by positivity
    have h2 : 1 < (2 + 2 / √γ0) * (εU + εW) := by nlinarith
    have h3 : 0 ≤ γ0 * kappaU εW εU (γ0 + η') := mul_nonneg hγ0.le (by unfold kappaU; positivity)
    linarith


theorem kappa_unif {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (Cf Mf : ℝ), DensityRatio f Cf Mf → SlowVar f → ∀ η > 0, ∃ ρ₀ : ℝ,
      ∀ ρ Kb : ℝ, ρ₀ ≤ ρ → (annIdx d (2 * Real.pi / L) ρ Kb).Nonempty → ∀ εW εU : ℝ, 0 ≤ εW → 0 ≤ εU →
      (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * ⨆ x, χ x ^ 2) * (1 - C * (εU + εW) - η) ≤
        kappaU εW εU ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖ *
          ((2 * Real.pi / L) ^ d)⁻¹ := by
  refine ⟨(2 + 2 / √(L ^ d * (⨆ x, χ x ^ 2) / (∫ x, χ x ^ 2))), ?_, fun f Cf Mf hf hii => (kappa_unif_L hf hχ hne hii a hL hsupp).2⟩
  have h1 : 0 ≤ 2 / √(L ^ d * (⨆ x, χ x ^ 2) / (∫ x, χ x ^ 2)) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  linarith
end MLEJets.TV57b
