import MLEJets.Bridge.NuggetEnv_56d

/-!
# `thm:nugget`: bounds of the score symbols with noise

Paper: `supp/part2.tex`, proof of `thm:nugget`: `s_a = (∂_af)_h/g_h`, `s_ε = (h/2π)^d/g_h`, `g_h = f_h + σ_ε²(h/2π)^d`;
`|s_a| ≤ Cm_aφ_h`, `|∇s_a| ≤ Cm_aφ_hm_1`, `|s_ε| ≤ C`, `|∇s_ε| ≤ Cm_1`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton Metric

variable {d : ℕ}

/-- `g_h = f_h + σ_ε²(h/2π)^d`. -/
def gh_56d (f : (Fin d → ℝ) → ℝ) (σ h : ℝ) (ω : Fin d → ℝ) : ℝ := foldSum h f ω + σ * kap_56d d h

section One

variable {f g : (Fin d → ℝ) → ℝ} {f' g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A Af γ c C s σ c₁ : ℝ}
  (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
  (hσ : 0 < σ) (hc₁ : 0 < c₁)

include hc hlo hhi hs hσ

/-- `f_h/g_h ≤ C'φ_h`. -/
lemma rho_le_56d (hc₁ : 0 < c₁) : ∃ K ≥ (1 : ℝ), ∀ h N : ℝ, 0 < h → h ≤ 1 → 0 < N → c₁ ≤ N ^ s * h ^ d → ∀ ω,
    foldSum h f ω / gh_56d f σ h ω ≤ K * phi_56d s N h ω := by
  have hC : 0 ≤ C := by have := (le_trans (by positivity) (hlo 0)).trans (hhi 0); simp at this; linarith
  set K0 := foldOneConst C s d * (2 * π) ^ d / (σ * c₁)
  have hK0 : 0 ≤ K0 := by have := foldOneConst_nonneg (d := d) (s := s) hC; positivity
  refine ⟨max 1 K0, le_max_left _ _, fun h N hh hh1 hN hNh ω => ?_⟩
  obtain ⟨h1, h2⟩ := fold_one hc hlo hhi hs hh hh1 ω
  have hm := mEnv_pos (d := d) h s ω
  have hf : 0 < foldSum h f ω := lt_of_lt_of_le (by positivity) h1
  have hk := kap_pos_56d (d := d) hh
  have hg : 0 < gh_56d f σ h ω := by unfold gh_56d; positivity
  unfold phi_56d
  rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ max 1 K0)]
  refine le_min ?_ ?_
  · rw [mul_one]; refine le_trans ((div_le_one hg).2 ?_) (le_max_left _ _)
    unfold gh_56d; linarith [mul_pos hσ hk]
  · calc foldSum h f ω / gh_56d f σ h ω ≤ foldOneConst C s d * mEnv h s ω / (σ * kap_56d d h) :=
          div_le_div₀ (le_trans hf.le h2) h2 (by positivity) (by unfold gh_56d; linarith)
      _ = K0 * (c₁ / h ^ d * mEnv h s ω) := by simp only [K0, kap_56d, div_pow]; field_simp
      _ ≤ K0 * (N ^ s * mEnv h s ω) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hm.le) hK0
          rw [div_le_iff₀ (by positivity)]; exact hNh
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

variable (hAf : 0 ≤ Af) (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ Af * wEnv 1 η * f η)
include hAf hf hf'

/-- `ρ = f_h/g_h` has `|∇ρ| ≤ A_fρm_1`. -/
lemma rho_deriv_56d {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) : ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
    HasFDerivAt (fun y => foldSum h f y / gh_56d f σ h y) D ω ∧
      ‖D‖ ≤ Af * mEnv h 1 ω * (foldSum h f ω / gh_56d f σ h ω) ∧
      ‖D‖ ≤ Af * mEnv h 1 ω * (σ * kap_56d d h / gh_56d f σ h ω) := by
  obtain ⟨h1, h2⟩ := norm_deriv_log_foldSum_le hc hlo hhi hs hh hAf hf hf' ω
  have hF0 : ∀ y, 0 < foldSum h f y := fun y => foldSum_pos hc hlo hhi hs hh y
  have hk := kap_pos_56d (d := d) hh
  have hG0 : ∀ y, 0 < gh_56d f σ h y := fun y => by have := hF0 y; unfold gh_56d; positivity
  set L := (foldSum h f ω)⁻¹ • ∑' q : Fin d → ℤ, f' (ω + (2 * π / h) • intVec q)
  have h3 : HasFDerivAt (foldSum h f) (foldSum h f ω • L) ω := by
    have := h1.exp
    simp only [Real.exp_log (hF0 _)] at this
    exact this
  have h4 : HasFDerivAt (gh_56d f σ h) (foldSum h f ω • L) ω := h3.add_const _
  set F := foldSum h f ω
  set G := gh_56d f σ h ω
  set r := F / G
  set t := σ * kap_56d d h / G
  have ht : 0 < t := div_pos (mul_pos hσ hk) (hG0 ω)
  have hr : 0 < r := div_pos (hF0 ω) (hG0 ω)
  have hrt : r + t = 1 := by simp only [r, t]; rw [← add_div]; exact div_self (hG0 ω).ne'
  have h5 : HasFDerivAt (fun y => foldSum h f y / gh_56d f σ h y) ((r * t) • L) ω := by
    have h6 := h3.mul ((hasDerivAt_inv (hG0 ω).ne').comp_hasFDerivAt ω h4)
    simp only [Function.comp_def, ← div_eq_mul_inv] at h6
    refine h6.congr_fderiv ?_
    ext v
    show F * (-(G ^ 2)⁻¹ * (F * L v)) + G⁻¹ * (F * L v) = r * t * L v
    have hG := (hG0 ω).ne'
    have e : σ * kap_56d d h = G - F := by simp only [G, F, gh_56d]; ring
    simp only [r, t, e]; field_simp; ring
  have h7 : ‖(r * t) • L‖ ≤ r * t * (Af * mEnv h 1 ω) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hm : 0 ≤ Af * mEnv h 1 ω := mul_nonneg hAf (mEnv_nonneg _ _ _)
  refine ⟨_, h5, h7.trans ?_, h7.trans ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le (by linarith)) hm
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le (by linarith)) hm

/-- `|s_ε| ≤ σ_ε^{-2}`, `|∇s_ε| ≤ Cm_1`. -/
theorem symE_bounds_56d {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) :
    0 < kap_56d d h / gh_56d f σ h ω ∧ kap_56d d h / gh_56d f σ h ω ≤ σ⁻¹ ∧
    kap_56d d h / gh_56d f σ h ω = σ⁻¹ * (1 - foldSum h f ω / gh_56d f σ h ω) ∧
    ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => kap_56d d h / gh_56d f σ h y) D ω ∧ ‖D‖ ≤ σ⁻¹ * Af * mEnv h 1 ω := by
  have hF0 : ∀ y, 0 < foldSum h f y := fun y => foldSum_pos hc hlo hhi hs hh y
  have hk := kap_pos_56d (d := d) hh
  have hG0 : ∀ y, 0 < gh_56d f σ h y := fun y => by have := hF0 y; unfold gh_56d; positivity
  have e : ∀ y, kap_56d d h / gh_56d f σ h y = σ⁻¹ * (1 - foldSum h f y / gh_56d f σ h y) := fun y => by
    have := (hG0 y).ne'
    field_simp; unfold gh_56d; ring
  obtain ⟨D, hD, hD1, hD2⟩ := rho_deriv_56d hc hlo hhi hs hσ hAf hf hf' hh ω
  have hr : 0 < foldSum h f ω / gh_56d f σ h ω := div_pos (hF0 ω) (hG0 ω)
  have hr1 : foldSum h f ω / gh_56d f σ h ω ≤ 1 := (div_le_one (hG0 ω)).2 (by unfold gh_56d; linarith [mul_pos hσ hk])
  have hi : 0 < σ⁻¹ := inv_pos.2 hσ
  refine ⟨div_pos hk (hG0 ω), by rw [e]; nlinarith, e ω, σ⁻¹ • -D, ?_, ?_⟩
  · simp only [e]
    exact (hD.const_sub 1).const_mul _
  · rw [norm_smul, norm_neg, Real.norm_of_nonneg hi.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD1.trans (mul_le_of_le_one_right (mul_nonneg hAf (mEnv_nonneg _ _ _)) hr1)) hi.le

variable (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η) (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η)
  (hg'f : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η)
include hγ hA hg hgf hg'f

/-- **`|s_a| ≤ Cm_aφ_h`, `|∇s_a| ≤ Cm_aφ_hm_1`**, uniformly in `h` and in `N_h` with `N_h^sh^d ≥ c₁`. -/
theorem symJ_bounds_56d (hc₁ : 0 < c₁) : ∃ K ≥ (0 : ℝ), ∀ h N : ℝ, 0 < h → h ≤ 1 → 0 < N → c₁ ≤ N ^ s * h ^ d →
    (∀ ω, |foldSum h g ω / gh_56d f σ h ω| ≤ K * (mEnv h γ ω * phi_56d s N h ω)) ∧
    ∀ ω : Fin d → ℝ, ‖ω‖ ≤ π / h → ω ≠ 0 → ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y => foldSum h g y / gh_56d f σ h y) D ω ∧
        ‖D‖ ≤ K * (mEnv h γ ω * phi_56d s N h ω) * mEnv h 1 ω := by
  obtain ⟨Kr, hKr, hρ⟩ := rho_le_56d hc hlo hhi hs hσ hc₁
  set K := A * (2 + 2 * Af) * Kr
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, fun h N hh hh1 hN hNh => ?_⟩
  obtain ⟨b1, b2⟩ := foldSym_bounds (h := h) hc hlo hhi hs hγ hh hA hAf (fun η _ => hf η) (fun η _ => hf' η) hg hgf hg'f
  have hF0 : ∀ y, 0 < foldSum h f y := fun y => foldSum_pos hc hlo hhi hs hh y
  have hk := kap_pos_56d (d := d) hh
  have hG0 : ∀ y, 0 < gh_56d f σ h y := fun y => by have := hF0 y; unfold gh_56d; positivity
  have e : ∀ y, foldSum h g y / gh_56d f σ h y = foldSum h g y / foldSum h f y * (foldSum h f y / gh_56d f σ h y) := fun y => by
    have := (hF0 y).ne'; have := (hG0 y).ne'; field_simp
  have hr0 : ∀ y, 0 < foldSum h f y / gh_56d f σ h y := fun y => div_pos (hF0 y) (hG0 y)
  refine ⟨fun ω => ?_, fun ω hω hω0 => ?_⟩
  · have hm := mEnv_nonneg (d := d) h γ ω
    rw [e, abs_mul, abs_of_pos (hr0 ω)]
    calc _ ≤ A * mEnv h γ ω * (Kr * phi_56d s N h ω) := mul_le_mul (b1 ω) (hρ h N hh hh1 hN hNh ω) (hr0 ω).le (by positivity)
      _ = A * Kr * (mEnv h γ ω * phi_56d s N h ω) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hm (phi_nonneg_56d hN.le _))
          have : 0 ≤ A * Kr := by positivity
          simp only [K]; nlinarith [mul_nonneg this hAf]
  · obtain ⟨D1, hD1, hD1b⟩ := b2 ω hω hω0
    obtain ⟨D2, hD2, hD2b, -⟩ := rho_deriv_56d hc hlo hhi hs hσ hAf hf hf' hh ω
    refine ⟨_, by simp only [e]; exact hD1.mul hD2, ?_⟩
    have hm := mEnv_nonneg (d := d) h γ ω
    have hm1 := mEnv_nonneg (d := d) h 1 ω
    rw [← mEnv_eq_wEnv hh hω, ← mEnv_eq_wEnv hh hω] at hD1b
    set r := foldSum h f ω / gh_56d f σ h ω
    have h1 : ‖(foldSum h g ω / foldSum h f ω) • D2‖ ≤ A * mEnv h γ ω * (Af * mEnv h 1 ω * r) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (b1 ω) hD2b (norm_nonneg _) (by positivity)
    have h2 : ‖r • D1‖ ≤ r * (A * (2 + Af) * mEnv h γ ω * mEnv h 1 ω) := by
      rw [norm_smul, Real.norm_of_nonneg (hr0 ω).le]; exact mul_le_mul_of_nonneg_left hD1b (hr0 ω).le
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc _ = A * (2 + 2 * Af) * mEnv h γ ω * mEnv h 1 ω * r := by ring
      _ ≤ A * (2 + 2 * Af) * mEnv h γ ω * mEnv h 1 ω * (Kr * phi_56d s N h ω) :=
          mul_le_mul_of_nonneg_left (hρ h N hh hh1 hN hNh ω) (by positivity)
      _ = _ := by simp only [K]; ring

end One

end MLEJets.Bridge
end
