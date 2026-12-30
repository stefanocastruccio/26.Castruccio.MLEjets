import MLEJets.Bridge.FoldC2_57a
import MLEJets.Bridge.PcSymbNuis_56a

/-!
# `z ↦ (e^{ℓ_z})_h(ω)` is `C²` (57a)

`contDiffOn_fold_exp_57a`: `ℓ_z(η)` is `C²` in `z` on an open set, `|∂_zℓ| ≤ AΛ_h`, `|∂²_zℓ| ≤ AΛ_h²` locally uniformly,
and `e^{ℓ_z(η)} ≤ C_z(1+|η|)^{-s_z}`, `s_z > d`, at every point `z`. Then the folded density is `C²` in `z`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The local hypotheses at `z₀`: power decay of `e^{ℓ_{z₀}}` and derivative bounds near `z₀`. -/
def ExpLoc_57a (S : Set V) (ℓ : V → (Fin d → ℝ) → ℝ) (h : ℝ) (z₀ : V) : Prop :=
  (∃ C s : ℝ, (d : ℝ) < s ∧ ∀ η, Real.exp (ℓ z₀ η) ≤ C * (1 + ‖η‖) ^ (-s)) ∧
  ∃ ρ > 0, Metric.ball z₀ ρ ⊆ S ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ Metric.ball z₀ ρ, ∀ η,
    ‖fderiv ℝ (fun z => ℓ z η) z‖ ≤ A * lamH h η ∧ ‖fderiv ℝ (fderiv ℝ fun z => ℓ z η) z‖ ≤ A * lamH h η ^ 2

theorem contDiffOn_fold_exp_57a {S : Set V} (hS : IsOpen S) {ℓ : V → (Fin d → ℝ) → ℝ}
    (hℓ : ∀ η, ContDiffOn ℝ 2 (fun z => ℓ z η) S) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hloc : ∀ z₀ ∈ S, ExpLoc_57a S ℓ h z₀) (ω : Fin d → ℝ) :
    ContDiffOn ℝ 2 (fun z => foldSum h (fun η => Real.exp (ℓ z η)) ω) S := by
  refine contDiffOn_foldSum_57a (F := fun z η => Real.exp (ℓ z η)) hS (fun η => (hℓ η).exp) (fun z₀ hz₀ => ?_) hh hh1 ω
  obtain ⟨⟨C, s, hs, hC⟩, ρ, hρ, hsub, A, hA, hb⟩ := hloc z₀ hz₀
  set ε := (s - d) / 4
  have hε : 0 < ε := by simp only [ε]; linarith
  set ρ' := min ρ (ε / (A + 1))
  have hρ' : 0 < ρ' := lt_min hρ (by positivity)
  have hρA : A * ρ' ≤ ε := by
    have h1 : ρ' ≤ ε / (A + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hsub' : Metric.ball z₀ ρ' ⊆ Metric.ball z₀ ρ := Metric.ball_subset_ball (min_le_left _ _)
  have hC0 : 0 ≤ C := by
    have := (Real.exp_pos _).le.trans (hC 0); simpa using this
  obtain ⟨B, hB, hdom⟩ := lam_dom_56a (d := d) (s := s) (e := ε) hh hh1 hε hε.le 2
  refine ⟨ρ', hρ', hsub'.trans hsub, (1 + A + A * A) * (C * B), s - (2 * ε + ε), by simp only [ε]; linarith, fun z hz η => ?_⟩
  have hl := one_le_lamH h η
  have hzS := hsub (hsub' hz)
  -- the value
  have hv : Real.exp (ℓ z η) * lamH h η ^ 2 ≤ C * B * (1 + ‖η‖) ^ (-(s - (2 * ε + ε))) := by
    have hmv : |ℓ z η - ℓ z₀ η| ≤ A * lamH h η * ‖z - z₀‖ :=
      mv_56a (convex_ball z₀ ρ') (fun e he => (((hℓ η).contDiffAt (hS.mem_nhds (hsub (hsub' he)))).differentiableAt
        (by norm_num))) (fun e he => (hb e (hsub' he) η).1) (Metric.mem_ball_self hρ') hz
    have h2 : A * lamH h η * ‖z - z₀‖ ≤ ε * lamH h η := by
      have h3 : ‖z - z₀‖ ≤ ρ' := (mem_ball_iff_norm.1 hz).le
      calc A * lamH h η * ‖z - z₀‖ ≤ A * lamH h η * ρ' := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (A * ρ') * lamH h η := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hρA (by linarith)
    have h4 : Real.exp (ℓ z η) ≤ Real.exp (ε * lamH h η) * Real.exp (ℓ z₀ η) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith [(abs_le.1 hmv).2]
    calc Real.exp (ℓ z η) * lamH h η ^ 2 ≤ (Real.exp (ε * lamH h η) * (C * (1 + ‖η‖) ^ (-s))) * lamH h η ^ 2 := by
          refine mul_le_mul_of_nonneg_right (h4.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hC η) (Real.exp_pos _).le
      _ = C * (lamH h η ^ 2 * Real.exp (ε * lamH h η) * (1 + ‖η‖) ^ (-s)) := by ring
      _ ≤ C * (B * (1 + ‖η‖) ^ (-(s - ((2 : ℕ) * ε + ε)))) := mul_le_mul_of_nonneg_left (hdom η) hC0
      _ = _ := by push_cast; ring
  have hE := Real.exp_pos (ℓ z η)
  have hl2 : lamH h η ≤ lamH h η ^ 2 := by nlinarith
  have hl1 : 1 ≤ lamH h η ^ 2 := by nlinarith
  have hbig : ∀ t : ℝ, 0 ≤ t → t ≤ (1 + A + A * A) * lamH h η ^ 2 → t * Real.exp (ℓ z η) ≤
      (1 + A + A * A) * (C * B) * (1 + ‖η‖) ^ (-(s - (2 * ε + ε))) := fun t _ ht => by
    calc t * Real.exp (ℓ z η) ≤ (1 + A + A * A) * lamH h η ^ 2 * Real.exp (ℓ z η) := mul_le_mul_of_nonneg_right ht hE.le
      _ = (1 + A + A * A) * (Real.exp (ℓ z η) * lamH h η ^ 2) := by ring
      _ ≤ (1 + A + A * A) * (C * B * (1 + ‖η‖) ^ (-(s - (2 * ε + ε)))) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  have hAA : 0 ≤ A * A := by positivity
  have hd : DifferentiableAt ℝ (fun z => ℓ z η) z := ((hℓ η).contDiffAt (hS.mem_nhds hzS)).differentiableAt (by norm_num)
  obtain ⟨hb1, hb2⟩ := hb z (hsub' hz) η
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg hE.le]
    have := hbig 1 zero_le_one (by nlinarith)
    rwa [one_mul] at this
  · rw [hd.hasFDerivAt.exp.fderiv, norm_smul, Real.norm_of_nonneg hE.le, mul_comm]
    exact hbig _ (norm_nonneg _) (hb1.trans (by nlinarith))
  · have h5 := second_pt_56a hS (hℓ η) hzS hb2 hb1
    refine h5.trans (hbig _ (by positivity) ?_)
    nlinarith

end MLEJets.Bridge
