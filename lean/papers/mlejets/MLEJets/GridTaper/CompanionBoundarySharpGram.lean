import MLEJets.GridTaper.CompanionShellOuter
import MLEJets.GridTaper.CompanionBoundarySharpMain
/-!
# Boundary case `γ_j = d/2`: `D_{N,jj}` has the sharp log constant
(companion paper: `appendix.tex`, Section `app:grid`; cor:closedform (a), step (a))

* **`GridModelPaper.gram_sub_main_div_log`**: `(D_{N,jj} − ∑_{𝒦_N} |k|^{-d} ẽ_j(k̂)²)/log(1/h) → 0`.
* **`GridModelPaper.gramDiag_div_log_tendsto`**: `D_{N,jj}/log(1/h) → C_j/(2 log 2)`.

No `sorry`, no `axiom`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
variable (M : GridModelPaper D f μ e β γ γR)
include M

theorem gram_sub_main_div_log (j : Fin (J + 1)) (hj : γ j = d / 2) :
    Tendsto (fun N => (gramDiag (D.K N) (D.a N) j - ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(d : ℝ)) *
        eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ^ 2) / Real.log (1 / D.h N)) atTop (𝓝 0) := by
  classical
  have H := M.gcHyp
  have hd := M.d_pos
  have hL := M.design.L_pos
  have hK := M.design.K0_pos
  have hr := H.r_pos
  have hβ : 0 < β := by
    have h1 := M.two_beta
    have h2 : (0 : ℝ) < d := Nat.cast_pos.2 hd
    linarith
  obtain ⟨C, hC⟩ := M.C1
  obtain ⟨Me0, hMe0⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn
    ((H.e_cont j).div (H.e_cont 0) fun y hy => (H.e0_pos y hy).ne')
  set Me := max Me0 0
  have hdir : ∀ N, ∀ k ∈ D.K N, ‖freqPt D.L k‖⁻¹ • freqPt D.L k ∈ sphere (0 : Freq d) 1 := by
    intro N k hk
    have := M.norm_freq_pos hk
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']
  have hE : ∀ N, ∀ k ∈ D.K N, |eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k)| ≤ Me := by
    intro N k hk
    have := hMe0 _ (hdir N k hk)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hp : ∀ N, ∀ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(d : ℝ)) = (‖freqPt D.L k‖ ^ (-γ j)) ^ 2 := by
    intro N k hk
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hj]; congr 1; push_cast; ring
  have key := tendsto_errSum_div_log hd hL hK M.h_nhdsGT (c := D.c * π) (by positivity)
    (r := fun N k => D.a N k j ^ 2 - ‖freqPt D.L k‖ ^ (-(d : ℝ)) *
        eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ^ 2) (A := |C| ^ 2 + Me ^ 2) (by positivity)
    (fun N k hk => by
      have hk' : k ∈ D.K N := hk
      rw [hp N k hk', show (‖freqPt D.L k‖ ^ (-γ j)) ^ 2 *
        eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ^ 2 = (‖freqPt D.L k‖ ^ (-γ j) *
        eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k)) ^ 2 by ring]
      exact sq_sub_sq_crude_le (Real.rpow_nonneg (norm_nonneg _) _)
        ((hC N k hk' j).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg (norm_nonneg _) _))) (hE N k hk'))
    (by
      intro δ hδ
      obtain ⟨η, hη0, hη⟩ := M.a_smooth_eta j
      obtain ⟨Kg, hKg0, hKg⟩ := H.gDir_sub_dir j
      set Q := |C| + Me + 1
      have hQ : 0 < Q := by positivity
      set δ1 := δ / (2 * Q)
      have hδ1 : 0 < δ1 := by positivity
      have hfin : {k | ¬ η k ∈ ball (0 : ℝ) δ1}.Finite := Filter.eventually_cofinite.1
        (hη0.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ1))
      set τ := min 1 ((δ1 / (Kg + 1)) ^ (2 * β)⁻¹)
      have hτ0 : 0 < τ := lt_min one_pos (by positivity)
      have hτK : Kg * τ ^ (2 * β) ≤ δ1 := by
        have h1 : τ ^ (2 * β) ≤ δ1 / (Kg + 1) := by
          calc τ ^ (2 * β) ≤ ((δ1 / (Kg + 1)) ^ (2 * β)⁻¹) ^ (2 * β) :=
                Real.rpow_le_rpow hτ0.le (min_le_right _ _) (by positivity)
            _ = δ1 / (Kg + 1) := Real.rpow_inv_rpow (by positivity) (by positivity)
        calc Kg * τ ^ (2 * β) ≤ Kg * (δ1 / (Kg + 1)) := mul_le_mul_of_nonneg_left h1 hKg0
          _ ≤ δ1 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      refine ⟨τ, hτ0, hfin.toFinset, fun N k hk hkF hkt => ?_⟩
      have hk' : k ∈ D.K N := hk
      have hh := M.design.h_pos N
      have hx := M.norm_freq_pos hk'
      have hηk : |η k| < δ1 := by
        have := hkF
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, mem_ball, Real.dist_eq,
          sub_zero] at this
        exact this
      set x := freqPt D.L k
      set u := D.h N • x
      have hu : ‖u‖ = D.h N * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
      have hupunc : u ∈ puncBall d (D.c * π) := by
        refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [hu]; have := M.norm_freq_le hk'; rwa [le_div_iff₀ hh, mul_comm] at this
        · simp only [Set.mem_singleton_iff, u, smul_eq_zero, not_or]
          exact ⟨hh.ne', norm_pos_iff.1 hx⟩
      have hu1 : ‖u‖ ≤ 1 := by rw [hu]; exact hkt.trans (min_le_left _ _)
      have hud : ‖u‖⁻¹ • u = ‖x‖⁻¹ • x := by
        rw [hu, smul_smul]; congr 1; field_simp
      have hGE := hKg u hupunc hu1
      rw [hud] at hGE
      have hGE' : |gDir e β γ j u - eDir e j (‖x‖⁻¹ • x)| ≤ δ1 := by
        refine hGE.trans ((mul_le_mul_of_nonneg_left ?_ hKg0).trans hτK)
        exact Real.rpow_le_rpow (norm_nonneg _) (by rw [hu]; exact hkt) (by positivity)
      have hpt := sq_sub_sq_err_le (Real.rpow_nonneg (norm_nonneg x) (-γ j)) (hη N k hk')
        ((hC N k hk' j).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg (norm_nonneg _) _))) (hE N k hk')
      show |D.a N k j ^ 2 - ‖x‖ ^ (-(d : ℝ)) * eDir e j (‖x‖⁻¹ • x) ^ 2| ≤ δ * ‖x‖ ^ (-(d : ℝ))
      rw [hp N k hk', show (‖x‖ ^ (-γ j)) ^ 2 * eDir e j (‖x‖⁻¹ • x) ^ 2 =
        (‖x‖ ^ (-γ j) * eDir e j (‖x‖⁻¹ • x)) ^ 2 by ring]
      refine hpt.trans ?_
      have hp2 : 0 ≤ (‖x‖ ^ (-γ j)) ^ 2 := sq_nonneg _
      have hs : (|η k| + |gDir e β γ j u - eDir e j (‖x‖⁻¹ • x)|) * (|C| + Me) ≤ δ := by
        have hCM : 0 ≤ |C| + Me := by positivity
        calc (|η k| + |gDir e β γ j u - eDir e j (‖x‖⁻¹ • x)|) * (|C| + Me) ≤ (2 * δ1) * Q := by
              apply mul_le_mul (by linarith) (by simp only [Q]; linarith) hCM (by positivity)
          _ = δ := by simp only [δ1]; field_simp
      exact mul_le_mul_of_nonneg_right hs hp2)
  refine key.congr fun N => ?_
  simp only [gramDiag, Finset.sum_sub_distrib]
  rfl

/-- **The sharp boundary constant**: `D_{N,jj}/log(1/h) → C_j/(2 log 2)` when `γ_j = d/2`. -/
theorem gramDiag_div_log_tendsto (j : Fin (J + 1)) (hj : γ j = d / 2) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) j / Real.log (1 / D.h N)) atTop
      (𝓝 (((D.L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * eDir e j (‖u‖⁻¹ • u) ^ 2)) /
          (2 * Real.log 2))) := by
  have h := (M.gram_sub_main_div_log j hj).add (M.mainSum_div_log_tendsto j)
  rw [zero_add] at h
  exact h.congr fun N => by rw [← add_div, sub_add_cancel]

end GridModelPaper

end Microergodic
