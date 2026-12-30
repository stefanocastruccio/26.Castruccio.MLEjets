import MLEJets.Bridge.BoundsSRaw_56a
import MLEJets.GridEnvelopesCrit
import GaussianLean.Lattice.RiemannCells
import MLEJets.GammaSAssEFG

/-!
# `thm:gammaS` (`supp/part3.tex`)

* **(a)** `AssLanS_56a.gammaS_a_57a`: under the hypotheses of `thm:lanS` (`AssLanS_56a`: Assumptions E–G and the grid), if
  `γ_J = d/2`, the entries `(J,β)` and `(J,τ)` of `Δ_hĨ_hΔ_h` are `O((log(1/h))^{-1/2})`, so `Γ_{Jβ} = Γ_{Jτ} = 0`;
* **(b)** `gammaS_b_d5_full` (`d ≥ 5`), `gammaS_b_d4_full` (`d = 4`): the Matérn jet `(τ,a,β)`: Assumptions E–G and the
  matrix `Γ`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {p d : ℕ}

lemma integrableOn_rpow_57a {s : ℝ} (hd : 0 < d) (hs : s < d) (r : ℝ) :
    IntegrableOn (fun u : Fin d → ℝ => ‖u‖ ^ (-s)) (Metric.closedBall 0 r) := by
  have h := integrableOn_ball_of_norm_le_rpow (μ := volume) (E := Fin d → ℝ) (f := fun u : Fin d → ℝ => ‖u‖ ^ (-s))
    (C := 1) (α := s) (r := r + 1) (by rw [Module.finrank_fin_fun]; exact hd) (by rw [Module.finrank_fin_fun]; exact hs)
    (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  exact h.mono_set (Metric.closedBall_subset_ball (by linarith))

/-- `∫_{C_h} m_{d/2}Λ̄_h ≤ C h^{-d/2}` (scaling `ω = w/h`; `|w|^{-d/2}|log|w||` is integrable at `0`). -/
theorem integral_crit_LambdaBar_le_57a (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∫ ω in gridCube (d := d) h 0, mEnv h ((d : ℝ) / 2) ω * LambdaBar h (dualLattice h) ω ≤ C * h ^ (-((d : ℝ) / 2)) := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := pi_pos
  set a := 2 * (1 + 2 * Real.log (1 + π)) ^ 2
  have ha : 0 ≤ a := by positivity
  set G : (Fin d → ℝ) → ℝ := fun w => (a + 1) * ‖w‖ ^ (-((d : ℝ) / 2)) + 6 * ‖w‖ ^ (-((d : ℝ) / 2 + 1 / 4))
  have hGi : IntegrableOn G (Metric.closedBall 0 π) :=
    ((integrableOn_rpow_57a (by omega) (by linarith) π).const_mul _).add
      ((integrableOn_rpow_57a (by omega) (by linarith) π).const_mul _)
  have hG0 : ∀ w, 0 ≤ G w := fun w => by positivity
  refine ⟨(∫ w in Metric.closedBall 0 π, G w) + 1,
    by have := setIntegral_nonneg (μ := volume) (s := Metric.closedBall (0 : Fin d → ℝ) π) Metric.isClosed_closedBall.measurableSet
        (fun w _ => hG0 w); linarith, fun h hh hh1 => ?_⟩
  have hr : 0 ≤ (1 - 0) * π / h := by rw [sub_zero, one_mul]; positivity
  have hS : gridCube (d := d) h 0 = Metric.closedBall (0 : Fin d → ℝ) (h⁻¹ * π) := by
    ext ω
    rw [mem_gridCube hr, mem_closedBall_zero_iff, sub_zero, one_mul, inv_mul_eq_div]
  have h1 : ∫ ω in gridCube (d := d) h 0, mEnv h ((d : ℝ) / 2) ω * LambdaBar h (dualLattice h) ω =
      ∫ ω in Metric.closedBall (0 : Fin d → ℝ) (h⁻¹ * π), GaussianLean.wEnv ((d : ℝ) / 2) ω * lamE h ω := by
    rw [← hS]
    refine setIntegral_congr_fun (gridCube_measurable h 0) fun ω hω => ?_
    have h3 : ‖ω‖ ≤ π / h := by rw [hS] at hω; rw [← inv_mul_eq_div]; exact mem_closedBall_zero_iff.1 hω
    show _ * _ = _ * _
    rw [mEnv_eq_wEnv hh h3, LambdaBar_eq_lamH hh h3]
    rfl
  rw [h1, setIntegral_closedBall_scale _ (inv_pos.2 hh) π, Module.finrank_fin_fun]
  -- the pointwise bound after scaling
  have hpt : ∀ w ∈ Metric.closedBall (0 : Fin d → ℝ) π, w ≠ 0 →
      GaussianLean.wEnv ((d : ℝ) / 2) (h⁻¹ • w) * lamE h (h⁻¹ • w) ≤ h ^ ((d : ℝ) / 2) * G w := by
    intro w hw hw0
    have hx : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hwn := mem_closedBall_zero_iff.1 hw
    have hq : 0 ≤ ‖w‖ ^ (-(1 / 4 : ℝ)) := by positivity
    have b1 : GaussianLean.wEnv ((d : ℝ) / 2) (h⁻¹ • w) ≤ h ^ ((d : ℝ) / 2) * ‖w‖ ^ (-((d : ℝ) / 2)) := by
      unfold GaussianLean.wEnv
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : h⁻¹ * ‖w‖ ≤ 1 + h⁻¹ * ‖w‖) (by linarith)).trans
        (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) hx.le, Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv]
    have b2 : lamE h (h⁻¹ • w) ≤ (a + 1) + 6 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by
      have h2 := lamE_scaled_sq_le hh hh1 hw0 hwn
      have h3 : (‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2 = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
      rw [← h3] at h2
      refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
      nlinarith [mul_nonneg ha hq, sq_nonneg a, sq_nonneg (‖w‖ ^ (-(1 / 4 : ℝ)))]
    have hl0 : 0 ≤ lamE h (h⁻¹ • w) := zero_le_one.trans (one_le_lamE h _)
    calc _ ≤ h ^ ((d : ℝ) / 2) * ‖w‖ ^ (-((d : ℝ) / 2)) * ((a + 1) + 6 * ‖w‖ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul b1 b2 hl0 (by positivity)
      _ = h ^ ((d : ℝ) / 2) * G w := by
          simp only [G]
          rw [neg_add, Real.rpow_add hx]
          ring
  have h2 : ∫ w in Metric.closedBall (0 : Fin d → ℝ) π, GaussianLean.wEnv ((d : ℝ) / 2) (h⁻¹ • w) * lamE h (h⁻¹ • w) ≤
      ∫ w in Metric.closedBall (0 : Fin d → ℝ) π, h ^ ((d : ℝ) / 2) * G w := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    refine integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (GaussianLean.wEnv_nonneg _ _)
      (zero_le_one.trans (one_le_lamE h _))) (hGi.const_mul _) ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet, ae_restrict_of_ae (Measure.ae_ne volume 0)]
      with w hw hw0 using hpt w hw hw0
  rw [integral_const_mul] at h2
  have e : (h⁻¹) ^ d * h ^ ((d : ℝ) / 2) = h ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    congr 1; ring
  calc _ ≤ (h⁻¹) ^ d * (h ^ ((d : ℝ) / 2) * ∫ w in Metric.closedBall (0 : Fin d → ℝ) π, G w) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (∫ w in Metric.closedBall (0 : Fin d → ℝ) π, G w) * h ^ (-((d : ℝ) / 2)) := by rw [← mul_assoc, e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hh.le _)

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}

/-- **`thm:gammaS`(a), boundary decoupling.** Hypotheses of `thm:lanS`; `γ_J = d/2`. With `W_h = Δ_hĨ_hΔ_h`,
`Ĩ_h = |D|/(2(2π)^d) ∫_{C_h}ss^⊤` (`p3JmatS`), `Δ_h = diag(Ĩ_h)^{-1/2}` (`centDelta`): `(W_h)_{Jβ}` and `(W_h)_{Jτ}` are
`O((log(1/h))^{-1/2})`, and `Γ_{Jβ} = Γ_{Jτ} = 0`. The index of `θ_J` is `J.succ.castSucc`, of `τ` `0`, of `β` the last. -/
theorem AssLanS_56a.gammaS_a_57a (H : AssLanS_56a L x₀ U γ Dd N h m Γ) (J : Fin p) (hJ : γ J = (d : ℝ) / 2) :
    let W := fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)
    (∃ C : ℝ, ∀ᶠ n in atTop, |W n J.succ.castSucc (Fin.last (p + 1))| ≤ C * Real.log (1 / h n) ^ (-(1 : ℝ) / 2) ∧
      |W n J.succ.castSucc 0| ≤ C * Real.log (1 / h n) ^ (-(1 : ℝ) / 2)) ∧
    Γ J.succ.castSucc (Fin.last (p + 1)) = 0 ∧ Γ J.succ.castSucc 0 = 0 := by
  intro W
  have hp := pi_pos
  have hd := H.dim
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hV := H.D_pos
  have hpos := H.delta_pos
  have hℓ := tendsto_log_inv_atTop H.h_pos H.h_lim
  set j : Fin (p + 2) := J.succ.castSucc
  set b : Fin (p + 2) := Fin.last (p + 1)
  have hj : j = Fin.succ (Fin.castSucc J) := rfl
  have hb : b = Fin.succ (Fin.last p) := rfl
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d
  have hcD : 0 < cD := by positivity
  obtain ⟨K, hK, hKb⟩ := centSym_bounds H.E H.F H.isOpen H.mem H.logScale
  obtain ⟨C1, hC1, hI⟩ := integral_crit_LambdaBar_le_57a (d := d) hd
  obtain ⟨c2, C2, -, hC2, hΔb⟩ := centDelta_beta_bounds_56a H.E H.F H.isOpen H.mem H.logScale hd H.h_pos H.h_le
    H.D_pos H.growth
  obtain ⟨CG, hCG⟩ := H.growth
  -- `Δ_JJ² ≤ C/log(1/h)`
  set c₁ := d * volume.real (Metric.ball (0 : Fin d → ℝ) 1) / 2 ^ d
  have hc₁ : 0 < c₁ := by
    have : 0 < volume.real (Metric.ball (0 : Fin d → ℝ) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  set C4 := √((|CG| + 1) / c₁)
  have hΔJ : ∀ n, 0 < Real.log (1 / h n) → centDelta Dd L x₀ h n j ≤ C4 * Real.log (1 / h n) ^ (-(1 : ℝ) / 2) := by
    intro n hl
    set I := cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) j ω * centSym L x₀ (h n) j ω
    have hI0 : 0 < I := centJ_pos (fun i => (H.F.order i).1) hd (H.h_pos n) (H.h_le n) hcD j (hCG n j)
    have h1 : c₁ * Real.log (1 / h n) ≤ (|CG| + 1) * I := by
      have h2 := log_le_integral_mEnv_sq_crit (d := d) hd (H.h_pos n) (H.h_le n) (γ := γ J) (by rw [hJ]; ring)
      have h3 := hCG n j
      rw [hj] at h3
      simp only [centEnv_theta] at h3
      have h4 : Real.log (1 / h n) ≤ Real.log (π / h n) :=
        Real.log_le_log (by have := H.h_pos n; positivity)
          (div_le_div_of_nonneg_right (by linarith [pi_gt_three]) (H.h_pos n).le)
      calc _ ≤ c₁ * Real.log (π / h n) := mul_le_mul_of_nonneg_left h4 hc₁.le
        _ ≤ _ := h2
        _ ≤ CG * I := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self CG]) hI0.le
    have h5 : centDelta Dd L x₀ h n j ^ 2 = I⁻¹ := by
      show (I ^ (-(1 : ℝ) / 2)) ^ 2 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI0.le, show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num,
        Real.rpow_neg_one]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h5, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (Real.log (1 / h n) ^ _), ← Real.rpow_mul hl.le,
      show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv, div_div,
      inv_eq_one_div, div_le_div_iff₀ hI0 (by positivity), one_mul]
    exact h1
  -- the entries
  have key : ∀ a : Fin (p + 2), (∀ n ω, centEnv γ (h n) a ω ≤ LambdaBar (h n) (dualLattice (d := d) (h n)) ω) →
      ∀ C3 : ℝ, 0 ≤ C3 → (∀ n, centDelta Dd L x₀ h n a ≤ C3 * h n ^ ((d : ℝ) / 2)) → ∀ n, 0 < Real.log (1 / h n) →
      |W n j a| ≤ C4 * (cD / 2 * (K ^ 2 * C1)) * C3 * Real.log (1 / h n) ^ (-(1 : ℝ) / 2) := by
    intro a ha C3 hC3 hΔa n hl
    have hn := H.h_pos n
    have h1 : |∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) j ω * centSym L x₀ (h n) a ω| ≤
        K ^ 2 * (C1 * h n ^ (-((d : ℝ) / 2))) := by
      have hc : Continuous fun ω : Fin d → ℝ => mEnv (h n) ((d : ℝ) / 2) ω * LambdaBar (h n) (dualLattice (h n)) ω :=
        (continuous_mEnv _ _).mul (continuous_LambdaBar hn _)
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
        ((integrableOn_gridCube hc (h n) 0).const_mul (K ^ 2)) (ae_of_all _ fun ω => ?_)).trans ?_)
      · have b1 := (hKb (h n) hn (H.h_le n) j ω).1
        have b2 := (hKb (h n) hn (H.h_le n) a ω).1
        rw [hj, centEnv_theta, hJ, ← hj] at b1
        have b3 := b2.trans (mul_le_mul_of_nonneg_left (ha n ω) hK)
        show |_ * _| ≤ _
        rw [abs_mul]
        refine (mul_le_mul b1 b3 (abs_nonneg _) (mul_nonneg hK (mEnv_nonneg _ _ _))).trans (le_of_eq ?_)
        ring
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hI (h n) hn (H.h_le n)) (sq_nonneg K)
    show |P3norm _ _ j a| ≤ _
    rw [P3norm_apply]
    simp only [p3JmatS, Matrix.of_apply]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hpos n j), abs_of_pos (hpos n a), abs_of_pos (by positivity : 0 < cD / 2)]
    have hr : h n ^ (-((d : ℝ) / 2)) * h n ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
    have hl0 : 0 ≤ Real.log (1 / h n) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hl.le _
    have hh0 : 0 ≤ h n ^ (-((d : ℝ) / 2)) := Real.rpow_nonneg hn.le _
    calc _ ≤ (C4 * Real.log (1 / h n) ^ (-(1 : ℝ) / 2)) * (cD / 2 * (K ^ 2 * (C1 * h n ^ (-((d : ℝ) / 2))))) *
          (C3 * h n ^ ((d : ℝ) / 2)) := by
          have hC4 : 0 ≤ C4 := Real.sqrt_nonneg _
          exact mul_le_mul (mul_le_mul (hΔJ n hl) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
            (mul_nonneg hC4 hl0)) (hΔa n) (hpos n a).le (by positivity)
      _ = C4 * (cD / 2 * (K ^ 2 * C1)) * C3 * Real.log (1 / h n) ^ (-(1 : ℝ) / 2) *
          (h n ^ (-((d : ℝ) / 2)) * h n ^ ((d : ℝ) / 2)) := by ring
      _ = _ := by rw [hr, mul_one]
  have hΔτ : ∀ n, centDelta Dd L x₀ h n 0 ≤ √(2 / (volume (closure Dd)).toReal) * h n ^ ((d : ℝ) / 2) := fun n => by
    have hn := H.h_pos n
    refine le_of_sq_le_sq (le_of_eq ?_) (by positivity)
    rw [centDelta_tau_sq_56a H.E (assF_diff_56a H.F H.isOpen H.mem) H.logScale H.h_pos H.D_pos n, mul_pow,
      Real.sq_sqrt (by positivity), ← Real.rpow_natCast (h n ^ _), ← Real.rpow_mul hn.le,
      show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = d by push_cast; ring, Real.rpow_natCast]
    ring
  have kβ := key b (fun n ω => by rw [hb, centEnv_beta]) C2 hC2.le (fun n => (hΔb n).2)
  have kτ := key 0 (fun n ω => by rw [centEnv_tau]; exact one_le_LambdaBar _ _ _) _ (Real.sqrt_nonneg _) hΔτ
  set A₁ := C4 * (cD / 2 * (K ^ 2 * C1)) * C2
  set A₂ := C4 * (cD / 2 * (K ^ 2 * C1)) * √(2 / (volume (closure Dd)).toReal)
  have hrate : Tendsto (fun n => Real.log (1 / h n) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hℓ
    refine this.congr fun n => ?_
    show _ ^ _ = _ ^ _
    congr 1; ring
  have hlim : ∀ (a : Fin (p + 2)) (A : ℝ), (∀ n, 0 < Real.log (1 / h n) → |W n j a| ≤
      A * Real.log (1 / h n) ^ (-(1 : ℝ) / 2)) → Γ j a = 0 := by
    intro a A hA
    have h1 : Tendsto (fun n => W n j a) atTop (𝓝 (Γ j a)) := ((continuous_id.matrix_elem j a).tendsto _).comp H.limit
    refine tendsto_nhds_unique h1 (squeeze_zero_norm' ?_ (mul_zero A ▸ hrate.const_mul A))
    filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
    exact hA n hn
  refine ⟨⟨max A₁ A₂, ?_⟩, hlim b A₁ kβ, hlim 0 A₂ kτ⟩
  filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
  have hl0 : 0 ≤ Real.log (1 / h n) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hn.le _
  exact ⟨(kβ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0),
    (kτ n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl0)⟩

/-- **`thm:gammaS`**: (a), and (b) for `d ≥ 5` and `d = 4`. -/
theorem thm_gammaS_paper_57a : (type_of% @AssLanS_56a.gammaS_a_57a) ∧ (type_of% @gammaS_b_d5_full) ∧
    (type_of% @gammaS_b_d4_full) :=
  ⟨@AssLanS_56a.gammaS_a_57a, @gammaS_b_d5_full, @gammaS_b_d4_full⟩

end MLEJets.Bridge
