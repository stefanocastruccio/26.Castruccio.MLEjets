import MLEJets.NlBetaQuGrad

/-!
# `QuNearG` from Assumption F(iii) at every point, without joint regularity

 Here the joint regularity is removed: the bound on
`∇_ω(ℓ_θ − ℓ₀ + 2(β−β₀)log(1+|ω|))` is obtained from a Lipschitz bound (converse mean value inequality,
`norm_fderiv_le_of_lip'`), and the Lipschitz bound from the mean value inequality in `t` along the segment
`ϑ_t = ϑ₀ + t(θ − ϑ₀)` (derivative `Dℓ_{ϑ_t}(θ − ϑ₀)`, from `NlBetaFamily.d1`), each score difference
`s_a(ϑ_t)(ω) − s_a(ϑ_t)(ω₀)` being bounded by the mean value inequality in `ω` with F(iii).

* `QuNearF3w`: F(iii) at every point of `Θ_c` (the `ω`-gradients of the scores exist off the origin, with the bounds
  of `QuNearF3`), without `QuNearF3.smooth`.
* **`quNearG_of_F3w`**: `QuNearG` with constant `(C_G + 2)(2 + ∑_j 2^{γ_j+1})` from `QuNearF3w` and the
  differentiability of `ω ↦ ℓ_θ(ω)` off the origin (the gradient clause of `ass:nlbeta`(i)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module ContinuousLinearMap
open GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Assumption F(iii) at every point of `Θ_c`** (no joint regularity). -/
structure QuNearF3w (Θc : Set (Fin q → ℝ)) (γ : Fin q → ℝ) (CG : ℝ) : Prop where
  nonneg : 0 ≤ CG
  diffs : ∀ θ ∈ Θc, ∀ a, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single a 1)) ω
  gradβ : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 →
    ‖fderiv ℝ (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single P.iβ 1)) ω‖ ≤ CG * (1 + ‖ω‖)⁻¹
  gradj : ∀ θ ∈ Θc, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω : E, ω ≠ 0 →
    ‖fderiv ℝ (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single j 1)) ω‖ ≤ CG * wP (γ j + 1) ω

/-- The centred log ratio `Φ_θ(ω) = ℓ_θ(ω) − ℓ₀(ω) + 2(β−β₀)log(1+|ω|)`. -/
def PhiC (θ : Fin q → ℝ) (ω : E) : ℝ :=
  P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω + 2 * (θ P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖)

/-- `A v = ∑_a v_a A(e_a)` for a linear form on `ℝ^q`. -/
lemma clm_apply_eq_sum (A : (Fin q → ℝ) →L[ℝ] ℝ) (v : Fin q → ℝ) : A v = ∑ a, v a * A (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- On the segment from `ω₀` to `ω` with `|ω − ω₀| ≤ |ω₀|/2`: `ξ ≠ 0` and `1 + |ξ| ≥ (1+|ω₀|)/2`. -/
lemma seg_facts {ω₀ ω ξ : E} (hω₀ : ω₀ ≠ 0) (hω : ‖ω - ω₀‖ ≤ ‖ω₀‖ / 2) (hξ : ξ ∈ segment ℝ ω₀ ω) :
    ξ ≠ 0 ∧ (1 + ‖ω₀‖) / 2 ≤ 1 + ‖ξ‖ ∧ ‖ω₀‖ / 2 ≤ ‖ξ‖ := by
  have hsub : segment ℝ ω₀ ω ⊆ closedBall ω₀ ‖ω - ω₀‖ :=
    (convex_closedBall ω₀ _).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm])
  have h1 : ‖ξ - ω₀‖ ≤ ‖ω - ω₀‖ := by have := hsub hξ; rwa [mem_closedBall, dist_eq_norm] at this
  have h2 : ‖ω₀‖ ≤ ‖ξ‖ + ‖ξ - ω₀‖ := by
    have := norm_sub_le ξ (ξ - ω₀); simp at this; linarith [norm_sub_rev ξ ω₀]
  have h3 : ‖ω₀‖ / 2 ≤ ‖ξ‖ := by linarith
  refine ⟨?_, by linarith [norm_nonneg ω₀], h3⟩
  intro h; rw [h, norm_zero] at h3
  have := norm_pos_iff.2 hω₀; linarith

/-- Mean value inequality on a segment with an explicit derivative. -/
lemma mvt_seg {g : E → ℝ} {g' : E → (E →L[ℝ] ℝ)} {ω₀ ω : E} {B : ℝ}
    (hg : ∀ ξ ∈ segment ℝ ω₀ ω, HasFDerivAt g (g' ξ) ξ) (hB : ∀ ξ ∈ segment ℝ ω₀ ω, ‖g' ξ‖ ≤ B) :
    |g ω - g ω₀| ≤ B * ‖ω - ω₀‖ := by
  have h := (convex_segment ω₀ ω).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun ξ hξ => (hg ξ hξ).hasFDerivWithinAt) hB (left_mem_segment ℝ ω₀ ω) (right_mem_segment ℝ ω₀ ω)
  rwa [Real.norm_eq_abs] at h

/-- `w_{γ+1}(ξ) ≤ 2^{γ+1}w_{γ+1}(ω₀)` when `1 + |ξ| ≥ (1+|ω₀|)/2`, `γ ≥ 0`. -/
lemma wP_le_of_half {ω₀ ξ : E} {γ : ℝ} (hγ : 0 ≤ γ) (h : (1 + ‖ω₀‖) / 2 ≤ 1 + ‖ξ‖) :
    wP (γ + 1) ξ ≤ (2 : ℝ) ^ (γ + 1) * wP (γ + 1) ω₀ := by
  unfold wP
  have h0 : 0 < (1 + ‖ω₀‖) / 2 := by positivity
  calc (1 + ‖ξ‖) ^ (-(γ + 1)) ≤ ((1 + ‖ω₀‖) / 2) ^ (-(γ + 1)) :=
        Real.rpow_le_rpow_of_nonpos h0 h (by linarith)
    _ = (2 : ℝ) ^ (γ + 1) * (1 + ‖ω₀‖) ^ (-(γ + 1)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]

lemma inv_le_of_half {ω₀ ξ : E} (h : (1 + ‖ω₀‖) / 2 ≤ 1 + ‖ξ‖) : (1 + ‖ξ‖)⁻¹ ≤ 2 * (1 + ‖ω₀‖)⁻¹ := by
  have h0 : 0 < (1 + ‖ω₀‖) / 2 := by positivity
  calc (1 + ‖ξ‖)⁻¹ ≤ ((1 + ‖ω₀‖) / 2)⁻¹ := inv_anti₀ h0 h
    _ = 2 * (1 + ‖ω₀‖)⁻¹ := by rw [inv_div, div_eq_mul_inv]

set_option maxHeartbeats 2000000 in
/-- **`QuNearG` from Assumption F(iii) at every point, without joint regularity** (see the module docstring). -/
theorem quNearG_of_F3w {Θc : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θc) (h0 : P.ϑ0 ∈ Θc) (γ : Fin q → ℝ)
    (hγ0 : ∀ j, 0 ≤ γ j) {CG : ℝ} (hF : P.QuNearF3w Θc γ CG)
    (hdl : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (P.ℓ θ P.η0) ω) :
    P.QuNearG Θc γ ((CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1))) (fun θ ω => fderiv ℝ (P.PhiC θ) ω) := by
  classical
  have hCG := hF.nonneg
  have hS0 : 0 ≤ ∑ j, (2 : ℝ) ^ (γ j + 1) := Finset.sum_nonneg fun j _ => by positivity
  set K' : ℝ := (CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1)) with hK'
  have hdPhi : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (P.PhiC θ) ω := fun θ hθ ω hω =>
    ((hdl θ hθ ω hω).sub (hdl _ h0 ω hω)).add
      ((hasFDerivAt_log_one_add_norm hω).1.differentiableAt.const_mul _)
  refine ⟨by positivity, fun θ hθ ω hω => (hdPhi θ hθ ω hω).hasFDerivAt, fun θ hθ ω₀ hω₀ => ?_⟩
  set v : Fin q → ℝ := θ - P.ϑ0 with hv
  set B : ℝ := K' * (|θ P.iβ - P.ϑ0 P.iβ| * (1 + ‖ω₀‖)⁻¹ +
    ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |θ j - P.ϑ0 j|) * wP (γ j + 1) ω₀) with hB
  have hB0 : 0 ≤ B := by
    refine mul_nonneg (by positivity) (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_))
    refine mul_nonneg ?_ (by unfold wP; positivity)
    split_ifs <;> positivity
  refine norm_fderiv_le_of_lip' ℝ hB0 ?_
  have hr : 0 < ‖ω₀‖ / 2 := half_pos (norm_pos_iff.2 hω₀)
  filter_upwards [closedBall_mem_nhds ω₀ hr] with ω hω
  rw [mem_closedBall, dist_eq_norm] at hω
  set θt : ℝ → Fin q → ℝ := fun t => P.ϑ0 + t • v with hθt
  have hθt_mem : ∀ t ∈ Icc (0 : ℝ) 1, θt t ∈ Θc := fun t ht => by
    show P.ϑ0 + t • (θ - P.ϑ0) ∈ Θc
    exact hΘ.add_smul_sub_mem h0 hθ ht
  set Lg : E → ℝ := fun ξ => Real.log (1 + ‖ξ‖) with hLg
  set hfun : ℝ → ℝ := fun t => P.ℓ (θt t) P.η0 ω - P.ℓ (θt t) P.η0 ω₀ + 2 * t * v P.iβ * (Lg ω - Lg ω₀)
    with hhfun
  set hder : ℝ → ℝ := fun t => P.Dℓ (θt t) P.η0 ω v - P.Dℓ (θt t) P.η0 ω₀ v + 2 * v P.iβ * (Lg ω - Lg ω₀)
    with hhder
  have hline : ∀ t, HasDerivAt θt v t := fun t => by
    show HasDerivAt (fun x => P.ϑ0 + x • v) v t
    have h := ((hasDerivAt_id t).smul_const v).const_add P.ϑ0
    rw [one_smul] at h
    exact h
  have hderiv : ∀ t, HasDerivAt hfun (hder t) t := by
    intro t
    have h1 := (P.d1 (θt t) P.η0 ω).comp_hasDerivAt t (hline t)
    have h2 := (P.d1 (θt t) P.η0 ω₀).comp_hasDerivAt t (hline t)
    have h3 := (((hasDerivAt_id t).const_mul 2).mul_const (v P.iβ)).mul_const (Lg ω - Lg ω₀)
    have := (h1.sub h2).add h3
    exact this.congr_deriv (by simp only [hhder]; ring)
  -- the derivative bound
  have hsegfacts := fun ξ (hξ : ξ ∈ segment ℝ ω₀ ω) => seg_facts hω₀ hω hξ
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, |P.Dℓ (θt t) P.η0 ω (Pi.single a 1) - P.Dℓ (θt t) P.η0 ω₀ (Pi.single a 1) +
      (if a = P.iβ then 2 * (Lg ω - Lg ω₀) else 0)| ≤
      (if a = P.iτ then 0 else if a = P.iβ then 2 * (CG + 2) * (1 + ‖ω₀‖)⁻¹
        else CG * (2 : ℝ) ^ (γ a + 1) * wP (γ a + 1) ω₀) * ‖ω - ω₀‖ := by
    intro t ht a
    have hθa := hθt_mem t ht
    by_cases haτ : a = P.iτ
    · subst haτ
      simp only [ite_eq_right P.τβ, P.score_τ, eq_self_iff_true, ite_true, sub_self, add_zero, abs_zero, zero_mul,
        le_refl]
    by_cases haβ : a = P.iβ
    · subst haβ
      simp only [ite_eq_right haτ, eq_self_iff_true, ite_true]
      have hmvt := mvt_seg (g := fun ξ => P.Dℓ (θt t) P.η0 ξ (Pi.single P.iβ 1) + 2 * Lg ξ)
        (g' := fun ξ => fderiv ℝ (fun ω' => P.Dℓ (θt t) P.η0 ω' (Pi.single P.iβ 1)) ξ +
          (2 : ℝ) • ((1 + ‖ξ‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ξ)) (B := 2 * (CG + 2) * (1 + ‖ω₀‖)⁻¹)
        (fun ξ hξ => ((hF.diffs _ hθa _ ξ (hsegfacts ξ hξ).1).hasFDerivAt).add
          ((hasFDerivAt_log_one_add_norm (hsegfacts ξ hξ).1).1.const_mul 2))
        (fun ξ hξ => by
          obtain ⟨hξ0, hξ1, -⟩ := hsegfacts ξ hξ
          have hi := inv_le_of_half hξ1
          have hg1 := hF.gradβ _ hθa ξ hξ0
          have hg2 := (hasFDerivAt_log_one_add_norm hξ0).2
          calc ‖fderiv ℝ (fun ω' => P.Dℓ (θt t) P.η0 ω' (Pi.single P.iβ 1)) ξ +
                (2 : ℝ) • ((1 + ‖ξ‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ξ)‖
              ≤ CG * (1 + ‖ξ‖)⁻¹ + 2 * (1 + ‖ξ‖)⁻¹ := by
                refine (norm_add_le _ _).trans (add_le_add hg1 ?_)
                rw [norm_smul, Real.norm_two]; exact mul_le_mul_of_nonneg_left hg2 (by norm_num)
            _ = (CG + 2) * (1 + ‖ξ‖)⁻¹ := by ring
            _ ≤ (CG + 2) * (2 * (1 + ‖ω₀‖)⁻¹) := mul_le_mul_of_nonneg_left hi (by linarith)
            _ = 2 * (CG + 2) * (1 + ‖ω₀‖)⁻¹ := by ring)
      have e : P.Dℓ (θt t) P.η0 ω (Pi.single P.iβ 1) - P.Dℓ (θt t) P.η0 ω₀ (Pi.single P.iβ 1) +
          2 * (Lg ω - Lg ω₀) = (P.Dℓ (θt t) P.η0 ω (Pi.single P.iβ 1) + 2 * Lg ω) -
          (P.Dℓ (θt t) P.η0 ω₀ (Pi.single P.iβ 1) + 2 * Lg ω₀) := by ring
      rw [e]; exact hmvt
    · rw [ite_eq_right haβ, add_zero, ite_eq_right haτ, ite_eq_right haβ]
      exact mvt_seg (g := fun ξ => P.Dℓ (θt t) P.η0 ξ (Pi.single a 1))
        (g' := fun ξ => fderiv ℝ (fun ω' => P.Dℓ (θt t) P.η0 ω' (Pi.single a 1)) ξ)
        (fun ξ hξ => (hF.diffs _ hθa _ ξ (hsegfacts ξ hξ).1).hasFDerivAt)
        (fun ξ hξ => by
          obtain ⟨hξ0, hξ1, -⟩ := hsegfacts ξ hξ
          refine (hF.gradj _ hθa a haτ haβ ξ hξ0).trans ?_
          have := wP_le_of_half (hγ0 a) hξ1
          calc CG * wP (γ a + 1) ξ ≤ CG * ((2 : ℝ) ^ (γ a + 1) * wP (γ a + 1) ω₀) :=
                mul_le_mul_of_nonneg_left this hCG
            _ = CG * (2 : ℝ) ^ (γ a + 1) * wP (γ a + 1) ω₀ := by ring)
  have hdecomp : ∀ t, hder t = ∑ a, v a * (P.Dℓ (θt t) P.η0 ω (Pi.single a 1) -
      P.Dℓ (θt t) P.η0 ω₀ (Pi.single a 1) + (if a = P.iβ then 2 * (Lg ω - Lg ω₀) else 0)) := by
    intro t
    simp only [hhder]
    rw [clm_apply_eq_sum (P.Dℓ (θt t) P.η0 ω) v, clm_apply_eq_sum (P.Dℓ (θt t) P.η0 ω₀) v,
      ← Finset.sum_sub_distrib]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_sub]
    ring
  have hbnd : ∀ t ∈ Ico (0 : ℝ) 1, ‖hder t‖ ≤ B * ‖ω - ω₀‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    rw [hdecomp t, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a, |v a * (P.Dℓ (θt t) P.η0 ω (Pi.single a 1) - P.Dℓ (θt t) P.η0 ω₀ (Pi.single a 1) +
        (if a = P.iβ then 2 * (Lg ω - Lg ω₀) else 0))| ≤
        K' * ((if a = P.iβ then |θ P.iβ - P.ϑ0 P.iβ| * (1 + ‖ω₀‖)⁻¹ else 0) +
          (if a = P.iτ ∨ a = P.iβ then 0 else |θ a - P.ϑ0 a|) * wP (γ a + 1) ω₀) * ‖ω - ω₀‖ := by
      intro a
      rw [abs_mul]
      have hca := hc t ht' a
      have hnn : 0 ≤ ‖ω - ω₀‖ := norm_nonneg _
      have hva : |v a| = |θ a - P.ϑ0 a| := by simp [hv]
      by_cases haτ : a = P.iτ
      · subst haτ
        rw [ite_eq_left rfl, zero_mul] at hca
        have : |v P.iτ| * |P.Dℓ (θt t) P.η0 ω (Pi.single P.iτ 1) - P.Dℓ (θt t) P.η0 ω₀ (Pi.single P.iτ 1) +
            (if P.iτ = P.iβ then 2 * (Lg ω - Lg ω₀) else 0)| = 0 := by
          rw [abs_nonpos_iff.1 hca, abs_zero, mul_zero]
        rw [this]
        refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_)) hnn
        · split_ifs <;> positivity
        · refine mul_nonneg ?_ (by unfold wP; positivity); split_ifs <;> positivity
      by_cases haβ : a = P.iβ
      · subst haβ
        simp only [ite_eq_right haτ, eq_self_iff_true, ite_true, or_true, zero_mul, add_zero] at hca ⊢
        rw [hva]
        have hK2 : 2 * (CG + 2) ≤ K' := by rw [hK']; nlinarith
        calc |θ P.iβ - P.ϑ0 P.iβ| * |P.Dℓ (θt t) P.η0 ω (Pi.single P.iβ 1) -
              P.Dℓ (θt t) P.η0 ω₀ (Pi.single P.iβ 1) + 2 * (Lg ω - Lg ω₀)|
            ≤ |θ P.iβ - P.ϑ0 P.iβ| * (2 * (CG + 2) * (1 + ‖ω₀‖)⁻¹ * ‖ω - ω₀‖) :=
              mul_le_mul_of_nonneg_left hca (abs_nonneg _)
          _ ≤ |θ P.iβ - P.ϑ0 P.iβ| * (K' * (1 + ‖ω₀‖)⁻¹ * ‖ω - ω₀‖) := by gcongr
          _ = K' * (|θ P.iβ - P.ϑ0 P.iβ| * (1 + ‖ω₀‖)⁻¹) * ‖ω - ω₀‖ := by ring
      · have hor : ¬(a = P.iτ ∨ a = P.iβ) := by tauto
        simp only [ite_eq_right haτ, ite_eq_right haβ, ite_eq_right hor, add_zero, zero_add] at hca ⊢
        rw [hva]
        have hKj : CG * (2 : ℝ) ^ (γ a + 1) ≤ K' := by
          have h1 : (2 : ℝ) ^ (γ a + 1) ≤ ∑ j, (2 : ℝ) ^ (γ j + 1) :=
            Finset.single_le_sum (f := fun j => (2 : ℝ) ^ (γ j + 1)) (fun j _ => by positivity)
              (Finset.mem_univ a)
          have h2 : 0 ≤ (2 : ℝ) ^ (γ a + 1) := by positivity
          rw [hK']; nlinarith
        have hw : 0 ≤ wP (γ a + 1) ω₀ := by unfold wP; positivity
        calc |θ a - P.ϑ0 a| * |P.Dℓ (θt t) P.η0 ω (Pi.single a 1) - P.Dℓ (θt t) P.η0 ω₀ (Pi.single a 1)|
            ≤ |θ a - P.ϑ0 a| * (CG * (2 : ℝ) ^ (γ a + 1) * wP (γ a + 1) ω₀ * ‖ω - ω₀‖) :=
              mul_le_mul_of_nonneg_left hca (abs_nonneg _)
          _ ≤ |θ a - P.ϑ0 a| * (K' * wP (γ a + 1) ω₀ * ‖ω - ω₀‖) := by gcongr
          _ = K' * (|θ a - P.ϑ0 a| * wP (γ a + 1) ω₀) * ‖ω - ω₀‖ := by ring
    refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, hB]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := hfun) (a := 0) (b := 1)
    (fun t _ => (hderiv t).hasDerivWithinAt) hbnd 1 (by simp)
  have e1 : hfun 1 - hfun 0 = P.PhiC θ ω - P.PhiC θ ω₀ := by
    simp only [hhfun, hθt, hv, one_smul, zero_smul, add_zero, add_sub_cancel, PhiC, hLg, Pi.sub_apply]
    ring
  rw [e1, sub_zero, mul_one] at hmvt
  exact hmvt

end NlBetaFamily

end MLEJets.NlBeta
