import MLEJets.Bridge.P1CorVerifyCPaper

/-!
# `cor:verify`(c) with the `ω`-gradient bounds of `ass:global` in the paper's pointwise form

Paper: `supp/part3.tex` l.14 (`ass:global`: "Assumptions `ass:ellip` and `ass:scorebounds` hold uniformly on a
neighbourhood of `Θ × H`, including the bounds on gradients in `ω` and `|∇_ω log f| ≤ Cw_1` at every point of it"),
(B2) l.40: `|∇_ω ∂_j f_ϑ| ≤ C w_j (1+|ω|)⁻¹ f_ϑ`.

* `wN_one_eq`: `w_1(t) = (1+t)⁻¹`, `t ≥ 0`.
* `P1ScoreLocal'.score_hasFDerivAt_B2`: (B2) for `∂_af_ϑ` and `|∇_ω log f_ϑ| ≤ Cw_1` give
  `|∇_ω s_{ϑ,a}| ≤ C(1+C_ℓ) w_a w_1` (`s_a = ∂_a f/f`, quotient rule, (B1)).
* `P1ScoreLocal'.Ldiff_of_score_grad`: `|∇_ω log f_ϑ - ∇_ω log f_{ϑ₀}| ≤ K ∑_a |ϑ_a - ϑ₀_a| w_a w_1` from the score
  gradient bound (mean value theorem in `ϑ` along the segment and in `ω` on small balls).
* **`P1ScoreLocal'.cor_verify_c_paper_B2`**: `cor_verify_c_paper` with these pointwise hypotheses in place of the
  integrated `hLdiff`, `hLb`, `hL0`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module Set
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma wN_one_eq {t : ℝ} (ht : 0 ≤ t) : wN 1 t = (1 + t)⁻¹ := by
  rw [wN, abs_of_nonneg ht, Real.rpow_neg_one]

lemma continuous_wN_toLp' (γ : ℝ) : Continuous fun v : Fin d → ℝ => wN γ ‖(WithLp.toLp 2 v : E)‖ := by
  unfold wN
  exact (continuous_const.add (PiLp.continuous_toLp 2 _).norm.abs).rpow_const fun v => Or.inl (ne_of_gt (by
    show (0 : ℝ) < 1 + |‖(WithLp.toLp 2 v : E)‖|
    have := abs_nonneg ‖(WithLp.toLp 2 v : E)‖
    linarith))

lemma clm_apply_eq_sum_single (f : (Fin q → ℝ) →L[ℝ] ℝ) (v : Fin q → ℝ) :
    f v = ∑ a, v a * f (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, smul_eq_mul]

namespace P1ScoreLocal'

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreLocal' q N d)

/-- **Gradient of the score symbol from (B2)**: if `∇_ω log f_ϑ = L` with `|L| ≤ A(1+|ω|)⁻¹` and
`∇_ω ∂_af_ϑ = G` with `|G| ≤ A w_a (1+|ω|)⁻¹ f_ϑ` (here `∂_af_ϑ = s_af_ϑ`), then `s_a` is differentiable in `ω` with
`|∇_ω s_a| ≤ A(1+C_ℓ) w_a w_1` (quotient rule and (B1) `|s_a| ≤ C_ℓw_a`). -/
lemma score_hasFDerivAt_B2 {θ : Fin q → ℝ} (hθ : θ ∈ P.U) (a : Fin q) {w : Fin d → ℝ}
    {L G : (Fin d → ℝ) →L[ℝ] ℝ} {AL : ℝ} (hAL : 0 ≤ AL)
    (hL : HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) L w)
    (hLb : ‖L‖ ≤ AL * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹)
    (hG : HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) *
      Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w'))) G w)
    (hGb : ‖G‖ ≤ AL * wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ *
      Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w))) :
    ∃ S : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1)) S w ∧
      ‖S‖ ≤ AL * (1 + P.Cℓ) * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖) := by
  have he : HasFDerivAt (fun w' : Fin d → ℝ => Real.exp (-P.ℓ θ P.η0 (WithLp.toLp 2 w')))
      (Real.exp (-P.ℓ θ P.η0 (WithLp.toLp 2 w)) • -L) w := hL.neg.exp
  have hp : HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) *
      Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w')) * Real.exp (-P.ℓ θ P.η0 (WithLp.toLp 2 w')))
      ((P.Dℓ θ P.η0 (WithLp.toLp 2 w) (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w))) •
        (Real.exp (-P.ℓ θ P.η0 (WithLp.toLp 2 w)) • -L) + Real.exp (-P.ℓ θ P.η0 (WithLp.toLp 2 w)) • G) w :=
    hG.mul he
  have hfun : (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) *
      Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w')) * Real.exp (-P.ℓ θ P.η0 (WithLp.toLp 2 w'))) =
      fun w' => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) := by
    funext w'; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hfun] at hp
  refine ⟨_, hp, ?_⟩
  rw [wN_one_eq (norm_nonneg _)]
  set ℓw := P.ℓ θ P.η0 (WithLp.toLp 2 w)
  set s := P.Dℓ θ P.η0 (WithLp.toLp 2 w) (Pi.single a 1)
  set u := (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹
  set wa := wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖
  have hs : |s| ≤ P.Cℓ * wa := P.b1 θ hθ P.η0 P.η0_mem a _
  have hexp : Real.exp ℓw * Real.exp (-ℓw) = 1 := by rw [← Real.exp_add]; simp
  have hu : 0 ≤ u := inv_nonneg.2 (by positivity)
  have hwa : 0 ≤ wa := wN_nonneg _ _
  have hC := P.Cℓ_nonneg
  have h1 : ‖(s * Real.exp ℓw) • (Real.exp (-ℓw) • -L)‖ = |s| * ‖L‖ := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos (-ℓw))]
    calc |s| * Real.exp ℓw * (Real.exp (-ℓw) * ‖L‖) = |s| * (Real.exp ℓw * Real.exp (-ℓw)) * ‖L‖ := by ring
      _ = _ := by rw [hexp, mul_one]
  have h2 : ‖Real.exp (-ℓw) • G‖ = Real.exp (-ℓw) * ‖G‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖(s * Real.exp ℓw) • (Real.exp (-ℓw) • -L) + Real.exp (-ℓw) • G‖
      ≤ ‖(s * Real.exp ℓw) • (Real.exp (-ℓw) • -L)‖ + ‖Real.exp (-ℓw) • G‖ := norm_add_le _ _
    _ = |s| * ‖L‖ + Real.exp (-ℓw) * ‖G‖ := by rw [h1, h2]
    _ ≤ (P.Cℓ * wa) * (AL * u) + Real.exp (-ℓw) * (AL * wa * u * Real.exp ℓw) := by
        refine add_le_add (mul_le_mul hs hLb (norm_nonneg _) (by positivity)) ?_
        exact mul_le_mul_of_nonneg_left hGb (Real.exp_pos _).le
    _ = AL * (1 + P.Cℓ) * (wa * u) := by
        have : Real.exp (-ℓw) * (AL * wa * u * Real.exp ℓw) = AL * wa * u * (Real.exp ℓw * Real.exp (-ℓw)) := by
          ring
        rw [this, hexp]; ring

/-- **The integrated gradient bound from the score-gradient bound**: if `∇_ω log f_ϑ = L_ϑ` and every score symbol
`s_{ϑ,a}` has `|∇_ω s_{ϑ,a}| ≤ K w_a w_1` (off `0`, for `ϑ ∈ Θ`, `Θ` convex), then
`|L_ϑ - L_{ϑ₀}| ≤ K ∑_a |ϑ_a - ϑ₀_a| w_a w_1`. -/
lemma Ldiff_of_score_grad {Θ : Set (Fin q → ℝ)} (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (hLd : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 → ∃ S : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1)) S w ∧
      ‖S‖ ≤ K * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖))
    {θ : Fin q → ℝ} (hθ : θ ∈ Θ) {w : Fin d → ℝ} (hw : w ≠ 0) :
    ‖Lω θ w - Lω P.θ0 w‖ ≤
      K * ∑ a, |θ a - P.θ0 a| * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖) := by
  set W : Fin q → (Fin d → ℝ) → ℝ := fun a z =>
    wN (P.γ a) ‖(WithLp.toLp 2 z : E)‖ * wN 1 ‖(WithLp.toLp 2 z : E)‖ with hWdef
  have hWc : ∀ a, Continuous (W a) := fun a => (continuous_wN_toLp' _).mul (continuous_wN_toLp' _)
  have hφ : HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w') - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 w'))
      (Lω θ w - Lω P.θ0 w) w := (hLd θ hθ w hw).sub (hLd P.θ0 hθ0 w hw)
  set A := ∑ a, |θ a - P.θ0 a| with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set T := K * A + 1 with hTdef
  have hT : 0 < T := by positivity
  set ε' := ε / T with hε'def
  have hε' : 0 < ε' := div_pos hε hT
  have hnb : ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ ∀ a, W a z < W a w + ε' := by
    refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 w, z ≠ 0 from isOpen_ne.mem_nhds hw) ?_
    rw [eventually_all]; intro a
    exact (hWc a).continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnb
  set Cl := K * ∑ a, |θ a - P.θ0 a| * (W a w + ε') with hCldef
  have hWn : ∀ a z, 0 ≤ W a z := fun a z => mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _)
  have hCl0 : 0 ≤ Cl := mul_nonneg hK (Finset.sum_nonneg fun a _ =>
    mul_nonneg (abs_nonneg _) (by linarith [hWn a w]))
  have hlip : ∀ᶠ y in 𝓝 w, ‖(P.ℓ θ P.η0 (WithLp.toLp 2 y) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 y)) -
      (P.ℓ θ P.η0 (WithLp.toLp 2 w) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 w))‖ ≤ Cl * ‖y - w‖ := by
    filter_upwards [Metric.ball_mem_nhds w hδ] with y hy
    -- the score symbols are `K(W_a(w) + ε')`-Lipschitz on the ball
    have hsa : ∀ θ' ∈ Θ, ∀ a, |P.Dℓ θ' P.η0 (WithLp.toLp 2 y) (Pi.single a 1) -
        P.Dℓ θ' P.η0 (WithLp.toLp 2 w) (Pi.single a 1)| ≤ K * (W a w + ε') * ‖y - w‖ := by
      intro θ' hθ' a
      have := (convex_ball w δ).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w' : Fin d → ℝ => P.Dℓ θ' P.η0 (WithLp.toLp 2 w') (Pi.single a 1)) (C := K * (W a w + ε'))
        (fun z hz => (hS θ' hθ' a z (hball z hz).1).choose_spec.1.differentiableAt)
        (fun z hz => by
          obtain ⟨S, hS1, hS2⟩ := hS θ' hθ' a z (hball z hz).1
          rw [hS1.fderiv]; exact hS2.trans (mul_le_mul_of_nonneg_left ((hball z hz).2 a).le hK))
        (Metric.mem_ball_self hδ) hy
      simpa only [Real.norm_eq_abs] using this
    -- the mean value theorem in `ϑ` along the segment
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, P.θ0 + t • (θ - P.θ0) ∈ Θ := fun t ht => hΘcv.add_smul_sub_mem hθ0 hθ ht
    set G : ℝ → ℝ := fun t => P.ℓ (P.θ0 + t • (θ - P.θ0)) P.η0 (WithLp.toLp 2 y) -
      P.ℓ (P.θ0 + t • (θ - P.θ0)) P.η0 (WithLp.toLp 2 w) with hGdef
    set G' : ℝ → ℝ := fun t => P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 (WithLp.toLp 2 y) (θ - P.θ0) -
      P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 (WithLp.toLp 2 w) (θ - P.θ0) with hG'def
    have hGd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' t) (Icc 0 1) t := by
      intro t ht
      have hpath : HasDerivAt (fun t : ℝ => P.θ0 + t • (θ - P.θ0)) (θ - P.θ0) t := by
        simpa using ((hasDerivAt_id t).smul_const (θ - P.θ0)).const_add P.θ0
      have hU := hΘU (hmem t ht)
      have h1 := (P.d1 _ hU P.η0 P.η0_mem (WithLp.toLp 2 y)).comp_hasDerivAt t hpath
      have h2 := (P.d1 _ hU P.η0 P.η0_mem (WithLp.toLp 2 w)).comp_hasDerivAt t hpath
      exact (h1.sub h2).hasDerivWithinAt
    have hGb : ∀ t ∈ Ico (0 : ℝ) 1, ‖G' t‖ ≤ Cl * ‖y - w‖ := by
      intro t ht
      have hθt := hmem t (Ico_subset_Icc_self ht)
      simp only [hG'def]
      rw [clm_apply_eq_sum_single, clm_apply_eq_sum_single, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hCldef, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul]
      calc |θ a - P.θ0 a| * |P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 (WithLp.toLp 2 y) (Pi.single a 1) -
            P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 (WithLp.toLp 2 w) (Pi.single a 1)|
          ≤ |θ a - P.θ0 a| * (K * (W a w + ε') * ‖y - w‖) :=
            mul_le_mul_of_nonneg_left (hsa _ hθt a) (abs_nonneg _)
        _ = K * (|θ a - P.θ0 a| * (W a w + ε')) * ‖y - w‖ := by ring
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hGd hGb 1 (right_mem_Icc.2 zero_le_one)
    have e1 : G 1 - G 0 = (P.ℓ θ P.η0 (WithLp.toLp 2 y) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 y)) -
        (P.ℓ θ P.η0 (WithLp.toLp 2 w) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 w)) := by
      simp only [hGdef, one_smul, zero_smul, add_zero, add_sub_cancel]; ring
    rw [← e1]
    simpa using hmv
  have hb := hφ.le_of_lip' hCl0 hlip
  refine hb.trans ?_
  have hKA : K * A * ε' ≤ ε := by
    rw [hε'def, ← mul_div_assoc, div_le_iff₀ hT]
    nlinarith
  have : Cl = K * ∑ a, |θ a - P.θ0 a| * W a w + K * A * ε' := by
    rw [hCldef, hAdef]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this]
  linarith


section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(c), regular grids, with the gradient bounds of `ass:global` in the paper's pointwise form.**
`cor_verify_c_paper` with its hypotheses `hgω, hgω'`, `hLb, hL0, hLdiff` replaced by (`supp/part3.tex` l.14 and
(B2) l.40, at every `ϑ ∈ Θ`, nuisance `η₀`, `ω ≠ 0`):
* `hLd`, `hLb`: `f_ϑ` is `C¹` in `ω` with `|∇_ω log f_ϑ| ≤ C(1+|ω|)⁻¹ = Cw_1`;
* `hGd`, `hGb`: `∂_af_ϑ = s_{ϑ,a}f_ϑ` is `C¹` in `ω` with `|∇_ω ∂_af_ϑ| ≤ Cw_a(1+|ω|)⁻¹f_ϑ` ((B2)).
The integrated bound `|∇_ω log f_ϑ - ∇_ω log f_{ϑ₀}| ≤ C∑_a|ϑ_a-ϑ₀_a|w_aw_1` is derived (`Ldiff_of_score_grad`,
`score_hasFDerivAt_B2`), and (B2) for `∂_af` at the truth (`hgω`) is the case `ϑ = ϑ₀`. The remaining (B2) hypothesis
`hfω, hfω'` is the bound for `f₀` at every `ω` (including `0`). Same conclusions as `cor_verify_c_paper`. -/
theorem cor_verify_c_paper_B2 (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w)
    (hLb : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ AL * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹)
    (Gω : (Fin q → ℝ) → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (hGd : ∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) *
        Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w'))) (Gω θ a w) w)
    (hGb : ∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 →
      ‖Gω θ a w‖ ≤ AL * wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ *
        Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w)))
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ∑ a, P.whJL cD h n a a * (θ a - P.θ0 a) ^ 2 - C ≤
        ∫ ω in (Ch (h n) : Set E), (foldE (h n) (P.fθL θ) ω / foldE (h n) P.f0L ω - 1) ^ 2) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a => P.whJL cD h n a a ^ (-(1 : ℝ) / 2)
    (∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ Nn x hx n a b - P.whJL cD h n a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ Nn x hx n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    (∀ a b, Tendsto (fun n => (Pe).Δn Nn x hx n a * (Pe).Iθ Nn x hx n a b * (Pe).Δn Nn x hx n b) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 Dd ((Pe).Qf η)) ∧
          MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
  have hC := P.Cℓ_nonneg
  set AL2 := AL * (1 + P.Cℓ) with hAL2
  have hAL2a : AL ≤ AL2 := by rw [hAL2]; nlinarith
  have hAL20 : 0 ≤ AL2 := hAL.trans hAL2a
  have hS : ∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 → ∃ S : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1)) S w ∧
      ‖S‖ ≤ AL2 * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖) :=
    fun θ hθ a w hw => P.score_hasFDerivAt_B2 (hΘU hθ) a hAL (hLd θ hθ w hw) (hLb θ hθ w hw) (hGd θ hθ a w hw)
      (hGb θ hθ a w hw)
  have hLdiff : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w - Lω P.θ0 w‖ ≤
      AL2 * ∑ a, |θ a - P.θ0 a| * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖) :=
    fun θ hθ w hw => P.Ldiff_of_score_grad hΘcv hΘU hθ0 Lω hLd hAL20 hS hθ hw
  have hu1 : ∀ w : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ ≤ 1 :=
    fun w => inv_le_one_of_one_le₀ (by linarith [norm_nonneg (WithLp.toLp 2 w : E)])
  have hLb' : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ AL2 := fun θ hθ w hw =>
    (hLb θ hθ w hw).trans ((mul_le_of_le_one_right hAL (hu1 w)).trans hAL2a)
  have hL0 : ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω P.θ0 w‖ ≤ AL2 * wN 1 ‖(WithLp.toLp 2 w : E)‖ := fun w hw => by
    rw [wN_one_eq (norm_nonneg _)]
    exact (hLb P.θ0 hθ0 w hw).trans (mul_le_mul_of_nonneg_right hAL2a (inv_nonneg.2 (by positivity)))
  set Aω2 := max Aω AL
  have hfω'' : ∀ η, ‖f' η‖ ≤ Aω2 * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η := fun η =>
    (hfω' η).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.2 (by positivity))) (Real.exp_pos _).le)
  have hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (Gω P.θ0 a η) η := fun a η hη => hGd P.θ0 hθ0 a η hη
  have hgω' : ∀ a η, η ≠ 0 → ‖Gω P.θ0 a η‖ ≤ Aω2 * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η := fun a η hη => by
    have h := hGb P.θ0 hθ0 a η hη
    rw [wN, abs_of_nonneg (norm_nonneg _)] at h
    refine h.trans (le_of_eq_of_le rfl ?_)
    have h0 : 0 ≤ (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ *
        Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 η)) := by positivity
    have := mul_le_mul_of_nonneg_right (le_max_right Aω AL) h0
    simp only [f0L]
    linarith [show AL * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ *
        Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 η)) = AL * ((1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
        (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 η))) by ring,
      show Aω2 * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ *
        Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 η)) = Aω2 * ((1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
        (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 η))) by ring]
  exact P.cor_verify_c_paper (hR := hR) (hΘc := hΘc) (hΘcv := hΘcv) (hΘU := hΘU) (hΘ := hΘ) hd hDm hDd hDd0 hDf
    Nn h m hh hh1 hm hgrid hx hxm hN1 hC2 (le_max_of_le_right hAL) hfω hfω'' hgω hgω' hh0 hγd hcD hC1 hΓ hW
    hH hHR hHc hHv hη₀ hint hηs Lω hAL20 hLd hLb' hL0 hLdiff hglob

end Main

end P1ScoreLocal'

end MLEJets.Bridge
