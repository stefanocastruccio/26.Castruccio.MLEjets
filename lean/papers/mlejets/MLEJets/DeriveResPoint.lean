import MLEJets.DeriveResSymb

/-!
# Pointwise symbol bounds on `𝒰ₙ × H` (mean value estimates)

For a finite representation `F` with (E) on `𝒰ₙ × H` (`FinRep.Ept`: `|∂_{u_a}r| ≤ Mₐ`, `|∂_{u_b}∂_{u_a}r| ≤ MₐM_b`) and
the mixed bound of (N) (`|∂_{u_a}∂_η r| ≤ Mₐ w`, for a field `Lη = ∂_η r` within `H`), on a convex `𝒰ₙ` and a convex
`H ∋ η₀` of diameter `≤ D` (`tool_lik.tex`, `lem:lk-bounds`, proofs of (c), (d)): at every frequency,

* `abs_r_sub_r0_le`: `|r_{u,η} - r_{0,η}| ≤ ‖u‖ ∑ₐMₐ`;
* `abs_dr_sub_dr0_le`: `|∂ₐr_{u,η} - ∂ₐr_{0,η}| ≤ ‖u‖ (∑ₐMₐ)²`;
* `norm_Lη_sub_le`: `‖∂_η r_{u,η} - ∂_η r_{0,η}‖ ≤ ‖u‖ (∑ₐMₐ) w`;
* `abs_mixed_sub_le`: `|r_{u,η} - r_{u,η₀} - r_{0,η} + r_{0,η₀}| ≤ ‖u‖ (∑ₐMₐ) w D`;
* `abs_dr0_sub_le`: `|∂ₐr_{0,η} - ∂ₐr_{0,η₀}| ≤ (∑ₐMₐ) w D` (difference quotients of the previous bound; no symmetry
  of mixed partials needed).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveRes

open Filter Topology Matrix MLEJets.Bridge Set

set_option linter.unusedSectionVars false

/-- `‖L‖ ≤ ∑ₐ ‖L eₐ‖` for a linear map on `Fin q → ℝ` (sup norm). -/
lemma opNorm_le_sum_single {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin q → ℝ) →L[ℝ] F) : ‖L‖ ≤ ∑ a, ‖L (Pi.single a 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ a, x a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖L x‖ = ‖∑ a, x a • L (Pi.single a 1)‖ := by
        conv_lhs => rw [hx]
        simp only [map_sum, map_smul]
    _ ≤ ∑ a, ‖x a • L (Pi.single a 1)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖x‖ * ‖L (Pi.single a 1)‖ := by
        gcongr with a; rw [norm_smul]; gcongr; exact norm_le_pi_norm x a
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} (F : FinRep q N m)

section Point

variable {n : ℕ} {U : Set (Fin q → ℝ)} {H : Set N}

/-- `|r_{u,η} - r_{0,η}| ≤ ‖u‖ ∑ₐMₐ` ((E) on the convex `U ∋ 0, u`). -/
lemma abs_r_sub_r0_le (hU : Convex ℝ U) (hE : ∀ v ∈ U, F.Ept n v η) {u : Fin q → ℝ} (hu : u ∈ U) (h0 : 0 ∈ U)
    (j : Fin (F.K n)) : |F.r n u η j - F.r n 0 η j| ≤ ‖u‖ * ∑ a, F.M n a j := by
  have h := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => F.r n v η j)
    (f' := fun v => F.Dr n v η j) (C := ∑ a, F.M n a j) (fun v hv => ((hE v hv j).1).hasFDerivWithinAt)
    (fun v hv => (opNorm_le_sum_single _).trans (Finset.sum_le_sum fun a _ => by
      rw [Real.norm_eq_abs]; exact (hE v hv j).2.2.1 a)) h0 hu
  simpa [Real.norm_eq_abs, mul_comm] using h

/-- `|∂ₐr_{u,η} - ∂ₐr_{0,η}| ≤ ‖u‖ (∑ₐMₐ)²` ((E), second derivatives). -/
lemma abs_dr_sub_dr0_le (hU : Convex ℝ U) (hE : ∀ v ∈ U, F.Ept n v η) (hM : ∀ a j, 0 ≤ F.M n a j)
    {u : Fin q → ℝ} (hu : u ∈ U) (h0 : 0 ∈ U) (a : Fin q) (j : Fin (F.K n)) :
    |F.dr n a u η j - F.dr n a 0 η j| ≤ ‖u‖ * (∑ b, F.M n b j) ^ 2 := by
  have h := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => F.Dr n v η j (Pi.single a 1))
    (f' := fun v => F.D2r n a v η j) (C := (∑ b, F.M n b j) ^ 2)
    (fun v hv => ((hE v hv j).2.1 a).hasFDerivWithinAt)
    (fun v hv => (opNorm_le_sum_single _).trans (by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Real.norm_eq_abs]
      refine ((hE v hv j).2.2.2 a b).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hM b j)
      exact Finset.single_le_sum (f := fun c => F.M n c j) (fun c _ => hM c j) (Finset.mem_univ a))) h0 hu
  simpa [FinRep.dr, Real.norm_eq_abs, mul_comm] using h

/-- **The mixed bound integrated in `u`**: `‖∂_η r_{u,η} - ∂_η r_{0,η}‖ ≤ ‖u‖ (∑ₐMₐ) w` ((N) mixed, convex `U`). -/
lemma norm_Lη_sub_le {w : ℝ → ℝ} {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ}
    (hU : Convex ℝ U) (hmix : ∀ v ∈ U, ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ,
      HasFDerivWithinAt (fun v => Lη n v η j) Lm U v ∧ ∀ a, ‖Lm (Pi.single a 1)‖ ≤ F.M n a j * w (F.ρ n j))
    {u : Fin q → ℝ} (hu : u ∈ U) (h0 : 0 ∈ U) :
    ‖Lη n u η j - Lη n 0 η j‖ ≤ ‖u‖ * ((∑ a, F.M n a j) * w (F.ρ n j)) := by
  classical
  choose Lm hLm using hmix
  have h := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => Lη n v η j)
    (f' := fun v => if hv : v ∈ U then Lm v hv else 0) (C := (∑ a, F.M n a j) * w (F.ρ n j))
    (fun v hv => by simpa [hv] using (hLm v hv).1)
    (fun v hv => by
      simp only [hv, dite_true]
      refine (opNorm_le_sum_single _).trans ?_
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => (hLm v hv).2 a) h0 hu
  simpa [mul_comm] using h

/-- **The mixed difference** (`lem:lk-bounds`(iv) with (N) mixed): with `U`, `H` convex,
`|r_{u,η} - r_{u,η₀} - r_{0,η} + r_{0,η₀}| ≤ ‖u‖ (∑ₐMₐ) w ‖η - η₀‖`. -/
lemma abs_mixed_sub_le {w : ℝ → ℝ} {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ}
    (hU : Convex ℝ U) (hH : Convex ℝ H) {j : Fin (F.K n)}
    (hmix : ∀ v ∈ U, ∀ e ∈ H, HasFDerivWithinAt (fun e => F.r n v e j) (Lη n v e j) H e ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v e j) Lm U v ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ F.M n a j * w (F.ρ n j))
    {u : Fin q → ℝ} (hu : u ∈ U) (h0 : 0 ∈ U) {η η₀ : N} (hη : η ∈ H) (hη₀ : η₀ ∈ H) :
    |F.r n u η j - F.r n u η₀ j - F.r n 0 η j + F.r n 0 η₀ j| ≤
      ‖u‖ * ((∑ a, F.M n a j) * w (F.ρ n j)) * ‖η - η₀‖ := by
  have h := hH.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => F.r n u e j - F.r n 0 e j)
    (f' := fun e => Lη n u e j - Lη n 0 e j) (C := ‖u‖ * ((∑ a, F.M n a j) * w (F.ρ n j)))
    (fun e he => ((hmix u hu e he).1).sub ((hmix 0 h0 e he).1))
    (fun e he => norm_Lη_sub_le F hU (fun v hv => (hmix v hv e he).2) hu h0) hη₀ hη
  rw [Real.norm_eq_abs] at h
  calc _ = |F.r n u η j - F.r n 0 η j - (F.r n u η₀ j - F.r n 0 η₀ j)| := by ring_nf
    _ ≤ _ := h

/-- **The `u`-derivative at `η` versus `η₀`**: `|∂ₐr_{0,η} - ∂ₐr_{0,η₀}| ≤ (∑ₐMₐ) w ‖η - η₀‖` (difference quotients
of `abs_mixed_sub_le`, `U` a neighbourhood of `0`). -/
lemma abs_dr0_sub_le {w : ℝ → ℝ} {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ}
    (hU : Convex ℝ U) (hU0 : U ∈ 𝓝 (0 : Fin q → ℝ)) (hH : Convex ℝ H) {j : Fin (F.K n)}
    (hmix : ∀ v ∈ U, ∀ e ∈ H, HasFDerivWithinAt (fun e => F.r n v e j) (Lη n v e j) H e ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v e j) Lm U v ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ F.M n a j * w (F.ρ n j))
    {η η₀ : N} (hη : η ∈ H) (hη₀ : η₀ ∈ H) (hE : F.Ept n 0 η) (hE₀ : F.Ept n 0 η₀)
    (hM : ∀ a, 0 ≤ F.M n a j) (hw : 0 ≤ w (F.ρ n j)) (a : Fin q) :
    |F.dr n a 0 η j - F.dr n a 0 η₀ j| ≤ (∑ b, F.M n b j) * w (F.ρ n j) * ‖η - η₀‖ := by
  have h0 : (0 : Fin q → ℝ) ∈ U := mem_of_mem_nhds hU0
  have hG : HasFDerivAt (fun v => F.r n v η j - F.r n v η₀ j) (F.Dr n 0 η j - F.Dr n 0 η₀ j) 0 :=
    (hE j).1.sub (hE₀ j).1
  have hC : 0 ≤ (∑ b, F.M n b j) * w (F.ρ n j) * ‖η - η₀‖ :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun b _ => hM b) hw) (norm_nonneg _)
  have hlip := hG.le_of_lip' hC (by
    filter_upwards [hU0] with v hv
    have := abs_mixed_sub_le F hU hH hmix hv h0 hη hη₀
    rw [Real.norm_eq_abs, sub_zero]
    calc |F.r n v η j - F.r n v η₀ j - (F.r n 0 η j - F.r n 0 η₀ j)|
        = |F.r n v η j - F.r n v η₀ j - F.r n 0 η j + F.r n 0 η₀ j| := by ring_nf
      _ ≤ _ := this
      _ = _ := by ring)
  have h1 := (F.Dr n 0 η j - F.Dr n 0 η₀ j).le_of_opNorm_le hlip (Pi.single a 1)
  have hn1 : ‖(Pi.single a (1 : ℝ) : Fin q → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      by_cases h : i = a <;> simp [h]
  rw [Real.norm_eq_abs] at h1
  change |F.Dr n 0 η j (Pi.single a 1) - F.Dr n 0 η₀ j (Pi.single a 1)| ≤ _ at h1
  simp only [FinRep.dr]
  exact h1.trans (mul_le_of_le_one_right hC hn1)

end Point

/-- `∑ₐ |uₐ| Mₐ ≤ ‖u‖ ∑ₐ Mₐ`. -/
lemma sum_abs_mul_le {n : ℕ} (hM : ∀ a j, 0 ≤ F.M n a j) (u : Fin q → ℝ) (j : Fin (F.K n)) :
    ∑ a, |u a| * F.M n a j ≤ ‖u‖ * ∑ a, F.M n a j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm u a) (hM a j)

/-- **The symbol bounds of the proof of (d) on `{‖u‖ ≤ T} × H`**, for all large `n`, at every frequency: with
`K_w` from (N) integrated along `[η₀, η]` and `D ≥ ‖η - η₀‖` on `H`,
(1) `|r_{u,η}| ≤ K_w w + T∑Mₐ`; (2) `|r_{0,η}| ≤ K_w w`; (3) `|∂ₐr_{u,η} - ∂ₐr_{0,η₀}| ≤ T(∑M)² + D(∑M)w`;
(4) `|r_{u,η} - r_{0,η} - ∑ₐuₐ∂ₐr_{0,η₀}| ≤ TD(∑M)w + T²(∑M)²/2`; (5) `|(∂_η r_{u,η} - ∂_η r_{0,η})x| ≤ T(∑M)w‖x‖`;
(6) `|∑ₐuₐ∂ₐr_{0,η₀}| ≤ T∑M`. -/
theorem symbol_bounds {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (h𝒰 : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hHc : Convex ℝ H)
    (h0H : F.η₀ ∈ H) {Dd : ℝ} (hDd : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Dd) (h4 : F.HF4) {w : ℝ → ℝ}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hN1 : F.HN1on w 𝒰 H) (hE : F.HE 𝒰 H)
    {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ} (hmix : F.HNmixOn w 𝒰 H Lη) {Tb : ℝ} (hTb : 0 ≤ Tb) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ Tb → ∀ η ∈ H, ∀ j,
      |F.r n u η j| ≤ Kw * w (F.ρ n j) + Tb * ∑ a, F.M n a j ∧
      |F.r n 0 η j| ≤ Kw * w (F.ρ n j) ∧
      (∀ a, |F.dr n a u η j - F.dr n a 0 F.η₀ j| ≤
        Tb * (∑ b, F.M n b j) ^ 2 + Dd * ((∑ b, F.M n b j) * w (F.ρ n j))) ∧
      |F.r n u η j - F.r n 0 η j - ∑ a, u a * F.dr n a 0 F.η₀ j| ≤
        Tb * Dd * ((∑ a, F.M n a j) * w (F.ρ n j)) + Tb ^ 2 * (∑ a, F.M n a j) ^ 2 / 2 ∧
      (∀ x : N, |Lη n u η j x - Lη n 0 η j x| ≤ Tb * ((∑ a, F.M n a j) * w (F.ρ n j)) * ‖x‖) ∧
      |∑ a, u a * F.dr n a 0 F.η₀ j| ≤ Tb * ∑ a, F.M n a j := by
  obtain ⟨Kw, hKw0, hKw⟩ := F.abs_r_sub_le_of_HN1on (fun x => (hw x).1) hHc h0H hDd hN1
  refine ⟨Kw, hKw0, ?_⟩
  filter_upwards [hball (Tb + 1), hE, hmix, hKw] with n hb hEn hmixn hKn u hu η hη j
  have hM : ∀ a j, 0 ≤ F.M n a j := h4.1 n
  have hw0 := (hw (F.ρ n j)).1
  have hD0 : 0 ≤ Dd := (norm_nonneg _).trans (hDd _ h0H)
  have hsub : Metric.closedBall (0 : Fin q → ℝ) Tb ⊆ 𝒰 n :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  have hu' : u ∈ 𝒰 n := hsub (mem_closedBall_zero_iff.2 hu)
  have h0' : (0 : Fin q → ℝ) ∈ 𝒰 n := hsub (Metric.mem_closedBall_self hTb)
  have hU0 : 𝒰 n ∈ 𝓝 (0 : Fin q → ℝ) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by linarith)) (Metric.ball_subset_closedBall.trans hb)
  have hEU : ∀ v ∈ 𝒰 n, F.Ept n v η := fun v hv => hEn v hv η hη
  have hmixj : ∀ v ∈ 𝒰 n, ∀ e ∈ H, HasFDerivWithinAt (fun e => F.r n v e j) (Lη n v e j) H e ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v e j) Lm (𝒰 n) v ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ F.M n a j * w (F.ρ n j) := fun v hv e he => hmixn v hv e he j
  have hr0 : F.r n 0 F.η₀ j = 0 := F.r_zero n j
  have b1 := abs_r_sub_r0_le F (h𝒰 n) hEU hu' h0' j
  have b2 := hKn 0 h0' η hη j
  rw [hr0, sub_zero] at b2
  have hsM : 0 ≤ ∑ a, F.M n a j := Finset.sum_nonneg fun a _ => hM a j
  refine ⟨?_, b2, fun a => ?_, ?_, fun x => ?_, ?_⟩
  · calc |F.r n u η j| ≤ |F.r n u η j - F.r n 0 η j| + |F.r n 0 η j| := by
          have := abs_add_le (F.r n u η j - F.r n 0 η j) (F.r n 0 η j); simpa using this
      _ ≤ ‖u‖ * ∑ a, F.M n a j + Kw * w (F.ρ n j) := add_le_add b1 b2
      _ ≤ _ := by nlinarith
  · have c1 := abs_dr_sub_dr0_le F (h𝒰 n) hEU hM hu' h0' a j
    have c2 := abs_dr0_sub_le F (h𝒰 n) hU0 hHc hmixj hη h0H (hEn 0 h0' η hη) (hEn 0 h0' F.η₀ h0H)
      (fun a => hM a j) hw0 a
    calc |F.dr n a u η j - F.dr n a 0 F.η₀ j|
        ≤ |F.dr n a u η j - F.dr n a 0 η j| + |F.dr n a 0 η j - F.dr n a 0 F.η₀ j| := by
          have := abs_add_le (F.dr n a u η j - F.dr n a 0 η j) (F.dr n a 0 η j - F.dr n a 0 F.η₀ j)
          simpa using this
      _ ≤ ‖u‖ * (∑ b, F.M n b j) ^ 2 + (∑ b, F.M n b j) * w (F.ρ n j) * ‖η - F.η₀‖ := add_le_add c1 c2
      _ ≤ _ := by
          have : 0 ≤ (∑ b, F.M n b j) * w (F.ρ n j) := mul_nonneg hsM hw0
          nlinarith [hDd η hη, sq_nonneg (∑ b, F.M n b j)]
  · have c1 := abs_mixed_sub_le F (h𝒰 n) hHc hmixj hu' h0' hη h0H
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, F.Ept n (t • u) F.η₀ := fun t ht =>
      hEn _ (hsub (mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]))) _ h0H
    have c2 := F.lk_bounds_i_symbol n u hseg j
    have c3 := sum_abs_mul_le F hM u j
    have c4 : (∑ a, |u a| * F.M n a j) ^ 2 ≤ (Tb * ∑ a, F.M n a j) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hM a j))
        (c3.trans (mul_le_mul_of_nonneg_right hu hsM)) 2
    rw [hr0] at c1
    calc |F.r n u η j - F.r n 0 η j - ∑ a, u a * F.dr n a 0 F.η₀ j|
        ≤ |F.r n u η j - F.r n u F.η₀ j - F.r n 0 η j + 0| +
            |F.r n u F.η₀ j - ∑ a, u a * F.dr n a 0 F.η₀ j| := by
          have := abs_add_le (F.r n u η j - F.r n u F.η₀ j - F.r n 0 η j + 0)
            (F.r n u F.η₀ j - ∑ a, u a * F.dr n a 0 F.η₀ j)
          ring_nf at this ⊢; linarith
      _ ≤ ‖u‖ * ((∑ a, F.M n a j) * w (F.ρ n j)) * ‖η - F.η₀‖ + (∑ a, |u a| * F.M n a j) ^ 2 / 2 :=
          add_le_add c1 c2
      _ ≤ _ := by
          have : 0 ≤ (∑ a, F.M n a j) * w (F.ρ n j) := mul_nonneg hsM hw0
          have e1 : ‖u‖ * ((∑ a, F.M n a j) * w (F.ρ n j)) * ‖η - F.η₀‖ ≤
              Tb * Dd * ((∑ a, F.M n a j) * w (F.ρ n j)) := by
            calc _ ≤ Tb * ((∑ a, F.M n a j) * w (F.ρ n j)) * Dd := by
                  gcongr; exact hDd η hη
              _ = _ := by ring
          nlinarith [c4]
  · have c := norm_Lη_sub_le F (h𝒰 n) (fun v hv => (hmixj v hv η hη).2) hu' h0'
    have := (Lη n u η j - Lη n 0 η j).le_opNorm x
    rw [Real.norm_eq_abs] at this
    change |(Lη n u η j - Lη n 0 η j) x| ≤ _
    refine this.trans (mul_le_mul_of_nonneg_right (c.trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right hu (mul_nonneg hsM hw0)
  · have hE0 := hEn 0 h0' F.η₀ h0H
    calc |∑ a, u a * F.dr n a 0 F.η₀ j| ≤ ∑ a, |u a| * F.M n a j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hE0 j).2.2.1 a) (abs_nonneg _)
      _ ≤ ‖u‖ * ∑ a, F.M n a j := sum_abs_mul_le F hM u j
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hsM

end MLEJets.DeriveRes
