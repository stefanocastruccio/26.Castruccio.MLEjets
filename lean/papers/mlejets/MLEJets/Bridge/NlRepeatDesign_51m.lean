import MLEJets.Bridge.P2NoisyEig
import MLEJets.NlTestVec

/-!
# `prop:nlorders` with repeated locations

Paper: `supp/part2.tex` l.114–117 (prop:nlorders: "the fill distance of `Tₙ` on `K₂` is at most `C₀n^{-1/d}`
(locations may repeat)"). The Lean lower bounds (`rawInfo_jet_lower`, `noisy_hinfo`) assume distinct locations.

Here they are extended to arbitrary design maps: the distinct locations form a sub-design `e : Fin kₙ → Fin Kₙ`
(`subIdx`), which carries less information (`trace_info_submatrix_le`), has the same fill distance, and has
`kₙ ≥ cKₙ` points (covering a ball of `D₂` by balls of radius `C Kₙ^{-1/d}`); the orders
`J^ε = ∫_{|ω| ≤ K^{1/s}} w_γ²` at `kₙ` and `Kₙ` are comparable (scaling, `intW_scale`).

* `subIdx`, `subIdx_spec`, `comp_subIdx_injective`, `exists_subIdx`;
* `intW_scale`, `intW_mono`, `Jε_le_of_card`;
* `card_image_ge_of_fill` (`kₙ ≥ cKₙ`);
* `rawInfo_quad_sub_le` (the sub-design has less information);
* **`rawInfo_jet_lower_rep`**, **`noisy_hinfo_rep`**: the lower bounds without injectivity.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module Set
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal Pointwise

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The sub-design of distinct locations -/

/-- One index for each distinct location of `x`. -/
def subIdx {m : ℕ} (x : Fin m → E) (i : Fin (Finset.univ.image x).card) : Fin m :=
  Classical.choose (Finset.mem_image.1 (((Finset.univ.image x).equivFin.symm i).2))

lemma subIdx_spec {m : ℕ} (x : Fin m → E) (i : Fin (Finset.univ.image x).card) :
    x (subIdx x i) = ((Finset.univ.image x).equivFin.symm i : E) :=
  (Classical.choose_spec (Finset.mem_image.1 (((Finset.univ.image x).equivFin.symm i).2))).2

lemma comp_subIdx_injective {m : ℕ} (x : Fin m → E) : Function.Injective (x ∘ subIdx x) := by
  intro i j h
  simp only [Function.comp, subIdx_spec] at h
  exact (Finset.univ.image x).equivFin.symm.injective (Subtype.ext h)

lemma subIdx_injective {m : ℕ} (x : Fin m → E) : Function.Injective (subIdx x) :=
  fun i j h => comp_subIdx_injective x (by simp only [Function.comp, h])

lemma exists_subIdx {m : ℕ} (x : Fin m → E) (j : Fin m) : ∃ i, x (subIdx x i) = x j :=
  ⟨(Finset.univ.image x).equivFin ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩, by
    rw [subIdx_spec x, Equiv.symm_apply_apply]⟩

/-! ### Orders of the weight integrals -/

lemma intW_integrableOn (γ : ℝ) (R : ℝ) :
    IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ))) (closedBall (0 : E) R) volume :=
  ((continuous_const.add continuous_norm).rpow_const fun ω =>
    Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne').continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma intW_mono (γ : ℝ) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    ∫ ω in closedBall (0 : E) R₁, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ ∫ ω in closedBall (0 : E) R₂, (1 + ‖ω‖) ^ (-(2 * γ)) :=
  setIntegral_mono_set (intW_integrableOn γ R₂) (Eventually.of_forall fun ω => by positivity)
    (Eventually.of_forall fun ω hω => closedBall_subset_closedBall h hω)

/-- **Scaling**: `∫_{|ω|≤R} w_γ² ≤ t^{-d}∫_{|ω|≤tR} w_γ²` for `0 < t ≤ 1`, `γ ≥ 0`. -/
lemma intW_scale {γ : ℝ} (hγ : 0 ≤ γ) {R t : ℝ} (hR : 0 ≤ R) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω in closedBall (0 : E) R, (1 + ‖ω‖) ^ (-(2 * γ)) ≤
      (t ^ d)⁻¹ * ∫ ω in closedBall (0 : E) (t * R), (1 + ‖ω‖) ^ (-(2 * γ)) := by
  have hfin : finrank ℝ E = d := finrank_euclideanSpace_fin
  set f : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-(2 * γ))
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  have hs := Measure.setIntegral_comp_smul_of_pos volume f (closedBall (0 : E) (t * R)) hti
  have hball : t⁻¹ • closedBall (0 : E) (t * R) = closedBall (0 : E) R := by
    rw [smul_closedBall _ _ (by positivity), smul_zero, Real.norm_eq_abs, abs_of_pos hti, ← mul_assoc,
      inv_mul_cancel₀ ht0.ne', one_mul]
  rw [hball, hfin, inv_pow, inv_inv] at hs
  -- `∫_{B(R)} f = t^{-d} ∫_{B(tR)} f(t⁻¹ω)`
  have hpos : 0 < t ^ d := pow_pos ht0 d
  have e : ∫ ω in closedBall (0 : E) R, f ω = (t ^ d)⁻¹ * ∫ ω in closedBall (0 : E) (t * R), f (t⁻¹ • ω) := by
    rw [hs, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpos.le)
  have hint1 : IntegrableOn (fun ω => f (t⁻¹ • ω)) (closedBall (0 : E) (t * R)) volume := by
    have hc : Continuous fun ω : E => f (t⁻¹ • ω) :=
      ((continuous_const.add (continuous_norm.comp (continuous_const_smul t⁻¹))).rpow_const fun ω =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖t⁻¹ • ω‖).ne')
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine setIntegral_mono_on hint1 (intW_integrableOn γ _) measurableSet_closedBall fun ω _ => ?_
  show (1 + ‖t⁻¹ • ω‖) ^ (-(2 * γ)) ≤ (1 + ‖ω‖) ^ (-(2 * γ))
  have hn : ‖ω‖ ≤ ‖t⁻¹ • ω‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hti]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv_iff₀.2 ⟨ht0, ht1⟩)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-! ### Counting the distinct locations -/

/-- **A set with nonempty interior forces many distinct locations**: if every point of `D₂` is within `r` of some
location, the number of distinct locations is at least `vol(B(y₀,ρ))/vol(B(0,r))`. -/
lemma card_image_ge_of_fill {m : ℕ} (x : Fin m → E) {D₂ : Set E} {y₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball y₀ ρ ⊆ D₂) {r : ℝ} (hr : 0 < r) (hfill : ∀ y ∈ D₂, ∃ i, dist (x i) y ≤ r) :
    volume (ball y₀ ρ) ≤ (Finset.univ.image x).card * volume (closedBall (0 : E) r) := by
  have hsub : ball y₀ ρ ⊆ ⋃ p ∈ Finset.univ.image x, closedBall p r := by
    intro y hy
    obtain ⟨i, hi⟩ := hfill y (hball hy)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem x (Finset.mem_univ i)))
      (by rw [mem_closedBall, dist_comm]; exact hi)
  calc volume (ball y₀ ρ) ≤ volume (⋃ p ∈ Finset.univ.image x, closedBall p r) := measure_mono hsub
    _ ≤ ∑ p ∈ Finset.univ.image x, volume (closedBall p r) := measure_biUnion_finset_le _ _
    _ = ∑ _p ∈ Finset.univ.image x, volume (closedBall (0 : E) r) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Measure.addHaar_closedBall _ _ hr.le, Measure.addHaar_closedBall _ _ hr.le]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ)

/-- **A sub-design carries less information** (quadratic form). -/
theorem rawInfo_quad_sub_le (hσ : 0 < σ0sq) (n : ℕ) (v : Fin (q + 1) → ℝ) {K' : ℕ → ℕ}
    (x' : ∀ n, Fin (K' n) → E) (e : Fin (K' n) → Fin (K n)) (he : Function.Injective e) (hx' : x' n = x n ∘ e) :
    v ⬝ᵥ (P.rawInfo K' x' σ0sq n *ᵥ v) ≤ v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  have hq : ∀ (K₁ : ℕ → ℕ) (x₁ : ∀ n, Fin (K₁ n) → E), v ⬝ᵥ (P.rawInfo K₁ x₁ σ0sq n *ᵥ v) =
      ((P.S0 K₁ x₁ σ0sq n)⁻¹ * P.rawDSv K₁ x₁ n v * (P.S0 K₁ x₁ σ0sq n)⁻¹ * P.rawDSv K₁ x₁ n v).trace / 2 :=
    fun K₁ x₁ => quad_info_eq _ _ v
  rw [hq, hq]
  have hS : P.S0 K' x' σ0sq n = (P.S0 K x σ0sq n).submatrix e e := by
    simp only [S0]
    rw [hx', specCov_comp]
    ext i j
    simp [Matrix.one_apply, he.eq_iff]
  have hD : P.rawDSv K' x' n v = (P.rawDSv K x n v).submatrix e e := by
    simp only [rawDSv, rawDS]
    rw [hx']
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, specCov_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [Matrix.one_apply, he.eq_iff]
  rw [hS, hD]
  have h := trace_info_submatrix_le (P.S0 K x σ0sq n) (P.rawDSv K x n v) (P.S0_posDef K x σ0sq hσ n)
    (P.rawDSv_symm K x n v) e he
  linarith

/-- **`J^ε` at `Kₙ` is at most `t^{-d}` times `J^ε` at `kₙ` when `c₀Kₙ ≤ kₙ`** (`t = c₀^{1/s}`). -/
lemma Jε_le_of_card {K' : ℕ → ℕ} (n : ℕ) (j : Fin q) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1)
    (hk : c₀ * (K n : ℝ) ≤ (K' n : ℝ)) :
    P.Jε K n j ≤ ((c₀ ^ P.s⁻¹) ^ d)⁻¹ * P.Jε K' n j := by
  have hs : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  have ht0 : 0 < c₀ ^ P.s⁻¹ := Real.rpow_pos_of_pos hc0 _
  have ht1 : c₀ ^ P.s⁻¹ ≤ 1 := Real.rpow_le_one hc0.le hc1 (inv_nonneg.2 hs.le)
  rw [Jε_eq_integral, Jε_eq_integral]
  refine (intW_scale (P.γ_nonneg j) (Real.rpow_nonneg (Nat.cast_nonneg _) _) ht0 ht1).trans ?_
  refine mul_le_mul_of_nonneg_left (intW_mono _ ?_) (inv_nonneg.2 (pow_nonneg ht0.le _))
  rw [← Real.mul_rpow hc0.le (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) hk (inv_nonneg.2 hs.le)


/-- **Counting**: if every point of a ball `B(y₀,ρ)` is within `C K^{-1/d}` of a location, there are at least
`(ρ/C)^d K` distinct locations. -/
lemma card_image_ge_mul {m : ℕ} (hd : 1 ≤ d) (x : Fin m → E) {D₂ : Set E} {y₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball y₀ ρ ⊆ D₂) {C : ℝ} (hC : 0 < C) (hm : 1 ≤ (m : ℝ))
    (hfill : ∀ y ∈ D₂, ∃ i, dist (x i) y ≤ C * (m : ℝ) ^ (-(1 / (d : ℝ)))) :
    (ρ / C) ^ d * (m : ℝ) ≤ (Finset.univ.image x).card := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < m := by linarith
  set rn := C * (m : ℝ) ^ (-(1 / (d : ℝ))) with hrn_def
  have hrn : 0 < rn := by positivity
  have hv := card_image_ge_of_fill x hρ hball hrn hfill
  have hfin : finrank ℝ E = d := finrank_euclideanSpace_fin
  rw [Measure.addHaar_ball_of_pos _ _ hρ, Measure.addHaar_closedBall _ _ hrn.le, hfin] at hv
  set V := volume (ball (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set k : ℕ := (Finset.univ.image x).card
  have hv' : ENNReal.ofReal (ρ ^ d) ≤ ENNReal.ofReal (k * rn ^ d) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    rw [← mul_assoc] at hv
    exact (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hv
  have hv'' : ρ ^ d ≤ k * rn ^ d := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hv'
  have hr : rn ^ d = C ^ d * (m : ℝ)⁻¹ := by
    rw [hrn_def, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul hm0.le]
    congr 1
    rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
  rw [hr] at hv''
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : ρ ^ d * m ≤ k * (C ^ d * (m : ℝ)⁻¹) * m := mul_le_mul_of_nonneg_right hv'' hm0.le
  calc ρ ^ d * m ≤ k * (C ^ d * (m : ℝ)⁻¹) * m := this
    _ = k * C ^ d := by field_simp

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ)

set_option maxHeartbeats 1600000 in
/-- **`rawInfo_jet_lower` with repeated locations allowed** (prop:nlorders, "locations may repeat"). -/
theorem rawInfo_jet_lower_rep (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) ≤
        v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  set K' : ℕ → ℕ := fun n => (Finset.univ.image (x n)).card with hK'def
  set x' : ∀ n, Fin (K' n) → E := fun n => x n ∘ subIdx (x n) with hx'def
  have hx' : ∀ n, Function.Injective (x' n) := fun n => comp_subIdx_injective (x n)
  obtain ⟨y0, hy0⟩ := hDi
  obtain ⟨ρ, hρ, hballρ⟩ := Metric.isOpen_iff.1 isOpen_interior y0 hy0
  have hballD : ball y0 ρ ⊆ D := fun y hy => interior_subset (hballρ hy)
  set Ch' := max Ch 1 with hCh'def
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c0 : ℝ := min 1 ((ρ / Ch') ^ d) with hc0def
  have hc0 : 0 < c0 := lt_min one_pos (by positivity)
  have hc1 : c0 ≤ 1 := min_le_left _ _
  have hfillC : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch' * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill] with n hn y hy
    obtain ⟨i, hi⟩ := hn y hy
    exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hcount : ∀ᶠ n in atTop, c0 * (K n : ℝ) ≤ (K' n : ℝ) ∧ (K' n : ℝ) ≤ K n ∧ 0 < K' n := by
    filter_upwards [hfillC, hK.eventually_ge_atTop 1] with n hn hK1
    have h1 := card_image_ge_mul hd (x n) hρ hballD hCh' hK1 hn
    have h2 : (K' n : ℝ) ≤ K n := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (K n)))) (f := x n)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : c0 * (K n : ℝ) ≤ (K' n : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h1
    refine ⟨h3, h2, ?_⟩
    have : (0 : ℝ) < K' n := lt_of_lt_of_le (by positivity) h3
    exact_mod_cast this
  have hK' : Tendsto (fun n => ((K' n : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hcount.mono fun n h => h.1) (hK.const_mul_atTop hc0)
  have hfillx' : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x' n i) y ≤ Ch' * ((K' n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfillC, hcount] with n hn hc y hy
    obtain ⟨j, hj⟩ := hn y hy
    obtain ⟨i, hi⟩ := exists_subIdx (x n) j
    refine ⟨i, ?_⟩
    show dist (x n (subIdx (x n) i)) y ≤ _
    rw [hi]
    refine hj.trans ?_
    have hk0 : (0 : ℝ) < K' n := by exact_mod_cast hc.2.2
    have h1 : ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) ≤ ((K' n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hk0 hc.2.1 (neg_nonpos.2 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 hCh'.le
  obtain ⟨c1, hc1pos, hlow⟩ := P.rawInfo_jet_lower K' x' σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr ⟨y0, hy0⟩ hx' hK'
    hfillx'
  have hs : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  set t := c0 ^ P.s⁻¹ with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  refine ⟨c1 * t ^ d, by positivity, ?_⟩
  filter_upwards [hlow, hcount] with n hn hc v hv
  have htd : 0 < t ^ d := by positivity
  have hJ : ∀ j, t ^ d * P.Jε K n j ≤ P.Jε K' n j := fun j => by
    have := P.Jε_le_of_card K n j hc0 hc1 hc.1
    calc t ^ d * P.Jε K n j ≤ t ^ d * ((t ^ d)⁻¹ * P.Jε K' n j) := mul_le_mul_of_nonneg_left this htd.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ htd.ne', one_mul]
  have hsum : t ^ d * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) ≤
      ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K' n j) a : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    induction a using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      have := mul_le_mul_of_nonneg_left (hJ j) (sq_nonneg (v (Fin.castSucc j)))
      linarith
  have hsub := P.rawInfo_quad_sub_le K x σ0sq hσ n v x' (subIdx (x n)) (subIdx_injective (x n)) rfl
  calc c1 * t ^ d * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ)
      = c1 * (t ^ d * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ)) := by ring
    _ ≤ c1 * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K' n j) a : ℝ) :=
        mul_le_mul_of_nonneg_left hsum hc1pos.le
    _ ≤ v ⬝ᵥ (P.rawInfo K' x' σ0sq n *ᵥ v) := hn v hv
    _ ≤ _ := hsub


/-- **`noisy_hinfo` with repeated locations allowed**: `I_{n,jj} ≥ cJ^ε_{n,j}`. -/
theorem noisy_hinfo_rep (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
  obtain ⟨c, hc, hlow⟩ := P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill
  refine ⟨c, hc, hlow.mono fun n hn j => ?_⟩
  have h := hn (Pi.single (Fin.castSucc j) 1) (by simp [Fin.castSucc_ne_last])
  have e1 : ∑ a, (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) a ^ 2 *
      (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) = P.Jε K n j := by
    rw [Finset.sum_eq_single (Fin.castSucc j) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
      (P.rawInfo K x σ0sq n *ᵥ Pi.single (Fin.castSucc j) 1) = P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
    simp
  rw [e1, e2] at h
  exact h

end P1ScoreFamily

end MLEJets.Bridge
