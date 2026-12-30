import MLEJets.Bridge.NlDesign_55f
import MLEJets.MaternWitness

/-!
# a design satisfying `ass:nlregular` but not the hypothesis of `prop:nlorders`

Paper: `supp/part2.tex` l.200-213 (locally regular designs: "a separated subset averages the noise over too few
observations").

`stackPt_55f d n`: the `(2ⁿ)^d` cell centres of the cube grid of side `2^{-n}`, each observed `n + 1` times;
`stackK_55f d n = (2ⁿ)^d(n+1)`. It has only `Kₙ/(n+1) = o(Kₙ)` distinct locations.

* `nlRegularAt_replicate_55f`: `ass:nlregular` (i)-(ii) is stable under replication;
* `nlRegularAt_grid_55f`: the grid satisfies (i)-(ii) with `n' = m^d`, `r = L/m` (norming-set argument of `gd-lem:lpr`);
* **`stack_nlRegular_55f`**: `AssNlRegular_55f` for every smoothness range;
* **`stack_not_quasiUnif_55f`**: `QuasiUnifK2` fails (volume count), whatever the domain;
* `stack_not_injective_55f`: the locations are not distinct.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.R55f

open Filter Topology MeasureTheory Matrix Set GaussianLean GaussianLean.Taper MLEJets.Part1Lower MLEJets.NlBeta

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Sums over the ball of a replicated design. -/
lemma sum_ball_replicate_55f {J : Type*} [Fintype J] {N μ : ℕ} (en : Fin N ≃ J × Fin μ) (t : J → E) (r : ℝ) (x : E)
    (F : J → ℝ) :
    ∑ i ∈ ballIdx (fun i => t (en i).1) r x, F (en i).1 = μ * ∑ j ∈ ballIdx t r x, F j := by
  classical
  have h1 : ∑ i ∈ ballIdx (fun i => t (en i).1) r x, F (en i).1 =
      ∑ i, (if dist (t (en i).1) x ≤ r then F (en i).1 else 0) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp [mem_ballIdx]
  have h2 : ∑ j ∈ ballIdx t r x, F j = ∑ j, (if dist (t j) x ≤ r then F j else 0) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp [mem_ballIdx]
  rw [h1, h2, Equiv.sum_comp en (fun p : J × Fin μ => if dist (t p.1) x ≤ r then F p.1 else 0),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

lemma card_ball_replicate_55f {J : Type*} [Fintype J] {N μ : ℕ} (en : Fin N ≃ J × Fin μ) (t : J → E) (r : ℝ) (x : E) :
    ((ballIdx (fun i => t (en i).1) r x).card : ℝ) = μ * (ballIdx t r x).card := by
  have := sum_ball_replicate_55f en t r x (fun _ => 1)
  simpa using this

/-- **`ass:nlregular` (i)-(ii) is stable under replication** (locations counted with multiplicity). -/
theorem nlRegularAt_replicate_55f {J : Type*} [Fintype J] {m N μ : ℕ} (hμ : 0 < μ) (en : Fin N ≃ J × Fin μ)
    {t : J → E} {n' r c₁ C₁ : ℝ} {K₁ : Set E} (h : NlRegularAt m t n' r c₁ C₁ K₁) :
    NlRegularAt m (fun i => t (en i).1) (n' * μ) r c₁ C₁ K₁ := by
  obtain ⟨hn, hr, h1, h2, h3⟩ := h
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  refine ⟨by positivity, hr, fun x hx => ?_, fun x hx w => ?_, fun y hy ϱ hϱ => ?_⟩
  · rw [card_ball_replicate_55f]
    calc c₁ * (n' * μ) * r ^ d = μ * (c₁ * n' * r ^ d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 x hx) hμ'.le
  · have h4 := h2 x hx w
    rw [quad_gramMat_55f] at h4 ⊢
    have h5 := sum_ball_replicate_55f en t r x (fun j => (scaledFeat d m t r x j ⬝ᵥ w) ^ 2)
    have h6 : ∑ j ∈ ballIdx (fun i => t (en i).1) r x, (scaledFeat d m (fun i => t (en i).1) r x j ⬝ᵥ w) ^ 2 =
        μ * ∑ j ∈ ballIdx t r x, (scaledFeat d m t r x j ⬝ᵥ w) ^ 2 := h5
    rw [h6, card_ball_replicate_55f, mul_inv]
    refine h4.trans (le_of_eq ?_)
    field_simp
  · rw [card_ball_replicate_55f]
    calc (μ : ℝ) * (ballIdx t ϱ y).card ≤ μ * (C₁ * n' * ϱ ^ d) := mul_le_mul_of_nonneg_left (h3 y hy ϱ hϱ) hμ'.le
      _ = _ := by ring

lemma cubeM_pow_55f (hd : 0 < d) (m : ℕ) : cubeM d (m ^ d) = m := by
  have h1 := cubeM_pow_le hd (m ^ d)
  have h2 := lt_cubeM_succ_pow hd (m ^ d)
  have h3 := (Nat.pow_le_pow_iff_left hd.ne').1 h1
  have h4 := (Nat.pow_lt_pow_iff_left hd.ne').1 h2
  omega

/-- The grid points are `1/m`-separated. -/
lemma grid_sep_55f (hd : 0 < d) {m : ℕ} (hm : 0 < m) (i j : Fin (m ^ d)) (hij : i ≠ j) :
    1 / (m : ℝ) ≤ dist (cubePt d (m ^ d) i) (cubePt d (m ^ d) j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM := cubeM_pow_55f hd m
  have hi : (i : ℕ) < cubeM d (m ^ d) ^ d := by rw [hM]; exact i.2
  have hj : (j : ℕ) < cubeM d (m ^ d) ^ d := by rw [hM]; exact j.2
  set gi := (finFunctionFinEquiv.symm ⟨i, hi⟩ : Fin d → Fin (cubeM d (m ^ d)))
  set gj := (finFunctionFinEquiv.symm ⟨j, hj⟩ : Fin d → Fin (cubeM d (m ^ d)))
  have hg : gi ≠ gj := fun h => hij (by
    have := finFunctionFinEquiv.symm.injective h
    exact Fin.ext (by simpa using this))
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hg
  have ha' : ((gi a : ℕ) : ℤ) - ((gj a : ℕ) : ℤ) ≠ 0 := by
    intro h; exact ha (Fin.ext (by omega))
  have h1 : (1 : ℝ) ≤ |((gi a : ℕ) : ℝ) - ((gj a : ℕ) : ℝ)| := by
    have := Int.one_le_abs ha'
    exact_mod_cast this
  have h2 := PiLp.norm_apply_le (cubePt d (m ^ d) i - cubePt d (m ^ d) j) a
  rw [← dist_eq_norm, PiLp.sub_apply, cubePt_grid i hi, cubePt_grid j hj, Real.norm_eq_abs] at h2
  refine le_trans ?_ h2
  have e : (((gi a : ℕ) : ℝ) + 1 / 2) / (cubeM d (m ^ d) : ℕ) - (((gj a : ℕ) : ℝ) + 1 / 2) / (cubeM d (m ^ d) : ℕ) =
      (((gi a : ℕ) : ℝ) - ((gj a : ℕ) : ℝ)) / m := by
    have hM' : ((cubeM d (m ^ d) : ℕ) : ℝ) = m := by exact_mod_cast hM
    rw [hM']; ring
  rw [e, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right h1 hm'.le

/-- The centre of the cube. -/
def cMid_55f (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => 1 / 2

lemma ball_sub_cube_55f : Metric.closedBall (cMid_55f d) (1 / 2) ⊆ unitCube d := by
  intro y hy i
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have h1 := (PiLp.norm_apply_le (y - cMid_55f d) i).trans hy
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
  have h2 := abs_le.1 h1
  have h3 : (cMid_55f d) i = 1 / 2 := rfl
  rw [h3] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

set_option maxHeartbeats 1000000 in
/-- **The grid satisfies `ass:nlregular` (i)-(ii)** with `n' = m^d`, `r = L/m`, for all large `m`. -/
theorem nlRegularAt_grid_55f (hd : 1 ≤ d) (k : ℕ) :
    ∃ Lr c₁ C₁ : ℝ, 0 < Lr ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m →
      NlRegularAt k (cubePt d (m ^ d)) ((m : ℝ) ^ d) (Lr / m) c₁ C₁ (Metric.closedBall (cMid_55f d) (1 / 4)) := by
  have hd0 : 0 < d := hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  set C := markovConst d k
  have hC : 1 ≤ C := one_le_markovConst
  set Lr : ℝ := 2 * C * √d with hLr
  have hLr0 : 0 < Lr := by positivity
  obtain ⟨Kc, hKc, hcoef⟩ := exists_coeff_bound d k
  set C₁ : ℝ := (1 / Lr + 2) ^ d with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set Dm : ℝ := (Fintype.card (MultiIdx d k) : ℝ)
  have hDm : 0 ≤ Dm := Nat.cast_nonneg _
  set cg : ℝ := 1 / (C₁ * Lr ^ d * ((Dm + 1) * ((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2)) with hcg
  have hcg0 : 0 < cg := by positivity
  set c₁ : ℝ := min C₁ (min (1 / Lr ^ d) cg)
  have hc₁0 : 0 < c₁ := lt_min hC₁0 (lt_min (by positivity) hcg0)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (4 * (Lr / 2))
  refine ⟨Lr, c₁, C₁, hLr0, hc₁0, min_le_left _ _, m₀, fun m hm hm0 => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmm : 4 * (Lr / 2) ≤ m := hm₀.trans (by exact_mod_cast hm)
  have hr : 0 < Lr / m := by positivity
  have hmd : 1 ≤ m ^ d := Nat.one_le_pow _ _ hm0
  have hsep := grid_sep_55f hd0 hm0
  -- the counts
  have hup : ∀ y : E, ∀ ϱ, Lr / m ≤ ϱ → ((ballIdx (cubePt d (m ^ d)) ϱ y).card : ℝ) ≤ C₁ * (m : ℝ) ^ d * ϱ ^ d := by
    intro y ϱ hϱ
    have hϱ0 : 0 < ϱ := hr.trans_le hϱ
    refine (card_ballIdx_le _ (by positivity : (0 : ℝ) < 1 / m) hϱ0.le hsep y).trans ?_
    rw [hC₁, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 : 1 ≤ 1 / Lr * (m * ϱ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hLr0, one_mul]
      rwa [div_le_iff₀ hm', mul_comm] at hϱ
    calc 1 + 2 * ϱ / (1 / (m : ℝ)) = 1 + 2 * (m * ϱ) := by field_simp
      _ ≤ 1 / Lr * (m * ϱ) + 2 * (m * ϱ) := by linarith
      _ = _ := by ring
  -- the fill distance
  have hfill : ∀ x ∈ Metric.closedBall (cMid_55f d) (1 / 4), ∀ y ∈ Metric.closedBall x (4 * C * (√d / (4 * m))),
      ∃ j, dist (cubePt d (m ^ d) j) y ≤ 2 * (√d / (4 * m)) := by
    intro x hx y hy
    have hye : 4 * C * (√d / (4 * m)) = Lr / 2 / m := by simp only [hLr]; field_simp
    rw [hye] at hy
    have hyr : Lr / 2 / m ≤ 1 / 4 := by rw [div_le_iff₀ hm']; linarith
    have hyc : y ∈ unitCube d := ball_sub_cube_55f (by
      rw [Metric.mem_closedBall] at hx hy ⊢
      linarith [dist_triangle y x (cMid_55f d)])
    obtain ⟨j, hj⟩ := exists_cubePt_near hd0 hmd hyc
    refine ⟨j, ?_⟩
    rw [dist_comm]
    refine hj.trans (le_of_eq ?_)
    rw [cubeM_pow_55f hd0]; ring
  refine ⟨by positivity, hr, fun x hx => ?_, fun x hx w => ?_, fun y _ ϱ hϱ => hup y ϱ hϱ⟩
  · -- at least one location
    obtain ⟨j, hj⟩ := hfill x hx x (Metric.mem_closedBall_self (by positivity))
    have hjm : j ∈ ballIdx (cubePt d (m ^ d)) (Lr / m) x := by
      rw [mem_ballIdx]
      refine hj.trans ?_
      rw [show 2 * (√(d : ℝ) / (4 * m)) = √d / 2 / m by ring]
      refine div_le_div_of_nonneg_right ?_ hm'.le
      simp only [hLr]; nlinarith
    have h1 : (1 : ℝ) ≤ (ballIdx (cubePt d (m ^ d)) (Lr / m) x).card := by
      exact_mod_cast Finset.card_pos.2 ⟨j, hjm⟩
    refine le_trans ?_ h1
    have h2 : c₁ ≤ 1 / Lr ^ d := (min_le_right _ _).trans (min_le_left _ _)
    calc c₁ * (m : ℝ) ^ d * (Lr / m) ^ d ≤ 1 / Lr ^ d * (m : ℝ) ^ d * (Lr / m) ^ d := by gcongr
      _ = 1 := by rw [div_pow]; field_simp
  · -- the Gram matrix
    set t := cubePt d (m ^ d)
    set S := ballIdx t (Lr / m) x
    rw [quad_gramMat_55f]
    set Q := ∑ j ∈ S, (scaledFeat d k t (Lr / m) x j ⬝ᵥ w) ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set f : E → ℝ := fun y => polyOf w ((Lr / m)⁻¹ • (y - x))
    have hf : f ∈ polyLe d k := by
      have := polyLe_comp_affine (polyOf_mem w) (-((Lr / m)⁻¹ • x)) (Lr / m)⁻¹
      convert this using 2 with y
      simp only [f]
      congr 1
      rw [smul_sub]; abel
    have hB : ∀ j, dist (t j) x ≤ 2 * (4 * C * (√d / (4 * m))) → |f (t j)| ≤ √Q := by
      intro j hj
      have hjS : j ∈ S := by
        rw [mem_ballIdx]; refine hj.trans (le_of_eq ?_)
        simp only [hLr]; field_simp
      refine Real.abs_le_sqrt ?_
      have e : f (t j) = scaledFeat d k t (Lr / m) x j ⬝ᵥ w := polyOf_eq_dotProduct _ _
      rw [e]
      exact Finset.single_le_sum (f := fun j => (scaledFeat d k t (Lr / m) x j ⬝ᵥ w) ^ 2)
        (fun _ _ => sq_nonneg _) hjS
    have hN := norming t x (by positivity : 0 < √(d : ℝ) / (4 * m)) (hfill x hx) hf hB
    set v : MultiIdx d k → ℝ := fun α => (2 : ℝ)⁻¹ ^ (∑ i, (α.1 i : ℕ)) * w α
    have hv : ∀ z ∈ Metric.closedBall (0 : E) 1, |polyOf v z| ≤ 2 * √Q := by
      intro z hz
      have h1 : polyOf v z = polyOf w ((2 : ℝ)⁻¹ • z) := by
        rw [polyOf_eq_dotProduct, polyOf_eq_dotProduct]
        simp only [dotProduct, monoVec]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [mono_half_55f]; simp only [v]; ring
      have h2 : polyOf w ((2 : ℝ)⁻¹ • z) = f (x + (Lr / m) • ((2 : ℝ)⁻¹ • z)) := by
        simp only [f, add_sub_cancel_left]
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [h1, h2]
      refine hN _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (by norm_num)]
      have hz1 := mem_closedBall_zero_iff.1 hz
      calc Lr / m * (2⁻¹ * ‖z‖) ≤ Lr / m * (2⁻¹ * 1) := by gcongr
        _ = 4 * C * (√d / (4 * m)) := by simp only [hLr]; field_simp
    have hvn := hcoef v _ hv
    have hwα : ∀ α, w α ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2 * Q := by
      intro α
      have h1 := (norm_le_pi_norm v α).trans hvn
      have h2 : |w α| ≤ (2 : ℝ) ^ k * |v α| := by
        simp only [v]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (∑ i, (α.1 i : ℕ))), ← mul_assoc]
        refine le_mul_of_one_le_left (abs_nonneg _) ?_
        rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) α.2
      have h3 : |w α| ≤ (2 : ℝ) ^ k * (Kc * (2 * √Q)) :=
        h2.trans (mul_le_mul_of_nonneg_left (by rwa [Real.norm_eq_abs] at h1) (by positivity))
      calc w α ^ 2 = |w α| ^ 2 := (sq_abs _).symm
        _ ≤ ((2 : ℝ) ^ k * (Kc * (2 * √Q))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = ((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2 * √Q ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hQ]
    have hww : w ⬝ᵥ w ≤ Dm * (((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2 * Q) := by
      calc w ⬝ᵥ w = ∑ α, w α ^ 2 := by simp only [dotProduct, sq]
        _ ≤ ∑ _α : MultiIdx d k, ((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2 * Q := Finset.sum_le_sum fun α _ => hwα α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hww0 : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    obtain ⟨j, hj⟩ := hfill x hx x (Metric.mem_closedBall_self (by positivity))
    have hjm : j ∈ S := by
      rw [mem_ballIdx]
      refine hj.trans ?_
      rw [show 2 * (√(d : ℝ) / (4 * m)) = √d / 2 / m by ring]
      refine div_le_div_of_nonneg_right ?_ hm'.le
      simp only [hLr]; nlinarith
    have hS1 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨j, hjm⟩
    have hS2 : (S.card : ℝ) ≤ C₁ * Lr ^ d := by
      refine (hup x (Lr / m) le_rfl).trans (le_of_eq ?_)
      rw [div_pow]; field_simp
    rw [inv_mul_eq_div, le_div_iff₀ hS1]
    have hc : c₁ ≤ cg := (min_le_right _ _).trans (min_le_right _ _)
    set A : ℝ := (Dm + 1) * ((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2 with hA
    have hA0 : 0 < A := by positivity
    have hwA : w ⬝ᵥ w ≤ A * Q := by
      refine hww.trans ?_
      simp only [hA]
      have : 0 ≤ ((2 : ℝ) ^ k) ^ 2 * (Kc * 2) ^ 2 * Q := by positivity
      nlinarith
    calc c₁ * (w ⬝ᵥ w) * S.card ≤ cg * (A * Q) * (C₁ * Lr ^ d) := by gcongr
      _ = Q := by simp only [hcg]; field_simp

/-- Sample size of the stacked grid. -/
def stackK_55f (d n : ℕ) : ℕ := (2 ^ n) ^ d * (n + 1)

/-- **The stacked grid**: the `(2ⁿ)^d` cell centres of side `2^{-n}`, each observed `n + 1` times. -/
def stackPt_55f (d n : ℕ) (i : Fin (stackK_55f d n)) : EuclideanSpace ℝ (Fin d) :=
  cubePt d ((2 ^ n) ^ d) (finProdFinEquiv.symm i).1

lemma stackK_cast_55f (d n : ℕ) : ((stackK_55f d n : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ d * ((n : ℝ) + 1) := by
  simp [stackK_55f]

lemma stackK_tendsto_55f (d : ℕ) : Tendsto (stackK_55f d) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (by positivity))) tendsto_id

lemma stackPt_mem_55f (n : ℕ) (i : Fin (stackK_55f d n)) : stackPt_55f d n i ∈ unitCube d := cubePt_mem _

/-- Repeated locations: from `n = 1` on, the locations are not distinct. -/
theorem stack_not_injective_55f {n : ℕ} (hn : 1 ≤ n) : ¬ Function.Injective (stackPt_55f d n) := by
  intro h
  have hj : 0 < (2 ^ n) ^ d := by positivity
  have h1 : stackPt_55f d n (finProdFinEquiv (⟨0, hj⟩, ⟨0, by omega⟩)) =
      stackPt_55f d n (finProdFinEquiv (⟨0, hj⟩, ⟨1, by omega⟩)) := by
    unfold stackPt_55f
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h2 := finProdFinEquiv.injective (h h1)
  simp at h2

/-- **The stacked grid is not a `prop:nlorders` design**: on no set with nonempty interior is the fill distance
`O(Kₙ^{-1/d})`, whatever the domain. -/
theorem stack_not_quasiUnif_55f (hd : 1 ≤ d) (D : Set E) :
    ¬ P1ScoreFamily.QuasiUnifK2 D (stackK_55f d) (stackPt_55f d) := by
  rintro ⟨-, D₂, ⟨c0, hc0⟩, Ch, hfill⟩
  have hd0 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  set Ch' := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set V : ℝ := (volume : Measure E).real (Metric.ball 0 1)
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hlim : Tendsto (fun n : ℕ => Ch' ^ d / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn, hn2⟩ := (hfill.and (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε ^ d)))).exists
  set M := (2 ^ n) ^ d
  set ρ : ℝ := Ch' * ((stackK_55f d n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))
  have hK0 : (0 : ℝ) < ((stackK_55f d n : ℕ) : ℝ) := by rw [stackK_cast_55f]; positivity
  have hρ : 0 ≤ ρ := by positivity
  have hsub : Metric.ball c0 ε ⊆ ⋃ j : Fin M, Metric.closedBall (cubePt d M j) ρ := by
    intro y hy
    obtain ⟨i, hi⟩ := hn y (interior_subset (hball hy))
    refine mem_iUnion.2 ⟨(finProdFinEquiv.symm i).1, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1 : (volume : Measure E).real (Metric.ball c0 ε) ≤ ∑ j : Fin M, (volume : Measure E).real
      (Metric.closedBall (cubePt d M j) ρ) :=
    (measureReal_mono hsub ((measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun j _ => measure_closedBall_lt_top)).ne).trans
      (measureReal_iUnion_fintype_le _)
  have h2 : ∀ c : E, (volume : Measure E).real (Metric.closedBall c ρ) = ρ ^ d * V := fun c => by
    rw [Measure.addHaar_real_closedBall _ _ hρ, finrank_euclideanSpace_fin]
  rw [volume_real_ball_eq c0 hε] at h1
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h3 : ε ^ d ≤ (M : ℝ) * ρ ^ d := by
    have : ε ^ d * V ≤ ((M : ℝ) * ρ ^ d) * V := by rw [mul_assoc]; exact h1
    exact le_of_mul_le_mul_right this hV
  have h4 : (M : ℝ) * ρ ^ d = Ch' ^ d / ((n : ℝ) + 1) := by
    simp only [ρ]
    rw [mul_pow, ← Real.rpow_natCast (((stackK_55f d n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul hK0.le,
      show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one, stackK_cast_55f]
    simp only [M]; push_cast; field_simp
  rw [h4] at h3
  exact absurd hn2 (not_lt.2 h3)

/-- **The stacked grid satisfies `ass:nlregular`**, with the degree condition of `prop:nlbeta`, for every true smoothness
`β₀ > d/2` and every `β₊`. -/
theorem stack_nlRegular_55f (hd : 1 ≤ d) {β₀ : ℝ} (βhi : ℝ) (hβ : (d : ℝ) < 2 * β₀) :
    AssNlRegular_55f β₀ βhi (unitCube d) (stackK_55f d) (stackPt_55f d) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) hβ
  obtain ⟨m1, hm1⟩ := exists_nat_ge (max β₀ (βhi + 1))
  set m := m0 + m1
  have hm1' : max β₀ (βhi + 1) ≤ (m : ℝ) := hm1.trans (by
    simp only [m]; push_cast; linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)])
  have ham : 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / (2 * β₀) := by
    refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (m0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right m0 _
    linarith
  have hmd : d ≤ m := hmd0.trans (Nat.le_add_right _ _)
  obtain ⟨Lr, c₁, C₁, hLr, hc₁, hcC, m₀, hreg⟩ := nlRegularAt_grid_55f hd m
  have hinv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa only [inv_pow] using this
  refine ⟨stackPt_mem_55f, m, max_le hmd (hd.trans hmd), by linarith [le_max_left β₀ (βhi + 1)],
    by linarith [le_max_right β₀ (βhi + 1)], ham, Metric.closedBall (cMid_55f d) (1 / 4), isCompact_closedBall _ _, ?_, ?_,
    fun n => Lr / 2 ^ n, ?_, ?_, c₁, C₁, hc₁, hcC, ?_⟩
  · exact (Metric.closedBall_subset_ball (by norm_num)).trans
      (interior_maximal (Metric.ball_subset_closedBall.trans ball_sub_cube_55f) Metric.isOpen_ball)
  · exact ⟨cMid_55f d, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩
  · simpa [div_eq_mul_inv] using hinv.const_mul Lr
  · -- `Lr 2^{-n} ≤ K^{-1/d+δ}`
    intro δ hδ
    set b : ℝ := (2 : ℝ) ^ ((d : ℝ) * δ) with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * (b⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by
        rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hb1)
    have hlim2 := (hlim.const_mul (2 * Lr)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
    filter_upwards [hlim2, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hK := stackK_cast_55f d n
    have hK1 : ((2 : ℝ) ^ n) ^ d ≤ ((stackK_55f d n : ℕ) : ℝ) := by
      rw [hK]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have hK0 : (0 : ℝ) < ((stackK_55f d n : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hK1
    have hbn : b ^ n ≤ ((stackK_55f d n : ℕ) : ℝ) ^ δ := by
      calc b ^ n = (((2 : ℝ) ^ n) ^ d) ^ δ := by
            rw [hb, ← Real.rpow_natCast (2 ^ ((d : ℝ) * δ)), ← Real.rpow_mul (by norm_num), ← pow_mul,
              ← Real.rpow_natCast 2 (n * d), ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hK1 hδ.le
    have hL2 : Lr * ((n : ℝ) + 1) ≤ b ^ n := by
      have hbp : 0 < b ^ n := by positivity
      rw [pow_one, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hbp] at hn
      nlinarith
    have hKd : ((stackK_55f d n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) = (2 ^ n)⁻¹ * ((n : ℝ) + 1) ^ (-(1 / (d : ℝ))) := by
      rw [hK, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ n) d,
        ← Real.rpow_mul hp.le, show (d : ℝ) * -(1 / (d : ℝ)) = -1 by field_simp, Real.rpow_neg_one]
    have hn3 : ((n : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1) ^ (-(1 / (d : ℝ))) := by
      rw [← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hdR
      linarith
    rw [Real.rpow_add hK0, hKd]
    calc Lr / 2 ^ n = (2 ^ n)⁻¹ * ((n : ℝ) + 1)⁻¹ * (Lr * ((n : ℝ) + 1)) := by field_simp
      _ ≤ (2 ^ n)⁻¹ * ((n : ℝ) + 1) ^ (-(1 / (d : ℝ))) * ((stackK_55f d n : ℕ) : ℝ) ^ δ := by
          gcongr
          exact hL2.trans hbn
  · filter_upwards [eventually_ge_atTop m₀] with n hn
    have h1 := hreg (2 ^ n) (hn.trans (Nat.lt_two_pow_self).le) (by positivity)
    have h2 := nlRegularAt_replicate_55f (Nat.succ_pos n) (finProdFinEquiv (m := (2 ^ n) ^ d) (n := n + 1)).symm h1
    have e : ((stackK_55f d n : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) ^ d * ((n.succ : ℕ) : ℝ) := by
      rw [stackK_cast_55f]; push_cast; ring
    rw [e]
    have e2 : Lr / ((2 ^ n : ℕ) : ℝ) = Lr / 2 ^ n := by push_cast; ring
    rw [e2] at h2
    exact h2

end MLEJets.Bridge.R55f
