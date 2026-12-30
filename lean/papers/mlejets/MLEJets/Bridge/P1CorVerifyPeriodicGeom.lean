import MLEJets.Bridge.P1CorVerifyPeriodic
import GaussianLean.Elementary.PiLpTransfer

/-!
# `cor:verify`(b): the cell geometry of a periodic pattern and `ass:info` from Assumption C for `Ĩ^per`

Paper: `supp/part1.tex`, proof of Corollary `cor:verify`(b) (l.420-422: "`C_{h,Λ}` contains a ball of radius `c/h`,
`n ≍ h^{-d}`, and the envelopes are powers") and Theorem `thm:gdperiodic` (l.433-500).

General (namespace `MLEJets.Periodic`):
* `frob`, `mulVec_dot_le`: `|Mv|² ≤ ‖M‖_F²|v|²`; `intVec_dot_ge_one`: `|k|² ≥ 1` for `k ∈ ℤ^d∖0`.
* `dual_dot_ge`: points of `Λ^* = B^{-⊤}ℤ^d∖0` have `|q|² ≥ 1/‖Bᵀ‖_F²` (`k = Bᵀq`).
* **`ball_subset_cell`**: `C_{h,Λ} ⊇ B(0, π/(h‖Bᵀ‖_F))`.
* **`cell_bounded`**, `cell_closed`: `C_{h,Λ}` is a bounded closed set (comparison with `±B^{-⊤}e_i`).
* `abs_mulVec_le`: `|(Mv)_i| ≤ (Σ_l|M_il|)‖v‖_∞`.
* **`card_le_periodic`**: an injective family of points of `{h(x_r + Bk)}` of norm `≤ R` has at most
  `p(2A+3)^d h^{-d}` elements (`0 < h ≤ 1`): `n ≤ Ch^{-d}`.
* `integral_ball_le_cell`: `∫_{B(0,r)} g(|ω|) ≤ ∫_{C_{h,Λ}} g` for `g ≥ 0` bounded and `r ≤ π/(h‖Bᵀ‖_F)`.

Paper-specific (`P1ScoreFamily`):
* **`Jm_le_cell`**: `J_{n,a} = ∫_{|ω|<n^{1/d}} m_a² ≤ C∫_{C_{h,Λ}} m_a²` for designs in a periodic pattern in a
  bounded set.
* **`cor_verify_b_info_per`**: `cor:verify`(b), `ass:info`, from the information part of `thm:gdperiodic` for the
  pattern, its Assumption C for `Ĩ^per_h` (`Ĩ^per_{h,aa} ≥ c∫_{C_{h,Λ}}m_a²`, `c > 0`) and `Δ_hĨ^per_hΔ_h → Γ ≻ 0`:
  the geometric hypothesis `J_{n,a} ≤ CĨ_{h,aa}` of `cor_verify_b_info` is now derived.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean Metric

variable {d p : ℕ}

/-- The squared Frobenius norm `Σ_{ij} M_ij²` (plus one, to be positive). -/
def frob (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2 + 1

lemma frob_pos (M : Matrix (Fin d) (Fin d) ℝ) : 0 < frob M := by
  unfold frob; have : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
  linarith

/-- `|Mv|² ≤ ‖M‖_F² |v|²` (Cauchy–Schwarz on each row). -/
lemma mulVec_dot_le (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frob M * (v ⬝ᵥ v) := by
  have hv : 0 ≤ v ⬝ᵥ v := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hrow : ∀ i, (M *ᵥ v) i * (M *ᵥ v) i ≤ (∑ j, M i j ^ 2) * (v ⬝ᵥ v) := by
    intro i
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
    have e : ∑ j, v j * v j = ∑ j, v j ^ 2 := Finset.sum_congr rfl fun j _ => (sq (v j)).symm
    simp only [mulVec, dotProduct] at this ⊢
    rw [← sq, e]; exact this
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ i, (M *ᵥ v) i * (M *ᵥ v) i := rfl
    _ ≤ ∑ i, (∑ j, M i j ^ 2) * (v ⬝ᵥ v) := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i, ∑ j, M i j ^ 2) * (v ⬝ᵥ v) := by rw [Finset.sum_mul]
    _ ≤ frob M * (v ⬝ᵥ v) := by unfold frob; nlinarith

/-- `|k|² ≥ 1` for a nonzero integer vector. -/
lemma intVec_dot_ge_one {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ intVec k ⬝ᵥ intVec k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have h1 : (1 : ℝ) ≤ intVec k i * intVec k i := by
    have : (1 : ℤ) ≤ k i * k i := by
      rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
    simp only [intVec]; exact_mod_cast this
  calc (1 : ℝ) ≤ intVec k i * intVec k i := h1
    _ ≤ ∑ j, intVec k j * intVec k j :=
        Finset.single_le_sum (f := fun j => intVec k j * intVec k j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)

namespace PerPattern

variable (P : PerPattern d p)

lemma isUnit_detT : IsUnit P.Bᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 P.B_det

lemma isUnit_det : IsUnit P.B.det := isUnit_iff_ne_zero.2 P.B_det

/-- `Bᵀ q = k` for `q = B^{-⊤}k`. -/
lemma BT_dual (k : Fin d → ℤ) : P.Bᵀ *ᵥ P.dual k = intVec k := by
  rw [dual, mulVec_mulVec, mul_nonsing_inv _ P.isUnit_detT, one_mulVec]

/-- **Points of the dual lattice are separated**: `|B^{-⊤}k|² ≥ 1/‖Bᵀ‖_F²` for `k ≠ 0`. -/
lemma dual_dot_ge {k : Fin d → ℤ} (hk : k ≠ 0) : 1 / frob P.Bᵀ ≤ P.dual k ⬝ᵥ P.dual k := by
  have h1 := intVec_dot_ge_one hk
  have h2 := mulVec_dot_le P.Bᵀ (P.dual k)
  rw [BT_dual] at h2
  rw [div_le_iff₀ (frob_pos _)]
  linarith

lemma dot_self_nonneg' (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **The cell contains a ball of radius `c/h`**: `|ω|² ≤ (π/h)²/‖Bᵀ‖_F²` implies `ω ∈ C_{h,Λ}`. -/
theorem ball_subset_cell {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ}
    (hω : ω ⬝ᵥ ω ≤ (π / h) ^ 2 / frob P.Bᵀ) : ω ∈ P.cell h := by
  intro k
  set c := 2 * π / h with hc
  have hc0 : 0 < c := by positivity
  set q := P.dual k
  have e : P.als h ω k ⬝ᵥ P.als h ω k = ω ⬝ᵥ ω + (2 * c * (ω ⬝ᵥ q) + c ^ 2 * (q ⬝ᵥ q)) := by
    simp only [als, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (P.dual k) ω]
    ring
  rw [e]
  by_cases hk : k = 0
  · have h0 : intVec (0 : Fin d → ℤ) = 0 := funext fun _ => by simp [intVec]
    have : q = 0 := by simp only [q, dual, hk, h0, mulVec_zero]
    rw [this]; simp
  have hQ := P.dual_dot_ge hk
  have hF := frob_pos P.Bᵀ
  have hQ0 : 0 ≤ q ⬝ᵥ q := dot_self_nonneg' q
  have hA0 : 0 ≤ ω ⬝ᵥ ω := dot_self_nonneg' ω
  -- `|ω|² ≤ c²|q|²/4`
  have hA : ω ⬝ᵥ ω ≤ c ^ 2 * (q ⬝ᵥ q) / 4 := by
    have h1 : (π / h) ^ 2 = c ^ 2 / 4 := by rw [hc]; ring
    rw [h1] at hω
    have h2 : c ^ 2 / 4 / frob P.Bᵀ ≤ c ^ 2 / 4 * (q ⬝ᵥ q) := by
      rw [div_le_iff₀ hF]
      have := (div_le_iff₀ hF).1 hQ
      nlinarith [sq_nonneg c]
    linarith
  -- Cauchy–Schwarz
  have hCS : (ω ⬝ᵥ q) ^ 2 ≤ (ω ⬝ᵥ ω) * (q ⬝ᵥ q) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ω q
    simp only [dotProduct]
    simpa [sq] using this
  have hX : (ω ⬝ᵥ q) ^ 2 ≤ (c * (q ⬝ᵥ q) / 2) ^ 2 := by
    calc (ω ⬝ᵥ q) ^ 2 ≤ (ω ⬝ᵥ ω) * (q ⬝ᵥ q) := hCS
      _ ≤ c ^ 2 * (q ⬝ᵥ q) / 4 * (q ⬝ᵥ q) := mul_le_mul_of_nonneg_right hA hQ0
      _ = (c * (q ⬝ᵥ q) / 2) ^ 2 := by ring
  have hX' : -(c * (q ⬝ᵥ q) / 2) ≤ ω ⬝ᵥ q := (abs_le_of_sq_le_sq' hX (by positivity)).1
  nlinarith

/-- **Aliases of a cell point are far**: for `ω ∈ C_{h,Λ}` and `q = B^{-⊤}k ≠ 0`,
`|ω_q|² ≥ (π/h)²/‖Bᵀ‖_F²` (`|2πq/h| = |ω_q - ω| ≤ 2|ω_q|`, as every alias of a cell point has at least its
modulus). -/
theorem als_dot_ge {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (π / h) ^ 2 / frob P.Bᵀ ≤ P.als h ω k ⬝ᵥ P.als h ω k := by
  set c := 2 * π / h with hc
  set a := P.als h ω k
  set q := P.dual k
  have hQ := P.dual_dot_ge hk
  have hF := frob_pos P.Bᵀ
  have hcell := hω k
  have hcq : c • q = a - ω := by simp only [a, als]; abel
  -- `|cq|² ≤ 2|a|² + 2|ω|²`
  have h1 : (c • q) ⬝ᵥ (c • q) ≤ 2 * (a ⬝ᵥ a) + 2 * (ω ⬝ᵥ ω) := by
    rw [hcq]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (a i + ω i)]
  have h2 : (c • q) ⬝ᵥ (c • q) = c ^ 2 * (q ⬝ᵥ q) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [h2] at h1
  have h3 : (π / h) ^ 2 = c ^ 2 / 4 := by rw [hc]; ring
  rw [h3, div_le_iff₀ hF]
  have h4 := (div_le_iff₀ hF).1 hQ
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith

/-- `|(Mv)_i| ≤ (Σ_l |M_il|)‖v‖_∞`. -/
lemma abs_mulVec_le (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin d) :
    |(M *ᵥ v) i| ≤ (∑ l, |M i l|) * ‖v‖ := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v l) (abs_nonneg _)

lemma cell_closed (h : ℝ) : IsClosed (P.cell h) := by
  have : P.cell h = ⋂ k : Fin d → ℤ, {ω | ω ⬝ᵥ ω ≤ P.als h ω k ⬝ᵥ P.als h ω k} := by
    ext ω; simp [cell]
  rw [this]
  refine isClosed_iInter fun k => isClosed_le ?_ ?_
  · exact Continuous.dotProduct continuous_id continuous_id
  · have : Continuous fun ω : Fin d → ℝ => P.als h ω k := by unfold als; fun_prop
    exact this.dotProduct this

/-- **The cell is bounded**: comparing `ω` with the aliases `±B^{-⊤}e_i` bounds `(B^{-1}ω)_i`, and `ω = B(B^{-1}ω)`. -/
theorem cell_bounded {h : ℝ} (hh : 0 < h) : Bornology.IsBounded (P.cell h) := by
  set c := 2 * π / h with hc
  have hc0 : 0 < c := by positivity
  set Bi := P.B⁻¹
  -- `(B^{-1} ω)_i = ω ⬝ q_i`, `q_i = B^{-⊤} e_i`
  set Y : ℝ := ∑ i, c * (P.dual (Pi.single i 1) ⬝ᵥ P.dual (Pi.single i 1)) / 2
  have hY : ∀ ω ∈ P.cell h, ∀ i, |ω ⬝ᵥ P.dual (Pi.single i 1)| ≤ c * (P.dual (Pi.single i 1) ⬝ᵥ
      P.dual (Pi.single i 1)) / 2 := by
    intro ω hω i
    set q := P.dual (Pi.single i 1)
    have hneg : P.dual (Pi.single i (-1)) = -q := by
      have : intVec (Pi.single i (-1 : ℤ) : Fin d → ℤ) = -intVec (Pi.single i 1) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [intVec]
        · simp [intVec, Pi.single_apply, hj]
      simp only [q, dual, this, mulVec_neg]
    have e : ∀ v : Fin d → ℝ, (ω + c • v) ⬝ᵥ (ω + c • v) = ω ⬝ᵥ ω + (2 * c * (ω ⬝ᵥ v) + c ^ 2 * (v ⬝ᵥ v)) := by
      intro v
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v ω]
      ring
    have h1 := hω (Pi.single i 1)
    have h2 := hω (Pi.single i (-1))
    simp only [als] at h1 h2
    rw [e] at h1; rw [hneg, e] at h2
    simp only [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm] at h2
    rw [abs_le]; constructor
    · nlinarith
    · nlinarith
  have hBi : ∀ ω : Fin d → ℝ, ∀ i, (Bi *ᵥ ω) i = ω ⬝ᵥ P.dual (Pi.single i 1) := by
    intro ω i
    have : P.dual (Pi.single i 1) = Biᵀ *ᵥ Pi.single i 1 := by
      have hs : intVec (Pi.single i (1 : ℤ) : Fin d → ℤ) = Pi.single i 1 := by
        funext j; by_cases hj : j = i
        · subst hj; simp [intVec]
        · simp [intVec, Pi.single_apply, hj]
      simp only [dual, hs, Bi, transpose_nonsing_inv]
    rw [this]
    simp [mulVec, dotProduct, Pi.single_apply, transpose_apply, mul_comm]
  set S : ℝ := ∑ i, ∑ l, |P.B i l|
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨S * Y, fun ω hω => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hω' : ω = P.B *ᵥ (Bi *ᵥ ω) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ P.isUnit_det, one_mulVec]
  have hYnn : ∀ i, 0 ≤ c * (P.dual (Pi.single i 1) ⬝ᵥ P.dual (Pi.single i 1)) / 2 := fun i => by
    have := dot_self_nonneg' (P.dual (Pi.single i 1)); positivity
  have hyv : ‖Bi *ᵥ ω‖ ≤ Y := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hYnn i)).2 fun i => ?_
    rw [Real.norm_eq_abs, hBi]
    exact (hY ω hω i).trans (Finset.single_le_sum (f := fun i => c * (P.dual (Pi.single i 1) ⬝ᵥ
      P.dual (Pi.single i 1)) / 2) (fun i _ => hYnn i) (Finset.mem_univ i))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hS0 (Finset.sum_nonneg fun i _ => hYnn i))).2 fun i => ?_
  rw [hω', Real.norm_eq_abs]
  refine (abs_mulVec_le _ _ i).trans ?_
  have hrow : ∑ l, |P.B i l| ≤ S := Finset.single_le_sum (f := fun i => ∑ l, |P.B i l|)
    (fun i _ => by positivity) (Finset.mem_univ i)
  exact mul_le_mul hrow hyv (norm_nonneg _) hS0

lemma cell_measurable (h : ℝ) : MeasurableSet (P.cell h) := (P.cell_closed h).measurableSet

lemma volume_cell_lt_top {h : ℝ} (hh : 0 < h) : volume (P.cell h) < ⊤ :=
  (P.cell_bounded hh).measure_lt_top

/-- The constant `A = (Σ_{il}|B^{-1}_{il}|)(R + Σ_r‖x_r‖)` of the lattice-point count. -/
def cardA (R : ℝ) : ℝ := (∑ i, ∑ l, |P.B⁻¹ i l|) * (R + ∑ r, ‖P.x r‖)

lemma cardA_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ P.cardA R := by
  unfold cardA
  exact mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
    (add_nonneg hR (Finset.sum_nonneg fun r _ => norm_nonneg _))

/-- **Lattice-point count**: `n ≤ C h^{-d}`. An injective family of `n` points of the periodic pattern
`{h(x_r + Bk)}` of norm at most `R` has `n ≤ p(2A+3)^d/h^d` for `0 < h ≤ 1`. -/
theorem card_le_periodic {n : ℕ} {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R) (y : Fin n → Fin d → ℝ)
    (hy : Function.Injective y) (hin : ∀ j, ∃ r k, y j = h • (P.x r + P.B *ᵥ intVec k))
    (hb : ∀ j, ‖y j‖ ≤ R) : (n : ℝ) ≤ p * (2 * P.cardA R + 3) ^ d / h ^ d := by
  classical
  choose rr kk hrk using hin
  set A := P.cardA R
  have hA : 0 ≤ A := P.cardA_nonneg hR
  set T : ℤ := ⌈A / h⌉
  have hbound : ∀ j i, |(kk j i : ℝ)| ≤ A / h := by
    intro j i
    have hk : intVec (kk j) = P.B⁻¹ *ᵥ (h⁻¹ • y j - P.x (rr j)) := by
      rw [hrk j, smul_smul, inv_mul_cancel₀ hh.ne', one_smul, add_sub_cancel_left, mulVec_mulVec,
        nonsing_inv_mul _ P.isUnit_det, one_mulVec]
    have h1 := abs_mulVec_le P.B⁻¹ (h⁻¹ • y j - P.x (rr j)) i
    rw [← hk] at h1
    have h2 : ‖h⁻¹ • y j - P.x (rr j)‖ ≤ (R + ∑ r, ‖P.x r‖) / h := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
      have hx : ‖P.x (rr j)‖ ≤ ∑ r, ‖P.x r‖ :=
        Finset.single_le_sum (f := fun r => ‖P.x r‖) (fun r _ => norm_nonneg _) (Finset.mem_univ _)
      have hx' : ∑ r, ‖P.x r‖ ≤ (∑ r, ‖P.x r‖) / h := by
        rw [le_div_iff₀ hh]
        exact mul_le_of_le_one_right (Finset.sum_nonneg fun r _ => norm_nonneg _) hh1
      have hy' : h⁻¹ * ‖y j‖ ≤ R / h := by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (hb j) hh.le
      rw [add_div]; linarith
    have hS : 0 ≤ ∑ l, |P.B⁻¹ i l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    have hSi : ∑ l, |P.B⁻¹ i l| ≤ ∑ i, ∑ l, |P.B⁻¹ i l| :=
      Finset.single_le_sum (f := fun i => ∑ l, |P.B⁻¹ i l|) (fun i _ => Finset.sum_nonneg fun l _ =>
        abs_nonneg _) (Finset.mem_univ i)
    calc |(kk j i : ℝ)| = |intVec (kk j) i| := rfl
      _ ≤ (∑ l, |P.B⁻¹ i l|) * ‖h⁻¹ • y j - P.x (rr j)‖ := h1
      _ ≤ (∑ i, ∑ l, |P.B⁻¹ i l|) * ((R + ∑ r, ‖P.x r‖) / h) :=
          mul_le_mul hSi h2 (norm_nonneg _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
      _ = A / h := by simp only [A, cardA]; ring
  have hinj : Function.Injective fun j => (rr j, kk j) := by
    intro j j' hjj
    simp only [Prod.mk.injEq] at hjj
    apply hy
    rw [hrk j, hrk j', hjj.1, hjj.2]
  have h1 : n ≤ ((Finset.univ : Finset (Fin p)) ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Icc (-T) T).card := by
    have := Finset.card_le_card_of_injOn (fun j => (rr j, kk j)) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin p)) ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Icc (-T) T) (fun j _ => ?_) hinj.injOn
    · simpa using this
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hc := Int.le_ceil (A / h)
    have h2 : (kk j i : ℝ) ≤ T := (le_abs_self _).trans ((hbound j i).trans hc)
    have h3 : -(T : ℝ) ≤ kk j i := by linarith [neg_abs_le (kk j i : ℝ), hbound j i]
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Int.card_Icc] at h1
  have hc : (0 : ℤ) ≤ T := Int.ceil_nonneg (div_nonneg hA hh.le)
  have e2 : T + 1 - -T = 2 * T + 1 := by ring
  have hnn : (0 : ℤ) ≤ 2 * T + 1 := by omega
  have e : (((T + 1 - -T).toNat : ℕ) : ℝ) = 2 * (T : ℝ) + 1 := by
    rw [e2, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
  have hlt := Int.ceil_lt_add_one (A / h)
  have hc' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hc
  have hT : 2 * (T : ℝ) + 1 ≤ (2 * A + 3) / h := by
    rw [le_div_iff₀ hh]
    have : 2 * (T : ℝ) + 1 ≤ 2 * (A / h) + 3 := by linarith
    have h4 : (2 * (A / h) + 3) * h ≤ 2 * A + 3 := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hh.ne']; nlinarith
    nlinarith
  calc (n : ℝ) ≤ ((p * (T + 1 - -T).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    _ = p * (2 * (T : ℝ) + 1) ^ d := by push_cast; rw [e]
    _ ≤ p * ((2 * A + 3) / h) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT d) (Nat.cast_nonneg _)
    _ = p * (2 * A + 3) ^ d / h ^ d := by rw [div_pow, mul_div_assoc]

lemma norm_toLp_sq (v : Fin d → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq]
  exact Finset.sum_congr rfl fun i _ => abs_mul_abs_self _

/-- **Ball to cell**: `∫_{B(0,r)} w_γ(|ω|)² ≤ ∫_{C_{h,Λ}} w_γ(|ω|)²` for `r² ≤ (π/h)²/‖Bᵀ‖_F²`. -/
theorem integral_ball_le_cell {h γ r : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) (hr : r ^ 2 ≤ (π / h) ^ 2 / frob P.Bᵀ) :
    ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) r, MLEJets.Bridge.wN γ ‖ω‖ ^ 2 ≤
      ∫ v in P.cell h, MLEJets.Bridge.wN γ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  set g : (Fin d → ℝ) → ℝ := fun v => MLEJets.Bridge.wN γ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2
  set S : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) r
  have hpre : ball (0 : EuclideanSpace ℝ (Fin d)) r = WithLp.ofLp ⁻¹' S := by ext ω; simp [S]
  have hT := MLEJets.PcLower.setIntegral_ofLp (d := d) S g
  have hgc : Continuous g := by
    simp only [g, MLEJets.Bridge.wN]
    have := PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
    have h1 : Continuous fun v : Fin d → ℝ => 1 + |‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖| := by
      fun_prop
    exact (h1.rpow_const fun v => Or.inl (by positivity)).pow 2
  calc ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) r, MLEJets.Bridge.wN γ ‖ω‖ ^ 2
      = ∫ ω in (WithLp.ofLp ⁻¹' S : Set (EuclideanSpace ℝ (Fin d))), g (WithLp.ofLp ω) := by
        rw [← hpre]
    _ = ∫ v in S, g v := hT
    _ ≤ ∫ v in P.cell h, g v := by
        refine setIntegral_mono_set ?_ (Eventually.of_forall fun v => sq_nonneg _)
          (Eventually.of_forall fun v hv => ?_)
        · refine Measure.integrableOn_of_bounded (M := 1) (P.volume_cell_lt_top hh).ne
            hgc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact MLEJets.Bridge.wN_sq_le_one hγ _
        · have hn : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ < r := by simpa [S] using hv
          refine P.ball_subset_cell hh ?_
          rw [← norm_toLp_sq]
          have h0 := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
          exact (pow_le_pow_left₀ h0 hn.le 2).trans hr

/-- `∫_{C_{h,Λ}} w_γ² > 0`. -/
lemma integral_cell_pos {h γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) :
    0 < ∫ v in P.cell h, MLEJets.Bridge.wN γ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  set r := π / h / √(frob P.Bᵀ)
  have hF := frob_pos P.Bᵀ
  have hr0 : 0 < r := by positivity
  have hr : r ^ 2 ≤ (π / h) ^ 2 / frob P.Bᵀ := by
    rw [div_pow, Real.sq_sqrt hF.le]
  refine lt_of_lt_of_le ?_ (P.integral_ball_le_cell hh hγ hr)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    (MLEJets.Bridge.integrableOn_wN_sq_ball γ hγ r)]
  have hsupp : Function.support (fun ω : EuclideanSpace ℝ (Fin d) => MLEJets.Bridge.wN γ ‖ω‖ ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun ω => by
      simp only [Function.mem_support, MLEJets.Bridge.wN]
      exact (pow_pos (rpow_pos_of_pos (by positivity) _) 2).ne'
  rw [hsupp, Set.univ_inter]
  exact measure_ball_pos _ _ hr0

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  MLEJets.Periodic Metric

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`J_{n,a} ≤ C∫_{C_{h,Λ}} m_a²`** for designs in a periodic pattern in a bounded set (`supp/part1.tex` l.421:
"`C_{h,Λ}` contains a ball of radius `c/h`, `n ≍ h^{-d}`, and the envelopes are powers"): `K_n ≤ Ch^{-d}`
(`card_le_periodic`), so `|ω| < K_n^{1/d}` lies in `B(lr_h)`, `r_h = π/(h‖Bᵀ‖_F)`; then scaling
(`setIntegral_ball_scale`) and `B(r_h) ⊆ C_{h,Λ}` (`integral_ball_le_cell`). -/
theorem Jm_le_cell (hd : 0 < d) (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hin : ∀ n j, ∃ r k, WithLp.ofLp (x n j) = h n • (Pat.x r + Pat.B *ᵥ intVec k))
    (hb : ∀ n j, ‖x n j‖ ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ n a, P.Jm K n a ≤ C * ∫ v in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2 := by
  set Cc : ℝ := p * (2 * Pat.cardA R + 3) ^ d
  have hA := Pat.cardA_nonneg hR
  have hCc : 0 ≤ Cc := by positivity
  set L : ℝ := Cc ^ ((d : ℝ)⁻¹)
  have hL : 0 ≤ L := rpow_nonneg hCc _
  set F := frob Pat.Bᵀ
  have hF : 0 < F := frob_pos _
  set l : ℝ := max 1 (L * √F / π)
  have hl : 1 ≤ l := le_max_left _ _
  refine ⟨l ^ d, by positivity, fun n a => ?_⟩
  have hhn := hh n
  set r0 : ℝ := π / h n / √F
  -- the number of points
  have hcard : (K n : ℝ) ≤ Cc / h n ^ d := by
    have := Pat.card_le_periodic hhn (hh1 n) hR (fun j => WithLp.ofLp (x n j))
      (fun j j' hjj => hx n (by simpa using congrArg (WithLp.toLp 2) hjj)) (hin n) (fun j => (MLEJets.PcLower.norm_ofLp_le _).trans (hb n j))
    simpa [Cc] using this
  have hrad : (K n : ℝ) ^ ((d : ℝ)⁻¹) ≤ l * r0 := by
    have h1 : (K n : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Cc / h n ^ d) ^ ((d : ℝ)⁻¹) :=
      rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
    rw [div_rpow hCc (by positivity), Real.pow_rpow_inv_natCast hhn.le hd.ne'] at h1
    refine h1.trans ?_
    have hsF : 0 < √F := Real.sqrt_pos.2 hF
    calc L / h n = (L * √F / π) * r0 := by simp only [r0]; field_simp
      _ ≤ l * r0 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hγ := P.γ_nonneg a
  have hr0 : r0 ^ 2 ≤ (π / h n) ^ 2 / F := by
    simp only [r0]; rw [div_pow, Real.sq_sqrt hF.le]
  calc P.Jm K n a = ∫ ω in ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹)), wN (P.γ a) ‖ω‖ ^ 2 := rfl
    _ ≤ ∫ ω in ball (0 : E) (l * r0), wN (P.γ a) ‖ω‖ ^ 2 :=
        setIntegral_mono_set (integrableOn_wN_sq_ball _ hγ _) (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (ball_subset_ball hrad))
    _ ≤ l ^ d * ∫ ω in ball (0 : E) r0, wN (P.γ a) ‖ω‖ ^ 2 := setIntegral_ball_scale hγ hl
    _ ≤ l ^ d * ∫ v in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Pat.integral_ball_le_cell hhn hγ hr0) (by positivity)

/-- **`cor:verify`(b), `ass:info`, for a periodic pattern, from the paper's assumptions** (proof of
`cor:verify`(b), `supp/part1.tex` l.420-422). The design `x_n` consists of distinct points of the periodic pattern
`{h_n(x_r + Bk)}` in a bounded set (`|x_{n,j}| ≤ R`), `0 < h_n ≤ 1`. Assume the information part of
`thm:gdperiodic` for it (`hper`, with `Ĩ^per_h` = `Pat.Iper |D| h f₀ ∂f₀`), Assumption C for `Ĩ^per_h`
(`Ĩ^per_{h,aa} ≥ c∫_{C_{h,Λ}}m_a²`, `c > 0`) and `Δ_hĨ^per_hΔ_h → Γ^per ≻ 0`. Then `Δ_hI_hΔ_h → Γ^per` and
`ass:info` holds. -/
theorem cor_verify_b_info_per (hd : 0 < d) (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hin : ∀ n j, ∃ r k, WithLp.ofLp (x n j) = h n • (Pat.x r + Pat.B *ᵥ intVec k))
    (hb : ∀ n j, ‖x n j‖ ≤ R) (vD : ℝ)
    (hC : ∃ c, 0 < c ∧ ∀ n a, c * ∫ v in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) P.f0R P.g0R a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) (fun n => Matrix.of fun a b => Pat.Iper vD (h n) P.f0R P.g0R a b))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper vD (h n) P.f0R P.g0R a b * Pat.Iper vD (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a b *
      Pat.Iper vD (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨c, hc, hCn⟩ := hC
  obtain ⟨C, hC0, hJm⟩ := P.Jm_le_cell hd Pat K x hx h hh hh1 hR hin hb
  have hpos : ∀ n a, 0 < (Matrix.of fun a b => Pat.Iper vD (h n) P.f0R P.g0R a b) a a := by
    intro n a
    simp only [Matrix.of_apply]
    exact lt_of_lt_of_le (mul_pos hc (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hCn n a)
  have hJ : ∃ C', ∀ n a, P.Jm K n a ≤ C' * (Matrix.of fun a b => Pat.Iper vD (h n) P.f0R P.g0R a b) a a := by
    refine ⟨C / c, fun n a => ?_⟩
    simp only [Matrix.of_apply]
    refine (hJm n a).trans ?_
    have := mul_le_mul_of_nonneg_left (hCn n a) (div_nonneg hC0 hc.le)
    calc C * _ = C / c * (c * ∫ v in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2) := by
          field_simp
      _ ≤ _ := this
  exact P.cor_verify_b_info K x hx _ hpos hper hΓ (by simpa only [Matrix.of_apply] using hW) hJ Θ Dset O trE2 kl₁
    kl₂

/-- **`cor:verify`(b), `ass:ident`, in the form of the proof of `thm:gdperiodic`** (`supp/part1.tex` l.494-499):
with `v = Δ_h⁻¹(ϑ-ϑ₀)` (here `(Δ_{n,a}/Δ_{h,a}u_a)_a`, `ϑ - ϑ₀ = Δₙu`) and `B_n(u)` the analogue of Assumption D,
`B_n = ∫_{C_{h,Λ}} tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ} - I)²}`:
* `hD`: `B_n ≥ c|v|² - C` (the identifiability hypothesis of `thm:gdperiodic`);
* `hLow`: the lower half of the information part applied to `r_ϑ`, for every `η > 0`:
  `tr(ΠR_ϑΠR_ϑ) ≥ c'{B_n/2 - η|v|² - C'}` eventually on `Uₙ` (l.497-498, the bound with `η = 1/2` and `δ, R, ρ` fixed).

Taking `η = c/4` gives `tr(ΠR_ϑΠR_ϑ) ≥ (c'c/4)|v|² - C''`, and `cor_verify_b_ident` gives `ass:ident`. -/
theorem cor_verify_b_ident_per [Nontrivial E] (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ n a, 0 < It n a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) It)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b)))
    (Bn : ℕ → (Fin q → ℝ) → ℝ)
    (hD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c * ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C ≤ Bn n u)
    (hLow : ∀ η : ℝ, 0 < η → ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * (Bn n u / 2 - η * ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  obtain ⟨c, C, hc, hDn⟩ := hD
  obtain ⟨c', C', hc', hL⟩ := hLow (c / 4) (by positivity)
  refine P.cor_verify_b_ident K x hx hΘU Dset O It hpos hper hW ⟨c' * c / 4, c' * (C / 2 + C'), by positivity, ?_⟩
  filter_upwards [hDn, hL] with n h1 h2 u hu
  have a1 := h1 u hu
  have a2 := h2 u hu
  set V := ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2
  have : c' * (c * V - C) / 2 ≤ c' * Bn n u / 2 := by
    have := mul_le_mul_of_nonneg_left a1 hc'.le; linarith
  nlinarith

end MLEJets.Bridge.P1ScoreFamily
