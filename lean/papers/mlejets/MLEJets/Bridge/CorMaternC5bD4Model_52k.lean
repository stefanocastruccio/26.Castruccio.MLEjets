import MLEJets.Bridge.CorMaternC5bD4AssD_52k
import MLEJets.Bridge.GridCompanion5bMaternEv

/-!
# `cor:matern`(b), `d = 4`, `ν` unknown, 5(b) pilot: the companion model at the true `β₀`

Gap R3, piece (i): `GridModelPaperEv` (companion Theorem 5(a)'s model, the taper meeting the grid only eventually)
for the Matérn `(τ, a, β)` truth `f = e^{τ₀}(a₀ + |ω|²)^{-β₀}` in the `J = 1` basis `b_j = (a_r + |ω|²)^{-(β₀+j)}`
(`MaternC5bD4.mB1 a_r β₀`), `4 ≤ d ≤ 7`, any reference range `a_r > 0`:

  `f = μ₀b₀ + μ₁b₁ + e^{τ₀}R₂(β₀; a₀ - a_r, a_r + |ω|²)`, `μ₀ = e^{τ₀}`, `μ₁ = -β₀e^{τ₀}(a₀ - a_r)`

(as `MaternParams.gridModel_matern_J1`, there with `χ(0) ≠ 0` and a `MaternParams` truth; here directly on
`gridDes`, with the companion's `χ ≢ 0`).

* `muD4_52k`, `fD4_sub_eq_52k`, `contDiff_fD4_sub_52k`, `rem_symbol_mB1_52k`, **`assAB_mB1_52k`** (Assumptions `ass:A`–`ass:B`, `γR = 4`),
  `design_gridDes_ev_52k`, **`gridModelEv_mB1_52k`**.
* `range_eq_muD4_52k`: `a₀ = a_r - μ₁/(β₀μ₀)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternC5bD4R52k

open MaternC5b MaternC5bD4 MLEJets.Bridge.MaternD4U GaussianLean.MaternKernel

variable {d : ℕ}

/-- The estimand of the `J = 1` companion basis: `μ = (e^{τ₀}, -β₀e^{τ₀}(a₀ - a_r))`. -/
def muD4_52k (τ₀ a₀ β₀ ar : ℝ) : Fin (1 + 1) → ℝ := ![Real.exp τ₀, -(β₀ * Real.exp τ₀ * (a₀ - ar))]

/-- **The range from the estimand**: `a₀ = a_r - μ₁/(β₀μ₀)`. -/
lemma range_eq_muD4_52k {τ₀ a₀ β₀ ar : ℝ} (hβ : β₀ ≠ 0) :
    a₀ = ar - muD4_52k τ₀ a₀ β₀ ar 1 / (β₀ * muD4_52k τ₀ a₀ β₀ ar 0) := by
  simp only [muD4_52k, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
  have := Real.exp_pos τ₀
  field_simp
  ring

/-- The remainder: `f - μ₀b₀ - μ₁b₁ = e^{τ₀}R₂(β₀; a₀ - a_r, a_r + |ω|²)`. -/
lemma fD4_sub_eq_52k {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (y : Freq d) :
    centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) y -
        ∑ j, muD4_52k τ₀ a₀ β₀ ar j * mB1 (d := d) ar β₀ j y =
      Real.exp τ₀ * mwR 2 β₀ (a₀ - ar) (ar + ‖y‖ ^ 2) := by
  rw [centFC_matLN_eq ha]
  have hs : ∑ j, muD4_52k τ₀ a₀ β₀ ar j * mB1 (d := d) ar β₀ j y =
      Real.exp τ₀ * (ar + ‖y‖ ^ 2) ^ (-β₀) + -(β₀ * Real.exp τ₀ * (a₀ - ar)) * (ar + ‖y‖ ^ 2) ^ (-(β₀ + 1)) := by
    simp [Fin.sum_univ_succ, muD4_52k, mB1]
  rw [hs]
  have hb : a₀ - ar + (ar + ‖y‖ ^ 2) = a₀ + ‖y‖ ^ 2 := by ring
  simp only [mwR, mwc, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, hb, Nat.cast_zero, Nat.cast_one, add_zero, zero_add, mul_one, one_mul, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, div_one, Nat.cast_ofNat]
  have e : -β₀ - 1 = -(β₀ + 1) := by ring
  rw [e]
  ring

/-- The remainder `f - μ₀b₀ - μ₁b₁` is smooth. -/
lemma contDiff_fD4_sub_52k {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (har : 0 < ar) :
    ContDiff ℝ 2 (fun ω : Freq d => centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω -
      ∑ j, muD4_52k τ₀ a₀ β₀ ar j * mB1 (d := d) ar β₀ j ω) := by
  have e : centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) =
      fun ω => Real.exp τ₀ * (a₀ + ‖ω‖ ^ 2) ^ (-β₀) := funext fun ω => centFC_matLN_eq ha ω
  refine ContDiff.sub (by rw [e]; exact contDiff_const.mul ((contDiff_base _).rpow_const_of_ne
    fun ω => (base_pos ha ω).ne')) ?_
  refine ContDiff.sum fun j _ => contDiff_const.mul ?_
  exact (contDiff_base _).rpow_const_of_ne fun ω => (base_pos har ω).ne'

/-- **The remainder symbol bound for any reference range `a_r > 0`**: `‖D^k(f - μ₀b₀ - μ₁b₁)(ω)‖ ≤
C|ω|^{-2β₀-4-k}`, `k ≤ 2`, `|ω| ≥ 1` (library `mwR_symbol_mul` for `|ω| ≥ R₀`, `R₀² ≥ 2(a_r - a₀)`, and compactness
of `1 ≤ |ω| ≤ R₀`). -/
theorem rem_symbol_mB1_52k {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (har : 0 < ar) (hβ0 : 0 ≤ β₀) :
    ∃ C, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k (fun ω => centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω -
        ∑ j, muD4_52k τ₀ a₀ β₀ ar j * mB1 (d := d) ar β₀ j ω) ω‖ ≤ C * ‖ω‖ ^ (-(2 * β₀ + 4) - k) := by
  set F : Freq d → ℝ := fun ω => centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω -
    ∑ j, muD4_52k τ₀ a₀ β₀ ar j * mB1 (d := d) ar β₀ j ω with hFdef
  set R₀ : ℝ := 1 + Real.sqrt (2 * |ar - a₀|)
  have hs0 : 0 ≤ Real.sqrt (2 * |ar - a₀|) := Real.sqrt_nonneg _
  have hR1 : 1 ≤ R₀ := by linarith
  have hRA : -(R₀ ^ 2 / 2) ≤ a₀ - ar := by
    have hsq : Real.sqrt (2 * |ar - a₀|) ^ 2 = 2 * |ar - a₀| := Real.sq_sqrt (by positivity)
    have : 2 * |ar - a₀| ≤ R₀ ^ 2 := by nlinarith
    have := le_abs_self (ar - a₀)
    linarith
  have H := mwR_symbol_mul (V := Freq d) (Real.exp τ₀) 2 (s := β₀) (S := β₀) (A := a₀ - ar)
    (B := ar) (R₀ := R₀) hβ0 le_rfl har.le (by linarith) hR1 hRA (F := F) (fun y _ => fD4_sub_eq_52k ha y)
  set K1 := 3 * (|Real.exp τ₀| * mwK 2 β₀ (a₀ - ar))
  -- the compact part `‖ω‖ ≤ R₀`
  have hFc := contDiff_fD4_sub_52k (d := d) (τ₀ := τ₀) ha har (β₀ := β₀) (ar := ar)
  set G : Freq d → ℝ := fun ω => ‖iteratedFDeriv ℝ 0 F ω‖ + ‖iteratedFDeriv ℝ 1 F ω‖ +
    ‖iteratedFDeriv ℝ 2 F ω‖
  have hc : ∀ k ≤ 2, Continuous fun ω => ‖iteratedFDeriv ℝ k F ω‖ := fun k hk =>
    (hFc.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm
  have hG : Continuous G := ((hc 0 (by norm_num)).add (hc 1 (by norm_num))).add (hc 2 le_rfl)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Freq d) R₀).exists_bound_of_continuousOn hG.continuousOn
  set M' := max M 0
  refine ⟨max K1 (M' * R₀ ^ (2 * β₀ + 6)), fun k hk ω hω => ?_⟩
  have hω0 : 0 < ‖ω‖ := by linarith
  have hp : 0 ≤ ‖ω‖ ^ (-(2 * β₀ + 4) - (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hR : R₀ ≤ ‖ω‖
  · have H' := H k hk ω hR
    have e : -(2 * β₀ + 2 * ((2 : ℕ) : ℝ)) - (k : ℝ) = -(2 * β₀ + 4) - k := by push_cast; ring
    rw [e] at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · push Not at hR
    have hmem : ω ∈ Metric.closedBall (0 : Freq d) R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR.le
    have hGb : G ω ≤ M' := by
      have := hM ω hmem
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hkG : ‖iteratedFDeriv ℝ k F ω‖ ≤ G ω := by
      have h0 := norm_nonneg (iteratedFDeriv ℝ 0 F ω)
      have h1 := norm_nonneg (iteratedFDeriv ℝ 1 F ω)
      have h2 := norm_nonneg (iteratedFDeriv ℝ 2 F ω)
      interval_cases k <;> simp only [G] <;> linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hR0 : 0 < R₀ := by linarith
    -- `1 ≤ R₀^{2β₀+6} ‖ω‖^{-(2β₀+4)-k}`
    have h1 : R₀ ^ (-(2 * β₀ + 4) - (k : ℝ)) ≤ ‖ω‖ ^ (-(2 * β₀ + 4) - (k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hω0 hR.le (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    have h2 : (1 : ℝ) ≤ R₀ ^ (2 * β₀ + 6) * R₀ ^ (-(2 * β₀ + 4) - (k : ℝ)) := by
      rw [← Real.rpow_add hR0]
      exact Real.one_le_rpow hR1 (by linarith)
    have h3 : (1 : ℝ) ≤ R₀ ^ (2 * β₀ + 6) * ‖ω‖ ^ (-(2 * β₀ + 4) - (k : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR0.le _))
    have hM0 : 0 ≤ M' := le_max_right _ _
    calc ‖iteratedFDeriv ℝ k F ω‖ ≤ M' := hkG.trans hGb
      _ ≤ M' * (R₀ ^ (2 * β₀ + 6) * ‖ω‖ ^ (-(2 * β₀ + 4) - (k : ℝ))) := le_mul_of_one_le_right hM0 h3
      _ = M' * R₀ ^ (2 * β₀ + 6) * ‖ω‖ ^ (-(2 * β₀ + 4) - (k : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

/-- **Assumptions `ass:A`–`ass:B` for the Matérn `(τ, a, β)` truth in the `J = 1` basis** (`γR = 4`,
any `a_r > 0`, `β₀ ≥ 0`). -/
theorem assAB_mB1_52k {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (har : 0 < ar) (hβ0 : 0 ≤ β₀) :
    AssAB (centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) (mB1 (d := d) ar β₀)
      (muD4_52k τ₀ a₀ β₀ ar) β₀ 4 where
  meas := by
    have e : centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) =
        fun ω => Real.exp τ₀ * (a₀ + ‖ω‖ ^ 2) ^ (-β₀) := funext fun ω => centFC_matLN_eq ha ω
    rw [e]
    exact (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ω => Or.inl (base_pos ha ω).ne')).measurable
  asymp := by
    set a' := Real.sqrt a₀
    have ha' : 0 < a' := Real.sqrt_pos.2 ha
    have hsq : a' ^ 2 = a₀ := Real.sq_sqrt ha.le
    refine ⟨Real.exp τ₀ * max a₀ 1 ^ (-β₀), Real.exp τ₀ * (min a₀ 1 / 2) ^ (-β₀),
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _), fun ω => ?_⟩
    have e : centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω =
        Real.exp τ₀ * maternKernel β₀ a' (WithLp.ofLp ω) := by
      rw [centFC_matLN_eq ha]
      simp only [maternKernel, MaternKernel.sq_eq_norm, WithLp.toLp_ofLp, hsq]
    rw [e]
    have hlo := maternKernel_lo (d := d) hβ0 ha' (le_of_eq (abs_of_pos ha').symm)
      (le_of_eq (abs_of_pos ha')) (WithLp.ofLp ω)
    have hhi := maternKernel_hi (d := d) hβ0 ha' (le_of_eq (abs_of_pos ha').symm) (WithLp.ofLp ω)
    simp only [WithLp.toLp_ofLp, hsq] at hlo hhi
    have h0 := Real.exp_pos τ₀
    rw [mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hlo h0.le, mul_le_mul_of_nonneg_left hhi h0.le⟩
  rem_bdd := by
    refine ⟨Real.exp τ₀ * a₀ ^ (-β₀) + |muD4_52k τ₀ a₀ β₀ ar 0| * ar ^ (-(β₀ + 0)) +
      |muD4_52k τ₀ a₀ β₀ ar 1| * ar ^ (-(β₀ + 1)), fun ω => ?_⟩
    have hb0 : 0 < mB1 (d := d) ar β₀ 0 ω := Real.rpow_pos_of_pos (base_pos har ω) _
    have hb1 : 0 < mB1 (d := d) ar β₀ 1 ω := Real.rpow_pos_of_pos (base_pos har ω) _
    have hle : ∀ j : Fin (1 + 1), mB1 (d := d) ar β₀ j ω ≤ ar ^ (-(β₀ + ((j : ℕ) : ℝ))) := fun j =>
      Real.rpow_le_rpow_of_nonpos har (by nlinarith [norm_nonneg ω])
        (by have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have h0 := hle 0
    have h1 := hle 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Fin.isValue] at h0 h1
    have hf0 : 0 ≤ centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω := by
      rw [centFC_matLN_eq ha]; exact (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (base_pos ha ω) _)).le
    have hf : |centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω| ≤ Real.exp τ₀ * a₀ ^ (-β₀) := by
      rw [abs_of_nonneg hf0, centFC_matLN_eq ha]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha (by nlinarith [norm_nonneg ω])
        (by linarith)) (Real.exp_pos _).le
    rw [Fin.sum_univ_two]
    calc |centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω -
          (muD4_52k τ₀ a₀ β₀ ar 0 * mB1 (d := d) ar β₀ 0 ω + muD4_52k τ₀ a₀ β₀ ar 1 * mB1 (d := d) ar β₀ 1 ω)|
        ≤ |centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω| +
          |muD4_52k τ₀ a₀ β₀ ar 0| * |mB1 (d := d) ar β₀ 0 ω| +
          |muD4_52k τ₀ a₀ β₀ ar 1| * |mB1 (d := d) ar β₀ 1 ω| := by
          rw [← abs_mul, ← abs_mul]
          have := abs_sub (centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω)
            (muD4_52k τ₀ a₀ β₀ ar 0 * mB1 (d := d) ar β₀ 0 ω + muD4_52k τ₀ a₀ β₀ ar 1 * mB1 (d := d) ar β₀ 1 ω)
          have := abs_add_le (muD4_52k τ₀ a₀ β₀ ar 0 * mB1 (d := d) ar β₀ 0 ω)
            (muD4_52k τ₀ a₀ β₀ ar 1 * mB1 (d := d) ar β₀ 1 ω)
          linarith
      _ ≤ _ := by
          rw [abs_of_pos hb0, abs_of_pos hb1]
          have := abs_nonneg (muD4_52k τ₀ a₀ β₀ ar 0)
          have := abs_nonneg (muD4_52k τ₀ a₀ β₀ ar 1)
          gcongr
  rem_symbol := rem_symbol_mB1_52k ha har hβ0
  mu0_pos := by simp only [muD4_52k, Matrix.cons_val_zero]; exact Real.exp_pos _

/-- The companion design conditions on `gridDes`, the taper meeting the grid only eventually. -/
theorem design_gridDes_ev_52k {J : ℕ} (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hh : ∀ n, 0 < h n) (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (Freq d)} (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχev : ∀ᶠ n in atTop, ∃ k : Fin d → ℤ, χ (gridPt (h n) k) ≠ 0)
    (b b' : Fin (J + 1) → Freq d → ℝ) :
    GridDesignPaperEv (C5b.withBasis (gridDes h N m L K₀ cc χ b) b') where
  L_pos := hL
  K0_pos := hK₀
  c_pos := hc0
  c_lt_one := hc1
  h_pos := hh
  h_tendsto := htend
  chi_smooth := hχs
  chi_compact := hχc
  chi_cube := hcube
  pts_inj := hm
  pts_cover n k hk := by
    have h1 : gridPt (h n) k ∈ Dd := hχD (subset_tsupport _ hk)
    rw [gridPt, latticePt_eq_smul_zE] at h1
    exact (hgrid n k).1 h1
  chi_hit_ev := hχev

/-- **`GridModelPaperEv` at the true `β₀` for the Matérn `(τ, a, β)` truth with the `J = 1` basis**
(`4 ≤ d ≤ 7`, any `a_r > 0`, `d < 2β₀`; the companion's taper: `χ` smooth, compactly supported in `D`, in a
cube of side `L`, `χ(x₀) ≠ 0` for some `x₀`). -/
theorem gridModelEv_mB1_52k (hd4 : 4 ≤ d) (hd7 : d ≤ 7) {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (har : 0 < ar)
    (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hh : ∀ n, 0 < h n) (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (Freq d)} (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) :
    GridModelPaperEv (C5b.withBasis (gridDes h N m L K₀ cc χ (mB1 (d := d) ar β₀)) (mB1 (d := d) ar β₀))
      (centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) (muD4_52k τ₀ a₀ β₀ ar) (mE1 β₀) β₀ mG1 4 where
  design := design_gridDes_ev_52k N h m hh hm htend hgrid hL hK₀ hc0 hc1 hχs hχc hcube hχD
    (Microergodic.eventually_chi_hit hχs.continuous hx₀ hh htend) _ _
  basis := assC_mB1 (by omega) har (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  density := assAB_mB1_52k ha har (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  d_pos := by omega
  two_beta := hβ
  gamma_zero := by simp [mG1]
  gamma_mono := fun i j hij => by
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    simp only [mG1]; linarith
  gamma_le j := by
    have hj := j_cast_le_one j
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
    simp only [mG1]; linarith
  gammaR := by
    have : (d : ℝ) ≤ 7 := by exact_mod_cast hd7
    linarith

end MaternC5bD4R52k

end MLEJets.Bridge
