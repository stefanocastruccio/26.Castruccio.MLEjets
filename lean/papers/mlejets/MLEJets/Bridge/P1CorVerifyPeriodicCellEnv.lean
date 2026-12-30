import MLEJets.Bridge.P1CorVerifyPeriodicScoreOscRel

/-!
# `cor:verify`(b), periodic designs, part 62: the envelope at the block frequencies vs its cell integral

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, the oscillation error of the lower bound (l.474, l.486): with the
relative oscillation constants `ε'_m = εm̄_v(k_m)` (`cell_slow_hyps_rel`), the error `(1+δ⁻¹)pΣ_mε'_m²` of
`taperCols_info_ge_integral_diag_var` is `ε²` times a lattice sum of `m̄_v²`, which is bounded by the cell integral:
`νΣ_mm̄_v(k_m)² ≤ qΣ_av_a²4^{γ_a}∫_Cm_a²` (`m_a` changes by at most `2^{γ_a}` across a lattice cell far from `0`). With
Assumption C for `Ĩ^per` and `v = Δ_hu`, this is `≤ C|u|²`, so the oscillation error is `O(ε²)|u|²`.

* `wN_le_two_pow`: `w_γ(s) ≤ 2^γw_γ(t)` for `0 ≤ t ≤ 2s`;
* **`sum_wN_sq_cells_le`**: `νΣ_{m∈K}w_γ(|k_m|)² ≤ (2^γ)²∫_Cw_γ²` for cells `Q_m ⊆ C`, `|k_m| ≥ ρ_c`;
* **`sum_mbar_sq_cells_le`** (`P1ScoreFamily`): `νΣ_mm̄_v(k_m)² ≤ qΣ_av_a²(2^{γ_a})²∫_Cm_a²`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory Set GaussianLean GaussianLean.Taper MLEJets.Bridge
open scoped Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma wN_le_two_pow {γ s t : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hts : t ≤ 2 * s) :
    wN γ s ≤ 2 ^ γ * wN γ t := by
  have h1 := wN_half_le hγ (by linarith : 0 ≤ 2 * s)
  rw [show 2 * s / 2 = s by ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (P1ScoreFamily.wN_anti hγ ht hts) (by positivity))

/-- **The envelope at the block frequencies vs its integral**: for cells `Q_m ⊆ C` (`C` measurable of finite measure)
with `|k_m| ≥ ρ_c = (2π/L)√d/2`, `(2π/L)^dΣ_{m∈K}w_γ(|k_m|)² ≤ (2^γ)²∫_Cw_γ(|ω|)²`. -/
theorem sum_wN_sq_cells_le {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 < L) (K : Finset (Fin d → ℤ))
    (hK : ∀ m ∈ K, 2 * π / L * √d / 2 ≤ ‖lat L m‖) {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (hCf : volume C < ⊤) (hsub : ∀ m ∈ K, PerPattern.cellQ L m ⊆ C) :
    (2 * π / L) ^ d * ∑ m ∈ K, wN γ ‖lat L m‖ ^ 2 ≤
      (2 ^ γ) ^ 2 * ∫ ω in C, wN γ ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
  set w : (Fin d → ℝ) → ℝ := fun ω => wN γ ‖(WithLp.toLp 2 ω : E)‖ ^ 2
  have hwc : Continuous w := by
    have : Continuous fun ω : Fin d → ℝ => wN γ ‖(WithLp.toLp 2 ω : E)‖ := by
      unfold wN
      exact Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)
    exact this.pow 2
  have hw1 : ∀ ω, w ω ≤ 1 := fun ω => by
    have := wN_le_one hγ ‖(WithLp.toLp 2 ω : E)‖
    have := wN_nonneg γ ‖(WithLp.toLp 2 ω : E)‖
    simp only [w]; nlinarith
  have hwi : IntegrableOn w C := by
    refine Measure.integrableOn_of_bounded hCf.ne hwc.aestronglyMeasurable (M := 1) ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hw1 ω
  have hQm := fun m => PerPattern.measurableSet_cellQ (d := d) L m
  have hdisj : Set.PairwiseDisjoint (↑K) (PerPattern.cellQ (d := d) L) := PerPattern.cellQ_disjoint hL _
  have hcell : ∀ m ∈ K, (2 * π / L) ^ d * wN γ ‖lat L m‖ ^ 2 ≤
      (2 ^ γ) ^ 2 * ∫ ω in PerPattern.cellQ L m, w ω := by
    intro m hm
    have hc : ∫ _ω in PerPattern.cellQ (d := d) L m, wN γ ‖lat L m‖ ^ 2 = (2 * π / L) ^ d * wN γ ‖lat L m‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, PerPattern.real_volume_cellQ hL]
    rw [← hc, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_const (PerPattern.volume_cellQ_lt_top hL m).ne)
      (((hwi.mono_set (hsub m hm))).const_mul _) (hQm m) fun ω hω => ?_
    have hd := PerPattern.cellQ_dist_le hL hω
    have hn : ‖(WithLp.toLp 2 ω : E)‖ ≤ 2 * ‖lat L m‖ := by
      have e : (WithLp.toLp 2 ω : E) = WithLp.toLp 2 (ω - WithLp.ofLp (lat L m)) + lat L m := by
        rw [WithLp.toLp_sub, WithLp.toLp_ofLp, sub_add_cancel]
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [hK m hm])
    have h1 := wN_le_two_pow hγ (norm_nonneg (lat L m)) (norm_nonneg _) hn
    have h0 := wN_nonneg γ ‖lat L m‖
    have := pow_le_pow_left₀ h0 h1 2
    simp only [w]
    calc wN γ ‖lat L m‖ ^ 2 ≤ (2 ^ γ * wN γ ‖(WithLp.toLp 2 ω : E)‖) ^ 2 := this
      _ = (2 ^ γ) ^ 2 * wN γ ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by ring
  have hU : ⋃ m ∈ K, PerPattern.cellQ (d := d) L m ⊆ C := iUnion₂_subset hsub
  have hint : ∫ ω in ⋃ m ∈ K, PerPattern.cellQ (d := d) L m, w ω ≤ ∫ ω in C, w ω :=
    setIntegral_mono_set hwi (ae_restrict_of_forall_mem hC fun ω _ => sq_nonneg _)
      (ae_of_all _ fun x hx => hU hx)
  rw [integral_biUnion_finset K (fun m _ => hQm m) hdisj fun m hm => hwi.mono_set (hsub m hm)] at hint
  calc (2 * π / L) ^ d * ∑ m ∈ K, wN γ ‖lat L m‖ ^ 2 = ∑ m ∈ K, (2 * π / L) ^ d * wN γ ‖lat L m‖ ^ 2 :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ K, (2 ^ γ) ^ 2 * ∫ ω in PerPattern.cellQ L m, w ω := Finset.sum_le_sum hcell
    _ = (2 ^ γ) ^ 2 * ∑ m ∈ K, ∫ ω in PerPattern.cellQ L m, w ω := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 ^ γ) ^ 2 * ∫ ω in C, w ω := mul_le_mul_of_nonneg_left hint (by positivity)

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Set GaussianLean GaussianLean.Taper MLEJets.Periodic

variable {d : ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The oscillation error is controlled by the envelope integral**: under the hypotheses of `sum_wN_sq_cells_le`,
`(2π/L)^dΣ_{m∈K}m̄_v(k_m)² ≤ qΣ_av_a²(2^{γ_a})²∫_Cm_a²`. -/
theorem sum_mbar_sq_cells_le {L : ℝ} (hL : 0 < L) (K : Finset (Fin d → ℤ))
    (hK : ∀ m ∈ K, 2 * π / L * √d / 2 ≤ ‖lat L m‖) {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (hCf : volume C < ⊤) (hsub : ∀ m ∈ K, PerPattern.cellQ L m ⊆ C) (v : Fin q → ℝ) :
    (2 * π / L) ^ d * ∑ m ∈ K, P.mbar v (WithLp.ofLp (lat L m)) ^ 2 ≤
      q * ∑ a, v a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in C, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
  have hcs : ∀ m, P.mbar v (WithLp.ofLp (lat L m)) ^ 2 ≤ q * ∑ a, v a ^ 2 * wN (P.γ a) ‖lat L m‖ ^ 2 := by
    intro m
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |v a| * wN (P.γ a) ‖lat L m‖)
    simp only [Finset.card_univ, Fintype.card_fin, mul_pow, sq_abs] at this
    simpa only [mbar, WithLp.toLp_ofLp] using this
  have hν : (0 : ℝ) ≤ (2 * π / L) ^ d := by positivity
  calc (2 * π / L) ^ d * ∑ m ∈ K, P.mbar v (WithLp.ofLp (lat L m)) ^ 2 ≤
      (2 * π / L) ^ d * ∑ m ∈ K, q * ∑ a, v a ^ 2 * wN (P.γ a) ‖lat L m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hcs m) hν
    _ = q * ∑ a, v a ^ 2 * ((2 * π / L) ^ d * ∑ m ∈ K, wN (P.γ a) ‖lat L m‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
        ring
    _ ≤ q * ∑ a, v a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in C, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg q)
        exact mul_le_mul_of_nonneg_left (sum_wN_sq_cells_le (P.γ_nonneg a) hL K hK hC hCf hsub) (sq_nonneg _)

end MLEJets.Bridge.P1ScoreFamily
