import MLEJets.GridTaper.ClosedformFoldCell
import GaussianLean.Lattice.RiemannCells

/-!
# `cor:closedform` (a2): the model facts behind the Whittle symbol `s_j = (b_j)_h/f_h`

For any `M : GridModelPaper D f μ e β γ γR` and a boundary coordinate `j` (`γ_j = d/2`), from Assumptions
`ass:A`–`ass:C` (`AssAB`, `AssC`):

* `e_bound`, `e0_lower`: `|e_i| ≤ E` and `e_0 ≥ e₋ > 0` on the sphere;
* `bJ_expansion`: `|b_j(ω) − ẽ-jet| = |b_j(ω) − e_j(ω̂)|ω|^{-(2β+d/2)}| ≤ C|ω|^{-(2β+γ_R)}` (`|ω| ≥ 1`): the
  triangular `T` has no term above `j` since `γ_j = d/2` is the largest order;
* `f_expansion`: `|f(ω) − μ₀e₀(ω̂)|ω|^{-2β}| ≤ C|ω|^{-(2β+δ)}` (`|ω| ≥ 1`) for some `δ > 0`;
* `bJ_decay`: `|b_j(x)| ≤ B(1+|x|)^{-(2β+d/2)}`.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson

namespace MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

lemma e_bound (M : GridModelPaper D f μ e β γ γR) :
    ∃ E, 0 ≤ E ∧ ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ E := by
  choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (M.basis.e_cont i)
  refine ⟨∑ i, |E i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i y hy => ?_⟩
  have := hE i y hy
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (E i))
    (Finset.mem_univ i)))

lemma e0_lower (M : GridModelPaper D f μ e β γ γR) :
    ∃ em > 0, ∀ y ∈ sphere (0 : Freq d) 1, em ≤ e 0 y := by
  have := nontrivial_freq' M.d_pos
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (M.basis.e_cont 0)
  exact ⟨e 0 y₀, M.basis.e0_pos y₀ hy₀, fun y hy => hmin hy⟩

lemma normalize_sphere {x : Freq d} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : Freq d) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma abs_jetTerm_le {E : ℝ} (hE : ∀ y ∈ sphere (0 : Freq d) 1, |e' y| ≤ E) {s : ℝ} {ω : Freq d}
    (hω : 1 ≤ ‖ω‖) : |jetTerm e' s ω| ≤ E * ‖ω‖ ^ (-s) := by
  have h0 : 0 < ‖ω‖ := by linarith
  rw [jetTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
  exact mul_le_mul_of_nonneg_right (hE _ (normalize_sphere (norm_pos_iff.1 h0))) (Real.rpow_nonneg h0.le _)

/-- The jet of the boundary basis function. -/
theorem bJ_expansion (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ C, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |D.b j ω - jetTerm (e j) (2 * β + d / 2) ω| ≤ C * ‖ω‖ ^ (-(2 * β + γR)) := by
  obtain ⟨T, C, hTd, hTl, hexp⟩ := M.basis.expansion
  refine ⟨C, fun ω hω => ?_⟩
  have := hexp j 0 (by norm_num) ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hsum : ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω = jetTerm (e j) (2 * β + d / 2) ω := by
    rw [Finset.sum_eq_single j]
    · rw [hTd, one_mul, hj]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hTl i j h, zero_mul]
      · have := M.gamma_mono h; have := M.gamma_le i; linarith
    · simp
  rw [← hsum]
  simpa using this

/-- The jet of `f`: `f = μ₀e₀(ω̂)|ω|^{-2β} + O(|ω|^{-(2β+δ)})`. -/
theorem f_expansion (M : GridModelPaper D f μ e β γ γR) :
    ∃ δ > 0, ∃ C, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |f ω - μ 0 * jetTerm (e 0) (2 * β) ω| ≤ C * ‖ω‖ ^ (-(2 * β + δ)) := by
  obtain ⟨T, C, hTd, hTl, hexp⟩ := M.basis.expansion
  obtain ⟨CR, hR⟩ := M.density.rem_symbol
  obtain ⟨E, hE0, hE⟩ := e_bound M
  have hγR : 0 < γR := lt_of_le_of_lt (by have := M.d_pos; positivity) M.gammaR
  -- `δ ≤ γR` and `δ ≤ γ k` for `k ≠ 0`
  obtain ⟨δ, hδ, hδR, hδk⟩ : ∃ δ > 0, δ ≤ γR ∧ ∀ k : Fin (J + 1), k ≠ 0 → δ ≤ γ k := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun k => if k = 0 then γR else min γR (γ k)), ?_, ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro k _
      split_ifs with hk
      · exact hγR
      · refine lt_min hγR ?_
        have := M.gamma_mono (Fin.pos_iff_ne_zero.2 hk); rw [M.gamma_zero] at this; exact this
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (by simp)
    · intro k hk
      exact (Finset.inf'_le _ (Finset.mem_univ k)).trans (by simp [hk])
  refine ⟨δ, hδ, |CR| + ∑ i, |μ i| * |C| + ∑ i, ∑ k, |μ i| * |T i k| * E, fun ω hω => ?_⟩
  have h0 : 0 < ‖ω‖ := by linarith
  have hmono : ∀ s ≥ δ, ‖ω‖ ^ (-(2 * β + s)) ≤ ‖ω‖ ^ (-(2 * β + δ)) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le hω (by linarith)
  have hp : 0 ≤ ‖ω‖ ^ (-(2 * β + δ)) := Real.rpow_nonneg h0.le _
  -- remainder of `f`
  have h1 : |f ω - ∑ i, μ i * D.b i ω| ≤ |CR| * ‖ω‖ ^ (-(2 * β + δ)) := by
    have := hR 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simp only [CharP.cast_eq_zero, sub_zero] at this
    exact this.trans (mul_le_mul (le_abs_self _) (hmono γR hδR) (Real.rpow_nonneg h0.le _) (abs_nonneg _))
  -- remainders of the `b_i`
  have h2 : ∀ i, |D.b i ω - ∑ k, T i k * jetTerm (e k) (2 * β + γ k) ω| ≤ |C| * ‖ω‖ ^ (-(2 * β + δ)) := by
    intro i
    have := hexp i 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simp only [CharP.cast_eq_zero, sub_zero] at this
    exact this.trans (mul_le_mul (le_abs_self _) (hmono γR hδR) (Real.rpow_nonneg h0.le _) (abs_nonneg _))
  -- the jet terms beyond `k = 0`
  have h3 : ∀ i k, |μ i * (T i k * jetTerm (e k) (2 * β + γ k) ω) -
      (if k = 0 then μ i * T i k * jetTerm (e 0) (2 * β) ω else 0)| ≤ |μ i| * |T i k| * E * ‖ω‖ ^ (-(2 * β + δ)) := by
    intro i k
    by_cases hk : k = 0
    · subst hk
      have h00 : μ i * (T i 0 * jetTerm (e 0) (2 * β + γ 0) ω) -
          (if (0 : Fin (J + 1)) = 0 then μ i * T i 0 * jetTerm (e 0) (2 * β) ω else 0) = 0 := by
        rw [ite_eq_left rfl, M.gamma_zero, add_zero]; ring
      rw [h00, abs_zero]; positivity
    · rw [ite_eq_right hk, sub_zero, abs_mul, abs_mul, mul_assoc (|μ i|), mul_assoc (|μ i|), mul_assoc (|T i k|)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
      exact (abs_jetTerm_le (hE k) hω).trans (mul_le_mul_of_nonneg_left (hmono _ (by linarith [hδk k hk,
        (le_refl (γ k))])) hE0)
  -- the `k = 0` coefficient is `μ₀`
  have hc0 : ∑ i, μ i * T i 0 = μ 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [hTd, mul_one]
    · intro i _ hi; rw [hTl 0 i (Fin.pos_iff_ne_zero.2 hi), mul_zero]
    · simp
  have hsplit : f ω - μ 0 * jetTerm (e 0) (2 * β) ω =
      (f ω - ∑ i, μ i * D.b i ω) + ∑ i, μ i * (D.b i ω - ∑ k, T i k * jetTerm (e k) (2 * β + γ k) ω) +
      ∑ i, ∑ k, (μ i * (T i k * jetTerm (e k) (2 * β + γ k) ω) -
        (if k = 0 then μ i * T i k * jetTerm (e 0) (2 * β) ω else 0)) := by
    simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, hc0]
    ring
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ?_
  have e2 : |∑ i, μ i * (D.b i ω - ∑ k, T i k * jetTerm (e k) (2 * β + γ k) ω)| ≤
      (∑ i, |μ i| * |C|) * ‖ω‖ ^ (-(2 * β + δ)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 i) (abs_nonneg _)
  have e3 : |∑ i, ∑ k, (μ i * (T i k * jetTerm (e k) (2 * β + γ k) ω) -
        (if k = 0 then μ i * T i k * jetTerm (e 0) (2 * β) ω else 0))| ≤
      (∑ i, ∑ k, |μ i| * |T i k| * E) * ‖ω‖ ^ (-(2 * β + δ)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h3 i k)
  linarith [h1, e2, e3]

/-- `|b_j(x)| ≤ B(1+|x|)^{-(2β+d/2)}` for the boundary coordinate. -/
theorem bJ_decay (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ B, ∀ x : Freq d, |D.b j x| ≤ B * (1 + ‖x‖) ^ (-(2 * β + d / 2)) := by
  obtain ⟨Mb, hMb⟩ := M.basis.bdd
  obtain ⟨C, hC⟩ := bJ_expansion M j hj
  obtain ⟨E, hE0, hE⟩ := e_bound M
  have hβ : 0 ≤ β := by have := M.two_beta; have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have key := abs_le_bracket_of_expansion (g := D.b j) (P := jetTerm (e j) (2 * β + d / 2))
    (β := β + d / 4) (γR := γR - d / 2) (M := Mb) (A := E) (C := C) (by linarith) (by linarith [M.gammaR])
    (hMb j) (fun ω hω => by
      have := abs_jetTerm_le (s := 2 * β + d / 2) (hE j) hω
      convert this using 3; ring)
    (fun ω hω => by
      have := hC ω hω
      convert this using 3; ring)
  exact ⟨_, fun x => by
    have := key x
    convert this using 3; ring⟩

end MLEJets.ClosedformA2W
