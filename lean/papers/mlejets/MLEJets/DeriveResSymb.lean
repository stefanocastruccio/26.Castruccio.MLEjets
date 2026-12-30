import MLEJets.DeriveResCore
import MLEJets.Bridge.ConditionsInputsKL

/-!
# Symbol-level estimates for the uniform residual estimate

For a finite representation `R` (`FinRep`) with (F3), (F4), (F5) and a nuisance envelope `w` (`HW`), the
compressions `Φᵀdiag(gₙ)Φ` of symbol sequences `gₙ` are controlled by envelopes of the symbols
(`tool_lik.tex`, `lem:lk-bounds`(ii)–(iv) and the proofs of (c), (d)):

* `hBdd_symMat_of_env`: `|gₙ| ≤ K w + K ∑ₐMₐ` ⇒ `‖Φᵀdiag(gₙ)Φ‖_HS` bounded ((F3), (F4), (F5) at `A = 1`, `HW`);
* `hSmall_symMat_of_env`: `|gₙ| ≤ K (∑ₐMₐ) w + K (∑ₐMₐ)²` ⇒ `‖Φᵀdiag(gₙ)Φ‖_HS → 0` (`∫Mₐ⁴dμ → 0`, and the split of
  `∫Mₐ²w² dμ` at `|ω| = A`: (F5) and `sup_{|ω|≤A}Mₐ → 0` below `A`, `w → 0` above);
* `tendsto_trace_mul_symMat_of_wenv`: `|gₙ| ≤ K w`, `‖Aₙ‖_op → 0`, `‖Aₙ‖_HS` bounded ⇒ `tr(AₙΦᵀdiag(gₙ)Φ) → 0`
  (the low/high-frequency split of `sec:lk-proofc`, (c2)).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveRes

open Filter Topology Matrix MLEJets.Bridge Set
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} (R : FinRep q N m)

/-- `‖Φᵀdiag(g)Φ‖²_HS ≤ ∑ g² μ` under (F3) at `n`. -/
lemma hs2_symMat_le {n : ℕ} (h3 : ∀ g : Fin (R.K n) → ℝ,
      ((diagonal g * R.Φ n)ᵀ * (diagonal g * R.Φ n)).trace ≤ ∑ j, g j ^ 2 * R.μ n j ∧
      (symMat (R.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * R.μ n j) (g : Fin (R.K n) → ℝ) :
    hs2 (symMat (R.Φ n) g) ≤ ∑ j, g j ^ 2 * R.μ n j := by
  rw [hs2_of_symm (symMat_transpose _ _)]
  exact (trace_symMat_sq_le _ (R.Φ_iso n) g).trans (h3 g).1

/-- **`w`-envelopes are square-integrable** ((F5) at `A = 1` and `HW`): `|g| ≤ K w ⇒ ∑ g² μ ≤ C_w K²`. -/
lemma sum_sq_le_of_wenv {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 lam C₀ d)
    (hw : R.HW w lam) : ∃ Cw, 0 ≤ Cw ∧ ∀ᶠ n in atTop, ∀ (K : ℝ) (g : Fin (R.K n) → ℝ),
      (∀ j, |g j| ≤ K * w (R.ρ n j)) → ∑ j, g j ^ 2 * R.μ n j ≤ Cw * K ^ 2 := by
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ + C₀ * |τ 1|, by have := h5.1; positivity, ?_⟩
  filter_upwards [h5.2, hτ] with n h5n hτn K g hg
  have hr2 : ∀ j, g j ^ 2 ≤ K ^ 2 * w (R.ρ n j) ^ 2 := fun j => by
    have h := hg j; rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hw1 : ∀ j, w (R.ρ n j) ^ 2 ≤ 1 := fun j => by have := hw.1 (R.ρ n j); nlinarith
  rw [sum_split (R.ρ n) 1]
  have p1 := (h5n.2 1 le_rfl).1 (fun j => g j ^ 2) (K ^ 2) (sq_nonneg _) fun j _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hr2 j, hw1 j, sq_nonneg K]
  have e : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ 1), |g j ^ 2| * R.μ n j =
      ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ 1), g j ^ 2 * R.μ n j :=
    Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (sq_nonneg (g j))]
  rw [e, one_pow, mul_one] at p1
  have p2 : ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), g j ^ 2 * R.μ n j ≤ C₀ * (K ^ 2 * |τ 1|) := by
    refine ((h5n.2 1 le_rfl).2 _).trans (mul_le_mul_of_nonneg_left ?_ h5.1)
    calc ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), g j ^ 2 * lam n j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), K ^ 2 * (w (R.ρ n j) ^ 2 * lam n j) :=
          Finset.sum_le_sum fun j _ => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hr2 j) (h5n.1 j)
      _ = K ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), w (R.ρ n j) ^ 2 * lam n j := by
          rw [Finset.mul_sum]
      _ ≤ K ^ 2 * |τ 1| := mul_le_mul_of_nonneg_left ((hτn 1 le_rfl).trans (le_abs_self _)) (sq_nonneg _)
  nlinarith [p1, p2]

/-- **`M`-envelopes are square-integrable** ((F4)): `|g| ≤ K ∑ₐ Mₐ ⇒ ∑ g² μ ≤ C_M K²`. -/
lemma sum_sq_le_of_Menv (h3 : R.HF3) (h4 : R.HF4) : ∃ CM, 0 ≤ CM ∧ ∀ᶠ n in atTop, ∀ (K : ℝ)
    (g : Fin (R.K n) → ℝ), (∀ j, |g j| ≤ K * ∑ a, R.M n a j) → ∑ j, g j ^ 2 * R.μ n j ≤ CM * K ^ 2 := by
  obtain ⟨C4, hC4⟩ := h4.2.1
  refine ⟨q * (q * |C4|), by positivity, ?_⟩
  filter_upwards [h3, hC4] with n h3n hC4n K g hg
  have hμ := R.μ_nonneg_of_F3 h3n
  have hb : ∀ j, g j ^ 2 ≤ K ^ 2 * (q * ∑ a, R.M n a j ^ 2) := fun j => by
    have h1 : g j ^ 2 ≤ (K * ∑ a, R.M n a j) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2
    have h2 : (∑ a, R.M n a j) ^ 2 ≤ q * ∑ a, R.M n a j ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => R.M n a j)
    rw [mul_pow] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  calc ∑ j, g j ^ 2 * R.μ n j ≤ ∑ j, K ^ 2 * (q * ∑ a, R.M n a j ^ 2) * R.μ n j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (hμ j)
    _ = K ^ 2 * q * ∑ a, ∑ j, R.M n a j ^ 2 * R.μ n j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ K ^ 2 * q * ∑ _a : Fin q, |C4| := by
        gcongr with a; exact (hC4n a).trans (le_abs_self _)
    _ = _ := by simp; ring

/-- **Hilbert–Schmidt boundedness from envelopes**: `|gₙ| ≤ K w + K ∑ₐMₐ` ⇒ `HBdd (Φᵀdiag(gₙ)Φ)`. -/
theorem hBdd_symMat_of_env (h3 : R.HF3) (h4 : R.HF4) {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ}
    {w : ℝ → ℝ} (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) {g : ∀ n, Fin (R.K n) → ℝ} {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ j, |g n j| ≤ K * w (R.ρ n j) + K * ∑ a, R.M n a j) :
    HBdd (fun n => symMat (R.Φ n) (g n)) := by
  obtain ⟨Cw, -, hCw⟩ := sum_sq_le_of_wenv R h5 hw
  obtain ⟨CM, -, hCM⟩ := sum_sq_le_of_Menv R h3 h4
  refine ⟨2 * (Cw * K ^ 2) + 2 * (CM * K ^ 2), ?_⟩
  filter_upwards [h3, hCw, hCM, hg] with n h3n hwn hMn hgn
  have hμ := R.μ_nonneg_of_F3 h3n
  have hw0 : ∀ j, 0 ≤ w (R.ρ n j) := fun j => (hw.1 _).1
  have hM0 : ∀ j, 0 ≤ ∑ a, R.M n a j := fun j => Finset.sum_nonneg fun a _ => h4.1 n a j
  have p1 := hwn |K| (fun j => |K| * w (R.ρ n j)) fun j => by
    rw [abs_mul, abs_abs, abs_of_nonneg (hw0 j)]
  have p2 := hMn |K| (fun j => |K| * ∑ a, R.M n a j) fun j => by
    rw [abs_mul, abs_abs, abs_of_nonneg (hM0 j)]
  simp only [sq_abs] at p1 p2
  refine (hs2_symMat_le R h3n _).trans ?_
  calc ∑ j, g n j ^ 2 * R.μ n j ≤ ∑ j, (2 * (|K| * w (R.ρ n j)) ^ 2 + 2 * (|K| * ∑ a, R.M n a j) ^ 2) *
        R.μ n j := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hμ j)
        have h := hgn j
        have hx : |g n j| ≤ |K| * w (R.ρ n j) + |K| * ∑ a, R.M n a j :=
          h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 j))
            (mul_le_mul_of_nonneg_right (le_abs_self _) (hM0 j)))
        have := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (|K| * w (R.ρ n j) - |K| * ∑ a, R.M n a j)]
    _ = 2 * ∑ j, (|K| * w (R.ρ n j)) ^ 2 * R.μ n j + 2 * ∑ j, (|K| * ∑ a, R.M n a j) ^ 2 * R.μ n j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by linarith

/-- **`∫ Mₐ² w² dμ → 0`** (`lem:lk-bounds`(iv)): split at `|ω| = A`; below `A`, (F5) and `sup_{|ω|≤A}Mₐ → 0`
((F4)); above `A`, `w ≤ δ` and `∫Mₐ² dμ ≤ C`. -/
theorem tendsto_sum_M_sq_w_sq (h3 : R.HF3) (h4 : R.HF4) {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ}
    {w : ℝ → ℝ} (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) (a : Fin q) :
    Tendsto (fun n => ∑ j, R.M n a j ^ 2 * w (R.ρ n j) ^ 2 * R.μ n j) atTop (𝓝 0) := by
  obtain ⟨C4, hC4⟩ := h4.2.1
  refine tendsto_zero_of_eventually_le ?_ fun ε hε => ?_
  · filter_upwards [h3] with n h3n
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (R.μ_nonneg_of_F3 h3n j)
  set δw := ε / (2 * (|C4| + 1)) with hδwdef
  have hδw : 0 < δw := by positivity
  have hw2 : Tendsto (fun x => w x ^ 2) atTop (𝓝 0) := by simpa using hw.2.1.pow 2
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hw2.eventually (gt_mem_nhds hδw))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  set X := C₀ * A ^ d
  have hX : 0 ≤ X := by have := h5.1; positivity
  set εM := min 1 (ε / (2 * (X + 1)))
  have hεM : 0 < εM := lt_min one_pos (by positivity)
  filter_upwards [h3, h5.2, hC4, h4.2.2.2 a A εM hεM] with n h3n h5n hC4n hMn
  have hμ := R.μ_nonneg_of_F3 h3n
  rw [sum_split (R.ρ n) A]
  have p1 : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), R.M n a j ^ 2 * w (R.ρ n j) ^ 2 * R.μ n j ≤
      ε / 2 := by
    have hb := (h5n.2 A hA1).1 (fun j => R.M n a j ^ 2 * w (R.ρ n j) ^ 2) (εM ^ 2) (sq_nonneg _) fun j hj => by
      have hM := hMn j hj
      have hM0 := h4.1 n a j
      have hw1 := hw.1 (R.ρ n j)
      rw [abs_of_nonneg (by positivity)]
      have : R.M n a j ^ 2 ≤ εM ^ 2 := pow_le_pow_left₀ hM0 hM 2
      have : w (R.ρ n j) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (R.M n a j), sq_nonneg (w (R.ρ n j))]
    have e : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), |R.M n a j ^ 2 * w (R.ρ n j) ^ 2| * R.μ n j =
        ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), R.M n a j ^ 2 * w (R.ρ n j) ^ 2 * R.μ n j :=
      Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (by positivity)]
    rw [e] at hb
    refine hb.trans ?_
    have h1 : εM ≤ 1 := min_le_left _ _
    have h2 : εM ≤ ε / (2 * (X + 1)) := min_le_right _ _
    have h3' : (X + 1) * (ε / (2 * (X + 1))) = ε / 2 := by field_simp
    calc C₀ * A ^ d * εM ^ 2 = X * εM ^ 2 := rfl
      _ ≤ X * εM := by gcongr; nlinarith
      _ ≤ (X + 1) * (ε / (2 * (X + 1))) := by nlinarith
      _ = ε / 2 := h3'
  have p2 : ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), R.M n a j ^ 2 * w (R.ρ n j) ^ 2 * R.μ n j ≤
      ε / 2 := by
    calc ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), R.M n a j ^ 2 * w (R.ρ n j) ^ 2 * R.μ n j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), δw * (R.M n a j ^ 2 * R.μ n j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : A < R.ρ n j := (Finset.mem_filter.1 hj).2
          have hwj : w (R.ρ n j) ^ 2 < δw := hA0 _ ((le_max_left _ _).trans hj'.le)
          have := mul_le_mul_of_nonneg_left hwj.le (mul_nonneg (sq_nonneg (R.M n a j)) (hμ j))
          nlinarith [hμ j]
      _ ≤ ∑ j, δw * (R.M n a j ^ 2 * R.μ n j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            mul_nonneg hδw.le (mul_nonneg (sq_nonneg _) (hμ j))
      _ = δw * ∑ j, R.M n a j ^ 2 * R.μ n j := by rw [Finset.mul_sum]
      _ ≤ δw * |C4| := by gcongr; exact (hC4n a).trans (le_abs_self _)
      _ ≤ δw * (|C4| + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hδwdef]; field_simp
  linarith

/-- `∫(∑ₐMₐ)⁴ dμ → 0` ((F4)). -/
theorem tendsto_sum_M4 (h3 : R.HF3) (h4 : R.HF4) :
    Tendsto (fun n => ∑ j, (∑ a, R.M n a j) ^ 4 * R.μ n j) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => (q : ℝ) ^ 3 * ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun a _ => h4.2.2.1 a).const_mul ((q : ℝ) ^ 3)
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [h3] with n h3n
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by
      have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => h4.1 n a j; positivity)
      (R.μ_nonneg_of_F3 h3n j)
  · filter_upwards [h3] with n h3n
    have hμ := R.μ_nonneg_of_F3 h3n
    calc ∑ j, (∑ a, R.M n a j) ^ 4 * R.μ n j ≤ ∑ j, ((q : ℝ) ^ 3 * ∑ a, R.M n a j ^ 4) * R.μ n j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (FinRep.sum_pow_four_le _) (hμ j)
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Hilbert–Schmidt smallness from envelopes**: `|gₙ| ≤ K (∑ₐMₐ) w + K (∑ₐMₐ)²` ⇒ `HSmall (Φᵀdiag(gₙ)Φ)`. -/
theorem hSmall_symMat_of_env (h3 : R.HF3) (h4 : R.HF4) {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ}
    {w : ℝ → ℝ} (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) {g : ∀ n, Fin (R.K n) → ℝ} {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ j, |g n j| ≤ K * (∑ a, R.M n a j) * w (R.ρ n j) + K * (∑ a, R.M n a j) ^ 2) :
    HSmall (fun n => symMat (R.Φ n) (g n)) := by
  have hl1 : Tendsto (fun n => 2 * K ^ 2 * (q * ∑ a, ∑ j, R.M n a j ^ 2 * w (R.ρ n j) ^ 2 * R.μ n j) +
      2 * K ^ 2 * ∑ j, (∑ a, R.M n a j) ^ 4 * R.μ n j) atTop (𝓝 0) := by
    simpa using (((tendsto_finsetSum Finset.univ fun a _ => tendsto_sum_M_sq_w_sq R h3 h4 h5 hw a).const_mul
      (q : ℝ)).const_mul (2 * K ^ 2)).add ((tendsto_sum_M4 R h3 h4).const_mul (2 * K ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hl1
  filter_upwards [h3, hg] with n h3n hgn
  have hμ := R.μ_nonneg_of_F3 h3n
  refine (hs2_symMat_le R h3n _).trans ?_
  have hw0 : ∀ j, 0 ≤ w (R.ρ n j) := fun j => (hw.1 _).1
  have hM0 : ∀ j, 0 ≤ ∑ a, R.M n a j := fun j => Finset.sum_nonneg fun a _ => h4.1 n a j
  have hpt : ∀ j, g n j ^ 2 ≤ 2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a j ^ 2 * w (R.ρ n j) ^ 2) +
      2 * K ^ 2 * (∑ a, R.M n a j) ^ 4 := fun j => by
    have h := hgn j
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (h.trans (le_abs_self _)) 2
    rw [sq_abs, sq_abs] at hsq
    have h2 : (∑ a, R.M n a j) ^ 2 ≤ q * ∑ a, R.M n a j ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => R.M n a j)
    have h2' : (∑ a, R.M n a j) ^ 2 * w (R.ρ n j) ^ 2 ≤ q * ∑ a, R.M n a j ^ 2 * w (R.ρ n j) ^ 2 := by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    nlinarith [sq_nonneg (K * (∑ a, R.M n a j) * w (R.ρ n j) - K * (∑ a, R.M n a j) ^ 2), sq_nonneg K,
      sq_nonneg (∑ a, R.M n a j)]
  calc ∑ j, g n j ^ 2 * R.μ n j ≤ ∑ j, (2 * K ^ 2 * ((q : ℝ) * ∑ a, R.M n a j ^ 2 * w (R.ρ n j) ^ 2) +
        2 * K ^ 2 * (∑ a, R.M n a j) ^ 4) * R.μ n j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpt j) (hμ j)
    _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun j _ => by ring

/-- **The low/high-frequency split** (`sec:lk-proofc`, (c2)): if `|gₙ| ≤ K w`, `‖Aₙ‖_op → 0` and `‖Aₙ‖_HS` is
bounded, then `tr(Aₙ Φᵀdiag(gₙ)Φ) → 0`: below `|ω| = A`, `|tr| ≤ ‖Aₙ‖_op ∫_{|ω|≤A}|g| dμ ≤ ‖Aₙ‖_op C₀A^dK`;
above, `|tr| ≤ ‖Aₙ‖_HS (C₀K² ∫_{|ω|>A}w² dω)^{1/2}`. -/
theorem tendsto_trace_mul_symMat_of_wenv (h3 : R.HF3) {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ}
    {w : ℝ → ℝ} (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) {g : ∀ n, Fin (R.K n) → ℝ} {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ j, |g n j| ≤ K * w (R.ρ n j)) {A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hA : OSmall A) (hAb : HBdd A) :
    Tendsto (fun n => (A n * symMat (R.Φ n) (g n)).trace) atTop (𝓝 0) := by
  obtain ⟨CA, hCA⟩ := hAb
  obtain ⟨τ, hτ0, hτ⟩ := hw.2.2
  refine squeeze_zero_norm' (a := fun n => |(A n * symMat (R.Φ n) (g n)).trace|)
    (Eventually.of_forall fun n => le_of_eq (Real.norm_eq_abs _)) ?_
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => abs_nonneg _) fun ε hε => ?_
  set Y := |CA| * C₀ * K ^ 2
  have hY : 0 ≤ Y := by have := h5.1; positivity
  set δ := ε ^ 2 / (4 * (Y + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hτ0.eventually (gt_mem_nhds hδ))
  set Ar := max A0 1
  have hA1 : 1 ≤ Ar := le_max_right _ _
  have hτA : τ Ar < δ := hA0 Ar (le_max_left _ _)
  have hDn : Tendsto (fun n => ‖A n‖ * (C₀ * Ar ^ d * |K|)) atTop (𝓝 0) := by
    simpa using hA.mul_const (C₀ * Ar ^ d * |K|)
  filter_upwards [h3, h5.2, hg, hCA, hτ, hDn.eventually (gt_mem_nhds (half_pos hε))]
    with n h3n h5n hKn hCAn hτn hDnn
  set r := g n
  set rle : Fin (R.K n) → ℝ := fun j => if R.ρ n j ≤ Ar then r j else 0
  set rgt : Fin (R.K n) → ℝ := fun j => if R.ρ n j ≤ Ar then 0 else r j
  have hr : r = rle + rgt := by ext j; by_cases h : R.ρ n j ≤ Ar <;> simp [rle, rgt, h]
  have hrK : ∀ j, |r j| ≤ |K| := fun j => (hKn j).trans (by
    have := hw.1 (R.ρ n j)
    calc K * w (R.ρ n j) ≤ |K| * w (R.ρ n j) := mul_le_mul_of_nonneg_right (le_abs_self _) this.1
      _ ≤ |K| := mul_le_of_le_one_right (abs_nonneg _) this.2)
  have e : (A n * symMat (R.Φ n) (g n)).trace = (A n * symMat (R.Φ n) rle).trace +
      (A n * symMat (R.Φ n) rgt).trace := by
    rw [show g n = r from rfl, hr, FinRep.symMat_add, Matrix.mul_add, trace_add]
  rw [e]
  have p1 : |(A n * symMat (R.Φ n) rle).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_symMat_le _ _ _).trans ?_
    have hs : ∑ j, |rle j| * specW (R.Φ n) j ≤
        ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ Ar), |r j| * R.μ n j := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : R.ρ n j ≤ Ar
      · simp only [rle, h, ite_true]
        exact mul_le_mul_of_nonneg_left (R.specW_le_μ_of_F3 (fun g => (h3n g).1) j) (abs_nonneg _)
      · simp [rle, h]
    have hb := (h5n.2 Ar hA1).1 r |K| (abs_nonneg _) fun j _ => hrK j
    calc ‖A n‖ * ∑ j, |rle j| * specW (R.Φ n) j ≤ ‖A n‖ * (C₀ * Ar ^ d * |K|) :=
          mul_le_mul_of_nonneg_left (hs.trans hb) (norm_nonneg _)
      _ ≤ ε / 2 := hDnn.le
  have p2 : |(A n * symMat (R.Φ n) rgt).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_le_hs2' _ _).trans ?_
    have hD : hs2 (A n) ≤ |CA| := hCAn.trans (le_abs_self _)
    have hgt : hs2 (symMat (R.Φ n) rgt) ≤ C₀ * K ^ 2 * δ := by
      refine (hs2_symMat_le R h3n rgt).trans ?_
      have e2 : ∑ j, rgt j ^ 2 * R.μ n j =
          ∑ j ∈ Finset.univ.filter (fun j => Ar < R.ρ n j), r j ^ 2 * R.μ n j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : R.ρ n j ≤ Ar
        · simp [rgt, h, not_lt.2 h]
        · simp [rgt, h, lt_of_not_ge h]
      rw [e2]
      refine ((h5n.2 Ar hA1).2 r).trans ?_
      have : ∑ j ∈ Finset.univ.filter (fun j => Ar < R.ρ n j), r j ^ 2 * lam n j ≤ K ^ 2 * δ := by
        calc ∑ j ∈ Finset.univ.filter (fun j => Ar < R.ρ n j), r j ^ 2 * lam n j
            ≤ ∑ j ∈ Finset.univ.filter (fun j => Ar < R.ρ n j), K ^ 2 * (w (R.ρ n j) ^ 2 * lam n j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h := hKn j
              have : r j ^ 2 ≤ K ^ 2 * w (R.ρ n j) ^ 2 := by
                rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this (h5n.1 j)
          _ = K ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => Ar < R.ρ n j), w (R.ρ n j) ^ 2 * lam n j := by
              rw [Finset.mul_sum]
          _ ≤ K ^ 2 * δ := mul_le_mul_of_nonneg_left ((hτn Ar hA1).trans hτA.le) (sq_nonneg _)
      calc C₀ * ∑ j ∈ Finset.univ.filter (fun j => Ar < R.ρ n j), r j ^ 2 * lam n j ≤ C₀ * (K ^ 2 * δ) :=
            mul_le_mul_of_nonneg_left this h5.1
        _ = C₀ * K ^ 2 * δ := by ring
    calc √(hs2 (A n)) * √(hs2 (symMat (R.Φ n) rgt)) ≤ √|CA| * √(C₀ * K ^ 2 * δ) := by
          gcongr
      _ = √(Y * δ) := by rw [← Real.sqrt_mul (abs_nonneg _)]; congr 1; ring
      _ ≤ √((ε / 2) ^ 2) := by
          gcongr
          rw [hδdef]
          have : Y * (ε ^ 2 / (4 * (Y + 1))) ≤ (Y + 1) * (ε ^ 2 / (4 * (Y + 1))) := by
            gcongr; linarith
          calc Y * (ε ^ 2 / (4 * (Y + 1))) ≤ (Y + 1) * (ε ^ 2 / (4 * (Y + 1))) := this
            _ = (ε / 2) ^ 2 := by field_simp; ring
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  linarith [abs_add_le (A n * symMat (R.Φ n) rle).trace (A n * symMat (R.Φ n) rgt).trace]

end MLEJets.DeriveRes
