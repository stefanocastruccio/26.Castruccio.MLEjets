import MLEJets.Bridge.LkVerify

/-!
# `thm:lk-verify` (Verification), truncated case, finite form

`supp/tool_lik.tex`, Theorem `thm:lk-verify`, **truncated case** (`e_n = (1+|ω|)^{κ_n}`), in the finite whitened
representation `FinRep` (as `MLEJets.Bridge.LkVerify` for the bounded case). The truncation radius is a sequence
`Atr n` (the paper's `A = n^{C₂}`).

* `sig_sq_le_hs`: `σ(g)² ≤ ∑ g² μ⁰` (operator norm `≤` Hilbert–Schmidt norm);
* `sig_le_trunc`, `sig_le_trunc_μ`: **finite form of `lem:tr-sigma`(a)**: if `|g| ≤ B` on `{ρ ≤ A}` then
  `σ(g) ≤ B + (∑_{ρ>A} g² μ⁰)^{1/2}`, and `μ⁰ ≤ μ` under (F3);
* `specOn_trunc`: (F1) (spectrum of `I+E` in `[c/2, 2C]`, `σ(R) ≤ max{C-1,1-c} + 1`) from `1+r ∈ [c,C]` on
  `{ρ ≤ Atr}` and the tails `∑_{ρ>Atr} μ`, `∑_{ρ>Atr} |1+r| μ`, `∑_{ρ>Atr} r² μ` small (the conclusion of
  `lem:tr-sigma`(b), `ϰ∫_{|ω|>A} g² f₀ → 0`, in finite form: these tails are hypotheses);
* `hF2_trunc`: (F2) from `|∂_{u_a}r| ≤ C_bΔ_aa m_a e_n` and `e_n ≤ C_e` on `{ρ ≤ Atr}`, `Δ_aa sup_{ρ≤Atr} m_a → 0`
  and small tails of `(∂_{u_a}r)²`;
* `hF4_trunc`: (F4), envelope part, with `M_a = C_*Δ_aa m_a e_n`, splitting at `Atr`;
* `hE_trunc`: (E) with `M_a = C_*Δ_aa m_a e_n` (`e_n ≥ 1`), from `hE_of_bounds`;
* `lk_verify_truncated`: the conjunction (F1)–(F5), (E).

The tails over `{ρ > Atr}` are taken as hypotheses: they are the finite form of `lem:tr-sigma`(b), which the library
proves for the continuous spectral measure (`GaussianLean.tr_sigma_truncation`, `GaussianLean.tr_sigma_a_measure`);
the passage from the continuous frequency integrals to the finite sums of `FinRep` (for a cell discretisation
`FinRep.CellDisc`) is `lk_verify_truncated_cells` in `MLEJets.Bridge.LkVerifyTruncCells`.
(N) (`(1+|ω|)^{κ_n}w_{γ'} ≤ w_{γ''}`) and the eigenvalue part of (F4) (an assumption of (V3), passed through) are not
treated here. No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Filter Topology Set Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Symbols

variable {K k : ℕ}

/-- `σ(g)² ≤ ‖diag(g)Φ‖²_HS = ∑ g² μ⁰`. -/
lemma sig_sq_le_hs (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) :
    sig Φ g ^ 2 ≤ ∑ j, g j ^ 2 * specW Φ j := by
  have h1 := Matrix.l2_opNorm_le_frobenius_norm (diagonal g * Φ)
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at h1
  have e : ∑ i, ∑ j, ‖(diagonal g * Φ) i j‖ ^ (2 : ℝ) = ∑ j, g j ^ 2 * specW Φ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [diagonal_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, specW, Finset.mul_sum]
  rw [e] at h1
  have h0 : 0 ≤ sig Φ g := norm_nonneg _
  calc sig Φ g ^ 2 ≤ Real.sqrt (∑ j, g j ^ 2 * specW Φ j) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (specW_nonneg _ j))

lemma sig_add (Φ : Matrix (Fin K) (Fin k) ℝ) (g h : Fin K → ℝ) : sig Φ (g + h) ≤ sig Φ g + sig Φ h := by
  show ‖diagonal (g + h) * Φ‖ ≤ ‖diagonal g * Φ‖ + ‖diagonal h * Φ‖
  rw [show diagonal (g + h) = diagonal g + diagonal h from (diagonal_add g h).symm, Matrix.add_mul]
  exact norm_add_le _ _

/-- **Finite form of `lem:tr-sigma`(a)**: if `|g| ≤ B` on `{ρ ≤ A}`, then `σ(g) ≤ B + (∑_{ρ>A} g² μ⁰)^{1/2}`. -/
lemma sig_le_trunc (Φ : Matrix (Fin K) (Fin k) ℝ) (hΦ : Φᵀ * Φ = 1) (g ρ : Fin K → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j, ρ j ≤ A → |g j| ≤ B) :
    sig Φ g ≤ B + Real.sqrt (∑ j ∈ Finset.univ.filter (fun j => A < ρ j), g j ^ 2 * specW Φ j) := by
  set g1 : Fin K → ℝ := fun j => if ρ j ≤ A then g j else 0
  set g2 : Fin K → ℝ := fun j => if ρ j ≤ A then 0 else g j
  have hg12 : g = g1 + g2 := by ext j; by_cases h : ρ j ≤ A <;> simp [g1, g2, h]
  have h1 : sig Φ g1 ≤ B := (sig_le_sup Φ hΦ g1).trans ((pi_norm_le_iff_of_nonneg hB).2 fun j => by
    by_cases h : ρ j ≤ A
    · simpa [g1, h, Real.norm_eq_abs] using hg j h
    · simpa [g1, h] using hB)
  have h2 : sig Φ g2 ≤ Real.sqrt (∑ j ∈ Finset.univ.filter (fun j => A < ρ j), g j ^ 2 * specW Φ j) := by
    have e : ∑ j, g2 j ^ 2 * specW Φ j = ∑ j ∈ Finset.univ.filter (fun j => A < ρ j), g j ^ 2 * specW Φ j := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : ρ j ≤ A
      · simp [g2, h, not_lt.2 h]
      · simp [g2, h, lt_of_not_ge h]
    rw [← e]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (sig_sq_le_hs Φ g2))
  calc sig Φ g = sig Φ (g1 + g2) := by rw [← hg12]
    _ ≤ _ := (sig_add Φ g1 g2).trans (add_le_add h1 h2)

/-- `(Φx)ⱼ² ≤ μ⁰ⱼ |x|²` (Cauchy–Schwarz). -/
lemma mulVec_sq_le_specW (Φ : Matrix (Fin K) (Fin k) ℝ) (x : Fin k → ℝ) (j : Fin K) :
    (Φ *ᵥ x) j ^ 2 ≤ specW Φ j * (x ⬝ᵥ x) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Φ j i) x
  simpa [mulVec, dotProduct, specW, sq] using this

end Symbols

namespace FinRep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} (R : FinRep q N m)

/-- **Finite form of `lem:tr-sigma`(a)** with the (F3) weight: `σ(g) ≤ B + (∑_{ρ>A} g² μ)^{1/2}` if `|g| ≤ B` on
`{ρ ≤ A}`. -/
lemma sig_le_trunc_μ {n : ℕ} (h3 : ∀ g : Fin (R.K n) → ℝ,
      ((diagonal g * R.Φ n)ᵀ * (diagonal g * R.Φ n)).trace ≤ ∑ j, g j ^ 2 * R.μ n j)
    (g : Fin (R.K n) → ℝ) {A B : ℝ} (hB : 0 ≤ B) (hg : ∀ j, R.ρ n j ≤ A → |g j| ≤ B) :
    sig (R.Φ n) g ≤ B + Real.sqrt (∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), g j ^ 2 * R.μ n j) := by
  refine (sig_le_trunc _ (R.Φ_iso n) g (R.ρ n) hB hg).trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (R.specW_le_μ_of_F3 h3 j) (sq_nonneg _)

/-- **(F1) of `thm:lk-verify`, truncated case** (class 1, finite form). If `0 < c ≤ C`, `1 + r ∈ [c,C]` on
`{ρ ≤ Atr}` and the tails `∑_{ρ>Atr} μ`, `∑_{ρ>Atr}|1+r|μ`, `∑_{ρ>Atr} r²μ` tend to zero uniformly on `𝒰ₙ × H`
(finite form of `lem:tr-sigma`(b)), then the spectrum of `I+E` lies in `[c/2, 2C]` and `σ(R) ≤ max{C-1,1-c} + 1`. -/
theorem specOn_trunc (h3 : R.HF3) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {Atr : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hcC : c ≤ C)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, R.ρ n j ≤ Atr n →
      c ≤ 1 + R.r n u η j ∧ 1 + R.r n u η j ≤ C)
    (ht0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.μ n j ≤ ε)
    (ht1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), |1 + R.r n u η j| * R.μ n j ≤ ε)
    (ht2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.r n u η j ^ 2 * R.μ n j ≤ ε) :
    R.SpecOn 𝒰 H (c / 2) (2 * C) ∧
      ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, sig (R.Φ n) (R.r n u η) ≤ max (C - 1) (1 - c) + 1 := by
  have hB : 0 ≤ max (C - 1) (1 - c) := by
    rcases le_total 0 (C - 1) with h0 | h0
    · exact le_max_of_le_left h0
    · exact le_max_of_le_right (by linarith)
  refine ⟨?_, ?_⟩
  · filter_upwards [h3, hrange, ht0 (1 / 4) (by norm_num), ht1 (c / 4) (by positivity)]
      with n h3n hn h0n h1n u hu η hη i
    refine AsymptoticStats.eigenvalues_one_add_mem_of_quad (symMat_isHermitian _ _) (fun x => ?_) i
    obtain ⟨hq, hx⟩ := quad_one_add_symMat (R.Φ n) (R.Φ_iso n) (R.r n u η) x
    set v := R.Φ n *ᵥ x
    set X := x ⬝ᵥ x
    have hX : 0 ≤ X := by rw [hx]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsw : ∀ j, v j ^ 2 ≤ R.μ n j * X := fun j =>
      (mulVec_sq_le_specW _ x j).trans (mul_le_mul_of_nonneg_right (R.specW_le_μ_of_F3 (fun g => (h3n g).1) j) hX)
    set S := Finset.univ.filter (fun j => R.ρ n j ≤ Atr n)
    set T := Finset.univ.filter (fun j => Atr n < R.ρ n j)
    have hsplit : ∀ f : Fin (R.K n) → ℝ, ∑ j, f j = ∑ j ∈ S, f j + ∑ j ∈ T, f j := fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => R.ρ n j ≤ Atr n)]
      simp only [not_le, S, T]
    have hP : ∑ j ∈ T, v j ^ 2 ≤ X / 4 := by
      calc ∑ j ∈ T, v j ^ 2 ≤ ∑ j ∈ T, R.μ n j * X := Finset.sum_le_sum fun j _ => hsw j
        _ = (∑ j ∈ T, R.μ n j) * X := by rw [Finset.sum_mul]
        _ ≤ (1 / 4) * X := mul_le_mul_of_nonneg_right h0n hX
        _ = X / 4 := by ring
    have hP0 : 0 ≤ ∑ j ∈ T, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hLX : ∑ j ∈ S, v j ^ 2 + ∑ j ∈ T, v j ^ 2 = X := by rw [hx, hsplit]
    have hQT : |∑ j ∈ T, (1 + R.r n u η j) * v j ^ 2| ≤ c / 4 * X := by
      calc |∑ j ∈ T, (1 + R.r n u η j) * v j ^ 2| ≤ ∑ j ∈ T, |1 + R.r n u η j| * (R.μ n j * X) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (sq_nonneg (v j))]
            exact mul_le_mul_of_nonneg_left (hsw j) (abs_nonneg _)
        _ = (∑ j ∈ T, |1 + R.r n u η j| * R.μ n j) * X := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ ≤ c / 4 * X := mul_le_mul_of_nonneg_right (h1n u hu η hη) hX
    have hQS1 : c * ∑ j ∈ S, v j ^ 2 ≤ ∑ j ∈ S, (1 + R.r n u η j) * v j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hn u hu η hη j (Finset.mem_filter.1 hj).2).1 (sq_nonneg _)
    have hQS2 : ∑ j ∈ S, (1 + R.r n u η j) * v j ^ 2 ≤ C * ∑ j ∈ S, v j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hn u hu η hη j (Finset.mem_filter.1 hj).2).2 (sq_nonneg _)
    rw [hq, hsplit]
    have hT := abs_le.1 hQT
    have hcP : c * ∑ j ∈ T, v j ^ 2 ≤ c * (X / 4) := mul_le_mul_of_nonneg_left hP hc.le
    have hCL : C * ∑ j ∈ S, v j ^ 2 ≤ C * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hcX : c * X ≤ C * X := mul_le_mul_of_nonneg_right hcC hX
    constructor <;> nlinarith
  · filter_upwards [h3, hrange, ht2 1 one_pos] with n h3n hn h2n u hu η hη
    refine (R.sig_le_trunc_μ (fun g => (h3n g).1) _ (A := Atr n) hB fun j hj => ?_).trans (add_le_add le_rfl ?_)
    · have := hn u hu η hη j hj
      rw [abs_le]; constructor
      · linarith [le_max_right (C - 1) (1 - c)]
      · linarith [le_max_left (C - 1) (1 - c)]
    · rw [Real.sqrt_le_one]; exact h2n u hu η hη

/-- **(F2) of `thm:lk-verify`, truncated case** (class 1, finite form). If balls lie in `𝒰ₙ` ((P)),
`|∂_{u_a}r| ≤ C_bΔ_aa m_a e_n` and `e_n ≤ C_e` on `{ρ ≤ Atr}`, `Δ_aa sup_{ρ≤Atr} m_a → 0` ((V3)) and the tails
`∑_{ρ>Atr}(∂_{u_a}r)²μ` tend to zero uniformly on `𝒰ₙ × H` (finite `lem:tr-sigma`(b)), then (F2) holds on `H`. -/
theorem hF2_trunc (h3 : R.HF3) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) {Atr : ℕ → ℝ}
    {Δ : ℕ → Fin q → ℝ} {mₑ e : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb Ce : ℝ} (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce)
    (he0 : ∀ n a j, 0 ≤ e n a j)
    (hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a j, R.ρ n j ≤ Atr n →
      |R.dr n a u η j| ≤ Cb * (Δ n a * mₑ n a j) * e n a j ∧ e n a j ≤ Ce)
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, R.ρ n j ≤ Atr n → Δ n a * mₑ n a j ≤ ε)
    (htail : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.dr n a u η j ^ 2 * R.μ n j ≤ ε) :
    R.HF2 H := by
  intro T ε hε
  set ε' := ε / (2 * (Cb * Ce + 1))
  have hε' : 0 < ε' := by positivity
  have hs : ∀ᶠ n in atTop, ∀ a j, R.ρ n j ≤ Atr n → Δ n a * mₑ n a j ≤ ε' := by
    rw [eventually_all]; intro a; exact hsup a _ hε'
  have ht : ∀ᶠ n in atTop, ∀ a, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.dr n a u η j ^ 2 * R.μ n j ≤ (ε / 2) ^ 2 := by
    rw [eventually_all]; intro a; exact htail a _ (by positivity)
  filter_upwards [h3, hball T, hd, hs, ht] with n h3n hb hn hsn htn u hu η hη a
  have hu' : u ∈ 𝒰 n := hb (by simpa using hu)
  have hlow : ∀ j, R.ρ n j ≤ Atr n → |R.dr n a u η j| ≤ ε / 2 := fun j hj => by
    obtain ⟨h1, h2⟩ := hn u hu' η hη a j hj
    have hx := hsn a j hj
    calc |R.dr n a u η j| ≤ Cb * (Δ n a * mₑ n a j) * e n a j := h1
      _ ≤ Cb * (ε' * Ce) := by
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hCb
          calc Δ n a * mₑ n a j * e n a j ≤ ε' * e n a j := mul_le_mul_of_nonneg_right hx (he0 n a j)
            _ ≤ ε' * Ce := mul_le_mul_of_nonneg_left h2 hε'.le
      _ = (Cb * Ce) * ε / (2 * (Cb * Ce + 1)) := by simp only [ε']; ring
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg hCb hCe]
  refine (R.sig_le_trunc_μ (fun g => (h3n g).1) _ (by positivity) hlow).trans ?_
  have := Real.sqrt_le_sqrt (htn a u hu' η hη)
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

/-- **(F4), envelope part, of `thm:lk-verify`, truncated case** (class 1, finite form). With `M_a = C_*Δ_aa m_a e_n`,
`Δ_aa m_a ≥ 0`, `e_n ≥ 0`, `e_n ≤ C_e` on `{ρ ≤ Atr}`, `Atr → ∞`, (V3) in the truncated form
(`Δ_aa²∫m_a²dμ ≤ C`, `Δ_aa⁴∫m_a⁴dμ → 0`, `Δ_aa sup_{ρ≤Atr} m_a → 0`) and the tails `∑_{ρ>Atr} M_a²μ` bounded,
`∑_{ρ>Atr} M_a⁴μ → 0` (finite `lem:tr-sigma`(a),(b)): (F4), envelope part. -/
theorem hF4_trunc {Atr : ℕ → ℝ} (hA : Tendsto Atr atTop atTop) {Δ : ℕ → Fin q → ℝ}
    {mₑ e : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cs Ce : ℝ} (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j) * e n a j) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (he0 : ∀ n a j, 0 ≤ e n a j) (he : ∀ᶠ n in atTop, ∀ a j, R.ρ n j ≤ Atr n → e n a j ≤ Ce)
    (hμ : ∀ᶠ n in atTop, ∀ j, 0 ≤ R.μ n j)
    (hL2 : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j ≤ C)
    (hL4 : ∀ a, Tendsto (fun n => ∑ j, (Δ n a * mₑ n a j) ^ 4 * R.μ n j) atTop (𝓝 0))
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, R.ρ n j ≤ Atr n → Δ n a * mₑ n a j ≤ ε)
    (ht2 : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 2 * R.μ n j ≤ C)
    (ht4 : ∀ a, Tendsto (fun n =>
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0)) :
    R.HF4 := by
  have hM0 : ∀ n a j, 0 ≤ R.M n a j := fun n a j => by
    rw [hM]; exact mul_nonneg (mul_nonneg hCs (hΔm n a j)) (he0 n a j)
  -- splitting a sum at `Atr`
  have hsplit : ∀ n (f : Fin (R.K n) → ℝ), ∑ j, f j =
      ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ Atr n), f j +
        ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), f j := fun n f => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => R.ρ n j ≤ Atr n)]
    simp only [not_le]
  -- below `Atr`, `M ≤ C_*C_e Δm`
  have hlowM : ∀ᶠ n in atTop, ∀ a j, R.ρ n j ≤ Atr n → R.M n a j ≤ Cs * Ce * (Δ n a * mₑ n a j) := by
    filter_upwards [he] with n hn a j hj
    rw [hM]
    calc Cs * (Δ n a * mₑ n a j) * e n a j ≤ Cs * (Δ n a * mₑ n a j) * Ce :=
          mul_le_mul_of_nonneg_left (hn a j hj) (mul_nonneg hCs (hΔm n a j))
      _ = Cs * Ce * (Δ n a * mₑ n a j) := by ring
  have hlowSum : ∀ (p : ℕ), ∀ᶠ n in atTop, ∀ a,
      ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ Atr n), R.M n a j ^ p * R.μ n j ≤
        (Cs * Ce) ^ p * ∑ j, (Δ n a * mₑ n a j) ^ p * R.μ n j := fun p => by
    filter_upwards [hlowM, hμ] with n hn hμn a
    calc ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ Atr n), R.M n a j ^ p * R.μ n j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ Atr n), (Cs * Ce) ^ p * ((Δ n a * mₑ n a j) ^ p * R.μ n j) :=
          Finset.sum_le_sum fun j hj => by
            rw [← mul_assoc, ← mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hM0 n a j) (hn a j (Finset.mem_filter.1 hj).2) p)
              (hμn j)
      _ ≤ ∑ j, (Cs * Ce) ^ p * ((Δ n a * mₑ n a j) ^ p * R.μ n j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (hΔm n a j) p) (hμn j))
      _ = (Cs * Ce) ^ p * ∑ j, (Δ n a * mₑ n a j) ^ p * R.μ n j := by rw [Finset.mul_sum]
  obtain ⟨C, hC⟩ := hL2
  obtain ⟨Ct, hCt⟩ := ht2
  refine ⟨hM0, ⟨(Cs * Ce) ^ 2 * C + Ct, ?_⟩, fun a => ?_, fun a A ε hε => ?_⟩
  · filter_upwards [hlowSum 2, hC, hCt] with n hl hn ht a
    rw [hsplit n]
    have := mul_le_mul_of_nonneg_left (hn a) (sq_nonneg (Cs * Ce))
    linarith [hl a, ht a]
  · have hg : Tendsto (fun n => (Cs * Ce) ^ 4 * ∑ j, (Δ n a * mₑ n a j) ^ 4 * R.μ n j +
        ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0) := by
      simpa using ((hL4 a).const_mul ((Cs * Ce) ^ 4)).add (ht4 a)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [hμ] with n hμn
      exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (hM0 n a j) 4) (hμn j)
    · filter_upwards [hlowSum 4] with n hl
      rw [hsplit n]; linarith [hl a]
  · set ε' := ε / (Cs * Ce + 1)
    have hε' : 0 < ε' := by positivity
    filter_upwards [hlowM, hsup a ε' hε', hA.eventually_ge_atTop A] with n hl hs hAn j hj
    have hj' : R.ρ n j ≤ Atr n := hj.trans hAn
    calc R.M n a j ≤ Cs * Ce * (Δ n a * mₑ n a j) := hl a j hj'
      _ ≤ Cs * Ce * ε' := mul_le_mul_of_nonneg_left (hs j hj') (mul_nonneg hCs hCe)
      _ ≤ (Cs * Ce + 1) * ε' := mul_le_mul_of_nonneg_right (by linarith) hε'.le
      _ = ε := by simp only [ε']; field_simp

/-- **(E) of `thm:lk-verify`, truncated case** (class 1). With `e_n ≥ 1`, the bounds
`|∂_{u_a}r| ≤ C_bΔ_aa m_a e_n`, `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b e_n` give (E) with `M_a = C_*Δ_aa m_a e_n`,
`C_* ≥ max{C_b,1}`. -/
theorem hE_trunc {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {Δ : ℕ → Fin q → ℝ}
    {mₑ e : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j) * e n a j) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (he1 : ∀ n a j, 1 ≤ e n a j)
    (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      HasFDerivAt (fun v => R.r n v η j) (R.Dr n u η j) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η j (Pi.single a 1)) (R.D2r n a u η j) u) ∧
      (∀ a, |R.Dr n u η j (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a j) * e n a j) ∧
      (∀ a b, |R.D2r n a u η j (Pi.single b 1)| ≤
        Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) * min (e n a j) (e n b j))) :
    R.HE 𝒰 H := by
  have hΔme : ∀ n a j, 0 ≤ Δ n a * (mₑ n a j * e n a j) := fun n a j => by
    rw [← mul_assoc]; exact mul_nonneg (hΔm n a j) (zero_le_one.trans (he1 n a j))
  refine R.hE_of_bounds (mₑ := fun n a j => mₑ n a j * e n a j) hCs (fun n a j => by rw [hM]; ring) hΔme ?_
  filter_upwards [h] with n hn u hu η hη j
  obtain ⟨h1, h2, h3, h4⟩ := hn u hu η hη j
  refine ⟨h1, h2, fun a => (h3 a).trans (le_of_eq (by ring)), fun a b => (h4 a b).trans ?_⟩
  have ha := he1 n a j
  have hb := he1 n b j
  have hp := mul_nonneg (hΔm n a j) (hΔm n b j)
  have hmin : min (e n a j) (e n b j) ≤ e n a j * e n b j :=
    (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) hb)
  calc Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) * min (e n a j) (e n b j)
      ≤ Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) * (e n a j * e n b j) :=
        mul_le_mul_of_nonneg_left hmin (mul_nonneg hCb hp)
    _ = Cb * ((Δ n a * (mₑ n a j * e n a j)) * (Δ n b * (mₑ n b j * e n b j))) := by ring

/-- **`thm:lk-verify`, truncated case, finite form** (class 1 given the finite tails). Hypotheses: (P) balls in `𝒰ₙ`;
(V1) as in `lk_verify_bounded`; (V2) truncated case: `e_n ≥ 1`, `e_n ≤ C_e` on `{ρ ≤ Atr}` (`Atr → ∞`, the paper's
`n^{C₂}`), `1 + r ∈ [c,C]` on `{ρ ≤ Atr}` (`0 < c`), `C²` in `u` with `|∂_{u_a}r| ≤ C_bΔ_aa m_a e_n`,
`|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b e_n`; (V3) truncated: `Δ_aa²∫m_a²dμ ≤ C`, `Δ_aa⁴∫m_a⁴dμ → 0`,
`Δ_aa sup_{ρ≤Atr} m_a → 0`; and the tails over `{ρ > Atr}` of `1`, `|1+r|`, `r²`, `(∂_{u_a}r)²`, `M_a²`, `M_a⁴`
against `μ` small (finite form of `lem:tr-sigma`(b)). With `M_a = C_*Δ_aa m_a e_n`, `C_* ≥ max{C_b,1}`: (F1)
(spectrum in `[c/2, 2C]`, `σ(R) ≤ max{C-1,1-c}+1`), (F2) on `H`, (F3), (F4) (envelope part), (F5) and (E). -/
theorem lk_verify_truncated {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hF3 : R.HF3) (lam : ∀ n, Fin (R.K n) → ℝ) {C₀ Cv : ℝ} (hC₀ : 0 ≤ C₀) (d : ℕ)
    (hV1 : ∀ᶠ n in atTop, (∀ j, 0 ≤ lam n j) ∧ (∀ j, 0 ≤ R.μ n j) ∧ (∀ j, R.μ n j ≤ C₀ * lam n j) ∧
      ∀ A : ℝ, 1 ≤ A → ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), lam n j ≤ Cv * A ^ d)
    {Atr : ℕ → ℝ} (hA : Tendsto Atr atTop atTop) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, R.ρ n j ≤ Atr n →
      c ≤ 1 + R.r n u η j ∧ 1 + R.r n u η j ≤ C)
    {Δ : ℕ → Fin q → ℝ} {mₑ e : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb Cs Ce : ℝ} (hCb : 0 ≤ Cb)
    (hCs : max Cb 1 ≤ Cs) (hCe : 0 ≤ Ce)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j) * e n a j) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (he1 : ∀ n a j, 1 ≤ e n a j) (he : ∀ᶠ n in atTop, ∀ a j, R.ρ n j ≤ Atr n → e n a j ≤ Ce)
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      HasFDerivAt (fun v => R.r n v η j) (R.Dr n u η j) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η j (Pi.single a 1)) (R.D2r n a u η j) u) ∧
      (∀ a, |R.Dr n u η j (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a j) * e n a j) ∧
      (∀ a b, |R.D2r n a u η j (Pi.single b 1)| ≤
        Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) * min (e n a j) (e n b j)))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∑ j, (Δ n a * mₑ n a j) ^ 4 * R.μ n j) atTop (𝓝 0))
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, R.ρ n j ≤ Atr n → Δ n a * mₑ n a j ≤ ε)
    (ht0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.μ n j ≤ ε)
    (ht1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), |1 + R.r n u η j| * R.μ n j ≤ ε)
    (ht2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.r n u η j ^ 2 * R.μ n j ≤ ε)
    (htd : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.dr n a u η j ^ 2 * R.μ n j ≤ ε)
    (htM2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 2 * R.μ n j ≤ C')
    (htM4 : ∀ a, Tendsto (fun n =>
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0)) :
    (R.SpecOn 𝒰 H (c / 2) (2 * C) ∧
      ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, sig (R.Φ n) (R.r n u η) ≤ max (C - 1) (1 - c) + 1) ∧
    R.HF2 H ∧ R.HF3 ∧ R.HF4 ∧ R.HF5 lam (C₀ * max Cv 1) d ∧ R.HE 𝒰 H := by
  have he0 : ∀ n a j, 0 ≤ e n a j := fun n a j => zero_le_one.trans (he1 n a j)
  have hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a j, R.ρ n j ≤ Atr n →
      |R.dr n a u η j| ≤ Cb * (Δ n a * mₑ n a j) * e n a j ∧ e n a j ≤ Ce := by
    filter_upwards [hV2, he] with n hn hen u hu η hη a j hj
    exact ⟨(hn u hu η hη j).2.2.1 a, hen a j hj⟩
  have hCs0 : 0 ≤ Cs := zero_le_one.trans ((le_max_right _ _).trans hCs)
  exact ⟨R.specOn_trunc hF3 hc hcC hrange ht0 ht1 ht2, R.hF2_trunc hF3 hball hCb hCe he0 hd hsup htd, hF3,
    R.hF4_trunc hA hCs0 hCe hM hΔm he0 he (hV1.mono fun n hn => hn.2.1) hL2 hL4 hsup htM2 htM4,
    R.hF5_of_density lam hC₀ d hV1, R.hE_trunc hCb hCs hM hΔm he1 hV2⟩

end FinRep

end MLEJets.Bridge
