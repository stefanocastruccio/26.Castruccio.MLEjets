import AsymptoticStats.ProbLimits

/-!
# Maximizers of approximately quadratic random criteria

The argmax step in the proof of asymptotic normality of (near-)maximizers under local asymptotic normality
(van der Vaart 1998, Thm 5.23 and §7.4; Le Cam and Yang 2000, §6.4): if a random criterion `Gₙ(u)` is, uniformly on
compact balls, `o_P(1)`-close to the quadratic `Qₙ(u) = uᵀZₙ - ½uᵀΓₙu` with `Zₙ = O_P(1)` and `Γₙ` uniformly coercive,
then every `O_P(1)` near-maximizer `ûₙ` of `Gₙ` satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)`.

## Conventions

* The local parameter is `u : Fin q → ℝ` with Mathlib's **sup norm** `‖u‖ = maxᵢ |uᵢ|` (as in the MLE-jets skeleton,
  `MLEJets.Skeleton.Tools`); quadratic forms are written with `⬝ᵥ` and `*ᵥ`.
* Coercivity is in the Euclidean form of the skeleton's `EigBdd`: `c (x ⬝ᵥ x) ≤ x ⬝ᵥ Γₙ *ᵥ x` for all `n`, `x`, `c > 0`.
  **No upper bound on `Γₙ` is needed** (the brief's `‖Γₙ‖ ≤ C` is dropped).
* `(Γ n)⁻¹` is Mathlib's `Matrix.inv` (`nonsing_inv`); coercivity makes `Γₙ` invertible.
* Probabilities are measures of arbitrary sets (outer probabilities); no measurability is assumed anywhere, and no
  `iSup` is used: the uniform approximation is stated with an existential (`UnifQuadApprox`).

## Main results

Deterministic algebra:
* `sq_norm_le_dotProduct_self`: `‖x‖² ≤ x ⬝ᵥ x` (sup norm);
* `dotProduct_le_card_mul_norm_mul_norm`: `x ⬝ᵥ y ≤ q ‖x‖ ‖y‖`;
* `isUnit_det_of_coercive`, `mulVec_inv_mulVec_of_coercive`: coercive matrices are invertible;
* `norm_inv_mulVec_le_of_coercive`: `‖Γ⁻¹ z‖ ≤ (q / c) ‖z‖` (sup norms, with the dimension factor `q`);
* `quadCrit_sub_eq`: `Q(Γ⁻¹Z) - Q(u) = ½ (u - Γ⁻¹Z)ᵀ Γ (u - Γ⁻¹Z)` (symmetric invertible `Γ`);
* `quadCrit_gap`: `(c/2) ‖u - Γ⁻¹Z‖² ≤ Q(Γ⁻¹Z) - Q(u)`.

Probability:
* `UnifQuadApprox`: hypothesis (A), `sup_{‖u‖≤T} |Gₙ(u) - Qₙ(u)| = o_P(1)` for every `T`;
* `bddP_norm_inv_mulVec`: `Γₙ⁻¹Zₙ = O_P(1)` when `Zₙ = O_P(1)`;
* `argmax_quadratic`: **main theorem**, `ûₙ - Γₙ⁻¹Zₙ = o_P(1)` for `O_P(1)` near-maximizers;
* `nearMax_of_isMaxOn`: an exact maximizer over sets `Uₙ` that eventually contain every ball is a near-maximizer
  (with `r = 0`);
* `argmax_quadratic_of_isMaxOn`: the main theorem for exact maximizers over such `Uₙ`.
-/

open MeasureTheory Filter Matrix
open scoped Topology ENNReal

namespace AsymptoticStats

/-! ### Deterministic algebra -/

section Algebra

variable {q : ℕ}

/-- The quadratic criterion `Q(u) = uᵀz - ½ uᵀΓu`. -/
noncomputable def quadCrit (Γ : Matrix (Fin q) (Fin q) ℝ) (z u : Fin q → ℝ) : ℝ :=
  u ⬝ᵥ z - (1 / 2) * (u ⬝ᵥ Γ *ᵥ u)

/-- The square of the sup norm is at most the squared Euclidean norm: `‖x‖² ≤ x ⬝ᵥ x`. -/
lemma sq_norm_le_dotProduct_self (x : Fin q → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = x ⬝ᵥ x := Real.sq_sqrt hnn

/-- `x ⬝ᵥ y ≤ q ‖x‖ ‖y‖` for the sup norm on `Fin q → ℝ`. -/
lemma dotProduct_le_card_mul_norm_mul_norm (x y : Fin q → ℝ) : x ⬝ᵥ y ≤ q * ‖x‖ * ‖y‖ := by
  calc x ⬝ᵥ y = ∑ i, x i * y i := rfl
    _ ≤ ∑ _i : Fin q, ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    _ = q * ‖x‖ * ‖y‖ := by simp [mul_assoc]

/-- A coercive matrix (`c (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ x`, `c > 0`) has invertible determinant. -/
lemma isUnit_det_of_coercive {Γ : Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) : IsUnit Γ.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hΓv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := hcoer v
  rw [hΓv, dotProduct_zero] at h1
  have h2 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h3 : v ⬝ᵥ v = 0 := le_antisymm (by nlinarith) h2
  exact hv (dotProduct_self_eq_zero.1 h3)

/-- For a coercive matrix, `Γ (Γ⁻¹ z) = z`. -/
lemma mulVec_inv_mulVec_of_coercive {Γ : Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (z : Fin q → ℝ) : Γ *ᵥ (Γ⁻¹ *ᵥ z) = z := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_coercive hc hcoer), one_mulVec]

/-- For a coercive matrix, `‖Γ⁻¹ z‖ ≤ (q / c) ‖z‖` (sup norms; the factor `q` comes from comparing the sup norm with
the Euclidean inner product). -/
lemma norm_inv_mulVec_le_of_coercive {Γ : Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (z : Fin q → ℝ) : ‖Γ⁻¹ *ᵥ z‖ ≤ q / c * ‖z‖ := by
  set v := Γ⁻¹ *ᵥ z
  have h1 := hcoer v
  rw [mulVec_inv_mulVec_of_coercive hc hcoer] at h1
  have h2 := dotProduct_le_card_mul_norm_mul_norm v z
  have h3 := sq_norm_le_dotProduct_self v
  have h4 : c * ‖v‖ ^ 2 ≤ q * ‖v‖ * ‖z‖ := by nlinarith
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have : ‖v‖ * (c * ‖v‖) ≤ ‖v‖ * (q * ‖z‖) := by nlinarith
    nlinarith [le_of_mul_le_mul_left this hpos]

/-- Symmetry of the bilinear form of a symmetric matrix: `x ⬝ᵥ Γ y = y ⬝ᵥ Γ x`. -/
lemma dotProduct_mulVec_comm_of_isSymm {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.IsSymm) (x y : Fin q → ℝ) :
    x ⬝ᵥ Γ *ᵥ y = y ⬝ᵥ Γ *ᵥ x := by
  rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hΓ.eq]

/-- **Quadratic identity**: for symmetric `Γ` and `ũ` with `Γ ũ = z`,
`Q(ũ) - Q(u) = ½ (u - ũ)ᵀ Γ (u - ũ)`. -/
lemma quadCrit_sub_eq {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.IsSymm) {z ũ : Fin q → ℝ} (hũ : Γ *ᵥ ũ = z)
    (u : Fin q → ℝ) :
    quadCrit Γ z ũ - quadCrit Γ z u = (1 / 2) * ((u - ũ) ⬝ᵥ Γ *ᵥ (u - ũ)) := by
  subst hũ
  have hs := dotProduct_mulVec_comm_of_isSymm hΓ ũ u
  simp only [quadCrit, mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

/-- **Quadratic gap**: for symmetric coercive `Γ`, `(c/2) ‖u - Γ⁻¹z‖² ≤ Q(Γ⁻¹z) - Q(u)` (sup norm). -/
lemma quadCrit_gap {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.IsSymm) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (z u : Fin q → ℝ) :
    c / 2 * ‖u - Γ⁻¹ *ᵥ z‖ ^ 2 ≤ quadCrit Γ z (Γ⁻¹ *ᵥ z) - quadCrit Γ z u := by
  rw [quadCrit_sub_eq hΓ (mulVec_inv_mulVec_of_coercive hc hcoer z)]
  have h1 := hcoer (u - Γ⁻¹ *ᵥ z)
  have h2 := sq_norm_le_dotProduct_self (u - Γ⁻¹ *ᵥ z)
  nlinarith

end Algebra

/-! ### Probability -/

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}

/-- Hypothesis (A): **uniform quadratic approximation on balls**, `sup_{‖u‖≤T} |Gₙ(u) - Qₙ(u)| = o_P(1)` for every `T`,
with `Qₙ(u) = uᵀZₙ - ½uᵀΓₙu`; stated without a supremum as
`Pₙ(∃ u, ‖u‖ ≤ T ∧ ε ≤ |Gₙ(u) - Qₙ(u)|) → 0` for all `T` and `ε > 0` (outer probability). -/
def UnifQuadApprox (P : ∀ n, Measure (Ω n)) (G : ∀ n, (Fin q → ℝ) → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ε ≤ |G n u ω - quadCrit (Γ n) (Z n ω) u|}) atTop (𝓝 0)

/-- If `Zₙ = O_P(1)` and the `Γₙ` are uniformly coercive, then `Γₙ⁻¹Zₙ = O_P(1)`. -/
theorem bddP_norm_inv_mulVec {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ n x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x) (hZ : BddP P (fun n ω => ‖Z n ω‖)) :
    BddP P (fun n ω => ‖(Γ n)⁻¹ *ᵥ Z n ω‖) := by
  have h := (BddP.const (P := P) (c := fun _ => (q : ℝ) / c) (q / c) fun _ => le_of_eq
    (abs_of_nonneg (by positivity))).mul hZ
  refine h.of_abs_le fun n ω => ?_
  rw [abs_norm, abs_of_nonneg (by positivity)]
  exact norm_inv_mulVec_le_of_coercive hc (hcoer n) _

/-- **Argmax theorem for approximately quadratic criteria** (van der Vaart 1998, Thm 5.23, argmax step).
Let `Γₙ` be symmetric with `c (x ⬝ᵥ x) ≤ x ⬝ᵥ Γₙ x` (`c > 0`), let `Gₙ` satisfy the uniform quadratic approximation (A)
with `Zₙ = O_P(1)` (B), and let `ûₙ = O_P(1)` be a near-maximizer (C): outside sets of probability `→ 0`,
`Gₙ(ûₙ) ≥ Gₙ(Γₙ⁻¹Zₙ) - rₙ` with `rₙ = o_P(1)`. Then `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` (sup norm). -/
theorem argmax_quadratic {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c) (hsymm : ∀ n, (Γ n).IsSymm)
    (hcoer : ∀ n x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hA : UnifQuadApprox P G Z Γ) (hZ : BddP P (fun n ω => ‖Z n ω‖))
    {û : ∀ n, Ω n → (Fin q → ℝ)} (hû : BddP P (fun n ω => ‖û n ω‖))
    {r : ∀ n, Ω n → ℝ} (hr : ConvP P r)
    (hnear : Tendsto (fun n => P n {ω | G n (û n ω) ω < G n ((Γ n)⁻¹ *ᵥ Z n ω) ω - r n ω}) atTop (𝓝 0)) :
    ConvP P (fun n ω => ‖û n ω - (Γ n)⁻¹ *ᵥ Z n ω‖) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ5 : 0 < δ / 5 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨T₁, hT₁⟩ := hû _ hδ5
  obtain ⟨T₂, hT₂⟩ := bddP_norm_inv_mulVec hc hcoer hZ _ hδ5
  set T := max T₁ T₂
  set η := c * ε ^ 2 / 6 with hη
  have hηpos : 0 < η := by positivity
  filter_upwards [hT₁, hT₂, ENNReal.tendsto_nhds_zero.1 hnear _ hδ5,
    ENNReal.tendsto_nhds_zero.1 (hA T η hηpos) _ hδ5, ENNReal.tendsto_nhds_zero.1 (hr η hηpos) _ hδ5]
    with n h1 h2 h3 h4 h5
  calc P n {ω | ε ≤ |‖û n ω - (Γ n)⁻¹ *ᵥ Z n ω‖|}
      ≤ P n ({ω | T₁ < |‖û n ω‖|} ∪ {ω | T₂ < |‖(Γ n)⁻¹ *ᵥ Z n ω‖|} ∪
          {ω | G n (û n ω) ω < G n ((Γ n)⁻¹ *ᵥ Z n ω) ω - r n ω} ∪
          {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ η ≤ |G n u ω - quadCrit (Γ n) (Z n ω) u|} ∪
          {ω | η ≤ |r n ω|}) := by
        refine measure_mono fun ω hω => ?_
        change ε ≤ |‖û n ω - (Γ n)⁻¹ *ᵥ Z n ω‖| at hω
        rw [abs_norm] at hω
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_exists, not_and,
          abs_norm] at hcon
        obtain ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩ := hcon
        set ũ := (Γ n)⁻¹ *ᵥ Z n ω
        have e1 := hb4 (û n ω) (hb1.trans (le_max_left _ _))
        have e2 := hb4 ũ (hb2.trans (le_max_right _ _))
        have gap : c / 2 * ‖û n ω - ũ‖ ^ 2 ≤ quadCrit (Γ n) (Z n ω) ũ - quadCrit (Γ n) (Z n ω) (û n ω) :=
          quadCrit_gap (hsymm n) hc (hcoer n) (Z n ω) (û n ω)
        have hsq : c / 2 * ε ^ 2 ≤ c / 2 * ‖û n ω - ũ‖ ^ 2 := by gcongr
        have a1 := (abs_lt.1 e1).2
        have a2 := (abs_lt.1 e2).1
        have a5 := (abs_lt.1 hb5).2
        nlinarith
    _ ≤ P n {ω | T₁ < |‖û n ω‖|} + P n {ω | T₂ < |‖(Γ n)⁻¹ *ᵥ Z n ω‖|} +
          P n {ω | G n (û n ω) ω < G n ((Γ n)⁻¹ *ᵥ Z n ω) ω - r n ω} +
          P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ η ≤ |G n u ω - quadCrit (Γ n) (Z n ω) u|} +
          P n {ω | η ≤ |r n ω|} := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ δ / 5 + δ / 5 + δ / 5 + δ / 5 + δ / 5 := by gcongr
    _ = δ := by
        rw [show δ / 5 + δ / 5 + δ / 5 + δ / 5 + δ / 5 = 5 * (δ / 5) by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- **Exact maximizers are near-maximizers.** If, with probability `→ 1`, `ûₙ` maximizes `Gₙ` over `Uₙ`, and every ball
`{‖u‖ ≤ T}` is eventually contained in `Uₙ`, then (for coercive `Γₙ` and `Zₙ = O_P(1)`)
`Pₙ(Gₙ(ûₙ) < Gₙ(Γₙ⁻¹Zₙ) - 0) → 0`, i.e. (C) holds with `r = 0`. -/
theorem nearMax_of_isMaxOn {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c) (hcoer : ∀ n x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hZ : BddP P (fun n ω => ‖Z n ω‖)) {U : ℕ → Set (Fin q → ℝ)}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, {u | ‖u‖ ≤ T} ⊆ U n) {û : ∀ n, Ω n → (Fin q → ℝ)}
    (hmax : Tendsto (fun n => P n {ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (û n ω) ω}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | G n (û n ω) ω < G n ((Γ n)⁻¹ *ᵥ Z n ω) ω - 0}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨T, hT⟩ := bddP_norm_inv_mulVec hc hcoer hZ _ (ENNReal.half_pos hδ.ne')
  filter_upwards [hT, hU T, ENNReal.tendsto_nhds_zero.1 hmax _ (ENNReal.half_pos hδ.ne')] with n h1 h2 h3
  calc P n {ω | G n (û n ω) ω < G n ((Γ n)⁻¹ *ᵥ Z n ω) ω - 0}
      ≤ P n ({ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (û n ω) ω} ∪ {ω | T < |‖(Γ n)⁻¹ *ᵥ Z n ω‖|}) := by
        refine measure_mono fun ω hω => ?_
        change G n (û n ω) ω < G n ((Γ n)⁻¹ *ᵥ Z n ω) ω - 0 at hω
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, abs_norm] at hcon
        have := hcon.1 _ (h2 hcon.2)
        linarith
    _ ≤ P n {ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (û n ω) ω} + P n {ω | T < |‖(Γ n)⁻¹ *ᵥ Z n ω‖|} :=
        measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h3 h1
    _ = δ := ENNReal.add_halves δ

/-- **Argmax theorem for exact maximizers over sets containing balls**: under (A), (B), symmetry and uniform coercivity
of `Γₙ`, if `ûₙ = O_P(1)` maximizes `Gₙ` over `Uₙ` with probability `→ 1` and every ball `{‖u‖ ≤ T}` is eventually
contained in `Uₙ`, then `ûₙ = Γₙ⁻¹Zₙ + o_P(1)`. (Membership `ûₙ ∈ Uₙ` is not needed.) -/
theorem argmax_quadratic_of_isMaxOn {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c) (hsymm : ∀ n, (Γ n).IsSymm)
    (hcoer : ∀ n x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hA : UnifQuadApprox P G Z Γ) (hZ : BddP P (fun n ω => ‖Z n ω‖))
    {U : ℕ → Set (Fin q → ℝ)} (hU : ∀ T : ℝ, ∀ᶠ n in atTop, {u | ‖u‖ ≤ T} ⊆ U n)
    {û : ∀ n, Ω n → (Fin q → ℝ)} (hû : BddP P (fun n ω => ‖û n ω‖))
    (hmax : Tendsto (fun n => P n {ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (û n ω) ω}) atTop (𝓝 0)) :
    ConvP P (fun n ω => ‖û n ω - (Γ n)⁻¹ *ᵥ Z n ω‖) :=
  argmax_quadratic hc hsymm hcoer hA hZ hû ConvP.zero (nearMax_of_isMaxOn hc hcoer hZ hU hmax)

end AsymptoticStats
