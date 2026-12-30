import Mathlib

/-!
# Concentration: multiplicative Chernoff bounds and the smallest eigenvalue of random Gram sums

Reusable, dimension-explicit concentration inequalities.

## Scalar Chernoff bounds (sums of independent `[0,1]` variables)
* `mgf_le_exp_of_mem_Icc`: `E e^{tX} ≤ exp((eᵗ - 1) E X)` for `X ∈ [0,1]`;
* `chernoff_upper`: `∑ E Xᵢ ≤ μ ⇒ P(∑ Xᵢ ≥ 2μ) ≤ e^{-μ/3}`;
* `chernoff_lower`: `0 ≤ μ ≤ ∑ E Xᵢ ⇒ P(∑ Xᵢ ≤ μ/2) ≤ e^{-μ/8}`;
* `chernoff_upper_bdd`, `chernoff_lower_bdd`: the same for variables in `[0,B]` (exponents `μ/(3B)`, `μ/(8B)`).

## Nets of balls and spheres (volume argument)
* `card_le_of_isSeparated_closedBall`: an `ε`-separated finite subset of a closed ball of radius `R` in a real normed space
  of dimension `k` has at most `(1 + 2R/ε)^k` points;
* `exists_finite_net`: every subset of such a ball has a finite `ε`-net inside it with at most `(1 + 2R/ε)^k` points;
* `exists_finite_net_sphere`: the unit sphere has an `ε`-net of at most `(3/ε)^k` unit vectors (`0 < ε ≤ 1`).

## Smallest eigenvalue of a sum of independent rank-one PSD matrices (no matrix Chernoff)
* `quadForm_lower_whp`: for independent random vectors `φᵢ` in a `k`-dimensional inner-product space with `‖φᵢ‖² ≤ B`,
  `∑ E⟨φᵢ,v⟩² ≥ μ` for all unit `v` (i.e. `E H ⪰ μ I` for `H = ∑ φᵢφᵢᵀ`) and `∑ E‖φᵢ‖² ≤ τ` (`E tr H ≤ τ`),
  `P(∃ v, ‖v‖ = 1, ∑⟨φᵢ,v⟩² ≤ μ/4) ≤ ((48τ/μ)^k + 1) e^{-μ/(8B)}`,
  i.e. `λ_min(H) > μ/4` outside an event of that probability. Proof: scalar Chernoff for every `wᵀHw`, `w` in a
  `μ/(16τ)`-net of the sphere, scalar Chernoff for `tr H < 2τ`, and `vᵀHv ≥ wᵀHw - 2‖v-w‖ tr H`.

All probabilities are of arbitrary (not necessarily measurable) events, as `P.real` of the set.
-/

open MeasureTheory ProbabilityTheory Real Set Metric Module
open scoped InnerProductSpace

namespace AsymptoticStats

section Chernoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Convexity bound `e^{tx} ≤ 1 + x (eᵗ - 1)` on `[0,1]`. -/
lemma exp_mul_le_one_add {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exp (t * x) ≤ 1 + x * (exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0) hx.1 (by linarith [hx.2] : 0 ≤ 1 - x)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  calc exp (t * x) = exp (x * t) := by rw [mul_comm]
    _ ≤ x * exp t + (1 - x) := h
    _ = 1 + x * (exp t - 1) := by ring

/-- Moment generating function of a `[0,1]`-valued variable: `E e^{tX} ≤ exp((eᵗ - 1) E X)`. -/
lemma mgf_le_exp_of_mem_Icc {X : Ω → ℝ} (hX : Measurable X) (h01 : ∀ ω, X ω ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X P t ≤ exp ((exp t - 1) * P[X]) := by
  have hXi : Integrable X P := by
    refine Integrable.of_bound hX.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]; exact (h01 ω).2
  have hint : Integrable (fun ω => 1 + X ω * (exp t - 1)) P :=
    (integrable_const 1).add (hXi.mul_const _)
  calc mgf X P t = P[fun ω => exp (t * X ω)] := rfl
    _ ≤ P[fun ω => 1 + X ω * (exp t - 1)] := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (exp_pos _).le) hint
          (Filter.Eventually.of_forall fun ω => exp_mul_le_one_add (h01 ω))
    _ = 1 + (exp t - 1) * P[X] := by
        rw [integral_add (integrable_const 1) (hXi.mul_const _), integral_mul_const]; simp; ring
    _ ≤ exp ((exp t - 1) * P[X]) := by linarith [add_one_le_exp ((exp t - 1) * P[X])]

/-- Integrability of `e^{tX}` for a bounded measurable `X`. -/
lemma integrable_exp_mul_of_bdd {X : Ω → ℝ} (hX : Measurable X) {M : ℝ} (hM : ∀ ω, |X ω| ≤ M) (t : ℝ) :
    Integrable (fun ω => exp (t * X ω)) P := by
  refine Integrable.of_bound (by fun_prop) (exp (|t| * M)) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  calc t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul _ _
    _ ≤ |t| * M := by gcongr; exact hM ω

/-- MGF of a sum of independent `[0,1]` variables: `E e^{t∑Xᵢ} ≤ exp((eᵗ-1) ∑ E Xᵢ)`. -/
lemma mgf_sum_le {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t ≤ exp ((exp t - 1) * ∑ i ∈ s, P[X i]) := by
  rw [hind.mgf_sum hm, Finset.mul_sum, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ => mgf_le_exp_of_mem_Icc (hm i) (h01 i) t)

/-- **Multiplicative Chernoff bound, upper tail.** For independent `[0,1]`-valued `Xᵢ` with `∑ E Xᵢ ≤ μ`,
`P(∑ Xᵢ ≥ 2μ) ≤ e^{-μ/3}`. -/
theorem chernoff_upper {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : ∑ i ∈ s, P[X i] ≤ μ) :
    P.real {ω | 2 * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (-μ / 3) := by
  have h0 : 0 ≤ ∑ i ∈ s, P[X i] :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => (h01 i ω).1
  have hμ0 : 0 ≤ μ := h0.trans hμ
  have hmS : Measurable (∑ i ∈ s, X i) := by fun_prop
  have hbd : ∀ ω, |(∑ i ∈ s, X i) ω| ≤ s.card := by
    intro ω
    rw [Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg fun i _ => (h01 i ω).1)]
    calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h01 i ω).2
      _ = s.card := by simp
  have hl2 := Real.log_two_gt_d9
  have key := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, X i) (2 * μ) (log_nonneg one_le_two)
    (integrable_exp_mul_of_bdd hmS hbd _)
  have hset : {ω | 2 * μ ≤ ∑ i ∈ s, X i ω} = {ω | 2 * μ ≤ (∑ i ∈ s, X i) ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  refine key.trans ?_
  have hm2 := mgf_sum_le s hind hm h01 (log 2)
  rw [exp_log two_pos] at hm2
  calc exp (-log 2 * (2 * μ)) * mgf (∑ i ∈ s, X i) P (log 2)
      ≤ exp (-log 2 * (2 * μ)) * exp ((2 - 1) * ∑ i ∈ s, P[X i]) := by gcongr
    _ = exp (-log 2 * (2 * μ) + (2 - 1) * ∑ i ∈ s, P[X i]) := (exp_add _ _).symm
    _ ≤ exp (-μ / 3) := by rw [exp_le_exp]; nlinarith

/-- **Multiplicative Chernoff bound, lower tail.** For independent `[0,1]`-valued `Xᵢ` with `0 ≤ μ ≤ ∑ E Xᵢ`,
`P(∑ Xᵢ ≤ μ/2) ≤ e^{-μ/8}`. -/
theorem chernoff_lower {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Icc (0 : ℝ) 1) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ ∑ i ∈ s, P[X i]) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ μ / 2} ≤ exp (-μ / 8) := by
  have hmS : Measurable (∑ i ∈ s, X i) := by fun_prop
  have hbd : ∀ ω, |(∑ i ∈ s, X i) ω| ≤ s.card := by
    intro ω
    rw [Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg fun i _ => (h01 i ω).1)]
    calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h01 i ω).2
      _ = s.card := by simp
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have key := measure_le_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, X i) (μ / 2)
    (neg_nonpos.2 (log_nonneg one_le_two)) (integrable_exp_mul_of_bdd hmS hbd _)
  have hset : {ω | ∑ i ∈ s, X i ω ≤ μ / 2} = {ω | (∑ i ∈ s, X i) ω ≤ μ / 2} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  refine key.trans ?_
  have hm2 := mgf_sum_le s hind hm h01 (-log 2)
  rw [exp_neg, exp_log two_pos] at hm2
  calc exp (- -log 2 * (μ / 2)) * mgf (∑ i ∈ s, X i) P (-log 2)
      ≤ exp (- -log 2 * (μ / 2)) * exp ((2⁻¹ - 1) * ∑ i ∈ s, P[X i]) := by gcongr
    _ = exp (- -log 2 * (μ / 2) + (2⁻¹ - 1) * ∑ i ∈ s, P[X i]) := (exp_add _ _).symm
    _ ≤ exp (-μ / 8) := by rw [exp_le_exp]; nlinarith

/-- Chernoff upper tail for variables in `[0,B]`: `∑ E Xᵢ ≤ μ ⇒ P(∑ Xᵢ ≥ 2μ) ≤ e^{-μ/(3B)}`. -/
theorem chernoff_upper_bdd {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) {B : ℝ} (hB : 0 < B) (h0B : ∀ i ω, X i ω ∈ Icc (0 : ℝ) B) {μ : ℝ}
    (hμ : ∑ i ∈ s, P[X i] ≤ μ) :
    P.real {ω | 2 * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (-(μ / B) / 3) := by
  have h := chernoff_upper (P := P) s (X := fun i ω => X i ω / B)
    (hind.comp (fun _ x => x / B) fun _ => by fun_prop) (fun i => (hm i).div_const B)
    (fun i ω => ⟨div_nonneg (h0B i ω).1 hB.le, (div_le_one hB).2 (h0B i ω).2⟩) (μ := μ / B)
    (by simp_rw [integral_div, ← Finset.sum_div]; gcongr)
  convert h using 3
  ext ω
  simp only [← Finset.sum_div]
  rw [le_div_iff₀ hB, mul_assoc, div_mul_cancel₀ _ hB.ne']

/-- Chernoff lower tail for variables in `[0,B]`: `0 ≤ μ ≤ ∑ E Xᵢ ⇒ P(∑ Xᵢ ≤ μ/2) ≤ e^{-μ/(8B)}`. -/
theorem chernoff_lower_bdd {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) {B : ℝ} (hB : 0 < B) (h0B : ∀ i ω, X i ω ∈ Icc (0 : ℝ) B) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ ∑ i ∈ s, P[X i]) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ μ / 2} ≤ exp (-(μ / B) / 8) := by
  have h := chernoff_lower (P := P) s (X := fun i ω => X i ω / B)
    (hind.comp (fun _ x => x / B) fun _ => by fun_prop) (fun i => (hm i).div_const B)
    (fun i ω => ⟨div_nonneg (h0B i ω).1 hB.le, (div_le_one hB).2 (h0B i ω).2⟩) (μ := μ / B)
    (div_nonneg hμ0 hB.le) (by simp_rw [integral_div, ← Finset.sum_div]; gcongr)
  convert h using 3
  ext ω
  simp only [← Finset.sum_div]
  rw [div_div, mul_comm B 2, ← div_div, div_le_div_iff_of_pos_right hB]

end Chernoff

section Net

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Volume (packing) bound.** An `ε`-separated finite subset of a closed ball of radius `R` in a real normed space of
dimension `k` has at most `(1 + 2R/ε)^k` points. -/
theorem card_le_of_isSeparated_closedBall {S : Finset E} {x₀ : E} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hS : ∀ x ∈ S, dist x x₀ ≤ R) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < dist x y) :
    (S.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h1 : S.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b
    have : finrank ℝ E = 0 := finrank_zero_of_subsingleton
    rw [this, pow_zero]; exact_mod_cast h1
  borelize E
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  set k := finrank ℝ E
  have hdisj : (S : Set E).PairwiseDisjoint fun x => ball x (ε / 2) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ S, ball x (ε / 2)) ⊆ ball x₀ (R + ε / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, mem_ball] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    linarith [dist_triangle z x x₀, hS x hx]
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)] at hmeas
  simp only [Measure.addHaar_ball μ _ (by positivity : (0:ℝ) ≤ ε / 2),
    Measure.addHaar_ball μ _ (by positivity : (0:ℝ) ≤ R + ε / 2), Finset.sum_const, nsmul_eq_mul] at hmeas
  have hV0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hV0 hVt, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
  have hpos : (0 : ℝ) < (ε / 2) ^ k := by positivity
  have : (1 + 2 * R / ε) ^ k = (R + ε / 2) ^ k / (ε / 2) ^ k := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [this, le_div_iff₀ hpos]
  exact hmeas

/-- **Finite nets.** Every subset `A` of a closed ball of radius `R` in a `k`-dimensional real normed space has, for
`ε > 0`, a finite `ε`-net `N ⊆ A` with at most `(1 + 2R/ε)^k` points. -/
theorem exists_finite_net {A : Set E} {x₀ : E} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hA : A ⊆ closedBall x₀ R) :
    ∃ N : Finset E, (N : Set E) ⊆ A ∧ (∀ x ∈ A, ∃ y ∈ N, dist x y ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := by
  classical
  set M : ℝ := (1 + 2 * R / ε) ^ finrank ℝ E
  let Q : ℕ → Prop := fun m => ∃ S : Finset E, (S : Set E) ⊆ A ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < dist x y) ∧ S.card = m
  have hQM : ∀ m, Q m → m ≤ ⌊M⌋₊ := by
    rintro m ⟨S, hSA, hsep, rfl⟩
    exact Nat.le_floor (card_le_of_isSeparated_closedBall hR hε
      (fun x hx => mem_closedBall.1 (hA (hSA hx))) hsep)
  have hQ0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨S, hSA, hsep, hcard⟩ := Nat.findGreatest_spec (P := Q) (n := ⌊M⌋₊) (Nat.zero_le _) hQ0
  refine ⟨S, hSA, fun x hx => ?_, ?_⟩
  · by_contra! hfar
    have hxS : x ∉ S := fun hxS => by linarith [hfar x hxS, dist_self x, hε]
    have hQ1 : Q (S.card + 1) := by
      refine ⟨insert x S, ?_, ?_, Finset.card_insert_of_notMem hxS⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hx hSA
      · intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hfar b hb
        · rw [dist_comm]; exact hfar a ha
        · exact hsep a ha b hb hab
    have h2 : S.card + 1 ≤ Nat.findGreatest Q ⌊M⌋₊ := Nat.le_findGreatest (hQM _ hQ1) hQ1

    omega
  · rw [hcard]
    exact (card_le_of_isSeparated_closedBall hR hε
      (fun x hx => mem_closedBall.1 (hA (hSA hx))) hsep).trans_eq' (by rw [hcard])

/-- **Nets of the unit sphere.** For `0 < ε ≤ 1` the unit sphere of a `k`-dimensional real normed space has an `ε`-net of
at most `(3/ε)^k` unit vectors. -/
theorem exists_finite_net_sphere {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset E, (∀ w ∈ N, ‖w‖ = 1) ∧ (∀ v : E, ‖v‖ = 1 → ∃ w ∈ N, ‖v - w‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (3 / ε) ^ finrank ℝ E := by
  obtain ⟨N, hNA, hcov, hcard⟩ := exists_finite_net (A := sphere (0 : E) 1) (x₀ := 0) zero_le_one hε
    sphere_subset_closedBall
  refine ⟨N, fun w hw => by simpa using hNA hw, fun v hv => ?_, hcard.trans ?_⟩
  · obtain ⟨w, hw, h⟩ := hcov v (by simpa using hv)
    exact ⟨w, hw, by rwa [← dist_eq_norm]⟩
  · gcongr
    rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']; linarith

end Net

section Gram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lipschitz step for rank-one quadratic forms: for unit `v, w` with `‖v - w‖ ≤ ε`,
`⟨x,w⟩² - 2ε‖x‖² ≤ ⟨x,v⟩²`. -/
lemma sq_inner_ge_of_near (x : E) {v w : E} {ε : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ‖v - w‖ ≤ ε) :
    ⟪x, w⟫_ℝ ^ 2 - 2 * ε * ‖x‖ ^ 2 ≤ ⟪x, v⟫_ℝ ^ 2 := by
  have ha : |⟪x, v⟫_ℝ| ≤ ‖x‖ := by simpa [hv] using abs_real_inner_le_norm x v
  have hb : |⟪x, w⟫_ℝ| ≤ ‖x‖ := by simpa [hw] using abs_real_inner_le_norm x w
  have hd : |⟪x, w⟫_ℝ - ⟪x, v⟫_ℝ| ≤ ‖x‖ * ε := by
    rw [← inner_sub_right]
    calc |⟪x, w - v⟫_ℝ| ≤ ‖x‖ * ‖w - v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * ε := by rw [norm_sub_rev]; gcongr
  have hs : |⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ| ≤ 2 * ‖x‖ := by
    linarith [abs_add_le ⟪x, w⟫_ℝ ⟪x, v⟫_ℝ]
  have hprod : ⟪x, w⟫_ℝ ^ 2 - ⟪x, v⟫_ℝ ^ 2 ≤ 2 * ε * ‖x‖ ^ 2 := by
    calc ⟪x, w⟫_ℝ ^ 2 - ⟪x, v⟫_ℝ ^ 2 = (⟪x, w⟫_ℝ - ⟪x, v⟫_ℝ) * (⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ) := by ring
      _ ≤ |(⟪x, w⟫_ℝ - ⟪x, v⟫_ℝ) * (⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ)| := le_abs_self _
      _ = |⟪x, w⟫_ℝ - ⟪x, v⟫_ℝ| * |⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ| := abs_mul _ _
      _ ≤ (‖x‖ * ε) * (2 * ‖x‖) := by
          have : 0 ≤ ‖x‖ * ε := (abs_nonneg _).trans hd
          gcongr
      _ = 2 * ε * ‖x‖ ^ 2 := by ring
  linarith

/-- A measurable function with values in `[0,B]` is integrable (probability measure). -/
lemma integrable_of_mem_Icc {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (h : ∀ ω, f ω ∈ Icc (0 : ℝ) B) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]; exact (h ω).2)

/-- **Smallest eigenvalue of a sum of independent rank-one PSD matrices** (fixed dimension `k = finrank ℝ E`, no matrix
Chernoff). Let `φᵢ` be independent random vectors with `‖φᵢ‖² ≤ B`, let `H = ∑ φᵢφᵢᵀ`, and assume `E H ⪰ μ I`
(`∑ E⟨φᵢ,v⟩² ≥ μ` for unit `v`) and `E tr H ≤ τ`. Then
`P(λ_min(H) ≤ μ/4) = P(∃ v, ‖v‖ = 1, ∑⟨φᵢ,v⟩² ≤ μ/4) ≤ ((48τ/μ)^k + 1) e^{-μ/(8B)}`. -/
theorem quadForm_lower_whp {ι : Type*} (s : Finset ι) {φ : ι → Ω → E} (hind : iIndepFun φ P)
    (hm : ∀ i, Measurable (φ i)) {B μ τ : ℝ} (hB : 0 < B) (hφ : ∀ i ω, ‖φ i ω‖ ^ 2 ≤ B) (hμ : 0 < μ)
    (hmean : ∀ v : E, ‖v‖ = 1 → μ ≤ ∑ i ∈ s, P[fun ω => ⟪φ i ω, v⟫_ℝ ^ 2])
    (htr : ∑ i ∈ s, P[fun ω => ‖φ i ω‖ ^ 2] ≤ τ) :
    P.real {ω | ∃ v : E, ‖v‖ = 1 ∧ ∑ i ∈ s, ⟪φ i ω, v⟫_ℝ ^ 2 ≤ μ / 4} ≤
      ((48 * τ / μ) ^ finrank ℝ E + 1) * exp (-(μ / B) / 8) := by
  classical
  -- bounds on the scalar summands
  have hsq : ∀ i ω, ‖φ i ω‖ ^ 2 ∈ Icc (0 : ℝ) B := fun i ω => ⟨by positivity, hφ i ω⟩
  have hinn : ∀ (v : E), ‖v‖ = 1 → ∀ i ω, ⟪φ i ω, v⟫_ℝ ^ 2 ≤ ‖φ i ω‖ ^ 2 := by
    intro v hv i ω
    have := abs_real_inner_le_norm (φ i ω) v
    rw [hv, mul_one] at this
    rw [← sq_abs]; gcongr
  have hτ0 : 0 ≤ τ := (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => (hsq i ω).1).trans htr
  have hRHS : 0 ≤ ((48 * τ / μ) ^ finrank ℝ E + 1) * exp (-(μ / B) / 8) := by positivity
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hem : {ω | ∃ v : E, ‖v‖ = 1 ∧ ∑ i ∈ s, ⟪φ i ω, v⟫_ℝ ^ 2 ≤ μ / 4} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω ⟨v, hv, _⟩ => ?_
      rw [Subsingleton.elim v 0, norm_zero] at hv; exact absurd hv zero_ne_one
    rw [hem, measureReal_empty]; exact hRHS
  obtain ⟨v₀, hv₀⟩ : ∃ v : E, ‖v‖ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
  have hmeasInn : ∀ (v : E) i, Measurable fun ω => ⟪φ i ω, v⟫_ℝ ^ 2 := fun v i => by fun_prop
  have hmeasSq : ∀ i, Measurable fun ω => ‖φ i ω‖ ^ 2 := fun i => by fun_prop
  have hμτ : μ ≤ τ := by
    refine (hmean v₀ hv₀).trans (le_trans ?_ htr)
    refine Finset.sum_le_sum fun i _ => integral_mono ?_ ?_ fun ω => hinn v₀ hv₀ i ω
    · exact integrable_of_mem_Icc (hmeasInn v₀ i) (B := B) fun ω =>
        ⟨by positivity, (hinn v₀ hv₀ i ω).trans (hφ i ω)⟩
    · exact integrable_of_mem_Icc (hmeasSq i) (hsq i)
  have hτ : 0 < τ := hμ.trans_le hμτ
  set ε := μ / (16 * τ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  obtain ⟨N, hNunit, hNcov, hNcard⟩ := exists_finite_net_sphere (E := E) hε0 hε1
  -- the bad event is covered by the large-trace event and the net events
  have hcover : {ω | ∃ v : E, ‖v‖ = 1 ∧ ∑ i ∈ s, ⟪φ i ω, v⟫_ℝ ^ 2 ≤ μ / 4} ⊆
      {ω | 2 * τ ≤ ∑ i ∈ s, ‖φ i ω‖ ^ 2} ∪ ⋃ w ∈ N, {ω | ∑ i ∈ s, ⟪φ i ω, w⟫_ℝ ^ 2 ≤ μ / 2} := by
    rintro ω ⟨v, hv, hsum⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_le, not_exists] at hcon
    obtain ⟨hT, hw⟩ := hcon
    obtain ⟨w, hwN, hvw⟩ := hNcov v hv
    have hlow : ∑ i ∈ s, (⟪φ i ω, w⟫_ℝ ^ 2 - 2 * ε * ‖φ i ω‖ ^ 2) ≤ ∑ i ∈ s, ⟪φ i ω, v⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun i _ => sq_inner_ge_of_near _ hv (hNunit w hwN) hvw
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlow
    have h1 := hw w hwN
    have h2 : 2 * ε * ∑ i ∈ s, ‖φ i ω‖ ^ 2 ≤ 2 * ε * (2 * τ) := by gcongr
    have h3 : 2 * ε * (2 * τ) = μ / 4 := by rw [hε]; field_simp; ring
    linarith
  -- probabilities
  have hT : P.real {ω | 2 * τ ≤ ∑ i ∈ s, ‖φ i ω‖ ^ 2} ≤ exp (-(μ / B) / 8) := by
    refine (chernoff_upper_bdd (P := P) s (X := fun i ω => ‖φ i ω‖ ^ 2)
      (hind.comp (fun _ x => ‖x‖ ^ 2) fun _ => by fun_prop) hmeasSq hB hsq htr).trans ?_
    rw [exp_le_exp]
    have : μ / B ≤ τ / B := by gcongr
    linarith [div_nonneg hμ.le hB.le]
  have hW : ∀ w ∈ N, P.real {ω | ∑ i ∈ s, ⟪φ i ω, w⟫_ℝ ^ 2 ≤ μ / 2} ≤ exp (-(μ / B) / 8) :=
    fun w hwN => chernoff_lower_bdd (P := P) s (X := fun i ω => ⟪φ i ω, w⟫_ℝ ^ 2)
      (hind.comp (fun _ x => ⟪x, w⟫_ℝ ^ 2) fun _ => by fun_prop) (hmeasInn w) hB
      (fun i ω => ⟨by positivity, (hinn w (hNunit w hwN) i ω).trans (hφ i ω)⟩) hμ.le
      (hmean w (hNunit w hwN))
  calc P.real {ω | ∃ v : E, ‖v‖ = 1 ∧ ∑ i ∈ s, ⟪φ i ω, v⟫_ℝ ^ 2 ≤ μ / 4}
      ≤ P.real ({ω | 2 * τ ≤ ∑ i ∈ s, ‖φ i ω‖ ^ 2} ∪
          ⋃ w ∈ N, {ω | ∑ i ∈ s, ⟪φ i ω, w⟫_ℝ ^ 2 ≤ μ / 2}) := measureReal_mono hcover
    _ ≤ P.real {ω | 2 * τ ≤ ∑ i ∈ s, ‖φ i ω‖ ^ 2} +
          P.real (⋃ w ∈ N, {ω | ∑ i ∈ s, ⟪φ i ω, w⟫_ℝ ^ 2 ≤ μ / 2}) := measureReal_union_le _ _
    _ ≤ exp (-(μ / B) / 8) + ∑ w ∈ N, P.real {ω | ∑ i ∈ s, ⟪φ i ω, w⟫_ℝ ^ 2 ≤ μ / 2} := by
          gcongr; exact measureReal_biUnion_finset_le _ _
    _ ≤ exp (-(μ / B) / 8) + ∑ _w ∈ N, exp (-(μ / B) / 8) := by gcongr with w hw; exact hW w hw
    _ = (N.card + 1) * exp (-(μ / B) / 8) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((48 * τ / μ) ^ finrank ℝ E + 1) * exp (-(μ / B) / 8) := by
          gcongr
          refine hNcard.trans_eq ?_
          congr 1; rw [hε]; field_simp; ring

end Gram

end AsymptoticStats
