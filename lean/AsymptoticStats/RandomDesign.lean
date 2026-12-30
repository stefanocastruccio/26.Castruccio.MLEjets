import AsymptoticStats.Concentration

/-!
# Random designs satisfy the locally-regular-design assumption (`lem:nliid`)

Paper: `tool_test.tex`, Lemma `lem:nliid`, and Assumption `ass:nlregular` (`part2.tex`).

Setting: `X 0, X 1, …` independent points of `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) with common law `ν`; a density in
`[c, C]` on `D` is stated as the measure inequalities `c vol|_D ≤ ν ≤ C vol`. The design `T_n` is `X 0, …, X (n-1)`.

## Assumption `ass:nlregular` (as predicates on `ω`)
* `CountBound X n r C₁ K₁ ω` — (i): `#(T_n ∩ B̄(y,ϱ)) ≤ C₁ n ϱ^d` for `dist(y,K₁) ≤ r`, `ϱ ≥ r`;
* `GramBound X n r c₁ K₁ p ω` — (ii): `N_x ≥ c₁ n r^d` and `λ_min(G_x) ≥ c₁` for `x ∈ K₁`, features `p`
  (for the paper, `p = monoVec d m`, the monomials of degree `≤ m`).

## Main results
* `cnt_upper`, `cnt_lower`: binomial Chernoff bounds for counts (from `AsymptoticStats.chernoff_upper/lower`);
* `gram_lower`: `λ_min` of the random Gram matrix `∑ ψ(Xᵢ)ψ(Xᵢ)ᵀ` (from `AsymptoticStats.quadForm_lower_whp`);
* `countBound_of_dyadic`: deterministic step for (i) (net of centres, dyadic scales);
* `gramBound_of_net`: deterministic step for (ii) (change of centre `x ↦ z`, `|x - z| ≤ r/4`, via shift-closedness);
* `integral_locFeat_ge`, `integral_norm_locFeat_le`: the expected local Gram matrix `≥ c r^d ∫_{B(0,1/2)} ppᵀ` and its trace;
* `prob_not_regular_le`: finite-sample bound on `P((i) or (ii) fails)`;
* `exists_gram_lower`: continuous Gram matrix of features independent on a ball is positive definite (compactness);
* `monoVec_indep` (monomials are independent on every ball), `monoVec_shift` (shift-closedness of polynomials of degree
  `≤ m`), `shift_coeff_lower` (uniform coefficient distortion of shifts);
* `nliid_of_features`: the asymptotic statement for a general feature map;
* **`nliid`**: `lem:nliid` — for every `m` there are `C₁, c₁ > 0`, `L₀` with `P((i) ∧ (ii)) → 1` for `L ≥ L₀`,
  `r_n = (L log n/n)^{1/d}`.

No hypotheses are left open: the paper's matrix Chernoff step is replaced by the `ε`-net argument of
`AsymptoticStats.quadForm_lower_whp`, and the `O(log n)` dyadic scales by `n` scales (still a polynomial union bound).
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Real Set Metric Module Filter
open scoped InnerProductSpace Topology ENNReal

namespace AsymptoticStats.RandomDesign

open AsymptoticStats

section Counts

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [MeasurableSpace E]

/-- Number of the first `n` design points `X 0, …, X (n-1)` lying in `A` (as a real number, with multiplicity). -/
noncomputable def cnt (X : ℕ → Ω → E) (n : ℕ) (A : Set E) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, A.indicator 1 (X i ω)

/-- The count is nonnegative. -/
lemma cnt_nonneg (X : ℕ → Ω → E) (n : ℕ) (A : Set E) (ω : Ω) : 0 ≤ cnt X n A ω :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The count is at most `n`. -/
lemma cnt_le (X : ℕ → Ω → E) (n : ℕ) (A : Set E) (ω : Ω) : cnt X n A ω ≤ n := by
  unfold cnt
  calc ∑ i ∈ Finset.range n, A.indicator 1 (X i ω) ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = n := by simp

/-- The count is monotone in the set. -/
lemma cnt_mono (X : ℕ → Ω → E) (n : ℕ) {A B : Set E} (h : A ⊆ B) (ω : Ω) : cnt X n A ω ≤ cnt X n B ω :=
  Finset.sum_le_sum fun _ _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

/-- Expectation of `f (X i)` under the law `ν` of `X i`. -/
lemma integral_comp_law {X : Ω → E} (hX : Measurable X) {ν : Measure E} (hlaw : P.map X = ν)
    {f : E → ℝ} (hf : Measurable f) : P[fun ω => f (X ω)] = ∫ y, f y ∂ν := by
  rw [← hlaw, integral_map hX.aemeasurable hf.aestronglyMeasurable]

/-- **Binomial upper tail.** For independent points with common law `ν` and `n ν(A) ≤ μ`,
`P(#{i < n : Xᵢ ∈ A} ≥ 2μ) ≤ e^{-μ/3}`. -/
theorem cnt_upper {X : ℕ → Ω → E} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {ν : Measure E}
    (hlaw : ∀ i, P.map (X i) = ν) (n : ℕ) {A : Set E} (hA : MeasurableSet A) {μ : ℝ}
    (hμ : n * ν.real A ≤ μ) :
    P.real {ω | 2 * μ ≤ cnt X n A ω} ≤ exp (-μ / 3) := by
  have hg : Measurable (A.indicator (1 : E → ℝ)) := measurable_const.indicator hA
  refine chernoff_upper (P := P) (Finset.range n) (X := fun i ω => A.indicator 1 (X i ω))
    (hind.comp (fun _ => A.indicator 1) fun _ => hg) (fun i => hg.comp (hm i))
    (fun i ω => ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
      Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩) ?_
  simp_rw [integral_comp_law (hm _) (hlaw _) hg, integral_indicator_one hA]
  simpa using hμ

/-- **Binomial lower tail.** For independent points with common law `ν` and `0 ≤ μ ≤ n ν(A)`,
`P(#{i < n : Xᵢ ∈ A} ≤ μ/2) ≤ e^{-μ/8}`. -/
theorem cnt_lower {X : ℕ → Ω → E} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {ν : Measure E}
    (hlaw : ∀ i, P.map (X i) = ν) (n : ℕ) {A : Set E} (hA : MeasurableSet A) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ n * ν.real A) :
    P.real {ω | cnt X n A ω ≤ μ / 2} ≤ exp (-μ / 8) := by
  have hg : Measurable (A.indicator (1 : E → ℝ)) := measurable_const.indicator hA
  refine chernoff_lower (P := P) (Finset.range n) (X := fun i ω => A.indicator 1 (X i ω))
    (hind.comp (fun _ => A.indicator 1) fun _ => hg) (fun i => hg.comp (hm i))
    (fun i ω => ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
      Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩) hμ0 ?_
  simp_rw [integral_comp_law (hm _) (hlaw _) hg, integral_indicator_one hA]
  simpa using hμ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Random Gram matrix.** For a bounded measurable feature map `ψ` (`‖ψ‖² ≤ B`) and independent points with law `ν`,
if `n ∫⟨ψ,v⟩² dν ≥ μ` for unit `v` and `n ∫‖ψ‖² dν ≤ τ`, then the Gram matrix `H = ∑_{i<n} ψ(Xᵢ)ψ(Xᵢ)ᵀ` has
`λ_min(H) > μ/4` outside an event of probability at most `((48τ/μ)^k + 1) e^{-μ/(8B)}`, `k = dim V`. -/
theorem gram_lower {X : ℕ → Ω → E} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {ν : Measure E} (hlaw : ∀ i, P.map (X i) = ν) (n : ℕ) {ψ : E → V} (hψ : Measurable ψ) {B μ τ : ℝ}
    (hB : 0 < B) (hψB : ∀ y, ‖ψ y‖ ^ 2 ≤ B) (hμ : 0 < μ)
    (hmean : ∀ v : V, ‖v‖ = 1 → μ ≤ n * ∫ y, ⟪ψ y, v⟫_ℝ ^ 2 ∂ν)
    (htr : n * ∫ y, ‖ψ y‖ ^ 2 ∂ν ≤ τ) :
    P.real {ω | ∃ v : V, ‖v‖ = 1 ∧ ∑ i ∈ Finset.range n, ⟪ψ (X i ω), v⟫_ℝ ^ 2 ≤ μ / 4} ≤
      ((48 * τ / μ) ^ finrank ℝ V + 1) * exp (-(μ / B) / 8) := by
  refine quadForm_lower_whp (P := P) (Finset.range n) (φ := fun i ω => ψ (X i ω))
    (hind.comp (fun _ => ψ) fun _ => hψ) (fun i => hψ.comp (hm i)) hB (fun i ω => hψB _) hμ
    (fun v hv => ?_) ?_
  · rw [Finset.sum_congr rfl fun i _ =>
      integral_comp_law (f := fun y => ⟪ψ y, v⟫_ℝ ^ 2) (hm i) (hlaw i) (by fun_prop)]
    simpa using hmean v hv
  · rw [Finset.sum_congr rfl fun i _ =>
      integral_comp_law (f := fun y => ‖ψ y‖ ^ 2) (hm i) (hlaw i) (by fun_prop)]
    simpa using htr

end Counts

section Design

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Assumption `ass:nlregular` (i) at sample size `n`, radius `r` and constant `C₁`: every closed ball `B(y,ϱ)` with `y`
within `r` of `K₁` and `ϱ ≥ r` contains at most `C₁ n ϱ^d` of the points `X 0, …, X (n-1)`. -/
def CountBound (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (r C₁ : ℝ)
    (K₁ : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) : Prop :=
  ∀ y, infDist y K₁ ≤ r → ∀ ϱ, r ≤ ϱ → cnt X n (closedBall y ϱ) ω ≤ C₁ * n * ϱ ^ d

/-- Assumption `ass:nlregular` (ii) at sample size `n` for a feature map `p` (the monomials of degree `≤ m` in the paper):
for `x ∈ K₁`, `N_x = #B(x,r) ≥ c₁ n r^d`, and `G_x = N_x⁻¹ ∑_{t ∈ B(x,r)} p((t-x)/r) p((t-x)/r)ᵀ` has
`λ_min(G_x) ≥ c₁`, written as `c₁ N_x ‖q‖² ≤ ∑_{t ∈ B(x,r)} ⟨p((t-x)/r), q⟩²` for all `q`. -/
def GramBound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (r c₁ : ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → V) (ω : Ω) : Prop :=
  ∀ x ∈ K₁, c₁ * n * r ^ d ≤ cnt X n (closedBall x r) ω ∧
    ∀ q : V, c₁ * cnt X n (closedBall x r) ω * ‖q‖ ^ 2 ≤
      ∑ i ∈ Finset.range n, (closedBall x r).indicator (fun t => ⟪p (r⁻¹ • (t - x)), q⟫_ℝ ^ 2) (X i ω)

/-- **Deterministic step for (i): dyadic scales.** If `Z` is an `r/4`-net of the `r`-neighbourhood of `K₁`,
`2^K r ≥ 1`, and every ball `B(z, 2^{j+1} r)`, `z ∈ Z`, `j ≤ K`, holds fewer than `2 n C (2^{j+1} r)^d` points, then
Assumption (i) holds with `C₁ = max 1 (2 C 4^d)`. -/
theorem countBound_of_dyadic {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {n : ℕ} {r C : ℝ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} {ω : Ω} {Z : Finset (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    (hr : 0 < r) (hK : 1 ≤ 2 ^ K * r) (hC : 0 ≤ C)
    (hZ : ∀ y, infDist y K₁ ≤ r → ∃ z ∈ Z, dist y z ≤ r / 4)
    (hω : ∀ z ∈ Z, ∀ j ∈ Finset.range (K + 1),
      cnt X n (closedBall z (2 ^ (j + 1) * r)) ω < 2 * (n * C * (2 ^ (j + 1) * r) ^ d)) :
    CountBound X n r (max 1 (2 * C * 4 ^ d)) K₁ ω := by
  intro y hy ϱ hϱ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hϱ0 : 0 < ϱ := hr.trans_le hϱ
  by_cases h1 : 1 ≤ ϱ
  · calc cnt X n (closedBall y ϱ) ω ≤ n := cnt_le _ _ _ _
      _ = 1 * n * 1 := by ring
      _ ≤ max 1 (2 * C * 4 ^ d) * n * ϱ ^ d := by
          gcongr
          · exact le_max_left _ _
          · exact one_le_pow₀ h1
  push Not at h1
  obtain ⟨z, hzZ, hyz⟩ := hZ y hy
  have hex : ∃ j, ϱ ≤ 2 ^ j * r := ⟨K, by linarith⟩
  classical
  set j := Nat.find hex with hjdef
  have hj : ϱ ≤ 2 ^ j * r := Nat.find_spec hex
  have hjK : j ≤ K := Nat.find_min' hex (by linarith)
  have h4 : 2 ^ (j + 1) * r ≤ 4 * ϱ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; norm_num; linarith
    · have hlt : ¬ ϱ ≤ 2 ^ (j - 1) * r := Nat.find_min hex (by omega)
      push Not at hlt
      have : (2 : ℝ) ^ (j + 1) = 4 * 2 ^ (j - 1) := by
        rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; ring
      rw [this, mul_assoc]; linarith
  have hsub : closedBall y ϱ ⊆ closedBall z (2 ^ (j + 1) * r) := by
    intro t ht
    rw [mem_closedBall] at ht ⊢
    have h2j : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have : r ≤ 2 ^ j * r := le_mul_of_one_le_left hr.le h2j
    calc dist t z ≤ dist t y + dist y z := dist_triangle _ _ _
      _ ≤ ϱ + r / 4 := add_le_add ht hyz
      _ ≤ 2 ^ (j + 1) * r := by rw [pow_succ]; linarith
  calc cnt X n (closedBall y ϱ) ω ≤ cnt X n (closedBall z (2 ^ (j + 1) * r)) ω := cnt_mono _ _ hsub _
    _ ≤ 2 * (n * C * (2 ^ (j + 1) * r) ^ d) :=
        (hω z hzZ j (Finset.mem_range.2 (Nat.lt_succ_of_le hjK))).le
    _ ≤ 2 * (n * C * (4 * ϱ) ^ d) := by gcongr
    _ = (2 * C * 4 ^ d) * n * ϱ ^ d := by rw [mul_pow]; ring
    _ ≤ max 1 (2 * C * 4 ^ d) * n * ϱ ^ d := by gcongr; exact le_max_right _ _

/-- The localized feature map at a net point `z`: `ψ_z(t) = 1{|t - z| ≤ r/2} p((t - z)/r)`. -/
noncomputable def locFeat {V : Type*} [NormedAddCommGroup V] (p : EuclideanSpace ℝ (Fin d) → V) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) : V :=
  (closedBall z (r / 2)).indicator (fun t => p (r⁻¹ • (t - z))) t

/-- A lower bound for unit vectors extends to all vectors by homogeneity. -/
lemma sum_sq_inner_ge_of_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*}
    (s : Finset ι) (f : ι → V) {a : ℝ} (h : ∀ v : V, ‖v‖ = 1 → a ≤ ∑ i ∈ s, ⟪f i, v⟫_ℝ ^ 2)
    (w : V) : a * ‖w‖ ^ 2 ≤ ∑ i ∈ s, ⟪f i, w⟫_ℝ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      inner_zero_right]; simp
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := h (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  simp_rw [inner_smul_right, mul_pow, ← Finset.mul_sum] at h1
  rw [inv_pow] at h1
  have h2 : 0 < ‖w‖ ^ 2 := by positivity
  rw [le_inv_mul_iff₀ h2] at h1
  linarith [mul_comm a (‖w‖ ^ 2)]

/-- **Deterministic step for (ii): change of centre.** Let `Z` be an `r/4`-net of `K₁`. Assume Assumption (i)
(`CountBound` with `C₁ > 0`), and that at every `z ∈ Z` the localized Gram matrix `H_z = ∑ ψ_z(Xᵢ)ψ_z(Xᵢ)ᵀ` has
`λ_min(H_z) > μ/4`, `μ = n κ r^d`. If the features are bounded by `Bp` on the ball of radius `1/2` and the feature
space is closed under shifts by `‖s‖ ≤ 1/4` with coefficient distortion `a₀` (`⟨p(u+s),q⟩ = ⟨p(u),w⟩`, `‖w‖ ≥ a₀‖q‖`;
for polynomials, `w = Aᵀq` with the shift matrix `A`), then Assumption (ii) holds with
`c₁ = min (κ/(4Bp)) (κ a₀²/(4C₁))`. -/
theorem gramBound_of_net {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {n : ℕ} {r C₁ κ Bp a₀ : ℝ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} {ω : Ω} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → V}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hκ : 0 < κ) (hBp : 0 < Bp) (ha₀ : 0 < a₀)
    (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp)
    (hshift : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ 1 / 4 → ∀ q : V,
      ∃ w : V, a₀ * ‖q‖ ≤ ‖w‖ ∧ ∀ u, ⟪p (u + s), q⟫_ℝ = ⟪p u, w⟫_ℝ)
    (hZ : ∀ x ∈ K₁, ∃ z ∈ Z, dist x z ≤ r / 4)
    (hI : CountBound X n r C₁ K₁ ω)
    (hII : ∀ z ∈ Z, ∀ v : V, ‖v‖ = 1 →
      n * κ * r ^ d / 4 < ∑ i ∈ Finset.range n, ⟪locFeat p r z (X i ω), v⟫_ℝ ^ 2) :
    GramBound X n r (min (κ / (4 * Bp)) (κ * a₀ ^ 2 / (4 * C₁))) K₁ p ω := by
  intro x hx
  obtain ⟨z, hzZ, hxz⟩ := hZ x hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hμ0 : 0 ≤ n * κ * r ^ d / 4 := by positivity
  have hsub : closedBall z (r / 2) ⊆ closedBall x r := by
    intro t ht
    rw [mem_closedBall] at ht ⊢
    linarith [dist_triangle t z x, dist_comm x z]
  -- count lower bound
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, ‖v‖ = 1 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    exact ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
  have hloc : ∀ t, ⟪locFeat p r z t, v₀⟫_ℝ ^ 2 ≤ Bp * (closedBall z (r / 2)).indicator 1 t := by
    intro t
    unfold locFeat
    by_cases ht : t ∈ closedBall z (r / 2)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
      have hu : ‖r⁻¹ • (t - z)‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm, inv_mul_le_iff₀ hr]
        linarith [mem_closedBall.1 ht]
      have := abs_real_inner_le_norm (p (r⁻¹ • (t - z))) v₀
      rw [hv₀, mul_one] at this
      calc ⟪p (r⁻¹ • (t - z)), v₀⟫_ℝ ^ 2 = |⟪p (r⁻¹ • (t - z)), v₀⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ ‖p (r⁻¹ • (t - z))‖ ^ 2 := by gcongr
        _ ≤ Bp := hpB _ hu
    · simp [Set.indicator_of_notMem ht]
  have hcnt_z : n * κ * r ^ d / 4 < Bp * cnt X n (closedBall z (r / 2)) ω := by
    refine (hII z hzZ v₀ hv₀).trans_le ?_
    unfold cnt
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hloc _
  have hcnt_x : cnt X n (closedBall z (r / 2)) ω ≤ cnt X n (closedBall x r) ω := cnt_mono _ _ hsub _
  have hcntup : cnt X n (closedBall x r) ω ≤ C₁ * n * r ^ d :=
    hI x (by rw [infDist_zero_of_mem hx]; exact hr.le) r le_rfl
  have hc₁0 : 0 ≤ min (κ / (4 * Bp)) (κ * a₀ ^ 2 / (4 * C₁)) := by positivity
  refine ⟨?_, fun q => ?_⟩
  · calc min (κ / (4 * Bp)) (κ * a₀ ^ 2 / (4 * C₁)) * n * r ^ d ≤ κ / (4 * Bp) * n * r ^ d := by
          gcongr; exact min_le_left _ _
      _ = (n * κ * r ^ d / 4) / Bp := by field_simp
      _ ≤ cnt X n (closedBall z (r / 2)) ω := by rw [div_le_iff₀ hBp]; linarith
      _ ≤ cnt X n (closedBall x r) ω := hcnt_x
  · set s : EuclideanSpace ℝ (Fin d) := r⁻¹ • (z - x)
    have hs : ‖s‖ ≤ 1 / 4 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm, inv_mul_le_iff₀ hr,
        dist_comm]
      linarith
    obtain ⟨w, hw, hpw⟩ := hshift s hs q
    have hpt : ∀ t, ⟪locFeat p r z t, w⟫_ℝ ^ 2 ≤
        (closedBall x r).indicator (fun t => ⟪p (r⁻¹ • (t - x)), q⟫_ℝ ^ 2) t := by
      intro t
      unfold locFeat
      by_cases ht : t ∈ closedBall z (r / 2)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht), ← hpw]
        have : r⁻¹ • (t - z) + s = r⁻¹ • (t - x) := by
          simp only [s, ← smul_add]; congr 1; abel
        rw [this]
      · rw [Set.indicator_of_notMem ht, inner_zero_left]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hgram := sum_sq_inner_ge_of_unit (Finset.range n) (fun i => locFeat p r z (X i ω))
      (fun v hv => (hII z hzZ v hv).le) w
    calc min (κ / (4 * Bp)) (κ * a₀ ^ 2 / (4 * C₁)) * cnt X n (closedBall x r) ω * ‖q‖ ^ 2
        ≤ κ * a₀ ^ 2 / (4 * C₁) * (C₁ * n * r ^ d) * ‖q‖ ^ 2 := by
          gcongr
          · exact cnt_nonneg _ _ _ _
          · exact min_le_right _ _
      _ = n * κ * r ^ d / 4 * (a₀ * ‖q‖) ^ 2 := by field_simp
      _ ≤ n * κ * r ^ d / 4 * ‖w‖ ^ 2 := by gcongr
      _ ≤ ∑ i ∈ Finset.range n, ⟪locFeat p r z (X i ω), w⟫_ℝ ^ 2 := hgram
      _ ≤ _ := Finset.sum_le_sum fun i _ => hpt _

end Design

section Means

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Volume of the closed unit ball of `ℝ^d`. -/
noncomputable def vb (d : ℕ) : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- `vol(B(z,ρ)) = ρ^d vb`. -/
lemma volume_real_closedBall (z : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (closedBall z ρ) = ρ ^ d * vb d := by
  rw [Measure.addHaar_real_closedBall' _ z hρ, finrank_euclideanSpace_fin, vb]

/-- An upper density bound `ν ≤ C vol` gives `ν(B) ≤ C vol(B)` for bounded `B`. -/
lemma measureReal_le_of_le_smul {ν : Measure (EuclideanSpace ℝ (Fin d))} {C : ℝ} (hC : 0 ≤ C)
    (hup : ν ≤ ENNReal.ofReal C • volume) (z : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    ν.real (closedBall z ρ) ≤ C * volume.real (closedBall z ρ) := by
  have hfin : volume (closedBall z ρ) ≠ ∞ := measure_closedBall_lt_top.ne
  have h := hup (closedBall z ρ)
  rw [smul_apply, smul_eq_mul] at h
  calc ν.real (closedBall z ρ) ≤ (ENNReal.ofReal C * volume (closedBall z ρ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    _ = C * volume.real (closedBall z ρ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, measureReal_def]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The localized features vanish outside `B(z, r/2)` and are bounded by `Bp` inside. -/
lemma norm_locFeat_sq_le {p : EuclideanSpace ℝ (Fin d) → V} {r Bp : ℝ} (hr : 0 < r)
    (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp) (z t : EuclideanSpace ℝ (Fin d)) :
    ‖locFeat p r z t‖ ^ 2 ≤ Bp * (closedBall z (r / 2)).indicator 1 t := by
  unfold locFeat
  by_cases ht : t ∈ closedBall z (r / 2)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
    refine hpB _ ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm, inv_mul_le_iff₀ hr]
    linarith [mem_closedBall.1 ht]
  · simp [Set.indicator_of_notMem ht]

omit [FiniteDimensional ℝ V] in
/-- Measurability of the localized features. -/
lemma measurable_locFeat {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Measurable (locFeat p r z) := by
  unfold locFeat
  exact (hp.measurable.comp (by fun_prop)).indicator measurableSet_closedBall

omit [FiniteDimensional ℝ V] in
/-- **Trace of the expected localized Gram matrix:** `∫‖ψ_z‖² dν ≤ Bp C (r/2)^d vb`. -/
lemma integral_norm_locFeat_le {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] {C : ℝ}
    (hC : 0 ≤ C) (hup : ν ≤ ENNReal.ofReal C • volume) {p : EuclideanSpace ℝ (Fin d) → V}
    {r Bp : ℝ} (hr : 0 < r) (hBp : 0 ≤ Bp) (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ‖locFeat p r z y‖ ^ 2 ∂ν ≤ Bp * (C * ((r / 2) ^ d * vb d)) := by
  have hind : Integrable ((closedBall z (r / 2)).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
  calc ∫ y, ‖locFeat p r z y‖ ^ 2 ∂ν ≤ ∫ y, Bp * (closedBall z (r / 2)).indicator 1 y ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => by positivity)
          (hind.const_mul Bp) (Filter.Eventually.of_forall fun y => norm_locFeat_sq_le hr hpB z y)
    _ = Bp * ν.real (closedBall z (r / 2)) := by
        rw [integral_const_mul, integral_indicator_one measurableSet_closedBall]
    _ ≤ Bp * (C * ((r / 2) ^ d * vb d)) := by
        gcongr
        rw [← volume_real_closedBall z (by positivity)]
        exact measureReal_le_of_le_smul hC hup z _

omit [FiniteDimensional ℝ V] in
/-- **Expected localized Gram matrix (scaling).** If `ν ≥ c vol` on `D ⊇ B(z, r/2)`, then
`∫⟨ψ_z, v⟩² dν ≥ c r^d ∫_{B(0,1/2)} ⟨p(u), v⟩² du`. -/
lemma integral_locFeat_ge {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) {D : Set (EuclideanSpace ℝ (Fin d))} (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν)
    {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) {r Bp : ℝ} (hr : 0 < r)
    (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp) {z : EuclideanSpace ℝ (Fin d)}
    (hzD : closedBall z (r / 2) ⊆ D) (v : V) :
    c * r ^ d * ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ⟪p u, v⟫_ℝ ^ 2 ≤
      ∫ y, ⟪locFeat p r z y, v⟫_ℝ ^ 2 ∂ν := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ⟪locFeat p r z y, v⟫_ℝ ^ 2
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)).indicator fun u => ⟪p u, v⟫_ℝ ^ 2
  have hmem : ∀ y, y ∈ closedBall z (r / 2) ↔ r⁻¹ • (y - z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    intro y
    rw [mem_closedBall_zero_iff, mem_closedBall, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      ← dist_eq_norm, inv_mul_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  have hfg : f = fun y => g (r⁻¹ • (y - z)) := by
    funext y
    simp only [f, g, locFeat]
    by_cases hy : y ∈ closedBall z (r / 2)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem y).1 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy ((hmem y).2 h))]
      simp
  have hfm : Measurable f := by
    have := measurable_locFeat hp r z; fun_prop
  have hfb : ∀ y, |f y| ≤ Bp * ‖v‖ ^ 2 := by
    intro y
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_real_inner_le_norm (locFeat p r z y) v
    have h2 := norm_locFeat_sq_le hr hpB z y
    have h3 : (closedBall z (r / 2)).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) _
    have h4 : 0 ≤ (closedBall z (r / 2)).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hBp : 0 ≤ Bp := by
      have := hpB 0 (by norm_num); exact (sq_nonneg _).trans this
    calc ⟪locFeat p r z y, v⟫_ℝ ^ 2 = |⟪locFeat p r z y, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖locFeat p r z y‖ * ‖v‖) ^ 2 := by gcongr
      _ = ‖locFeat p r z y‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ (Bp * 1) * ‖v‖ ^ 2 := by gcongr; exact h2.trans (by gcongr)
      _ = Bp * ‖v‖ ^ 2 := by ring
  have hfi : Integrable f ν :=
    Integrable.of_bound hfm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hfb y)
  have hzero : ∀ y, y ∉ D → f y = 0 := by
    intro y hy
    have : y ∉ closedBall z (r / 2) := fun h => hy (hzD h)
    simp only [f, locFeat, Set.indicator_of_notMem this, inner_zero_left]; simp
  calc c * r ^ d * ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ⟪p u, v⟫_ℝ ^ 2
      = c * ∫ y, f y := by
        rw [hfg, integral_sub_right_eq_self (fun y => g (r⁻¹ • y)) z,
          Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, finrank_euclideanSpace_fin,
          integral_indicator measurableSet_closedBall, smul_eq_mul, mul_assoc]
    _ = c * ∫ y in D, f y := by rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ = ∫ y, f y ∂(ENNReal.ofReal c • volume.restrict D) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    _ ≤ ∫ y, f y ∂ν := integral_mono_measure hlow
        (Filter.Eventually.of_forall fun y => sq_nonneg _) hfi

end Means

section FiniteSample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The constant `C₁` of Assumption (i) produced by the proof: `max 1 (2 C vb 4^d)`. -/
noncomputable def constC₁ (d : ℕ) (C : ℝ) : ℝ := max 1 (2 * (C * vb d) * 4 ^ d)

/-- The constant `c₁` of Assumption (ii) produced by the proof. -/
noncomputable def constc₁ (d : ℕ) (c C ℓ₀ Bp a₀ : ℝ) : ℝ :=
  min (c * ℓ₀ / (4 * Bp)) (c * ℓ₀ * a₀ ^ 2 / (4 * constC₁ d C))

/-- The unit ball has positive volume. -/
lemma vb_pos (d : ℕ) : 0 < vb d := by
  unfold vb
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne

/-- **Finite-sample form of `lem:nliid`.** `n` independent points with law `ν`, `c vol|_D ≤ ν ≤ C vol`; a feature map `p`
(the monomials of degree `≤ m`) with `‖p‖² ≤ Bp` on `B(0,1/2)`, shift-closed with distortion `a₀`, and continuous Gram
matrix `∫_{B(0,1/2)} p pᵀ ⪰ ℓ₀ I`. Let `Z` be an `r/4`-net of the `r`-neighbourhood of `K₁` with `B(z,r/2) ⊆ D`, and
`2^K r ≥ 1`. Then Assumption `ass:nlregular` (i)–(ii) holds with `C₁ = constC₁`, `c₁ = constc₁` outside an event of
probability at most
`|Z| (K+1) e^{-n C vb r^d/3} + |Z| ((48 Bp C vb / (2^d c ℓ₀))^k + 1) e^{-n c ℓ₀ r^d/(8 Bp)}`. -/
theorem prob_not_regular_le [Nontrivial V]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ i, P.map (X i) = ν)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν) (hup : ν ≤ ENNReal.ofReal C • volume)
    {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) {Bp a₀ ℓ₀ : ℝ} (hBp : 0 < Bp) (ha₀ : 0 < a₀)
    (hℓ₀ : 0 < ℓ₀) (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp)
    (hshift : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ 1 / 4 → ∀ q : V,
      ∃ w : V, a₀ * ‖q‖ ≤ ‖w‖ ∧ ∀ u, ⟪p (u + s), q⟫_ℝ = ⟪p u, w⟫_ℝ)
    (hℓ : ∀ v : V, ‖v‖ = 1 → ℓ₀ ≤ ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ⟪p u, v⟫_ℝ ^ 2)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) {K : ℕ}
    (hK : 1 ≤ 2 ^ K * r) {Z : Finset (EuclideanSpace ℝ (Fin d))}
    (hZ : ∀ y, infDist y K₁ ≤ r → ∃ z ∈ Z, dist y z ≤ r / 4)
    (hZD : ∀ z ∈ Z, closedBall z (r / 2) ⊆ D) :
    P.real {ω | ¬ (CountBound X n r (constC₁ d C) K₁ ω ∧
        GramBound X n r (constc₁ d c C ℓ₀ Bp a₀) K₁ p ω)} ≤
      Z.card * (K + 1) * exp (-(n * (C * vb d) * r ^ d) / 3) +
      Z.card * ((48 * Bp * C * vb d / (2 ^ d * c * ℓ₀)) ^ finrank ℝ V + 1) *
        exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8) := by
  classical
  have hvb := vb_pos d
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set μj : ℕ → ℝ := fun j => n * (C * vb d) * (2 ^ (j + 1) * r) ^ d with hμj
  set μ : ℝ := n * (c * ℓ₀) * r ^ d with hμ
  set τ : ℝ := n * (Bp * (C * ((r / 2) ^ d * vb d))) with hτ
  set Ecnt : Set Ω := ⋃ z ∈ Z, ⋃ j ∈ Finset.range (K + 1),
    {ω | 2 * μj j ≤ cnt X n (closedBall z (2 ^ (j + 1) * r)) ω} with hEcnt
  set Egram : Set Ω := ⋃ z ∈ Z,
    {ω | ∃ v : V, ‖v‖ = 1 ∧ ∑ i ∈ Finset.range n, ⟪locFeat p r z (X i ω), v⟫_ℝ ^ 2 ≤ μ / 4} with hEgram
  have hsub : {ω | ¬ (CountBound X n r (constC₁ d C) K₁ ω ∧
      GramBound X n r (constc₁ d c C ℓ₀ Bp a₀) K₁ p ω)} ⊆ Ecnt ∪ Egram := by
    intro ω hω
    by_contra hcon
    simp only [hEcnt, hEgram, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_and, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hI : CountBound X n r (constC₁ d C) K₁ ω :=
      countBound_of_dyadic hr hK (by positivity) hZ fun z hz j hj => h1 z hz j hj
    refine hω ⟨hI, ?_⟩
    exact gramBound_of_net hr (lt_max_of_lt_left one_pos) (by positivity) hBp ha₀ hpB hshift
      (fun x hx => hZ x (by rw [infDist_zero_of_mem hx]; exact hr.le)) hI
      (fun z hz v hv => h2 z hz v hv)
  have hψB : ∀ z y, ‖locFeat p r z y‖ ^ 2 ≤ Bp := fun z y =>
    (norm_locFeat_sq_le hr hpB z y).trans (by
      have := Set.indicator_le_self' (s := closedBall z (r / 2)) (f := (1 : EuclideanSpace ℝ (Fin d) → ℝ))
        (fun _ _ => zero_le_one) y
      calc Bp * (closedBall z (r / 2)).indicator 1 y ≤ Bp * 1 := by gcongr; exact this
        _ = Bp := mul_one _)
  have hcnt : P.real Ecnt ≤ Z.card * (K + 1) * exp (-(n * (C * vb d) * r ^ d) / 3) := by
    calc P.real Ecnt ≤ ∑ z ∈ Z, P.real (⋃ j ∈ Finset.range (K + 1),
          {ω | 2 * μj j ≤ cnt X n (closedBall z (2 ^ (j + 1) * r)) ω}) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ Z, ∑ j ∈ Finset.range (K + 1),
          P.real {ω | 2 * μj j ≤ cnt X n (closedBall z (2 ^ (j + 1) * r)) ω} :=
          Finset.sum_le_sum fun z _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ Z, ∑ j ∈ Finset.range (K + 1), exp (-(n * (C * vb d) * r ^ d) / 3) := by
          gcongr with z hz j hj
          refine (cnt_upper hind hm hlaw n measurableSet_closedBall ?_).trans ?_
          · rw [hμj]
            have := measureReal_le_of_le_smul hC.le hup z (2 ^ (j + 1) * r)
            rw [volume_real_closedBall z (by positivity)] at this
            calc (n : ℝ) * ν.real (closedBall z (2 ^ (j + 1) * r))
                ≤ n * (C * ((2 ^ (j + 1) * r) ^ d * vb d)) := by gcongr
              _ = n * (C * vb d) * (2 ^ (j + 1) * r) ^ d := by ring
          · rw [exp_le_exp, hμj]
            have : r ^ d ≤ (2 ^ (j + 1) * r) ^ d := by
              gcongr; exact le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
            have : n * (C * vb d) * r ^ d ≤ n * (C * vb d) * (2 ^ (j + 1) * r) ^ d := by gcongr
            linarith
      _ = Z.card * (K + 1) * exp (-(n * (C * vb d) * r ^ d) / 3) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hgram : P.real Egram ≤ Z.card * ((48 * Bp * C * vb d / (2 ^ d * c * ℓ₀)) ^ finrank ℝ V + 1) *
      exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8) := by
    have hratio : 48 * τ / μ = 48 * Bp * C * vb d / (2 ^ d * c * ℓ₀) := by
      rw [hτ, hμ, div_pow]; field_simp
    calc P.real Egram ≤ ∑ z ∈ Z, P.real {ω | ∃ v : V, ‖v‖ = 1 ∧
          ∑ i ∈ Finset.range n, ⟪locFeat p r z (X i ω), v⟫_ℝ ^ 2 ≤ μ / 4} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ Z, ((48 * τ / μ) ^ finrank ℝ V + 1) * exp (-(μ / Bp) / 8) := by
          gcongr with z hz
          refine gram_lower hind hm hlaw n (measurable_locFeat hp r z) hBp (hψB z) (by positivity)
            (fun v hv => ?_) ?_
          · have h := integral_locFeat_ge hc.le hlow hp hr hpB (hZD z hz) v
            have h2 := hℓ v hv
            calc μ = n * (c * r ^ d * ℓ₀) := by rw [hμ]; ring
              _ ≤ n * (c * r ^ d * ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
                    ⟪p u, v⟫_ℝ ^ 2) := by gcongr
              _ ≤ n * ∫ y, ⟪locFeat p r z y, v⟫_ℝ ^ 2 ∂ν := by gcongr
          · rw [hτ]; gcongr
            exact integral_norm_locFeat_le hC.le hup hr hBp.le hpB z
      _ = Z.card * ((48 * Bp * C * vb d / (2 ^ d * c * ℓ₀)) ^ finrank ℝ V + 1) *
          exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8) := by
          rw [hratio, Finset.sum_const, nsmul_eq_mul]; ring
  calc _ ≤ P.real (Ecnt ∪ Egram) := measureReal_mono hsub
    _ ≤ P.real Ecnt + P.real Egram := measureReal_union_le _ _
    _ ≤ _ := add_le_add hcnt hgram

end FiniteSample

section GramPositive

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Continuous Gram matrix of independent features is positive definite.** If the continuous features `p` are linearly
independent on the open ball `B(0,ρ)` (no nonzero `v` with `⟨p(u), v⟩ = 0` for all `|u| < ρ`), then
`∫_{B̄(0,ρ)} ⟨p(u), v⟩² du ≥ ℓ₀ > 0` for all unit `v` (compactness of the unit sphere). -/
theorem exists_gram_lower {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) {ρ : ℝ}
    (hind : ∀ v : V, v ≠ 0 → ∃ u ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ, ⟪p u, v⟫_ℝ ≠ 0) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ v : V, ‖v‖ = 1 →
      ℓ₀ ≤ ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, ⟪p u, v⟫_ℝ ^ 2 := by
  set G : V → ℝ := fun v => ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, ⟪p u, v⟫_ℝ ^ 2
  have hG : Continuous G :=
    continuous_parametric_integral_of_continuous (f := fun v u => ⟪p u, v⟫_ℝ ^ 2)
      (by fun_prop) (isCompact_closedBall _ _)
  have hpos : ∀ v : V, v ≠ 0 → 0 < G v := by
    intro v hv
    obtain ⟨u₀, hu₀, hne⟩ := hind v hv
    have hcont : Continuous fun u => ⟪p u, v⟫_ℝ ^ 2 := by fun_prop
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun u => sq_nonneg _)
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
    have hopen : IsOpen ((Function.support fun u => ⟪p u, v⟫_ℝ ^ 2) ∩ ball 0 ρ) :=
      hcont.isOpen_support.inter isOpen_ball
    have hne' : ((Function.support fun u => ⟪p u, v⟫_ℝ ^ 2) ∩ ball 0 ρ).Nonempty :=
      ⟨u₀, by simpa [Function.mem_support] using hne, hu₀⟩
    exact (hopen.measure_pos volume hne').trans_le
      (measure_mono (Set.inter_subset_inter_right _ ball_subset_closedBall))
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    rw [Subsingleton.elim v 0, norm_zero] at hv; exact absurd hv zero_ne_one
  obtain ⟨v₀, hv₀⟩ : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨v₁, hv₁, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨v₀, hv₀⟩ hG.continuousOn
  have hv₁0 : v₁ ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv₁; exact zero_ne_one hv₁
  refine ⟨G v₁, hpos v₁ hv₁0, fun v hv => hmin (by simpa using hv)⟩

end GramPositive

section Asymptotic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The radius `r_n = (L log n / n)^{1/d}` of `lem:nliid`. -/
noncomputable def radius (d : ℕ) (L : ℝ) (n : ℕ) : ℝ := (L * log n / n) ^ ((d : ℝ)⁻¹)

/-- `r_n^d = L log n / n`. -/
lemma radius_pow {d : ℕ} (hd : d ≠ 0) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    radius d L n ^ d = L * log n / n := by
  unfold radius
  exact rpow_inv_natCast_pow (div_nonneg (mul_nonneg hL (log_natCast_nonneg n)) (Nat.cast_nonneg n)) hd

/-- `r_n → 0`. -/
lemma tendsto_radius {d : ℕ} (hd : d ≠ 0) (L : ℝ) : Tendsto (radius d L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => L * (log n / n)) atTop (𝓝 (L * 0)) := by
    refine (Tendsto.const_mul L ?_)
    have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    exact this.congr fun n => by simp
  rw [mul_zero] at h1
  have h2 : Tendsto (fun x : ℝ => x ^ ((d : ℝ)⁻¹)) (𝓝 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 ((d : ℝ)⁻¹) (Or.inr (by positivity))).tendsto
    rwa [zero_rpow (by positivity)] at this
  have := h2.comp h1
  refine this.congr fun n => ?_
  simp [radius, mul_div_assoc]

/-- **`lem:nliid` (random designs), for a general feature map.** Let `X 0, X 1, …` be independent points with law `ν`,
`c vol|_D ≤ ν ≤ C vol` (a density in `[c, C]` on `D`), `K₁ ⊆ D°` compact and nonempty, and let the features `p` satisfy
the bounds of `prob_not_regular_le`. There is `L₀` such that for every `L ≥ L₀`, with `r_n = (L log n/n)^{1/d}`,
Assumption `ass:nlregular` (i)–(ii) holds with probability tending to one (with `C₁ = constC₁ d C`,
`c₁ = constc₁ d c C ℓ₀ Bp a₀`). -/
theorem nliid_of_features [Nontrivial V] (hd : d ≠ 0)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ i, P.map (X i) = ν)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν) (hup : ν ≤ ENNReal.ofReal C • volume)
    {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) {Bp a₀ ℓ₀ : ℝ} (hBp : 0 < Bp) (ha₀ : 0 < a₀)
    (hℓ₀ : 0 < ℓ₀) (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp)
    (hshift : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ 1 / 4 → ∀ q : V,
      ∃ w : V, a₀ * ‖q‖ ≤ ‖w‖ ∧ ∀ u, ⟪p (u + s), q⟫_ℝ = ⟪p u, w⟫_ℝ)
    (hℓ : ∀ v : V, ‖v‖ = 1 → ℓ₀ ≤ ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ⟪p u, v⟫_ℝ ^ 2)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₁D : K₁ ⊆ interior D) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, Tendsto (fun n : ℕ => P.real {ω | ¬ (CountBound X n (radius d L n) (constC₁ d C) K₁ ω ∧
        GramBound X n (radius d L n) (constc₁ d c C ℓ₀ Bp a₀) K₁ p ω)}) atTop (𝓝 0) := by
  classical
  have hvb := vb_pos d
  obtain ⟨δ, hδ, hδD⟩ := hK₁.exists_cthickening_subset_open isOpen_interior hK₁D
  obtain ⟨R₀, hR₀⟩ := hK₁.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0 + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [le_max_right R₀ 0]
  set α : ℝ := C * vb d / 3 with hαdef
  set β : ℝ := c * ℓ₀ / Bp / 8 with hβdef
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  refine ⟨max (3 / α) (3 / β), fun L hL => ?_⟩
  have hLα : 3 ≤ α * L := by
    have := (le_max_left _ _).trans hL; rwa [div_le_iff₀' hα] at this
  have hLβ : 3 ≤ β * L := by
    have := (le_max_right _ _).trans hL; rwa [div_le_iff₀' hβ] at this
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hL)
  set ρ₀ : ℝ := 48 * Bp * C * vb d / (2 ^ d * c * ℓ₀)
  set M : ℝ := (9 * R) ^ d * (2 + (ρ₀ ^ finrank ℝ V + 1))
  -- eventual properties of `n`
  have hev_log : ∀ᶠ n : ℕ in atTop, 1 ≤ L * log n := by
    have := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / L)
    filter_upwards [this] with n hn
    simp only [Function.comp_apply] at hn
    rwa [div_le_iff₀' hL0] at hn
  have hev_r : ∀ᶠ n : ℕ in atTop, radius d L n < min 1 (δ / 2) :=
    (tendsto_order.1 (tendsto_radius hd L)).2 _ (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat M) (Filter.Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hev_log, hev_r, Filter.eventually_ge_atTop 2] with n hlog hrn hn2
  have hn1 : 1 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by positivity
  have hlogn : 0 < log n := by
    have : (1 : ℝ) < n := by exact_mod_cast hn2
    exact log_pos this
  set r := radius d L n with hrdef
  have hrd : r ^ d = L * log n / n := radius_pow hd hL0.le n
  have hr : 0 < r := by
    unfold r radius; positivity
  have hr1 : r ≤ 1 := (hrn.trans_le (min_le_left _ _)).le
  have hrδ : r ≤ δ / 2 := (hrn.trans_le (min_le_right _ _)).le
  -- `2^n r ≥ 1`
  have hK : 1 ≤ 2 ^ n * r := by
    by_contra hlt
    push Not at hlt
    have h1 : (2 ^ n * r) ^ d < 1 := pow_lt_one₀ (by positivity) hlt hd
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ n ≤ (2 ^ n) ^ d := le_self_pow₀ (one_le_pow₀ (by norm_num)) hd
    have h4 : 1 / (n : ℝ) ≤ r ^ d := by
      rw [hrd]; gcongr
    have : (1 : ℝ) ≤ (2 ^ n * r) ^ d := by
      rw [mul_pow]
      calc (1 : ℝ) = n * (1 / n) := by field_simp
        _ ≤ (2 ^ n) ^ d * r ^ d := by gcongr; exact h2.trans h3
    linarith
  -- the net
  set A : Set (EuclideanSpace ℝ (Fin d)) := {y | infDist y K₁ ≤ r}
  have hAR : A ⊆ closedBall 0 R := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hK₁.exists_infDist_eq_dist hK₁ne y
    have hy' : dist y x ≤ r := hxy ▸ hy
    have hx' := mem_closedBall.1 (hR₀ hx)
    rw [mem_closedBall]
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ r + R₀ := add_le_add hy' hx'
      _ ≤ R := by rw [hR]; linarith [le_max_left R₀ 0]
  obtain ⟨Z, hZA, hZcov, hZcard⟩ := exists_finite_net (by linarith : (0 : ℝ) ≤ R)
    (by positivity : 0 < r / 4) hAR
  have hZ : ∀ y, infDist y K₁ ≤ r → ∃ z ∈ Z, dist y z ≤ r / 4 := fun y hy => hZcov y hy
  have hZD : ∀ z ∈ Z, closedBall z (r / 2) ⊆ D := by
    intro z hz t ht
    have hzA : infDist z K₁ ≤ r := hZA hz
    obtain ⟨x, hx, hxz⟩ := hK₁.exists_infDist_eq_dist hK₁ne t
    apply interior_subset
    apply hδD
    refine mem_cthickening_of_dist_le t x δ K₁ hx ?_
    rw [← hxz]
    calc infDist t K₁ ≤ infDist z K₁ + dist t z := infDist_le_infDist_add_dist
      _ ≤ r + r / 2 := add_le_add hzA (mem_closedBall.1 ht)
      _ ≤ δ := by linarith
  have hmain := prob_not_regular_le (P := P) hind hm hlaw hc hC hlow hup hp hBp ha₀ hℓ₀ hpB hshift hℓ
    (K₁ := K₁) (by omega : 0 < n) hr hK hZ hZD
  refine hmain.trans ?_
  -- estimate the bound
  rw [finrank_euclideanSpace_fin] at hZcard
  have hcard : (Z.card : ℝ) ≤ (9 * R) ^ d * n := by
    refine hZcard.trans ?_
    have hRr : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    calc (1 + 2 * R / (r / 4)) ^ d ≤ (9 * R / r) ^ d := by
          gcongr
          have : 2 * R / (r / 4) = 8 * (R / r) := by field_simp; ring
          rw [this]; field_simp; linarith [hRr]
      _ = (9 * R) ^ d / r ^ d := div_pow _ _ _
      _ = (9 * R) ^ d * (n / (L * log n)) := by rw [hrd]; field_simp
      _ ≤ (9 * R) ^ d * n := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  have hexp3 : exp (-(3 * log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [exp_neg, show (3 : ℝ) * log n = log ((n : ℝ) ^ 3) by rw [log_pow]; norm_num,
      exp_log (by positivity), one_div]
  have he1 : exp (-(n * (C * vb d) * r ^ d) / 3) ≤ 1 / (n : ℝ) ^ 3 := by
    rw [← hexp3, exp_le_exp, hrd]
    have : n * (C * vb d) * (L * log n / n) / 3 = (α * L) * log n := by
      rw [hαdef]; field_simp
    rw [neg_div, this]
    nlinarith
  have he2 : exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8) ≤ 1 / (n : ℝ) ^ 3 := by
    rw [← hexp3, exp_le_exp, hrd]
    have : n * (c * ℓ₀) * (L * log n / n) / Bp / 8 = (β * L) * log n := by
      rw [hβdef]; field_simp
    rw [neg_div, this]
    nlinarith
  have hρ0 : 0 ≤ ρ₀ ^ finrank ℝ V + 1 := by positivity
  calc (Z.card : ℝ) * (n + 1) * exp (-(n * (C * vb d) * r ^ d) / 3) +
        Z.card * (ρ₀ ^ finrank ℝ V + 1) * exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8)
      ≤ ((9 * R) ^ d * n) * (n + 1) * (1 / (n : ℝ) ^ 3) +
        ((9 * R) ^ d * n) * (ρ₀ ^ finrank ℝ V + 1) * (1 / (n : ℝ) ^ 3) := by
        gcongr
    _ = (9 * R) ^ d * (((n + 1) / n) + (ρ₀ ^ finrank ℝ V + 1) / n) / n := by
        field_simp
    _ ≤ (9 * R) ^ d * (2 + (ρ₀ ^ finrank ℝ V + 1)) / n := by
        gcongr
        · rw [div_le_iff₀ hnr]; linarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]
        · exact div_le_self hρ0 (by exact_mod_cast hn1)

end Asymptotic

section Monomials

/-- Multi-indices `α ∈ {0,…,m}^d` of total degree `≤ m`: the index set of the monomials of degree `≤ m`. -/
abbrev Mono (d m : ℕ) := {α : Fin d → Fin (m + 1) // ∑ i, (α i : ℕ) ≤ m}

/-- The vector `P(u) = (u^α)_{|α| ≤ m}` of monomials of degree `≤ m` (the `P` of `ass:nlregular`). -/
noncomputable def monoVec (d m : ℕ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Mono d m) :=
  WithLp.toLp 2 (fun α => ∏ i, u i ^ (α.1 i : ℕ))

/-- `⟨P(u), v⟩ = ∑_α v_α u^α`. -/
lemma inner_monoVec (d m : ℕ) (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Mono d m)) :
    ⟪monoVec d m u, v⟫_ℝ = ∑ α, v α * ∏ i, u i ^ (α.1 i : ℕ) := by
  simp [monoVec, PiLp.inner_apply]

/-- A multi-index as an exponent `Fin d →₀ ℕ`. -/
noncomputable def Mono.toF {d m : ℕ} (α : Mono d m) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α.1 i : ℕ)

/-- Distinct multi-indices give distinct exponents. -/
lemma Mono.toF_injective {d m : ℕ} : Function.Injective (Mono.toF (d := d) (m := m)) := by
  intro α β h
  apply Subtype.ext
  funext i
  have := congrArg (fun f : Fin d →₀ ℕ => f i) h
  simp only [Mono.toF] at this
  exact Fin.ext (by simpa using this)

/-- The polynomial `∑_α v_α X^α` with coefficient vector `v`. -/
noncomputable def monoPoly {d m : ℕ} (v : EuclideanSpace ℝ (Mono d m)) : MvPolynomial (Fin d) ℝ :=
  ∑ α, MvPolynomial.monomial α.toF (v α)

/-- Evaluation of `monoPoly`. -/
lemma eval_monoPoly {d m : ℕ} (v : EuclideanSpace ℝ (Mono d m)) (x : Fin d → ℝ) :
    MvPolynomial.eval x (monoPoly v) = ∑ α, v α * ∏ i, x i ^ (α.1 i : ℕ) := by
  simp only [monoPoly, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

/-- Coefficients of `monoPoly`. -/
lemma coeff_monoPoly {d m : ℕ} (v : EuclideanSpace ℝ (Mono d m)) (β : Mono d m) :
    (monoPoly v).coeff β.toF = v β := by
  classical
  simp only [monoPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα; rw [ite_eq_right_iff.2 (fun h => absurd (Mono.toF_injective h).symm hα)]
  · simp

/-- **Monomials are linearly independent on every ball:** a nonzero coefficient vector gives a polynomial that does not
vanish identically on `B(0,ρ)` (a nonzero polynomial cannot vanish on a box, `MvPolynomial.funext_set`). -/
theorem monoVec_indep {d m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (v : EuclideanSpace ℝ (Mono d m)) (hv : v ≠ 0) :
    ∃ u ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ, ⟪monoVec d m u, v⟫_ℝ ≠ 0 := by
  by_contra! h
  apply hv
  set δ : ℝ := ρ / (d + 1)
  have hδ : 0 < δ := by positivity
  have hQ : monoPoly v = 0 := by
    refine MvPolynomial.funext_set (fun _ => Ioo (-δ) δ) (fun _ => Ioo_infinite (by linarith)) ?_
    intro x hx
    rw [map_zero, eval_monoPoly]
    have hxb : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈ ball 0 ρ := by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, sqrt_lt' hρ]
      have hxi : ∀ i, ‖x i‖ ^ 2 ≤ δ ^ 2 := fun i => by
        have := hx i (mem_univ i)
        rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq' this.1.le this.2.le
      calc ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 :=
            Finset.sum_le_sum fun i _ => hxi i
        _ = d * δ ^ 2 := by simp
        _ < ρ ^ 2 := by
            rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
            have : (0:ℝ) < ρ ^ 2 := by positivity
            have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
            have : (d : ℝ) < (d + 1) ^ 2 := by nlinarith
            nlinarith
    have := h _ hxb
    rw [inner_monoVec] at this
    simpa using this
  ext β
  rw [← coeff_monoPoly v β, hQ]
  simp

/-- The polynomial `u ↦ ⟨monoVec (u + s), q⟩`. -/
noncomputable def shiftPoly {d m : ℕ} (q : EuclideanSpace ℝ (Mono d m)) (s : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ α : Mono d m, MvPolynomial.C (q α) * ∏ i, (MvPolynomial.X i + MvPolynomial.C (s i)) ^ (α.1 i : ℕ)

/-- Evaluation of `shiftPoly`. -/
lemma eval_shiftPoly {d m : ℕ} (q : EuclideanSpace ℝ (Mono d m)) (s x : Fin d → ℝ) :
    MvPolynomial.eval x (shiftPoly q s) = ∑ α : Mono d m, q α * ∏ i, (x i + s i) ^ (α.1 i : ℕ) := by
  simp [shiftPoly]

/-- Shifting does not raise the degree. -/
lemma totalDegree_shiftPoly {d m : ℕ} (q : EuclideanSpace ℝ (Mono d m)) (s : Fin d → ℝ) :
    (shiftPoly q s).totalDegree ≤ m := by
  unfold shiftPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) α.2
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have : (MvPolynomial.X i + MvPolynomial.C (s i) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
  calc (α.1 i : ℕ) * (MvPolynomial.X i + MvPolynomial.C (s i) : MvPolynomial (Fin d) ℝ).totalDegree
      ≤ (α.1 i : ℕ) * 1 := Nat.mul_le_mul_left _ this
    _ = α.1 i := mul_one _

/-- **Shift-closedness of polynomials of degree `≤ m`:** `⟨P(u+s), q⟩ = ⟨P(u), w⟩` for some `w`. -/
theorem monoVec_shift {d m : ℕ} (s : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Mono d m)) :
    ∃ w : EuclideanSpace ℝ (Mono d m), ∀ u, ⟪monoVec d m (u + s), q⟫_ℝ = ⟪monoVec d m u, w⟫_ℝ := by
  classical
  set Q := shiftPoly q (fun i => s i)
  refine ⟨WithLp.toLp 2 fun β => Q.coeff β.toF, fun u => ?_⟩
  rw [inner_monoVec, inner_monoVec]
  have h1 : ∑ α : Mono d m, q α * ∏ i, (u + s) i ^ (α.1 i : ℕ) = MvPolynomial.eval (fun i => u i) Q := by
    rw [eval_shiftPoly]; simp
  rw [h1, MvPolynomial.eval_eq]
  have hsub : Q.support ⊆ Finset.univ.image (Mono.toF (d := d) (m := m)) := by
    intro γ hγ
    have hdeg := (MvPolynomial.le_totalDegree hγ).trans (totalDegree_shiftPoly q _)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    refine Finset.mem_image.2 ⟨⟨fun i => ⟨γ i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)).trans hdeg)⟩, by simpa using hdeg⟩,
      Finset.mem_univ _, ?_⟩
    ext i; simp [Mono.toF]
  rw [Finset.sum_subset hsub (fun γ _ hγ => by rw [MvPolynomial.notMem_support_iff.1 hγ, zero_mul]),
    Finset.sum_image (fun a _ b _ h => Mono.toF_injective h)]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Mono.toF]
  congr 1
  rw [Finset.prod_subset (Finset.subset_univ _)
    (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, pow_zero])]
  simp

end Monomials

section Constants

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continuous features are bounded on balls: `‖p u‖² ≤ B` for `‖u‖ ≤ R`, with `B > 0`. -/
lemma exists_sq_norm_bound {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u, ‖u‖ ≤ R → ‖p u‖ ^ 2 ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨M ^ 2 + 1, by positivity, fun u hu => ?_⟩
  have h := hM u (mem_closedBall_zero_iff.2 hu)
  have : ‖p u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

/-- **Coefficient distortion under a shift.** If `⟨p(u+s), q⟩ = ⟨p(u), w⟩` for all `u`, `‖s‖ ≤ 1/4`, `‖p‖² ≤ B₁` on the
unit ball and `∫_{B̄(0,1/2)} ⟨p,v⟩² ≥ ℓ₀` for unit `v`, then `ℓ₀ ‖q‖² ≤ vol(B̄(0,1/2)) B₁ ‖w‖²`. -/
lemma shift_coeff_lower {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) {B₁ ℓ₀ : ℝ}
    (hB₁ : ∀ u, ‖u‖ ≤ 1 → ‖p u‖ ^ 2 ≤ B₁)
    (hℓ : ∀ v : V, ‖v‖ = 1 → ℓ₀ ≤ ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ⟪p u, v⟫_ℝ ^ 2)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ ≤ 1 / 4) {q w : V}
    (hqw : ∀ u, ⟪p (u + s), q⟫_ℝ = ⟪p u, w⟫_ℝ) :
    ℓ₀ * ‖q‖ ^ 2 ≤
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) * B₁ * ‖w‖ ^ 2 := by
  set S := closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
  have hint : IntegrableOn (fun u => ⟪p u, q⟫_ℝ ^ 2) S :=
    (by fun_prop : Continuous fun u => ⟪p u, q⟫_ℝ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have h1 : ℓ₀ * ‖q‖ ^ 2 ≤ ∫ u in S, ⟪p u, q⟫_ℝ ^ 2 := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        inner_zero_right]; simp
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
    have h := hℓ (‖q‖⁻¹ • q) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    simp_rw [inner_smul_right, mul_pow] at h
    rw [integral_const_mul, inv_pow, le_inv_mul_iff₀ (by positivity)] at h
    linarith [mul_comm ℓ₀ (‖q‖ ^ 2)]
  have h2 : ∫ u in S, ⟪p u, q⟫_ℝ ^ 2 ≤ ∫ _u in S, B₁ * ‖w‖ ^ 2 := by
    refine setIntegral_mono_on hint (integrableOn_const (measure_closedBall_lt_top.ne))
      measurableSet_closedBall fun u hu => ?_
    have huv : ‖u - s‖ ≤ 1 := by
      have := norm_sub_le u s
      rw [mem_closedBall_zero_iff] at hu
      linarith
    have heq : ⟪p u, q⟫_ℝ = ⟪p (u - s), w⟫_ℝ := by rw [← hqw, sub_add_cancel]
    rw [heq]
    have hcs := abs_real_inner_le_norm (p (u - s)) w
    calc ⟪p (u - s), w⟫_ℝ ^ 2 = |⟪p (u - s), w⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖p (u - s)‖ * ‖w‖) ^ 2 := by gcongr
      _ = ‖p (u - s)‖ ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ B₁ * ‖w‖ ^ 2 := by gcongr; exact hB₁ _ huv
  rw [setIntegral_const, smul_eq_mul] at h2
  linarith

end Constants

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- **Lemma `lem:nliid` (random designs).** Let `X 0, X 1, …` be independent points of `ℝ^d` (`d ≥ 1`) with common law
`ν`, `c vol|_D ≤ ν ≤ C vol` (a density `ρ` with `c ≤ ρ ≤ C` on `D`, `0 < c ≤ C`), and let `K₁ ⊆ D°` be compact and
nonempty. For every degree `m` there are constants `C₁, c₁ > 0` and `L₀` such that for every `L ≥ L₀`, with
`r_n = (L log n / n)^{1/d}`, Assumption `ass:nlregular` holds with probability tending to one:
(i) every ball `B(y,ϱ)`, `dist(y,K₁) ≤ r_n`, `ϱ ≥ r_n`, contains at most `C₁ n ϱ^d` of the first `n` points;
(ii) for `x ∈ K₁`, `N_x ≥ c₁ n r_n^d` and the local Gram matrix `G_x` of the monomials of degree `≤ m` has
`λ_min(G_x) ≥ c₁`. -/
theorem nliid (hd : d ≠ 0) (m : ℕ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ i, P.map (X i) = ν)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν) (hup : ν ≤ ENNReal.ofReal C • volume)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₁D : K₁ ⊆ interior D) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∃ L₀ : ℝ, ∀ L ≥ L₀,
      Tendsto (fun n : ℕ => P.real {ω | ¬ (CountBound X n (radius d L n) C₁ K₁ ω ∧
        GramBound X n (radius d L n) c₁ K₁ (monoVec d m) ω)}) atTop (𝓝 0) := by
  have : Nonempty (Mono d m) := ⟨⟨fun _ => 0, by simp⟩⟩
  have hp : Continuous (monoVec d m) := by unfold monoVec; fun_prop
  obtain ⟨B₁, hB₁, hB₁b⟩ := exists_sq_norm_bound hp 1
  obtain ⟨ℓ₀, hℓ₀, hℓ⟩ := exists_gram_lower hp (ρ := 1 / 2)
    (fun v hv => monoVec_indep (by norm_num) v hv)
  set Vh : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hVh : 0 < Vh := ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num)).ne'
    measure_closedBall_lt_top.ne
  set a₀ : ℝ := sqrt (ℓ₀ / (Vh * B₁))
  have ha₀ : 0 < a₀ := sqrt_pos.2 (by positivity)
  have hpB : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 / 2 → ‖monoVec d m u‖ ^ 2 ≤ B₁ :=
    fun u hu => hB₁b u (by linarith)
  have hshift : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ 1 / 4 → ∀ q : EuclideanSpace ℝ (Mono d m),
      ∃ w, a₀ * ‖q‖ ≤ ‖w‖ ∧ ∀ u, ⟪monoVec d m (u + s), q⟫_ℝ = ⟪monoVec d m u, w⟫_ℝ := by
    intro s hs q
    obtain ⟨w, hw⟩ := monoVec_shift s q
    refine ⟨w, ?_, hw⟩
    have h := shift_coeff_lower hp hB₁b hℓ hs hw
    have h' : (ℓ₀ / (Vh * B₁)) * ‖q‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    calc a₀ * ‖q‖ = sqrt ((ℓ₀ / (Vh * B₁)) * ‖q‖ ^ 2) := by
          rw [sqrt_mul (by positivity), sqrt_sq (norm_nonneg _)]
      _ ≤ sqrt (‖w‖ ^ 2) := sqrt_le_sqrt h'
      _ = ‖w‖ := sqrt_sq (norm_nonneg _)
  refine ⟨constC₁ d C, constc₁ d c C ℓ₀ B₁ a₀, lt_max_of_lt_left one_pos, ?_, ?_⟩
  · have : 0 < constC₁ d C := lt_max_of_lt_left one_pos
    unfold constc₁; exact lt_min (by positivity) (by positivity)
  exact nliid_of_features hd hind hm hlaw hc hC hlow hup hp hB₁ ha₀ hℓ₀ hpB hshift hℓ hK₁ hK₁ne hK₁D

end Main

end AsymptoticStats.RandomDesign
