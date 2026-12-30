import Mathlib
import GaussianLean.Fourier.SmoothingZero_52s
import GaussianLean.Fourier.ContPathRegressors_52s

/-!
# (C1) of the continuous-path estimator: `a_j(k) = ẽ_j(k̂)|k|^{-γ_j}(1 + o(1))`

Companion paper (Castruccio 2026), proof of `thm:clt`, "Consequences" (C1): with `B_j(k) = ∫ b_j|χ̂(ω-k)|²`,
`a_j = B_j/B₀` and `ẽ_j = e_j/e₀`, `a_j(k) = |k|^{-γ_j}ẽ_j(k/|k|) + o(|k|^{-γ_j})`. This is the input of Lemma `lem:G`
(Riemann sums: the library's `cross_tendsto_ev` takes exactly this relative error) and of the slow variation of the
regressors (Step 2, item 2). Here it is derived from the **value** form of Assumption C
(`|b_j(ω) - ∑_i T_{ji}e_i(ω̂)|ω|^{-2β-γ_i}| ≤ C|ω|^{-2β-γ_{J+1}}` for `|ω| ≥ 1`, `T` unit upper triangular,
`e_i` continuous on the sphere, `e₀ > 0`), by the zeroth-order smoothing lemma (`smoothing_zero_52s`); no derivative
of `b_j` is used.

* `RelSmall_52s F q`: `F(k) = o(|k|^{-q})`; closure lemmas;
* `smoothB_homog_52s`: `B_{h}(k) = ‖χ̂‖² h(k) + o(|k|^{-q})` for a cut-off homogeneous term `h` of order `q`;
* `ContBasisValue_52s`: the value form of Assumption C;
* **`B_expansion_52s`**: `B_j(k) = ‖χ̂‖² e_j(k̂)|k|^{-2β-γ_j} + o(|k|^{-2β-γ_j})`;
* **`regressor_expansion_52s`** (C1): `a_j(k) - ẽ_j(k̂)|k|^{-γ_j} = o(|k|^{-γ_j})`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric
open scoped Topology

namespace GaussianLean.ContPathR52s

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `F(k) = o(|k|^{-q})` as `|k| → ∞`. -/
def RelSmall_52s (F : V → ℝ) (q : ℝ) : Prop :=
  ∀ δ > 0, ∃ R : ℝ, ∀ k : V, R ≤ ‖k‖ → |F k| ≤ δ * ‖k‖ ^ (-q)

namespace RelSmall_52s

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma add {F G : V → ℝ} {q : ℝ} (hF : RelSmall_52s F q) (hG : RelSmall_52s G q) :
    RelSmall_52s (fun k => F k + G k) q := by
  intro δ hδ
  obtain ⟨R1, h1⟩ := hF (δ / 2) (by positivity)
  obtain ⟨R2, h2⟩ := hG (δ / 2) (by positivity)
  refine ⟨max R1 R2, fun k hk => ?_⟩
  have a := h1 k ((le_max_left _ _).trans hk)
  have b := h2 k ((le_max_right _ _).trans hk)
  calc |F k + G k| ≤ |F k| + |G k| := abs_add_le _ _
    _ ≤ δ / 2 * ‖k‖ ^ (-q) + δ / 2 * ‖k‖ ^ (-q) := add_le_add a b
    _ = δ * ‖k‖ ^ (-q) := by ring

lemma const_mul {F : V → ℝ} {q : ℝ} (hF : RelSmall_52s F q) (c : ℝ) : RelSmall_52s (fun k => c * F k) q := by
  intro δ hδ
  obtain ⟨R, h⟩ := hF (δ / (|c| + 1)) (by positivity)
  refine ⟨R, fun k hk => ?_⟩
  rw [abs_mul]
  have hp : 0 ≤ ‖k‖ ^ (-q) := rpow_nonneg (norm_nonneg _) _
  calc |c| * |F k| ≤ |c| * (δ / (|c| + 1) * ‖k‖ ^ (-q)) := mul_le_mul_of_nonneg_left (h k hk) (abs_nonneg _)
    _ = (|c| / (|c| + 1)) * δ * ‖k‖ ^ (-q) := by ring
    _ ≤ 1 * δ * ‖k‖ ^ (-q) := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = δ * ‖k‖ ^ (-q) := by ring

lemma congr {F G : V → ℝ} {q : ℝ} (hF : RelSmall_52s F q) (h : ∃ R : ℝ, ∀ k : V, R ≤ ‖k‖ → F k = G k) :
    RelSmall_52s G q := by
  obtain ⟨R0, h0⟩ := h
  intro δ hδ
  obtain ⟨R, hR⟩ := hF δ hδ
  exact ⟨max R R0, fun k hk => by
    rw [← h0 k ((le_max_right _ _).trans hk)]; exact hR k ((le_max_left _ _).trans hk)⟩

lemma finset_sum {ι : Type*} (s : Finset ι) {F : ι → V → ℝ} {q : ℝ} (hF : ∀ i ∈ s, RelSmall_52s (F i) q) :
    RelSmall_52s (fun k => ∑ i ∈ s, F i k) q := by
  classical
  induction s using Finset.induction_on with
  | empty => intro δ hδ; exact ⟨0, fun k _ => by simp; positivity⟩
  | insert a s ha ih =>
    have h := (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    refine h.congr ⟨0, fun k _ => ?_⟩
    rw [Finset.sum_insert ha]

/-- A smaller order is a weaker statement. -/
lemma mono {F : V → ℝ} {q q' : ℝ} (hF : RelSmall_52s F q') (hq : q ≤ q') : RelSmall_52s F q := by
  intro δ hδ
  obtain ⟨R, h⟩ := hF δ hδ
  refine ⟨max R 1, fun k hk => (h k ((le_max_left _ _).trans hk)).trans ?_⟩
  have hk1 : 1 ≤ ‖k‖ := (le_max_right _ _).trans hk
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hk1 (by linarith)) hδ.le

/-- `O(|k|^{-q'})` with `q' > q` is `o(|k|^{-q})`. -/
lemma of_bigO {F : V → ℝ} {q q' C : ℝ} (hq : q < q') (h : ∃ R : ℝ, ∀ k : V, R ≤ ‖k‖ → |F k| ≤ C * ‖k‖ ^ (-q')) :
    RelSmall_52s F q := by
  obtain ⟨R0, h0⟩ := h
  intro δ hδ
  have hlim : Tendsto (fun r : ℝ => (|C| + 1) * r ^ (-(q' - q))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < q' - q)).const_mul (|C| + 1)
  obtain ⟨R1, h1⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max (max R0 R1) 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ ‖k‖ := (le_max_right _ _).trans hk
  have hk0 : 0 < ‖k‖ := by linarith
  have hR0 : R0 ≤ ‖k‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hR1 : R1 ≤ ‖k‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hsplit : ‖k‖ ^ (-q') = ‖k‖ ^ (-(q' - q)) * ‖k‖ ^ (-q) := by
    rw [← rpow_add hk0]; ring_nf
  have hpq : 0 ≤ ‖k‖ ^ (-q) := rpow_nonneg hk0.le _
  have hpq' : 0 ≤ ‖k‖ ^ (-(q' - q)) := rpow_nonneg hk0.le _
  calc |F k| ≤ C * ‖k‖ ^ (-q') := h0 k hR0
    _ ≤ (|C| + 1) * ‖k‖ ^ (-q') := by
        gcongr; linarith [le_abs_self C]
    _ = ((|C| + 1) * ‖k‖ ^ (-(q' - q))) * ‖k‖ ^ (-q) := by rw [hsplit]; ring
    _ ≤ δ * ‖k‖ ^ (-q) := mul_le_mul_of_nonneg_right (h1 _ hR1).le hpq

end RelSmall_52s

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma bracket_le_norm_52s {q : ℝ} (hq : 0 ≤ q) {k : V} (hk : 0 < ‖k‖) : (1 + ‖k‖) ^ (-q) ≤ ‖k‖ ^ (-q) :=
  rpow_le_rpow_of_nonpos hk (by linarith) (by linarith)

/-- **Smoothing a cut-off homogeneous term**: `∫ h(ω)|A(ω-k)|² = ‖A‖² h(k) + o(|k|^{-q})`. -/
theorem smoothB_homog_52s {e : V → ℝ} (he : ContinuousOn e (sphere (0 : V) 1)) {q : ℝ} (hq : 0 ≤ q)
    (hem : Measurable (homogCut_52s e q)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) :
    RelSmall_52s (fun k => locVar (homogCut_52s e q) A k - homogCut_52s e q k * ∫ η, ‖A η‖ ^ 2) q := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn he
  have hM' : ∀ y ∈ sphere (0 : V) 1, |e y| ≤ max M 0 := fun y hy => by
    have := hM y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hb := homogCut_bound_52s hq hM' (le_max_right _ _)
  have hs := smoothing_zero_52s hq hem.aestronglyMeasurable hb (relCont_homog_52s he hq) hA hAc
  intro δ hδ
  obtain ⟨R, hR⟩ := hs δ hδ
  refine ⟨max R 1, fun k hk => (hR k ((le_max_left _ _).trans hk)).trans ?_⟩
  have hk0 : 0 < ‖k‖ := by linarith [le_max_right R 1, hk]
  exact mul_le_mul_of_nonneg_left (bracket_le_norm_52s hq hk0) hδ.le

/-- **Assumption C, value form** (with Assumption A for `b₀`): a unit upper-triangular `T`, direction functions `e_i`
continuous on the sphere, `e₀ > 0`, and `|b_j(ω) - ∑_i T_{ji}e_i(ω̂)|ω|^{-2β-γ_i}| ≤ C|ω|^{-2β-γR}` for `|ω| ≥ 1`. -/
structure ContBasisValue_52s {J : ℕ} (b : Fin (J + 1) → V → ℝ) (e : Fin (J + 1) → V → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  b_meas : ∀ j, Measurable (b j)
  b_bdd : ∃ M, ∀ j ω, |b j ω| ≤ M
  e_cont : ∀ j, ContinuousOn (e j) (sphere 0 1)
  e0_pos : ∀ y ∈ sphere (0 : V) 1, 0 < e 0 y
  beta_nonneg : 0 ≤ β
  gamma_zero : γ 0 = 0
  gamma_mono : StrictMono γ
  gammaR : ∀ j, γ j < γR
  expansion : ∃ (T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) (C : ℝ), (∀ j, T j j = 1) ∧
    (∀ i j, i < j → T j i = 0) ∧ ∀ j, ∀ ω : V, 1 ≤ ‖ω‖ →
      |b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω| ≤ C * ‖ω‖ ^ (-(2 * β + γR))

omit [FiniteDimensional ℝ V] in
lemma measurable_homogCut_52s {e : V → ℝ} (he : ContinuousOn e (sphere 0 1)) (q : ℝ) :
    Measurable (homogCut_52s e q) := by
  classical
  have hS : MeasurableSet {ω : V | 1 ≤ ‖ω‖} := measurableSet_le measurable_const measurable_norm
  have e1 : homogCut_52s e q = {ω : V | 1 ≤ ‖ω‖}.piecewise (fun ω => e (‖ω‖⁻¹ • ω) * ‖ω‖ ^ (-q)) 0 := by
    funext ω; simp [homogCut_52s, Set.piecewise]
  rw [e1]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hS
  have hne : ∀ ω ∈ {ω : V | 1 ≤ ‖ω‖}, ‖ω‖ ≠ 0 := fun ω hω => by
    have : (1 : ℝ) ≤ ‖ω‖ := hω; linarith
  have hmaps : Set.MapsTo (fun ω : V => ‖ω‖⁻¹ • ω) {ω : V | 1 ≤ ‖ω‖} (sphere 0 1) := fun ω hω => by
    have h0 : 0 < ‖ω‖ := by have : (1 : ℝ) ≤ ‖ω‖ := hω; linarith
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
  refine (he.comp ((continuous_norm.continuousOn.inv₀ hne).smul continuousOn_id) hmaps).mul ?_
  exact continuousOn_id.norm.rpow_const fun ω hω => Or.inl (hne ω hω)

namespace ContBasisValue_52s

variable {J : ℕ} {b : Fin (J + 1) → V → ℝ} {e : Fin (J + 1) → V → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (H : ContBasisValue_52s b e β γ γR)
include H

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma gamma_nonneg (j : Fin (J + 1)) : 0 ≤ γ j := by
  rw [← H.gamma_zero]; exact H.gamma_mono.monotone (Fin.zero_le j)

/-- **`B_j(k) = ‖A‖² e_j(k̂)|k|^{-2β-γ_j} + o(|k|^{-2β-γ_j})`.** -/
theorem B_expansion_52s {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (j : Fin (J + 1)) :
    RelSmall_52s (fun k => locVar (b j) A k - (∫ η, ‖A η‖ ^ 2) * homogCut_52s (e j) (2 * β + γ j) k)
      (2 * β + γ j) := by
  obtain ⟨T, C, hT1, hT0, hexp⟩ := H.expansion
  obtain ⟨Mb, hMb⟩ := H.b_bdd
  set W0 : ℝ := ∫ η, ‖A η‖ ^ 2
  have hγ := H.gamma_nonneg
  -- bounds on the homogeneous terms
  have hEb : ∀ i, ∃ M, 0 ≤ M ∧ ∀ ω, |homogCut_52s (e i) (2 * β + γ i) ω| ≤ M * (1 + ‖ω‖) ^ (-(2 * β + γ i)) := by
    intro i
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn (H.e_cont i)
    have hM' : ∀ y ∈ sphere (0 : V) 1, |e i y| ≤ max M 0 := fun y hy => by
      have := hM y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    exact ⟨max M 0 * 2 ^ (2 * β + γ i), by positivity,
      homogCut_bound_52s (by linarith [H.beta_nonneg, hγ i]) hM' (le_max_right _ _)⟩
  have hhm : ∀ i, Measurable (homogCut_52s (e i) (2 * β + γ i)) := fun i =>
    measurable_homogCut_52s (H.e_cont i) _
  -- bounded homogeneous terms (for linearity)
  have hEbdd : ∀ i, ∃ M, ∀ ω, |homogCut_52s (e i) (2 * β + γ i) ω| ≤ M := by
    intro i
    obtain ⟨M, hM0, hM⟩ := hEb i
    refine ⟨M, fun ω => (hM ω).trans ?_⟩
    have : (1 + ‖ω‖) ^ (-(2 * β + γ i)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [H.beta_nonneg, hγ i])
    nlinarith [rpow_nonneg (show (0 : ℝ) ≤ 1 + ‖ω‖ by positivity) (-(2 * β + γ i))]
  choose ME hME using hEbdd
  set MEmax : ℝ := ∑ i, |ME i|
  have hMEmax : ∀ i ω, |homogCut_52s (e i) (2 * β + γ i) ω| ≤ MEmax := fun i ω =>
    (hME i ω).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |ME i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  -- the remainder `b_j - ∑_i T_{ji} h_i` is `O((1+|ω|)^{-2β-γR})` everywhere
  set Rj : V → ℝ := fun ω => b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω
  have hRj : ∃ C', ∀ ω, |Rj ω| ≤ C' * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
    set MT : ℝ := ∑ i, |T j i|
    refine ⟨max C 0 * 2 ^ (2 * β + γR) + (|Mb| + MT * MEmax) * 2 ^ (2 * β + γR), fun ω => ?_⟩
    have hqR : 0 ≤ 2 * β + γR := by linarith [H.beta_nonneg, hγ j, H.gammaR j]
    have hbr : 0 < (1 + ‖ω‖) ^ (-(2 * β + γR)) := rpow_pos_of_pos (by positivity) _
    by_cases hω : 1 ≤ ‖ω‖
    · have h1 := hexp j ω hω
      have h2 := norm_rpow_neg_le_bracket_52s hqR hω
      have hA0 : 0 ≤ (|Mb| + MT * MEmax) * 2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
        have : 0 ≤ MT := Finset.sum_nonneg fun i _ => abs_nonneg _
        have : 0 ≤ MEmax := Finset.sum_nonneg fun i _ => abs_nonneg _
        positivity
      calc |Rj ω| ≤ C * ‖ω‖ ^ (-(2 * β + γR)) := h1
        _ ≤ max C 0 * ‖ω‖ ^ (-(2 * β + γR)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (norm_nonneg _) _)
        _ ≤ max C 0 * (2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR))) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ ≤ _ := by nlinarith
    · push Not at hω
      have hsum : |∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω| ≤ MT * MEmax := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hMEmax i ω) (abs_nonneg _)
      have hb2 : 1 ≤ 2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
        have h1 : (2 : ℝ) ^ (-(2 * β + γR)) ≤ (1 + ‖ω‖) ^ (-(2 * β + γR)) :=
          rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        have h2 : (0 : ℝ) < 2 ^ (2 * β + γR) := by positivity
        calc (1 : ℝ) = 2 ^ (2 * β + γR) * 2 ^ (-(2 * β + γR)) := by
              rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ h2.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2.le
      have hR1 : |Rj ω| ≤ |Mb| + MT * MEmax :=
        (abs_sub _ _).trans (add_le_add ((hMb j ω).trans (le_abs_self _)) hsum)
      have hnn : 0 ≤ |Mb| + MT * MEmax := le_trans (abs_nonneg _) hR1
      have : 0 ≤ max C 0 * 2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by positivity
      calc |Rj ω| ≤ (|Mb| + MT * MEmax) * 1 := by rw [mul_one]; exact hR1
        _ ≤ (|Mb| + MT * MEmax) * (2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR))) :=
            mul_le_mul_of_nonneg_left hb2 hnn
        _ ≤ _ := by nlinarith
  obtain ⟨C', hC'⟩ := hRj
  -- linearity: `B_j = ∑_i T_{ji} B_{h_i} + B_{R_j}`
  have hlin : ∀ k, locVar (b j) A k =
      ∑ i, T j i * locVar (homogCut_52s (e i) (2 * β + γ i)) A k + locVar Rj A k := by
    intro k
    have h := locVar_sub_sum_52s (fun i => homogCut_52s (e i) (2 * β + γ i)) (T j)
      (H.b_meas j).aestronglyMeasurable (fun i => (hhm i).aestronglyMeasurable)
      (M := max Mb MEmax) (fun ω => (hMb j ω).trans (le_max_left _ _))
      (fun i ω => (hMEmax i ω).trans (le_max_right _ _)) hA hAc k
    simp only [Rj]
    linarith
  -- the three pieces
  have hP1 : RelSmall_52s (fun k => ∑ i, T j i * (locVar (homogCut_52s (e i) (2 * β + γ i)) A k -
      homogCut_52s (e i) (2 * β + γ i) k * W0)) (2 * β + γ j) := by
    refine RelSmall_52s.finset_sum _ fun i _ => ?_
    by_cases hij : i < j
    · refine (show RelSmall_52s (fun _ => (0 : ℝ)) (2 * β + γ j) from fun δ hδ =>
        ⟨0, fun k _ => by simp; positivity⟩).congr ⟨0, fun k _ => by simp [hT0 i j hij]⟩
    · push Not at hij
      have hγij : γ j ≤ γ i := H.gamma_mono.monotone hij
      exact ((smoothB_homog_52s (H.e_cont i) (by linarith [H.beta_nonneg, hγ i]) (hhm i) hA hAc).mono
        (by linarith)).const_mul (T j i)
  have hP2 : RelSmall_52s (fun k => W0 * ∑ i ∈ Finset.univ.erase j,
      T j i * homogCut_52s (e i) (2 * β + γ i) k) (2 * β + γ j) := by
    refine RelSmall_52s.const_mul ?_ W0
    refine RelSmall_52s.finset_sum _ fun i hi => ?_
    have hine : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hij : i < j
    · refine (show RelSmall_52s (fun _ => (0 : ℝ)) (2 * β + γ j) from fun δ hδ =>
        ⟨0, fun k _ => by simp; positivity⟩).congr ⟨0, fun k _ => by simp [hT0 i j hij]⟩
    · have hji : j < i := lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hine)
      have hγji : γ j < γ i := H.gamma_mono hji
      obtain ⟨M, hM0, hM⟩ := hEb i
      refine (RelSmall_52s.of_bigO (q' := 2 * β + γ i) (C := M) (by linarith) ⟨1, fun k hk => ?_⟩).const_mul
        (T j i)
      exact (hM k).trans (mul_le_mul_of_nonneg_left (bracket_le_norm_52s (by linarith [H.beta_nonneg, hγ i])
        (by linarith)) hM0)
  have hP3 : RelSmall_52s (fun k => locVar Rj A k) (2 * β + γ j) := by
    have hb := abs_locVar_le_of_decay_52s hC' hA hAc
    have hlt : 2 * β + γ j < 2 * β + γR := by linarith [H.gammaR j]
    refine RelSmall_52s.of_bigO (q' := 2 * β + γR)
      (C := C' * ∫ η : V, (1 + ‖η‖) ^ |2 * β + γR| * ‖A η‖ ^ 2) hlt ⟨1, fun k hk => ?_⟩
    refine (hb k).trans ?_
    have hW : 0 ≤ C' * ∫ η : V, (1 + ‖η‖) ^ |2 * β + γR| * ‖A η‖ ^ 2 := by
      have hC'0 : 0 ≤ C' := by
        have h := (abs_nonneg _).trans (hC' 0)
        have hp : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β + γR)) := rpow_pos_of_pos (by positivity) _
        nlinarith
      exact mul_nonneg hC'0 (integral_nonneg fun η => mul_nonneg (rpow_nonneg (by positivity) _) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (bracket_le_norm_52s (by linarith [H.beta_nonneg, hγ j, H.gammaR j])
      (by linarith)) hW
  refine ((hP1.add hP2).add hP3).congr ⟨0, fun k _ => ?_⟩
  rw [hlin k, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hT1 j]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hT1 j]
  ring_nf

/-- **(C1)**: `a_j(k) = B_j(k)/B₀(k) = ẽ_j(k̂)|k|^{-γ_j} + o(|k|^{-γ_j})`, `ẽ_j = e_j/e₀`, for a window `A ≢ 0`. -/
theorem regressor_expansion_52s {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
    (j : Fin (J + 1)) :
    RelSmall_52s (fun k => locVar (b j) A k / locVar (b 0) A k -
      e j (‖k‖⁻¹ • k) / e 0 (‖k‖⁻¹ • k) * ‖k‖ ^ (-γ j)) (γ j) := by
  set W0 : ℝ := ∫ η, ‖A η‖ ^ 2
  have hW0 : 0 < W0 := by
    obtain ⟨η₀, hη₀⟩ := hA0
    simpa using integral_weight_normSq_pos hA hAc hη₀ 0
  have hcomp := isCompact_sphere (0 : V) 1
  -- `e₀ ≥ c_e > 0` on the sphere, `|e_j|, |e₀| ≤ M_e`
  have hne : (sphere (0 : V) 1).Nonempty ∨ (sphere (0 : V) 1) = ∅ := Set.eq_empty_or_nonempty _ |>.symm
  obtain ⟨ce, hce, hce'⟩ : ∃ ce : ℝ, 0 < ce ∧ ∀ y ∈ sphere (0 : V) 1, ce ≤ e 0 y := by
    rcases (sphere (0 : V) 1).eq_empty_or_nonempty with hemp | hnon
    · exact ⟨1, one_pos, fun y hy => by simp [hemp] at hy⟩
    · obtain ⟨y0, hy0, hmin⟩ := hcomp.exists_isMinOn hnon (H.e_cont 0)
      exact ⟨e 0 y0, H.e0_pos y0 hy0, fun y hy => hmin hy⟩
  obtain ⟨Me, hMe⟩ : ∃ Me : ℝ, 0 ≤ Me ∧ ∀ y ∈ sphere (0 : V) 1, |e j y| ≤ Me ∧ |e 0 y| ≤ Me := by
    obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn (H.e_cont j)
    obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn (H.e_cont 0)
    refine ⟨max (max M1 M2) 0, le_max_right _ _, fun y hy => ⟨?_, ?_⟩⟩
    · have := hM1 y hy; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have := hM2 y hy; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hMe0, hMe⟩ := And.intro hMe.1 hMe.2
  have hBj := H.B_expansion_52s hA hAc j
  have hB0 := H.B_expansion_52s hA hAc 0
  rw [H.gamma_zero, add_zero] at hB0
  intro δ hδ
  -- choose the smallness of the two errors
  set δ' : ℝ := min (W0 * ce / 2) (δ * (W0 * ce ^ 2 / 2) / (2 * Me + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨Rj, hRj⟩ := hBj δ' hδ'
  obtain ⟨R0, hR0⟩ := hB0 δ' hδ'
  refine ⟨max (max Rj R0) 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ ‖k‖ := (le_max_right _ _).trans hk
  have hk0 : 0 < ‖k‖ := by linarith
  set u : V := ‖k‖⁻¹ • k
  have hu : u ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk0), inv_mul_cancel₀ hk0.ne']
  have hcut : ∀ q, homogCut_52s (e j) q k = e j u * ‖k‖ ^ (-q) := fun q => by
    simp [homogCut_52s, hk1, u]
  have hcut0 : ∀ q, homogCut_52s (e 0) q k = e 0 u * ‖k‖ ^ (-q) := fun q => by
    simp [homogCut_52s, hk1, u]
  have h1 := hRj k ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
  have h0 := hR0 k ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  simp only [hcut] at h1
  simp only [hcut0] at h0
  set xj := locVar (b j) A k - W0 * (e j u * ‖k‖ ^ (-(2 * β + γ j)))
  set x0 := locVar (b 0) A k - W0 * (e 0 u * ‖k‖ ^ (-(2 * β)))
  have hpb : 0 < ‖k‖ ^ (-(2 * β)) := rpow_pos_of_pos hk0 _
  have hpg : 0 < ‖k‖ ^ (-γ j) := rpow_pos_of_pos hk0 _
  have hsplit : ‖k‖ ^ (-(2 * β + γ j)) = ‖k‖ ^ (-γ j) * ‖k‖ ^ (-(2 * β)) := by
    rw [← rpow_add hk0]; ring_nf
  have he0 : ce ≤ e 0 u := hce' u hu
  have he0p : 0 < e 0 u := lt_of_lt_of_le hce he0
  have hδ'1 : δ' ≤ W0 * ce / 2 := min_le_left _ _
  have hδ'2 : δ' ≤ δ * (W0 * ce ^ 2 / 2) / (2 * Me + 1) := min_le_right _ _
  -- lower bound on `B₀`
  have hB0low : W0 * ce / 2 * ‖k‖ ^ (-(2 * β)) ≤ locVar (b 0) A k := by
    have : -(δ' * ‖k‖ ^ (-(2 * β))) ≤ x0 := by have := neg_abs_le x0; linarith
    have hx : W0 * ce * ‖k‖ ^ (-(2 * β)) ≤ W0 * (e 0 u * ‖k‖ ^ (-(2 * β))) := by
      have := mul_le_mul_of_nonneg_right he0 hpb.le
      nlinarith
    nlinarith
  have hB0p : 0 < locVar (b 0) A k := lt_of_lt_of_le (by positivity) hB0low
  -- the difference
  have e1 : locVar (b j) A k / locVar (b 0) A k - e j u / e 0 u * ‖k‖ ^ (-γ j) =
      (xj * e 0 u - e j u * ‖k‖ ^ (-γ j) * x0) / (locVar (b 0) A k * e 0 u) := by
    have hgen : ∀ Bj B0 ej e0 pg : ℝ, B0 ≠ 0 → e0 ≠ 0 →
        Bj / B0 - ej / e0 * pg = (Bj * e0 - ej * pg * B0) / (B0 * e0) := by
      intro Bj B0 ej e0 pg h1 h2; field_simp
    rw [hgen _ _ _ _ _ hB0p.ne' he0p.ne']
    congr 1
    have hj : locVar (b j) A k = xj + W0 * (e j u * (‖k‖ ^ (-γ j) * ‖k‖ ^ (-(2 * β)))) := by
      simp only [xj, hsplit]; ring
    have h0' : locVar (b 0) A k = x0 + W0 * (e 0 u * ‖k‖ ^ (-(2 * β))) := by simp only [x0]; ring
    rw [hj, h0']
    ring
  show |locVar (b j) A k / locVar (b 0) A k - e j u / e 0 u * ‖k‖ ^ (-γ j)| ≤ δ * ‖k‖ ^ (-γ j)
  rw [e1, abs_div, abs_of_pos (mul_pos hB0p he0p), div_le_iff₀ (mul_pos hB0p he0p)]
  have hnum : |xj * e 0 u - e j u * ‖k‖ ^ (-γ j) * x0| ≤ (2 * Me) * δ' * ‖k‖ ^ (-γ j) * ‖k‖ ^ (-(2 * β)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpg]
    have a1 : |xj| * |e 0 u| ≤ δ' * (‖k‖ ^ (-γ j) * ‖k‖ ^ (-(2 * β))) * Me := by
      rw [← hsplit]; exact mul_le_mul h1 (hMe u hu).2 (abs_nonneg _) (by positivity)
    have a2 : |e j u| * ‖k‖ ^ (-γ j) * |x0| ≤ Me * ‖k‖ ^ (-γ j) * (δ' * ‖k‖ ^ (-(2 * β))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hMe u hu).1 hpg.le) h0 (abs_nonneg _) (by positivity)
    nlinarith
  refine hnum.trans ?_
  have hden : W0 * ce / 2 * ‖k‖ ^ (-(2 * β)) * ce ≤ locVar (b 0) A k * e 0 u :=
    mul_le_mul hB0low he0 hce.le hB0p.le
  have key : (2 * Me) * δ' ≤ δ * (W0 * ce ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left hδ'2 (by positivity : (0 : ℝ) ≤ 2 * Me + 1)
    rw [mul_div_cancel₀ _ (by positivity : (2 * Me + 1 : ℝ) ≠ 0)] at this
    nlinarith
  calc (2 * Me) * δ' * ‖k‖ ^ (-γ j) * ‖k‖ ^ (-(2 * β))
      ≤ δ * (W0 * ce ^ 2 / 2) * ‖k‖ ^ (-γ j) * ‖k‖ ^ (-(2 * β)) := by gcongr
    _ = δ * ‖k‖ ^ (-γ j) * (W0 * ce / 2 * ‖k‖ ^ (-(2 * β)) * ce) := by ring
    _ ≤ δ * ‖k‖ ^ (-γ j) * (locVar (b 0) A k * e 0 u) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

end ContBasisValue_52s

end GaussianLean.ContPathR52s
