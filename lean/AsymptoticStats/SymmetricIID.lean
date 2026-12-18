import AsymptoticStats.MonotoneNormalizedAS

/-!
# Symmetric functions of i.i.d. points: Efron–Stein and Hewitt–Savage (named inputs), permutation invariance

For an i.i.d. sequence `U_0, U_1, … : Ω → E`, write `T_n(ω) = {U_i(ω) : i < n}` (`ptSet`). Neither the Efron–Stein
inequality nor the Hewitt–Savage zero–one law is in Mathlib; both are stated here as **named inputs** with their
exact content:

* `EfronSteinSymm`: for every `F : Set E → ℝ` with `u ↦ F(T_n(u))` measurable and `F(T_n) ∈ L²`, `Var F(T_n) ≤ n E(F(T_n) - F(T_{n-1}))²`
  (Efron–Stein `Var Z ≤ ∑_i E(Z - Z_{(i)})²` with `Z_{(i)} = F({U_j : j < n, j ≠ i})`, which does not depend on `U_i`;
  each term equals `E(F(T_n) - F(T_{n-1}))²` by exchangeability);
* `HewittSavage`: a measurable function of the sequence invariant under finite permutations is a.s. constant.

Proved (class 1):
* `ptSet_succ`: `T_{n+1} = insert U_n T_n`;
* `image_perm_Iio`, `limsup_perm_invariant`: for a permutation `σ` fixing every `i ≥ m`, `T_n(u ∘ σ) = T_n(u)` for
  `n ≥ m`, hence every `limsup_n`, `liminf_n` of a function of `T_n` is invariant (exchangeable);
* `ae_const_limsup_liminf`: with `HewittSavage`, `limsup_n G(T_n)/c_n` and `liminf_n G(T_n)/c_n` are a.s. constant;
* `limsup_liminf_mem_Icc`: values in `[0,M]` have `limsup`, `liminf` in `[0,M]`;
* `tendsto_iff_of_ae_limsup_liminf_eq`, `tendsto_measure_of_sameLaw`: convergence
  transfer between a bounded random sequence and its mean when their `limsup`/`liminf` agree a.s.
-/

open MeasureTheory Filter Topology ProbabilityTheory

namespace AsymptoticStats

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The set of the first `n` points, `T_n = {u_i : i < n}`. -/
def ptSet (u : ℕ → E) (n : ℕ) : Set E := u '' Set.Iio n

lemma ptSet_succ (u : ℕ → E) (n : ℕ) : ptSet u (n + 1) = insert (u n) (ptSet u n) := by
  have : Set.Iio (n + 1) = insert n (Set.Iio n) := by ext i; simp [Nat.lt_succ_iff_lt_or_eq]
  rw [ptSet, this, Set.image_insert_eq]; rfl

/-- **Named input: Efron–Stein inequality for symmetric functions of i.i.d. points.** -/
def EfronSteinSymm (P : Measure Ω) (U : ℕ → Ω → E) : Prop :=
  (∀ i, Measurable (U i)) → iIndepFun U P → (∀ i, IdentDistrib (U i) (U 0) P P) →
    ∀ F : Set E → ℝ, (∀ n, Measurable fun u : ℕ → E => F (ptSet u n)) →
      (∀ n, MemLp (fun ω => F (ptSet (fun i => U i ω) n)) 2 P) →
      ∀ n : ℕ, 1 ≤ n → variance (fun ω => F (ptSet (fun i => U i ω) n)) P ≤
        n * ∫ ω, (F (ptSet (fun i => U i ω) n) - F (ptSet (fun i => U i ω) (n - 1))) ^ 2 ∂P

/-- **Named input: Hewitt–Savage zero–one law** (in the form used): a measurable `F : (ℕ → E) → ℝ` invariant under
every permutation of `ℕ` fixing all `i ≥ m` for some `m` is a.s. constant along an i.i.d. sequence. -/
def HewittSavage (P : Measure Ω) (U : ℕ → Ω → E) : Prop :=
  (∀ i, Measurable (U i)) → iIndepFun U P → (∀ i, IdentDistrib (U i) (U 0) P P) →
    ∀ F : (ℕ → E) → ℝ, Measurable F →
      (∀ σ : Equiv.Perm ℕ, (∃ m, ∀ i, m ≤ i → σ i = i) → ∀ u, F (u ∘ σ) = F u) →
        ∃ c : ℝ, ∀ᵐ ω ∂P, F (fun i => U i ω) = c

/-- A permutation fixing every `i ≥ m` maps `{i < n}` onto itself for `n ≥ m`. -/
lemma image_perm_Iio (σ : Equiv.Perm ℕ) {m : ℕ} (hσ : ∀ i, m ≤ i → σ i = i) {n : ℕ} (hn : m ≤ n) :
    σ '' Set.Iio n = Set.Iio n := by
  have key : ∀ τ : Equiv.Perm ℕ, (∀ i, m ≤ i → τ i = i) → ∀ i < n, τ i < n := by
    intro τ hτ i hi
    by_cases hmi : m ≤ i
    · rw [hτ i hmi]; exact hi
    · by_contra h
      have h1 : τ (τ i) = τ i := hτ _ (by omega)
      have := τ.injective h1
      omega
  have hσ' : ∀ i, m ≤ i → σ.symm i = i := fun i hi => by
    conv_lhs => rw [← hσ i hi]
    exact σ.symm_apply_apply i
  ext j
  simp only [Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact key σ hσ i hi
  · intro hj; exact ⟨σ.symm j, key σ.symm hσ' j hj, σ.apply_symm_apply j⟩

lemma ptSet_perm (u : ℕ → E) (σ : Equiv.Perm ℕ) {m : ℕ} (hσ : ∀ i, m ≤ i → σ i = i) {n : ℕ} (hn : m ≤ n) :
    ptSet (u ∘ σ) n = ptSet u n := by
  rw [ptSet, ptSet, Set.image_comp, image_perm_Iio σ hσ hn]

/-- `limsup_n G(T_n)/c_n` and `liminf_n G(T_n)/c_n` are invariant under finite permutations. -/
lemma limsup_perm_invariant (G : Set E → ℝ) (c : ℕ → ℝ) (σ : Equiv.Perm ℕ) (hσ : ∃ m, ∀ i, m ≤ i → σ i = i)
    (u : ℕ → E) :
    limsup (fun n => G (ptSet (u ∘ σ) n) / c n) atTop = limsup (fun n => G (ptSet u n) / c n) atTop ∧
    liminf (fun n => G (ptSet (u ∘ σ) n) / c n) atTop = liminf (fun n => G (ptSet u n) / c n) atTop := by
  obtain ⟨m, hm⟩ := hσ
  have hev : (fun n => G (ptSet (u ∘ σ) n) / c n) =ᶠ[atTop] fun n => G (ptSet u n) / c n := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [ptSet_perm u σ hm hn]
  exact ⟨limsup_congr hev, liminf_congr hev⟩

/-- **Exchangeable limits are a.s. constant** (from `HewittSavage`). -/
theorem ae_const_limsup_liminf {P : Measure Ω} {U : ℕ → Ω → E} (hHS : HewittSavage P U)
    (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (G : Set E → ℝ) (c : ℕ → ℝ) (hG : ∀ n, Measurable fun u : ℕ → E => G (ptSet u n)) :
    (∃ L, ∀ᵐ ω ∂P, limsup (fun n => G (ptSet (fun i => U i ω) n) / c n) atTop = L) ∧
    (∃ L, ∀ᵐ ω ∂P, liminf (fun n => G (ptSet (fun i => U i ω) n) / c n) atTop = L) := by
  have hm : ∀ n, Measurable fun u : ℕ → E => G (ptSet u n) / c n := fun n => (hG n).div_const _
  exact ⟨hHS hUm hind hid _ (Measurable.limsup hm) fun σ hσ u => (limsup_perm_invariant G c σ hσ u).1,
    hHS hUm hind hid _ (Measurable.liminf hm) fun σ hσ u => (limsup_perm_invariant G c σ hσ u).2⟩

variable {x y : ℕ → ℝ} {M L : ℝ}

/-- Values in `[0,M]` have `limsup`, `liminf` in `[0,M]`. -/
lemma limsup_liminf_mem_Icc (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M) :
    (0 ≤ limsup x atTop ∧ limsup x atTop ≤ M) ∧ (0 ≤ liminf x atTop ∧ liminf x atTop ≤ M) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop x := isBoundedUnder_of ⟨M, fun n => (hx n).2⟩
  have hb' : IsBoundedUnder (· ≥ ·) atTop x := isBoundedUnder_of ⟨0, fun n => (hx n).1⟩
  have h1 : liminf x atTop ≤ limsup x atTop := liminf_le_limsup hb hb'
  have h2 : limsup x atTop ≤ M :=
    limsup_le_of_le hb'.isCoboundedUnder_flip (Eventually.of_forall fun n => (hx n).2)
  have h3 : 0 ≤ liminf x atTop :=
    le_liminf_of_le hb.isCoboundedUnder_flip (Eventually.of_forall fun n => (hx n).1)
  exact ⟨⟨h3.trans h1, h2⟩, h3, h1.trans h2⟩

/-- If `x` (in `[0,M]`) has the same `limsup` and `liminf` as `y` and `y → L`, then `x → L`. -/
lemma tendsto_of_limsup_liminf_eq (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M)
    (h : limsup x atTop = limsup y atTop ∧ liminf x atTop = liminf y atTop) (hy : Tendsto y atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) :=
  tendsto_of_liminf_eq_limsup (h.2.trans hy.liminf_eq) (h.1.trans hy.limsup_eq)
    (isBoundedUnder_of ⟨M, fun n => (hx n).2⟩) (isBoundedUnder_of ⟨0, fun n => (hx n).1⟩)

/-- **Transfer to the mean** (`prop:random`(c) shape). Let `X_n(ω) ∈ [0,M]` and `e_n ∈ [0,M]` have a.s. the same
`limsup` and `liminf`. Then `X_n → L` a.s. iff `e_n → L`. -/
theorem tendsto_iff_of_ae_limsup_liminf_eq (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {e : ℕ → ℝ}
    (hX : ∀ n ω, 0 ≤ X n ω ∧ X n ω ≤ M) (he : ∀ n, 0 ≤ e n ∧ e n ≤ M)
    (hae : ∀ᵐ ω ∂P, limsup (fun n => X n ω) atTop = limsup e atTop ∧
      liminf (fun n => X n ω) atTop = liminf e atTop) (L : ℝ) :
    Tendsto e atTop (𝓝 L) ↔ ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 L) := by
  refine ⟨fun hL => ?_, fun hT => ?_⟩
  · filter_upwards [hae] with ω hω
    exact tendsto_of_limsup_liminf_eq (fun n => hX n ω) hω hL
  · obtain ⟨ω, hω, hT⟩ := (hae.and hT).exists
    exact tendsto_of_limsup_liminf_eq he ⟨hω.1.symm, hω.2.symm⟩ hT

/-- **Transfer to other designs with the same law** (`prop:random`(c), last clause): if `X_n → L` a.s. and
`P'(|X'_n - L| ≥ η) = P(|X_n - L| ≥ η)` for all `n, η`, then `X'_n → L` in probability. -/
theorem tendsto_measure_of_sameLaw (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hXm : ∀ n, Measurable (X n)) {L : ℝ} (hT : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 L))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (X' : ℕ → Ω' → ℝ)
    (hlaw : ∀ n (η : ℝ), P' {ω | η ≤ |X' n ω - L|} = P {ω | η ≤ |X n ω - L|}) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => P' {ω | η ≤ |X' n ω - L|}) atTop (𝓝 0) := by
  have hm : TendstoInMeasure P X atTop (fun _ => L) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hXm n).aestronglyMeasurable) hT
  refine (hm (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).congr fun n => ?_
  rw [hlaw n η]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

end AsymptoticStats

namespace AsymptoticStats

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Variance from an Efron–Stein bound and increment bounds.** If `Var Z_n ≤ nE(Z_n - Z_{n-1})²` and
`0 ≤ Z_n - Z_{n-1} ≤ L`, `Z_n - Z_{n-1} ≤ a(Φ_n - Φ_{n-1}) + bn^{α-1}` pointwise, then
`Var Z_n ≤ L(a·n(EΦ_n - EΦ_{n-1}) + bn^α)`. -/
theorem variance_le_of_increment_ae (P : Measure Ω) [IsProbabilityMeasure P] {Z Φ : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) {L a b α : ℝ} (hL : 0 ≤ L)
    (hES : variance (Z n) P ≤ n * ∫ ω, (Z n ω - Z (n - 1) ω) ^ 2 ∂P)
    (hi1 : Integrable (Φ n) P) (hi2 : Integrable (Φ (n - 1)) P)
    (hinc : ∀ᵐ ω ∂P, 0 ≤ Z n ω - Z (n - 1) ω ∧ Z n ω - Z (n - 1) ω ≤ L ∧
      Z n ω - Z (n - 1) ω ≤ a * (Φ n ω - Φ (n - 1) ω) + b * (n : ℝ) ^ (α - 1)) :
    variance (Z n) P ≤ L * (a * (n * ((∫ ω, Φ n ω ∂P) - ∫ ω, Φ (n - 1) ω ∂P)) + b * (n : ℝ) ^ α) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ᵐ ω ∂P, (Z n ω - Z (n - 1) ω) ^ 2 ≤ L * (a * (Φ n ω - Φ (n - 1) ω) + b * (n : ℝ) ^ (α - 1)) := by
    filter_upwards [hinc] with ω hω; obtain ⟨h0, h1, h2⟩ := hω; nlinarith
  have hint : ∫ ω, (Z n ω - Z (n - 1) ω) ^ 2 ∂P ≤
      L * (a * ((∫ ω, Φ n ω ∂P) - ∫ ω, Φ (n - 1) ω ∂P) + b * (n : ℝ) ^ (α - 1)) := by
    have hR : Integrable (fun ω => L * (a * (Φ n ω - Φ (n - 1) ω) + b * (n : ℝ) ^ (α - 1))) P :=
      (((hi1.sub hi2).const_mul a).add (integrable_const _)).const_mul L
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hR
      hpt).trans_eq ?_
    have h3 : Integrable (fun ω => a * (Φ n ω - Φ (n - 1) ω)) P := (hi1.sub hi2).const_mul a
    rw [integral_const_mul, integral_add h3 (integrable_const _), integral_const_mul,
      integral_sub hi1 hi2, integral_const]
    simp
  have e : (n : ℝ) * (n : ℝ) ^ (α - 1) = (n : ℝ) ^ α := by
    rw [Real.rpow_sub_one hn0.ne', mul_div_cancel₀ _ hn0.ne']
  calc variance (Z n) P ≤ n * ∫ ω, (Z n ω - Z (n - 1) ω) ^ 2 ∂P := hES
    _ ≤ n * (L * (a * ((∫ ω, Φ n ω ∂P) - ∫ ω, Φ (n - 1) ω ∂P) + b * (n : ℝ) ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left hint hn0.le
    _ = _ := by rw [← e]; ring

/-- `variance_le_of_increment_ae` with the increment bounds for every `ω`. -/
theorem variance_le_of_increment (P : Measure Ω) [IsProbabilityMeasure P] {Z Φ : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) {L a b α : ℝ} (hL : 0 ≤ L)
    (hES : variance (Z n) P ≤ n * ∫ ω, (Z n ω - Z (n - 1) ω) ^ 2 ∂P)
    (hi1 : Integrable (Φ n) P) (hi2 : Integrable (Φ (n - 1)) P)
    (hinc : ∀ ω, 0 ≤ Z n ω - Z (n - 1) ω ∧ Z n ω - Z (n - 1) ω ≤ L ∧
      Z n ω - Z (n - 1) ω ≤ a * (Φ n ω - Φ (n - 1) ω) + b * (n : ℝ) ^ (α - 1)) :
    variance (Z n) P ≤ L * (a * (n * ((∫ ω, Φ n ω ∂P) - ∫ ω, Φ (n - 1) ω ∂P)) + b * (n : ℝ) ^ α) :=
  variance_le_of_increment_ae P hn hL hES hi1 hi2 (Eventually.of_forall hinc)

end AsymptoticStats

/-! ## Functionals of finite sets of points (round 25d, moved from the MLE-jets folder at the merge) -/

namespace AsymptoticStats

section OfFinset

variable {V : Type*} [DecidableEq V]

open Classical in
/-- A functional of finite sets extended by `0` to infinite sets. -/
noncomputable def ofFinset (F : Finset V → ℝ) (S : Set V) : ℝ := if h : S.Finite then F h.toFinset else 0

/-- Increments of a monotone functional along `insert`. -/
lemma ofFinset_insert (F G : Finset V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ S T : Finset V, S ⊆ T → 0 ≤ F T - F S ∧ F T - F S ≤ K * (T.card - S.card) ∧
      F T - F S ≤ G T - G S) (S : Set V) (t : V) :
    0 ≤ ofFinset F (insert t S) - ofFinset F S ∧ ofFinset F (insert t S) - ofFinset F S ≤ K ∧
      ofFinset F (insert t S) - ofFinset F S ≤ ofFinset G (insert t S) - ofFinset G S := by
  by_cases hS : S.Finite
  · have hS' : (insert t S).Finite := hS.insert t
    simp only [ofFinset, dite_eq_left hS, dite_eq_left hS']
    have hsub : hS.toFinset ⊆ hS'.toFinset := by intro p; simp; tauto
    have hc : (hS'.toFinset.card : ℝ) - hS.toFinset.card ≤ 1 := by
      have : hS'.toFinset ⊆ insert t hS.toFinset := by intro p; simp
      have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
      have : (hS'.toFinset.card : ℝ) ≤ hS.toFinset.card + 1 := by exact_mod_cast this
      linarith
    obtain ⟨h1, h2, h3⟩ := h _ _ hsub
    exact ⟨h1, h2.trans (mul_le_of_le_one_right hK hc), h3⟩
  · have hS' : ¬ (insert t S).Finite := fun h' => hS (h'.subset (Set.subset_insert _ _))
    simp [ofFinset, dite_eq_right hS, dite_eq_right hS', hK]

variable [MeasurableSpace V]

lemma ofFinset_ptSet (F : Finset V → ℝ) (u : ℕ → V) (n : ℕ) :
    ofFinset F (ptSet u n) = F (Finset.univ.image fun i : Fin n => u i) := by
  have hfin : (ptSet u n).Finite := (Set.finite_Iio n).image u
  rw [ofFinset, dite_eq_left hfin]
  congr 1; ext p
  simp only [Set.Finite.mem_toFinset, ptSet, Set.mem_image, Set.mem_Iio, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩

lemma measurable_ofFinset_ptSet (F : Finset V → ℝ) (hF : ∀ n, Measurable fun x : Fin n → V => F (Finset.univ.image x))
    (n : ℕ) : Measurable fun u : ℕ → V => ofFinset F (ptSet u n) := by
  simp only [ofFinset_ptSet]
  exact (hF n).comp (by fun_prop)

end OfFinset

end AsymptoticStats
