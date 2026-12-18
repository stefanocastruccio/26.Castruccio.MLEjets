import Mathlib

/-!
# The Hewitt–Savage zero–one law

For the product `ν = μ^{⊗ℕ}` (`Measure.infinitePi`) of a probability measure `μ`:

* `measure_zero_or_one_of_perm_invariant`: a measurable `A ⊆ E^ℕ` invariant under every permutation of `ℕ` that moves
  finitely many indices has `ν A ∈ {0, 1}`;
* `ae_const_of_perm_invariant`: a measurable `F : E^ℕ → ℝ` invariant under such permutations is `ν`-a.s. constant;
* `hewittSavage`: the same along an i.i.d. sequence `U₀, U₁, …` on any probability space.

Proof: approximate `A` by a measurable cylinder `t` on the first `N` coordinates (Mathlib
`exists_measure_symmDiff_lt_of_generateFrom_isSetRing`, `isSetRing_measurableCylinders`); the permutation `σ`
exchanging the blocks `[0,N)` and `[N,2N)` maps `t` to a cylinder `t'` independent of `t`
(`indep_iSup_of_disjoint`, `iIndepFun_infinitePi`) and preserves `ν` and `A`, so
`ν A ≈ ν(t ∩ t') = ν(t)² ≈ ν(A)²`.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace

namespace AsymptoticStats

/-- `|μ s - μ t| ≤ μ(s ∆ t)` (finite measure, real form). -/
lemma abs_measureReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s t : Set α) : |μ.real s - μ.real t| ≤ μ.real (symmDiff s t) := by
  have h1 : μ.real s ≤ μ.real t + μ.real (symmDiff s t) := by
    refine (measureReal_mono (show s ⊆ t ∪ symmDiff s t from fun x hx => ?_)).trans
      (measureReal_union_le _ _)
    by_cases h : x ∈ t
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hx, h⟩)
  have h2 : μ.real t ≤ μ.real s + μ.real (symmDiff s t) := by
    refine (measureReal_mono (show t ⊆ s ∪ symmDiff s t from fun x hx => ?_)).trans
      (measureReal_union_le _ _)
    by_cases h : x ∈ s
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hx, h⟩)
  rw [abs_le]; constructor <;> linarith

/-- The involution of `ℕ` exchanging `[0,N)` and `[N,2N)`. -/
def blockSwap (N : ℕ) (i : ℕ) : ℕ := if i < N then i + N else if i < 2 * N then i - N else i

lemma blockSwap_involutive (N : ℕ) : Function.Involutive (blockSwap N) := by
  intro i; unfold blockSwap
  by_cases h1 : i < N
  · simp only [h1, ite_true]
    have : ¬ i + N < N := by omega
    simp only [this, ite_false]
    have : i + N < 2 * N := by omega
    simp only [this, ite_true]; omega
  · by_cases h2 : i < 2 * N
    · simp only [h1, h2, ite_false, ite_true]
      have : i - N < N := by omega
      simp only [this, ite_true]; omega
    · simp only [h1, h2, ite_false]

variable {E : Type*} [MeasurableSpace E]

/-- **Hewitt–Savage zero–one law** (product form). -/
theorem measure_zero_or_one_of_perm_invariant (μ : Measure E) [IsProbabilityMeasure μ] {A : Set (ℕ → E)}
    (hA : MeasurableSet A)
    (hinv : ∀ σ : Equiv.Perm ℕ, (∃ m, ∀ i, m ≤ i → σ i = i) → (fun u : ℕ → E => u ∘ σ) ⁻¹' A = A) :
    Measure.infinitePi (fun _ : ℕ => μ) A = 0 ∨ Measure.infinitePi (fun _ : ℕ => μ) A = 1 := by
  set ν := Measure.infinitePi (fun _ : ℕ => μ)
  set a := ν.real A
  have key : ∀ ε : ℝ, 0 < ε → |a - a ^ 2| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨t, ht, htA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
      (isSetRing_measurableCylinders (α := fun _ : ℕ => E)) ⟨{Set.univ}, Set.countable_singleton _,
        by simpa using univ_mem_measurableCylinders (fun _ : ℕ => E), by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
    set N := s.sup id + 1
    have hsN : ∀ i ∈ s, i < N := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    set σ : Equiv.Perm ℕ := (blockSwap_involutive N).toPerm _
    have hσ : ∀ i, σ i = blockSwap N i := fun i => rfl
    set T : (ℕ → E) → (ℕ → E) := fun u => u ∘ σ
    have hTm : Measurable T := measurable_pi_iff.2 fun i => measurable_pi_apply _
    have hTmp : MeasurePreserving T ν ν := ⟨hTm, by
      have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) σ.injective
      exact this⟩
    have hAinv : T ⁻¹' A = A := hinv σ ⟨2 * N, fun i hi => by
      rw [hσ]; unfold blockSwap
      have h1 : ¬ i < N := by omega
      have h2 : ¬ i < 2 * N := by omega
      simp [h1, h2]⟩
    set t := cylinder (α := fun _ : ℕ => E) s S
    set t' := T ⁻¹' t
    have htm : MeasurableSet t := MeasurableSet.of_mem_measurableCylinders ht
    -- independence of `t` and `t'`
    set mI : ℕ → MeasurableSpace (ℕ → E) := fun i => MeasurableSpace.comap (fun u : ℕ → E => u i) ‹_›
    have hiI : iIndep mI ν := by
      have h := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x) (fun _ => measurable_id)
      exact (iIndepFun_iff_iIndep _ _ _).1 h
    have hle : ∀ i, mI i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
    have hInd := indep_iSup_of_disjoint hle hiI (S := Set.Iio N) (T := Set.Ico N (2 * N))
      (Set.disjoint_left.2 fun i h1 h2 => by simp at h1 h2; omega)
    have hcoord : ∀ (W : Set ℕ) (i : ℕ), i ∈ W → Measurable[⨆ j ∈ W, mI j] (fun u : ℕ → E => u i) :=
      fun W i hi => (comap_measurable (fun u : ℕ → E => u i)).mono (le_iSup₂ (f := fun j _ => mI j) i hi)
        le_rfl
    have ht1 : MeasurableSet[⨆ j ∈ Set.Iio N, mI j] t := by
      have hr : Measurable[⨆ j ∈ Set.Iio N, mI j] (s.restrict (π := fun _ : ℕ => E)) := by
        let _ : MeasurableSpace (ℕ → E) := ⨆ j ∈ Set.Iio N, mI j
        exact measurable_pi_iff.2 fun i => hcoord _ _ (by simpa using hsN i i.2)
      exact hr hS
    have ht2 : MeasurableSet[⨆ j ∈ Set.Ico N (2 * N), mI j] t' := by
      have hr : Measurable[⨆ j ∈ Set.Ico N (2 * N), mI j] (fun u => s.restrict (π := fun _ : ℕ => E) (T u)) := by
        let _ : MeasurableSpace (ℕ → E) := ⨆ j ∈ Set.Ico N (2 * N), mI j
        refine measurable_pi_iff.2 fun i => ?_
        have hi := hsN i i.2
        have : σ i = i + N := by rw [hσ]; unfold blockSwap; simp [hi]
        show Measurable[⨆ j ∈ Set.Ico N (2 * N), mI j] fun u : ℕ → E => u (σ i)
        rw [this]; exact hcoord _ _ (by simp; omega)
      exact hr hS
    have hinter : ν (t ∩ t') = ν t * ν t' := (Indep_iff _ _ ν).1 hInd t t' ht1 ht2
    have ht' : ν t' = ν t := hTmp.measure_preimage htm.nullMeasurableSet
    have ht'A : ν (symmDiff t' A) = ν (symmDiff t A) := by
      rw [show symmDiff t' A = T ⁻¹' (symmDiff t A) by rw [Set.preimage_symmDiff, hAinv]]
      exact hTmp.measure_preimage (htm.symmDiff hA).nullMeasurableSet
    -- real arithmetic
    set b := ν.real t
    have hb : ν.real (t ∩ t') = b * b := by
      simp only [measureReal_def, hinter, ht', ENNReal.toReal_mul, b]
    have hdA : ν.real (symmDiff t A) < ε := by
      rw [measureReal_def]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 htA |>.trans_eq
        (ENNReal.toReal_ofReal hε.le)
    have hdA' : ν.real (symmDiff t' A) < ε := by rw [measureReal_def, ht'A, ← measureReal_def]; exact hdA
    have h1 : |b - a| ≤ ν.real (symmDiff t A) := abs_measureReal_sub_le_symmDiff ν _ _
    have h2 : |ν.real (t ∩ t') - a| ≤ ν.real (symmDiff t A) + ν.real (symmDiff t' A) := by
      refine (abs_measureReal_sub_le_symmDiff ν _ _).trans ?_
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
      tauto
    have ha0 : 0 ≤ a := measureReal_nonneg
    have ha1 : a ≤ 1 := measureReal_le_one
    have hb0 : 0 ≤ b := measureReal_nonneg
    have hb1 : b ≤ 1 := measureReal_le_one
    rw [hb] at h2
    have e : a - a ^ 2 = (a - b * b) + (b - a) * (b + a) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm a]
    have h3 : |b + a| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have := mul_le_mul h1 h3 (abs_nonneg _) measureReal_nonneg
    linarith
  have ha : a = a ^ 2 := by
    by_contra hne
    have hpos : 0 < |a - a ^ 2| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|a - a ^ 2| / 8) (by positivity)
    linarith
  have : a = 0 ∨ a = 1 := by
    have : a * (a - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases this with h | h
  · left; rwa [measureReal_eq_zero_iff] at h
  · right
    have h' : ν A = ENNReal.ofReal 1 := by rw [← h, ofReal_measureReal]
    simpa using h'

/-- A measurable real function all of whose sublevel sets have measure `0` or `1` is a.s. constant. -/
theorem ae_const_of_forall_measure_le_zero_or_one {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {F : α → ℝ} (hF : Measurable F)
    (h01 : ∀ q : ℝ, ν {x | F x ≤ q} = 0 ∨ ν {x | F x ≤ q} = 1) : ∃ c, ∀ᵐ x ∂ν, F x = c := by
  have h01' : ∀ q : ℝ, (∀ᵐ x ∂ν, F x ≤ q) ∨ ∀ᵐ x ∂ν, q < F x := by
    intro q
    have hm : MeasurableSet {x | F x ≤ q} := measurableSet_le hF measurable_const
    rcases h01 q with h | h
    · right
      rw [ae_iff]; simpa using h
    · left
      rw [ae_iff]
      have : ν {x | F x ≤ q}ᶜ = 0 := by rw [prob_compl_eq_zero_iff hm]; exact h
      simpa [Set.compl_def] using this
  set S := {q : ℝ | ∀ᵐ x ∂ν, F x ≤ q}
  have hne : S.Nonempty := by
    by_contra hS
    have hall : ∀ n : ℕ, ∀ᵐ x ∂ν, (n : ℝ) < F x := fun n =>
      (h01' n).resolve_left fun h => hS ⟨n, h⟩
    obtain ⟨x, hx⟩ := (ae_all_iff.2 hall).exists
    obtain ⟨n, hn⟩ := exists_nat_gt (F x)
    exact absurd (hx n) (not_lt.2 hn.le)
  have hbdd : BddBelow S := by
    have : ∃ n : ℕ, ¬ (∀ᵐ x ∂ν, F x ≤ -(n : ℝ)) := by
      by_contra h
      push Not at h
      obtain ⟨x, hx⟩ := (ae_all_iff.2 h).exists
      obtain ⟨n, hn⟩ := exists_nat_gt (-F x)
      linarith [hx n]
    obtain ⟨n, hn⟩ := this
    have hlow := (h01' (-(n : ℝ))).resolve_left hn
    refine ⟨-(n : ℝ), fun q hq => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := (hlow.and hq).exists
    linarith
  set c := sInf S
  refine ⟨c, ?_⟩
  have hup : ∀ k : ℕ, ∀ᵐ x ∂ν, F x ≤ c + 1 / (k + 1) := fun k => by
    obtain ⟨q, hq, hqc⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right c (Nat.one_div_pos_of_nat (n := k)))
    filter_upwards [hq] with x hx using hx.trans hqc.le
  have hlo : ∀ k : ℕ, ∀ᵐ x ∂ν, c - 1 / (k + 1) < F x := fun k =>
    (h01' _).resolve_left fun h => by
      have := csInf_le hbdd h
      have : (0 : ℝ) < 1 / (k + 1) := Nat.one_div_pos_of_nat
      linarith
  filter_upwards [ae_all_iff.2 hup, ae_all_iff.2 hlo] with x h1 h2
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [h1 k]
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [h2 k]

/-- **Hewitt–Savage** for functions (product form): a measurable `F : E^ℕ → ℝ` invariant under every permutation
moving finitely many indices is `μ^{⊗ℕ}`-a.s. constant. -/
theorem ae_const_of_perm_invariant (μ : Measure E) [IsProbabilityMeasure μ] {F : (ℕ → E) → ℝ}
    (hF : Measurable F)
    (hinv : ∀ σ : Equiv.Perm ℕ, (∃ m, ∀ i, m ≤ i → σ i = i) → ∀ u, F (u ∘ σ) = F u) :
    ∃ c, ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ => μ), F u = c :=
  ae_const_of_forall_measure_le_zero_or_one _ hF fun q =>
    measure_zero_or_one_of_perm_invariant μ (measurableSet_le hF measurable_const) fun σ hσ => by
      ext u; simp [hinv σ hσ u]

/-- **Hewitt–Savage zero–one law** along an i.i.d. sequence: a measurable `F : E^ℕ → ℝ` invariant under every
permutation moving finitely many indices satisfies `F(U₀, U₁, …) = c` a.s. -/
theorem hewittSavage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → E) (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P)
    (hid : ∀ i, IdentDistrib (U i) (U 0) P P) {F : (ℕ → E) → ℝ} (hF : Measurable F)
    (hinv : ∀ σ : Equiv.Perm ℕ, (∃ m, ∀ i, m ≤ i → σ i = i) → ∀ u, F (u ∘ σ) = F u) :
    ∃ c, ∀ᵐ ω ∂P, F (fun i => U i ω) = c := by
  have : IsProbabilityMeasure (P.map (U 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hUm 0).aemeasurable).2 inferInstance
  have hX : Measurable fun ω i => U i ω := measurable_pi_iff.2 hUm
  have hlaw : P.map (fun ω i => U i ω) = Measure.infinitePi fun _ : ℕ => P.map (U 0) := by
    rw [hind.map_fun_eq_infinitePi_map hUm]
    congr 1; ext1 i; exact (hid i).map_eq
  obtain ⟨c, hc⟩ := ae_const_of_perm_invariant (P.map (U 0)) hF hinv
  refine ⟨c, ?_⟩
  rw [← hlaw] at hc
  exact ae_of_ae_map hX.aemeasurable hc

end AsymptoticStats
