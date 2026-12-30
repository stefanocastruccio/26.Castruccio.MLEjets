import GaussianLean.Lattice.CellSums

/-!
# Lattice sums bounded below by integrals (`lem:tv-gridsum`(b), abstract form)

For pairwise disjoint measurable cells `Q_k ⊂ B` of measure `ν` with centres `pt k`, a set `A` covered by the cells up to
a measurable set `N`, `|s| ≤ m̄`, and on each cell `|s(ω)² - s(k)²| ≤ C_r ō(k) m̄(k)` with `ō(k) ≤ C_* ō(ω)`,
`m̄(k) ≤ C_* m̄(ω)`:
`∫_A s² ≤ ν ∑_k s(k)² + C_r C_*² (∫_B ō²)^{1/2} (∫_B m̄²)^{1/2} + ∫_N m̄²` (`cell_sum_ge`), which is
`lem:tv-gridsum`(b) (with `C_r = C C_{r_L}`; `osc_sq_le` gives the cell bound from `osc_{r_L}(s)(k) ≤ C_{r_L} ō(k)`).
`cell_sum_ge'`: the variant with `C_r C_*² ∫_B ō m̄` in place of the Cauchy–Schwarz product (`lem:tv-sum`(c)).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Set
set_option autoImplicit false

/-- The cell bound: `|s(ω) - s(k)| ≤ O`, `|s| ≤ m̄`, `m̄(ω) ≤ C' m̄(k)` give `|s(ω)² - s(k)²| ≤ (1 + C') O m̄(k)`. -/
lemma osc_sq_le {a b O mω mk C' : ℝ} (hO : |a - b| ≤ O) (ha : |a| ≤ mω) (hb : |b| ≤ mk) (hm : mω ≤ C' * mk) :
    |a ^ 2 - b ^ 2| ≤ (1 + C') * O * mk := by
  have hO0 : 0 ≤ O := (abs_nonneg _).trans hO
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  have hab : |a + b| ≤ (1 + C') * mk := by
    have := abs_add_le a b
    linarith
  calc |a - b| * |a + b| ≤ O * ((1 + C') * mk) := mul_le_mul hO hab (abs_nonneg _) hO0
    _ = _ := by ring

/-- **`lem:tv-gridsum`(b), abstract form.** -/
theorem cell_sum_ge {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι) (Q : ι → Set α)
    (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {A B N : Set α}
    (hB : MeasurableSet B) (hN : MeasurableSet N)
    (hsub : ∀ k ∈ K, Q k ⊆ B) (hcover : A ⊆ (⋃ k ∈ K, Q k) ∪ N) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤) (pt : ι → α) (s ob mb : α → ℝ)
    (hs : Measurable s) (hob0 : ∀ ω, 0 ≤ ob ω) (hsm : ∀ ω, |s ω| ≤ mb ω)
    (hobi : IntegrableOn (fun ω => ob ω ^ 2) B μ) (hmbi : IntegrableOn (fun ω => mb ω ^ 2) B μ)
    (hmbN : IntegrableOn (fun ω => mb ω ^ 2) N μ) {Cr Cs : ℝ} (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs)
    (hosc : ∀ k ∈ K, ∀ ω ∈ Q k, |s ω ^ 2 - s (pt k) ^ 2| ≤ Cr * ob (pt k) * mb (pt k))
    (hobc : ∀ k ∈ K, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) (hmbc : ∀ k ∈ K, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) :
    ∫ ω in A, s ω ^ 2 ∂μ ≤ ν * ∑ k ∈ K, s (pt k) ^ 2 +
      Cr * Cs ^ 2 * Real.sqrt (∫ ω in B, ob ω ^ 2 ∂μ) * Real.sqrt (∫ ω in B, mb ω ^ 2 ∂μ) +
      ∫ ω in N, mb ω ^ 2 ∂μ := by
  have hmb0 : ∀ ω, 0 ≤ mb ω := fun ω => (abs_nonneg _).trans (hsm ω)
  have hs2m : AEStronglyMeasurable (fun ω => s ω ^ 2) μ := (hs.pow_const 2).aestronglyMeasurable
  have hs2le : ∀ ω, ‖s ω ^ 2‖ ≤ mb ω ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsm ω) 2
  have hsB : IntegrableOn (fun ω => s ω ^ 2) B μ :=
    hmbi.mono' hs2m.restrict (Filter.Eventually.of_forall hs2le)
  have hsN : IntegrableOn (fun ω => s ω ^ 2) N μ :=
    hmbN.mono' hs2m.restrict (Filter.Eventually.of_forall hs2le)
  set U := ⋃ k ∈ K, Q k
  have hU : MeasurableSet U := Finset.measurableSet_biUnion K hm
  have hUB : U ⊆ B := iUnion₂_subset hsub
  have hsU : IntegrableOn (fun ω => s ω ^ 2) U μ := hsB.mono_set hUB
  -- `∫_A s² ≤ ∫_U s² + ∫_N s²`
  have h1 : ∫ ω in A, s ω ^ 2 ∂μ ≤ ∫ ω in U, s ω ^ 2 ∂μ + ∫ ω in N, s ω ^ 2 ∂μ := by
    have hUN : IntegrableOn (fun ω => s ω ^ 2) (U ∪ N) μ := hsU.union hsN
    calc ∫ ω in A, s ω ^ 2 ∂μ ≤ ∫ ω in U ∪ N, s ω ^ 2 ∂μ :=
          setIntegral_mono_set hUN (Filter.Eventually.of_forall fun ω => sq_nonneg _)
            (Filter.Eventually.of_forall hcover)
      _ = ∫ ω in U, s ω ^ 2 ∂μ + ∫ ω in N \ U, s ω ^ 2 ∂μ := by
          rw [← union_sdiff_self]
          exact setIntegral_union disjoint_sdiff_self_right (hN.diff hU) hsU (hsN.mono_set sdiff_subset)
      _ ≤ _ := by
          have := setIntegral_mono_set (s := N \ U) hsN (Filter.Eventually.of_forall fun ω => sq_nonneg (s ω))
            (Filter.Eventually.of_forall sdiff_subset)
          linarith
  -- the cells
  have h2 : ∫ ω in U, s ω ^ 2 ∂μ ≤ ∑ k ∈ K, ν * (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) := by
    rw [integral_biUnion_finset K hm hdisj (fun k hk => hsB.mono_set (hsub k hk))]
    refine Finset.sum_le_sum fun k hk => ?_
    have := setIntegral_mono_on (hsB.mono_set (hsub k hk)) (integrableOn_const (hfin k hk).ne) (hm k hk)
      (fun ω hω => by have := hosc k hk ω hω; rw [abs_le] at this; linarith : ∀ ω ∈ Q k,
        s ω ^ 2 ≤ s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k))
    rw [setIntegral_const, smul_eq_mul, hν k hk] at this
    exact this
  have h3 : ν * ∑ k ∈ K, ob (pt k) ^ 2 ≤ Cs ^ 2 * ∫ ω in B, ob ω ^ 2 ∂μ :=
    cell_sum_le μ K Q hm hdisj hsub hν hfin (fun ω => sq_nonneg _) hobi _ (sq_nonneg _)
      fun k hk ω hω => by
        have := hobc k hk ω hω
        rw [← mul_pow]; exact pow_le_pow_left₀ (hob0 _) this 2
  have h4 : ν * ∑ k ∈ K, mb (pt k) ^ 2 ≤ Cs ^ 2 * ∫ ω in B, mb ω ^ 2 ∂μ :=
    cell_sum_le μ K Q hm hdisj hsub hν hfin (fun ω => sq_nonneg _) hmbi _ (sq_nonneg _)
      fun k hk ω hω => by
        have := hmbc k hk ω hω
        rw [← mul_pow]; exact pow_le_pow_left₀ (hmb0 _) this 2
  -- Cauchy–Schwarz
  have h5 : ν * ∑ k ∈ K, ob (pt k) * mb (pt k) ≤
      Real.sqrt (ν * ∑ k ∈ K, ob (pt k) ^ 2) * Real.sqrt (ν * ∑ k ∈ K, mb (pt k) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hcs2 : (∑ k ∈ K, ob (pt k) * mb (pt k)) ^ 2 ≤ (∑ k ∈ K, ob (pt k) ^ 2) * ∑ k ∈ K, mb (pt k) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq K _ _
    have h0 : 0 ≤ ν * ∑ k ∈ K, ob (pt k) * mb (pt k) :=
      mul_nonneg hν0 (Finset.sum_nonneg fun k _ => mul_nonneg (hob0 _) (hmb0 _))
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    calc (ν * ∑ k ∈ K, ob (pt k) * mb (pt k)) ^ 2 = ν ^ 2 * (∑ k ∈ K, ob (pt k) * mb (pt k)) ^ 2 := by ring
      _ ≤ ν ^ 2 * ((∑ k ∈ K, ob (pt k) ^ 2) * ∑ k ∈ K, mb (pt k) ^ 2) := by gcongr
      _ = _ := by ring
  have h6 : Real.sqrt (ν * ∑ k ∈ K, ob (pt k) ^ 2) * Real.sqrt (ν * ∑ k ∈ K, mb (pt k) ^ 2) ≤
      Cs ^ 2 * Real.sqrt (∫ ω in B, ob ω ^ 2 ∂μ) * Real.sqrt (∫ ω in B, mb ω ^ 2 ∂μ) := by
    have e1 := Real.sqrt_le_sqrt h3
    have e2 := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCs] at e1 e2
    calc _ ≤ (Cs * Real.sqrt (∫ ω in B, ob ω ^ 2 ∂μ)) * (Cs * Real.sqrt (∫ ω in B, mb ω ^ 2 ∂μ)) :=
          mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have h7 : ∫ ω in N, s ω ^ 2 ∂μ ≤ ∫ ω in N, mb ω ^ 2 ∂μ :=
    setIntegral_mono_on hsN hmbN hN fun ω _ => by
      have := hs2le ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this; exact this
  have e : ∑ k ∈ K, ν * (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) =
      ν * ∑ k ∈ K, s (pt k) ^ 2 + Cr * (ν * ∑ k ∈ K, ob (pt k) * mb (pt k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h8 : Cr * (ν * ∑ k ∈ K, ob (pt k) * mb (pt k)) ≤
      Cr * Cs ^ 2 * Real.sqrt (∫ ω in B, ob ω ^ 2 ∂μ) * Real.sqrt (∫ ω in B, mb ω ^ 2 ∂μ) := by
    have := mul_le_mul_of_nonneg_left (h5.trans h6) hCr
    linarith
  linarith

/-- **`lem:tv-sum`(c), abstract form** (no Cauchy–Schwarz): under the hypotheses of `cell_sum_ge`, with `ō·m̄`
integrable on `B`, `∫_A s² ≤ ν ∑_k s(k)² + C_r C_*² ∫_B ō m̄ + ∫_N m̄²`. For `s = g = c + g'`, `ō = o`, `m̄ = |c| + m`
(so `m̄² ≤ 2c² + 2m²`) this is `ϖ∑_k g(k)² ≥ ∫_{ρ≤|ω|≤K} g² - E_lat`. -/
theorem cell_sum_ge' {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι) (Q : ι → Set α)
    (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {A B N : Set α}
    (hB : MeasurableSet B) (hN : MeasurableSet N)
    (hsub : ∀ k ∈ K, Q k ⊆ B) (hcover : A ⊆ (⋃ k ∈ K, Q k) ∪ N) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤) (pt : ι → α) (s ob mb : α → ℝ)
    (hs : Measurable s) (hob0 : ∀ ω, 0 ≤ ob ω) (hsm : ∀ ω, |s ω| ≤ mb ω)
    (hobi : IntegrableOn (fun ω => ob ω * mb ω) B μ) (hmbi : IntegrableOn (fun ω => mb ω ^ 2) B μ)
    (hmbN : IntegrableOn (fun ω => mb ω ^ 2) N μ) {Cr Cs : ℝ} (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs)
    (hosc : ∀ k ∈ K, ∀ ω ∈ Q k, |s ω ^ 2 - s (pt k) ^ 2| ≤ Cr * ob (pt k) * mb (pt k))
    (hobc : ∀ k ∈ K, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) (hmbc : ∀ k ∈ K, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) :
    ∫ ω in A, s ω ^ 2 ∂μ ≤ ν * ∑ k ∈ K, s (pt k) ^ 2 + Cr * Cs ^ 2 * ∫ ω in B, ob ω * mb ω ∂μ +
      ∫ ω in N, mb ω ^ 2 ∂μ := by
  have hmb0 : ∀ ω, 0 ≤ mb ω := fun ω => (abs_nonneg _).trans (hsm ω)
  have hs2m : AEStronglyMeasurable (fun ω => s ω ^ 2) μ := (hs.pow_const 2).aestronglyMeasurable
  have hs2le : ∀ ω, ‖s ω ^ 2‖ ≤ mb ω ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsm ω) 2
  have hsB : IntegrableOn (fun ω => s ω ^ 2) B μ :=
    hmbi.mono' hs2m.restrict (Filter.Eventually.of_forall hs2le)
  have hsN : IntegrableOn (fun ω => s ω ^ 2) N μ :=
    hmbN.mono' hs2m.restrict (Filter.Eventually.of_forall hs2le)
  set U := ⋃ k ∈ K, Q k
  have hU : MeasurableSet U := Finset.measurableSet_biUnion K hm
  have hUB : U ⊆ B := iUnion₂_subset hsub
  have hsU : IntegrableOn (fun ω => s ω ^ 2) U μ := hsB.mono_set hUB
  have h1 : ∫ ω in A, s ω ^ 2 ∂μ ≤ ∫ ω in U, s ω ^ 2 ∂μ + ∫ ω in N, s ω ^ 2 ∂μ := by
    have hUN : IntegrableOn (fun ω => s ω ^ 2) (U ∪ N) μ := hsU.union hsN
    calc ∫ ω in A, s ω ^ 2 ∂μ ≤ ∫ ω in U ∪ N, s ω ^ 2 ∂μ :=
          setIntegral_mono_set hUN (Filter.Eventually.of_forall fun ω => sq_nonneg _)
            (Filter.Eventually.of_forall hcover)
      _ = ∫ ω in U, s ω ^ 2 ∂μ + ∫ ω in N \ U, s ω ^ 2 ∂μ := by
          rw [← union_sdiff_self]
          exact setIntegral_union disjoint_sdiff_self_right (hN.diff hU) hsU (hsN.mono_set sdiff_subset)
      _ ≤ _ := by
          have := setIntegral_mono_set (s := N \ U) hsN (Filter.Eventually.of_forall fun ω => sq_nonneg (s ω))
            (Filter.Eventually.of_forall sdiff_subset)
          linarith
  have h2 : ∫ ω in U, s ω ^ 2 ∂μ ≤ ∑ k ∈ K, ν * (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) := by
    rw [integral_biUnion_finset K hm hdisj (fun k hk => hsB.mono_set (hsub k hk))]
    refine Finset.sum_le_sum fun k hk => ?_
    have := setIntegral_mono_on (hsB.mono_set (hsub k hk)) (integrableOn_const (hfin k hk).ne) (hm k hk)
      (fun ω hω => by have := hosc k hk ω hω; rw [abs_le] at this; linarith : ∀ ω ∈ Q k,
        s ω ^ 2 ≤ s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k))
    rw [setIntegral_const, smul_eq_mul, hν k hk] at this
    exact this
  have h3 : ν * ∑ k ∈ K, ob (pt k) * mb (pt k) ≤ Cs ^ 2 * ∫ ω in B, ob ω * mb ω ∂μ :=
    cell_sum_le μ K Q hm hdisj hsub hν hfin (fun ω => mul_nonneg (hob0 ω) (hmb0 ω)) hobi _ (sq_nonneg _)
      fun k hk ω hω => by
        have h1 := hobc k hk ω hω
        have h2 := hmbc k hk ω hω
        calc ob (pt k) * mb (pt k) ≤ (Cs * ob ω) * (Cs * mb ω) :=
              mul_le_mul h1 h2 (hmb0 _) (by have := hob0 ω; positivity)
          _ = Cs ^ 2 * (ob ω * mb ω) := by ring
  have h7 : ∫ ω in N, s ω ^ 2 ∂μ ≤ ∫ ω in N, mb ω ^ 2 ∂μ :=
    setIntegral_mono_on hsN hmbN hN fun ω _ => by
      have := hs2le ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this; exact this
  have e : ∑ k ∈ K, ν * (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) =
      ν * ∑ k ∈ K, s (pt k) ^ 2 + Cr * (ν * ∑ k ∈ K, ob (pt k) * mb (pt k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h8 := mul_le_mul_of_nonneg_left h3 hCr
  nlinarith

end GaussianLean.TaperGrid
