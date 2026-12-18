import MLEJets.TVSum
import GaussianLean.Lattice.AnnulusCells

/-!
# `lem:tv-sum` (b), (c) on the concrete lattice cells

`Λ = aℤ^d`, `a = 2π/L`, `ϖ = a^d`, `r_L = √d a`, `𝒦 = Λ ∩ {ρ ≤ |k| ≤ K}` (`latK`, indexed by
`GaussianLean.annIdx`), cells `Q_k = k + a[-½,½)^d` (`GaussianLean.latticeCell`).

* `EnvSys.le_mul_of_near`, `EnvSys.o_le_mul_of_near`, `EnvSys.le_mul_up`, `EnvSys.o_le_mul_up`: the comparability of
  an envelope system with the constant `max C_* 1`;
* `lem_tv_sum_b`: **`lem:tv-sum`(b)**: `ϖ ∑_{k∈𝒦} (σ_k(g) - g(k))² ≤ C ∫_{ρ/2≤|ω|≤2K} {R²o² + (τ_R² + ε'²)m²}`,
  `C` depending only on `C_f`, `M_f`, `C_*`, `χ` (and the weight `a_τ` of `τ_R`), for `ρ ≥ max{2R, 2r_L, 1}`;
* `lem_tv_sum_c`: **`lem:tv-sum`(c)**: `ϖ ∑_{k∈𝒦} g(k)² ≥ ∫_{ρ≤|ω|≤K} g² - E_lat`,
  `E_lat = C ∫_{ρ/2≤|ω|≤2K} o(|c| + m) + C ∫_N (c² + m²)`, `N = {||ω|-ρ| ≤ r_L or ||ω|-K| ≤ r_L}`, `C` depending only on
  `C_*`, `d`, `L`;
* `card_latK_le`: `ϖ #𝒦 ≤ (2K)^d |B_1|` (the count `ϖ#𝒦 ≤ CK^d` of `cor:kl-int`).

The square integrability of `m`, `o` on the annuli is derived from their comparability on balls
(`GaussianLean.integrableOn_sq_of_comp`), so no integrability hypothesis is added. As in `tv_sum_a`, `σ_k` enters through
`|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)` (`lem:tv-generic`(b)).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.R1

open MeasureTheory Set GaussianLean.Taper GaussianLean
open scoped Classical

section EnvComp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma EnvSys.le_mul_of_near {K : Set V} {g' m o : V → ℝ} {Cs : ℝ} (h : EnvSys K g' m o Cs) {ω k : V}
    (hωk : ‖ω - k‖ ≤ ‖k‖ / 2) : m k ≤ max Cs 1 * m ω := by
  have hω := h.m_nonneg ω
  rcases le_or_gt Cs 0 with hC | hC
  · have := (h.m_comp k k (by simp; positivity)).2
    have : m k ≤ 0 := by nlinarith [h.m_nonneg k]
    nlinarith [le_max_right Cs 1]
  · have h1 := (h.m_comp ω k hωk).1
    have h2 : m k ≤ Cs * m ω := by
      have := mul_le_mul_of_nonneg_left h1 hC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hω)

lemma EnvSys.o_le_mul_of_near {K : Set V} {g' m o : V → ℝ} {Cs : ℝ} (h : EnvSys K g' m o Cs) {ω k : V}
    (hωk : ‖ω - k‖ ≤ ‖k‖ / 2) : o k ≤ max Cs 1 * o ω := by
  have hω := h.o_nonneg ω
  rcases le_or_gt Cs 0 with hC | hC
  · have := (h.o_comp k k (by simp; positivity)).2
    have : o k ≤ 0 := by nlinarith [h.o_nonneg k]
    nlinarith [le_max_right Cs 1]
  · have h1 := (h.o_comp ω k hωk).1
    have h2 : o k ≤ Cs * o ω := by
      have := mul_le_mul_of_nonneg_left h1 hC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hω)

lemma EnvSys.le_mul_up {K : Set V} {g' m o : V → ℝ} {Cs : ℝ} (h : EnvSys K g' m o Cs) (ω k : V)
    (hωk : ‖ω - k‖ ≤ ‖k‖ / 2) : m ω ≤ max Cs 1 * m k :=
  (h.m_comp ω k hωk).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.m_nonneg k))

lemma EnvSys.o_le_mul_up {K : Set V} {g' m o : V → ℝ} {Cs : ℝ} (h : EnvSys K g' m o Cs) (ω k : V)
    (hωk : ‖ω - k‖ ≤ ‖k‖ / 2) : o ω ≤ max Cs 1 * o k :=
  (h.o_comp ω k hωk).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.o_nonneg k))

end EnvComp

variable {d : ℕ}

/-- The lattice frequency set `𝒦 = aℤ^d ∩ {ρ ≤ |k| ≤ K}`. -/
def latK (d : ℕ) (a ρ K : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := lcPt d a '' ↑(annIdx d a ρ K)

lemma lcPt_mem_latK {a ρ K : ℝ} {n : Fin d → ℤ} (hn : n ∈ annIdx d a ρ K) : lcPt d a n ∈ latK d a ρ K :=
  mem_image_of_mem _ hn

/-- `lcPt` is injective for `a ≠ 0`, so sums over `annIdx` are sums over the points of `𝒦`. -/
lemma lcPt_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective (lcPt d a) := by
  intro n n' h
  funext i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
  simp only [lcPt] at this
  exact_mod_cast mul_left_cancel₀ ha this

/-- The count `ϖ #𝒦 ≤ (2K)^d |B_1|` (`cor:kl-int`), for `r_L ≤ K`. -/
theorem card_latK_le {L ρ K : ℝ} (hL : 0 < L) (hK : √d * (2 * Real.pi / L) ≤ K) :
    (2 * Real.pi / L) ^ d * (annIdx d (2 * Real.pi / L) ρ K).card ≤
      (2 * K) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have ha : 0 < 2 * Real.pi / L := by positivity
  refine card_annIdx_le ha ?_
  have := Real.sqrt_nonneg (d : ℝ)
  nlinarith

/-- **`lem:tv-sum`(b)** on the concrete lattice cells. -/
theorem lem_tv_sum_b {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L ρ K R : ℝ), 0 < L → 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (c : ℝ) (g' m o : EuclideanSpace ℝ (Fin d) → ℝ), Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ K) g' m o Cs →
      ∀ (σ : (Fin d → ℤ) → ℝ) (dk : EuclideanSpace ℝ (Fin d) → ℝ) (ε' : ℝ),
      (∀ n ∈ annIdx d (2 * Real.pi / L) ρ K, |σ n - (c + g' (lcPt d (2 * Real.pi / L) n))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) n) + dk (lcPt d (2 * Real.pi / L) n)) →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ K, dk k ≤ ε' * m k) →
      (2 * Real.pi / L) ^ d * ∑ n ∈ annIdx d (2 * Real.pi / L) ρ K,
          (σ n - (c + g' (lcPt d (2 * Real.pi / L) n))) ^ 2 ≤
        C * ∫ ω in closedAnnulus (ρ / 2) (2 * K),
          (R ^ 2 * o ω ^ 2 + (tauR (angFT (cplx χ)) aτ R ^ 2 + ε' ^ 2) * m ω ^ 2) := by
  have ha' : Mf + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 ≤ aτ := by
    rw [finrank_euclideanSpace_fin]; exact ha
  obtain ⟨C0, hC0, hA⟩ := tv_sum_ek hf hχ hne ha'
  set Cs' := max Cs 1 with hCs'
  have hCs'1 : 1 ≤ Cs' := le_max_right _ _
  set M := max 1 (C0 ^ 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : C0 ^ 2 ≤ M := le_max_right _ _
  refine ⟨6 * Cs' ^ 2 * M, by positivity, fun L ρ K R hL hR hRρ hrρ hρ1 c g' m o hmm hom henv σ dk ε' hσ hdk => ?_⟩
  set a := 2 * Real.pi / L with ha_def
  have ha0 : 0 < a := by positivity
  have hsq := Real.sqrt_nonneg (d : ℝ)
  have hr : a * √d / 2 ≤ ρ / 2 := by nlinarith
  set τ := tauR (angFT (cplx χ)) aτ R
  have hτ : 0 ≤ τ := tauR_nonneg _ _ _
  set S := annIdx d a ρ K
  set B := (closedAnnulus (ρ / 2) (2 * K) : Set (EuclideanSpace ℝ (Fin d)))
  have hBc : IsCompact B := closedAnnulus_isCompact _ _
  have hB0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ B := zero_not_mem_closedAnnulus (by linarith)
  have hoi : IntegrableOn (fun ω => o ω ^ 2) B :=
    integrableOn_sq_of_comp volume hom henv.o_nonneg (fun ω k h => henv.o_le_mul_up ω k h) hBc hB0
  have hmi : IntegrableOn (fun ω => m ω ^ 2) B :=
    integrableOn_sq_of_comp volume hmm henv.m_nonneg (fun ω k h => henv.le_mul_up ω k h) hBc hB0
  have hbound : ∀ n ∈ S, |σ n - (c + g' (lcPt d a n))| ≤
      R * o (lcPt d a n) + (C0 * τ + |ε'|) * m (lcPt d a n) + 0 * 0 * 0 := by
    intro n hn
    have hk := lcPt_mem_latK hn
    have hkρ : ρ ≤ ‖lcPt d a n‖ := ((mem_annIdx ha0 n).1 hn).1
    have := hA (latK d a ρ K) c g' m o Cs henv _ hk R hR (by linarith)
    have := hσ n hn
    have := hdk _ hk
    have hm := henv.m_nonneg (lcPt d a n)
    have : ε' * m (lcPt d a n) ≤ |ε'| * m (lcPt d a n) := mul_le_mul_of_nonneg_right (le_abs_self _) hm
    simp only [mul_zero, add_zero]
    nlinarith
  have key := TaperGrid.tv_gridsum_a volume S (latticeCell d a) (fun n _ => latticeCell_measurableSet a n)
    ((latticeCell_disjoint ha0).set_pairwise _) (A := B) (fun n hn ω hω => (cell_near_annIdx ha0 hr hn hω).2)
    (ν := a ^ d) (by positivity) (fun n _ => latticeCell_real_volume ha0 n)
    (fun n _ => latticeCell_volume_lt_top ha0 n) (lcPt d a) σ (fun ω => c + g' ω) o m
    henv.o_nonneg henv.m_nonneg hoi hmi (CR := R) (Cτ := C0 * τ + |ε'|) (Cs := Cs') (CM := 0) (Sinf := 0)
    (hM := 0) hR (by positivity) (by positivity) hbound
    (fun n hn ω hω => henv.o_le_mul_of_near (cell_near_annIdx ha0 hr hn hω).1)
    (fun n hn ω hω => henv.le_mul_of_near (cell_near_annIdx ha0 hr hn hω).1)
  · have hI1 : 0 ≤ ∫ ω in B, o ω ^ 2 := integral_nonneg fun ω => sq_nonneg _
    have hI2 : 0 ≤ ∫ ω in B, m ω ^ 2 := integral_nonneg fun ω => sq_nonneg _
    have hlin : ∫ ω in B, (R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2) =
        R ^ 2 * (∫ ω in B, o ω ^ 2) + (τ ^ 2 + ε' ^ 2) * ∫ ω in B, m ω ^ 2 := by
      rw [integral_add (hoi.const_mul _) (hmi.const_mul _), integral_const_mul, integral_const_mul]
    rw [hlin]
    have hq : (C0 * τ + |ε'|) ^ 2 ≤ 2 * M * (τ ^ 2 + ε' ^ 2) := by
      have h1 : (C0 * τ + |ε'|) ^ 2 ≤ 2 * (C0 ^ 2 * τ ^ 2) + 2 * ε' ^ 2 := by
        nlinarith [sq_nonneg (C0 * τ - |ε'|), sq_abs ε']
      have h2 : C0 ^ 2 * τ ^ 2 ≤ M * τ ^ 2 := mul_le_mul_of_nonneg_right hMC (sq_nonneg _)
      have h3 : ε' ^ 2 ≤ M * ε' ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM1
      nlinarith
    have hCs2 : 0 ≤ Cs' ^ 2 := sq_nonneg _
    have k2 : 3 * ((C0 * τ + |ε'|) ^ 2 * Cs' ^ 2 * (∫ ω in B, m ω ^ 2)) ≤
        6 * Cs' ^ 2 * M * ((τ ^ 2 + ε' ^ 2) * ∫ ω in B, m ω ^ 2) := by
      have := mul_le_mul_of_nonneg_right hq (mul_nonneg hCs2 hI2)
      nlinarith
    have k1 : 3 * (R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2)) ≤ 6 * Cs' ^ 2 * M * (R ^ 2 * ∫ ω in B, o ω ^ 2) := by
      have hX : 0 ≤ R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2) := by positivity
      calc 3 * (R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2)) ≤ 6 * (M * (R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2))) := by
            nlinarith
        _ = _ := by ring
    simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at key
    nlinarith

/-- **`lem:tv-sum`(c)** on the concrete lattice cells: `ϖ∑_{k∈𝒦} g(k)² ≥ ∫_{ρ≤|ω|≤K} g² - E_lat`. -/
theorem lem_tv_sum_c (Cs L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ K : ℝ), 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (c : ℝ) (g' m o : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ K) g' m o Cs →
      (∫ ω in closedAnnulus ρ K, (c + g' ω) ^ 2) -
          (C * (∫ ω in closedAnnulus (ρ / 2) (2 * K), o ω * (|c| + m ω)) +
            C * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - ρ| ≤ √d * (2 * Real.pi / L) ∨
              |‖ω‖ - K| ≤ √d * (2 * Real.pi / L)}, (c ^ 2 + m ω ^ 2)) ≤
        (2 * Real.pi / L) ^ d * ∑ n ∈ annIdx d (2 * Real.pi / L) ρ K, (c + g' (lcPt d (2 * Real.pi / L) n)) ^ 2 := by
  set a := 2 * Real.pi / L with ha_def
  have ha0 : 0 < a := by positivity
  set r := a * √d / 2
  have hr0 : 0 ≤ r := by positivity
  set P := (1 + r) ^ ((d : ℝ) / 2)
  have hP : 0 ≤ P := by positivity
  set Cs' := max Cs 1
  have hCs'1 : 1 ≤ Cs' := le_max_right _ _
  set Cr := r * (2 + P)
  have hCr : 0 ≤ Cr := by positivity
  refine ⟨max (Cr * Cs' ^ 2) 2, by positivity, fun ρ K hrρ hρ1 c g' m o hgm hmm hom henv => ?_⟩
  set C := max (Cr * Cs' ^ 2) 2
  have hC1 : Cr * Cs' ^ 2 ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := le_max_right _ _
  have hsq := Real.sqrt_nonneg (d : ℝ)
  set rL := √d * a
  have hrL : r ≤ rL := by simp only [r, rL]; nlinarith
  have hr : a * √d / 2 ≤ ρ / 2 := by nlinarith
  set S := annIdx d a ρ K
  set A := (closedAnnulus ρ K : Set (EuclideanSpace ℝ (Fin d)))
  set B := (closedAnnulus (ρ / 2) (2 * K) : Set (EuclideanSpace ℝ (Fin d)))
  set N := {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - ρ| ≤ rL ∨ |‖ω‖ - K| ≤ rL}
  have hmb0 : ∀ ω, 0 ≤ |c| + m ω := fun ω => by have := henv.m_nonneg ω; positivity
  have hI0 : 0 ≤ ∫ ω in B, o ω * (|c| + m ω) := integral_nonneg fun ω => mul_nonneg (henv.o_nonneg ω) (hmb0 ω)
  have hN0 : 0 ≤ ∫ ω in N, (c ^ 2 + m ω ^ 2) := integral_nonneg fun ω => by positivity
  have hsum0 : 0 ≤ a ^ d * ∑ n ∈ S, (c + g' (lcPt d a n)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases lt_or_ge K ρ with hKρ | hρK
  · -- empty band
    have hA : A = ∅ := by
      ext ω; simp only [A, closedAnnulus, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h; linarith
    rw [hA, Measure.restrict_empty, integral_zero_measure]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C) hI0
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C) hN0
    linarith
  -- the comparison functions
  have hmbc_up : ∀ ω k : EuclideanSpace ℝ (Fin d), ‖ω - k‖ ≤ ‖k‖ / 2 → |c| + m ω ≤ Cs' * (|c| + m k) := by
    intro ω k h
    have := henv.le_mul_up ω k h
    nlinarith [abs_nonneg c]
  have hBc : IsCompact B := closedAnnulus_isCompact _ _
  have hB0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ B := zero_not_mem_closedAnnulus (by linarith)
  have hobi : IntegrableOn (fun ω => o ω * (|c| + m ω)) B :=
    integrableOn_mul_of_comp volume hom (measurable_const.add hmm) henv.o_nonneg hmb0
      (fun ω k h => henv.o_le_mul_up ω k h) hmbc_up hBc hB0
  -- `N ⊆ {ρ/2 ≤ |ω| ≤ K + r_L}`
  set B' := (closedAnnulus (ρ / 2) (K + rL) : Set (EuclideanSpace ℝ (Fin d)))
  have hNB' : N ⊆ B' := by
    intro ω hω
    rcases hω with h | h <;> rw [abs_le] at h <;> constructor <;> linarith
  have hB'c : IsCompact B' := closedAnnulus_isCompact _ _
  have hB'0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ B' := zero_not_mem_closedAnnulus (by linarith)
  have hNm : MeasurableSet N :=
    (measurableSet_le ((measurable_norm.sub_const ρ).abs) measurable_const).union
      (measurableSet_le ((measurable_norm.sub_const K).abs) measurable_const)
  set N' := N ∩ {ω : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖ω‖}
  have hN'm : MeasurableSet N' := hNm.inter (measurableSet_le measurable_const measurable_norm)
  have hmbB' : IntegrableOn (fun ω => (|c| + m ω) ^ 2) B' :=
    integrableOn_sq_of_comp volume (measurable_const.add hmm) hmb0 hmbc_up hB'c hB'0
  have hmB' : IntegrableOn (fun ω => m ω ^ 2) B' :=
    integrableOn_sq_of_comp volume hmm henv.m_nonneg (fun ω k h => henv.le_mul_up ω k h) hB'c hB'0
  have hcmN : IntegrableOn (fun ω => c ^ 2 + m ω ^ 2) N :=
    ((integrableOn_const hB'c.measure_lt_top.ne).add hmB').mono_set hNB'
  -- the oscillation on the cells
  have hosc : ∀ n ∈ S, ∀ ω ∈ latticeCell d a n,
      |(c + g' ω) ^ 2 - (c + g' (lcPt d a n)) ^ 2| ≤ Cr * o (lcPt d a n) * (|c| + m (lcPt d a n)) := by
    intro n hn ω hω
    set k := lcPt d a n
    have hk : k ∈ latK d a ρ K := lcPt_mem_latK hn
    have hkρ : ρ ≤ ‖k‖ := ((mem_annIdx ha0 n).1 hn).1
    have hnear := (cell_near_annIdx ha0 hr hn hω).1
    have hωk : ‖ω - k‖ ≤ r := norm_sub_lcPt_le ha0 hω
    have h1 : |g' ω - g' k| ≤ r * o k :=
      (henv.s2 k hk ω hnear).trans (mul_le_mul_of_nonneg_right hωk (henv.o_nonneg k))
    have h2 : |g' k| ≤ m k := henv.s1a k (by linarith)
    have h3 : |g' ω - g' k| ≤ P * m k := by
      refine (henv.s1b k hk ω).trans (mul_le_mul_of_nonneg_right ?_ (henv.m_nonneg k))
      rw [finrank_euclideanSpace_fin]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h4 : |2 * c + g' ω + g' k| ≤ (2 + P) * (|c| + m k) := by
      have e : 2 * c + g' ω + g' k = 2 * c + (g' ω - g' k) + 2 * g' k := by ring
      rw [e]
      calc |2 * c + (g' ω - g' k) + 2 * g' k| ≤ |2 * c| + |g' ω - g' k| + |2 * g' k| := abs_add_three _ _ _
        _ ≤ 2 * |c| + P * m k + 2 * m k := by
            rw [abs_mul, abs_mul, abs_two]; linarith
        _ ≤ (2 + P) * (|c| + m k) := by nlinarith [abs_nonneg c, henv.m_nonneg k]
    have e : (c + g' ω) ^ 2 - (c + g' k) ^ 2 = (g' ω - g' k) * (2 * c + g' ω + g' k) := by ring
    rw [e, abs_mul]
    calc |g' ω - g' k| * |2 * c + g' ω + g' k| ≤ (r * o k) * ((2 + P) * (|c| + m k)) :=
          mul_le_mul h1 h4 (abs_nonneg _) (by have := henv.o_nonneg k; positivity)
      _ = Cr * o k * (|c| + m k) := by simp only [Cr]; ring
  have hcover : A ⊆ (⋃ n ∈ S, latticeCell d a n) ∪ N' := by
    intro ω hω
    rcases closedAnnulus_subset_cells (d := d) ha0 hrL hω with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by show 1 ≤ ‖ω‖; linarith [hω.1]⟩
  have hdom : ∀ ω ∈ N', |c + g' ω| ≤ |c| + m ω := fun ω hω =>
    (abs_add_le _ _).trans (by linarith [henv.s1a ω hω.2])
  have key := TaperGrid.cell_sum_ge_loc volume S (latticeCell d a) (fun n _ => latticeCell_measurableSet a n)
    ((latticeCell_disjoint ha0).set_pairwise _) (A := A) (B := B) (N := N') hN'm
    (fun n hn ω hω => (cell_near_annIdx ha0 hr hn hω).2) hcover (ν := a ^ d)
    (fun n _ => latticeCell_real_volume ha0 n) (fun n _ => latticeCell_volume_lt_top ha0 n) (lcPt d a)
    (fun ω => c + g' ω) o (fun ω => |c| + m ω) (measurable_const.add hgm) henv.o_nonneg hmb0 hdom hobi
    (hmbB'.mono_set (inter_subset_left.trans hNB')) hCr hosc
    (fun n hn ω hω => henv.o_le_mul_of_near (cell_near_annIdx ha0 hr hn hω).1)
    (fun n hn ω hω => by
      have := henv.le_mul_of_near (cell_near_annIdx ha0 hr hn hω).1
      nlinarith [abs_nonneg c, henv.m_nonneg ω])
  have hN'2 : ∫ ω in N', (|c| + m ω) ^ 2 ≤ 2 * ∫ ω in N, (c ^ 2 + m ω ^ 2) := by
    rw [← integral_const_mul]
    calc ∫ ω in N', (|c| + m ω) ^ 2 ≤ ∫ ω in N', 2 * (c ^ 2 + m ω ^ 2) :=
          setIntegral_mono_on (hmbB'.mono_set (inter_subset_left.trans hNB'))
            (IntegrableOn.mono_set (hcmN.const_mul 2) inter_subset_left) hN'm fun ω _ => by
              nlinarith [sq_abs c, sq_nonneg (|c| - m ω)]
      _ ≤ ∫ ω in N, 2 * (c ^ 2 + m ω ^ 2) :=
          setIntegral_mono_set (hcmN.const_mul 2) (Filter.Eventually.of_forall fun ω => by positivity)
            (Filter.Eventually.of_forall inter_subset_left)
  have k1 : Cr * Cs' ^ 2 * (∫ ω in B, o ω * (|c| + m ω)) ≤ C * ∫ ω in B, o ω * (|c| + m ω) :=
    mul_le_mul_of_nonneg_right hC1 hI0
  have k2 : 2 * ∫ ω in N, (c ^ 2 + m ω ^ 2) ≤ C * ∫ ω in N, (c ^ 2 + m ω ^ 2) :=
    mul_le_mul_of_nonneg_right hC2 hN0
  linarith

end GaussianLean.R1
