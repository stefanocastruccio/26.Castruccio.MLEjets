import MLEJets.Bridge.ClausesM_58n
set_option autoImplicit false
noncomputable section
namespace RvKP


section Forms
open Matrix Filter Topology
variable {n : ℕ}

/-- `(w·x)² ≤ (w·G⁻¹w)(x·Gx)`. -/
lemma quad_cs {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (w x : Fin n → ℝ) :
    (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ G⁻¹ *ᵥ w) * (x ⬝ᵥ G *ᵥ x) := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hG.isHermitian
  set z := G⁻¹ *ᵥ w with hz
  have hGz : G *ᵥ z = w := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hsym : x ⬝ᵥ G *ᵥ z = z ⬝ᵥ G *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGt, dotProduct_comm]
  set A := w ⬝ᵥ z
  set B := x ⬝ᵥ G *ᵥ x
  have hA : z ⬝ᵥ G *ᵥ z = A := by rw [hGz, dotProduct_comm]
  have hwx : z ⬝ᵥ G *ᵥ x = w ⬝ᵥ x := by rw [← hsym, hGz, dotProduct_comm]
  have hq : ∀ s : ℝ, 0 ≤ B * (s * s) + (-2 * (w ⬝ᵥ x)) * s + A := fun s => by
    have h0 : 0 ≤ (z - s • x) ⬝ᵥ G *ᵥ (z - s • x) := by
      have := hG.posSemidef.dotProduct_mulVec_nonneg (z - s • x)
      simpa using this
    have e : (z - s • x) ⬝ᵥ G *ᵥ (z - s • x) = B * (s * s) + (-2 * (w ⬝ᵥ x)) * s + A := by
      rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hsym, hA, hwx]
      simp only [smul_eq_mul]; ring
    rwa [e] at h0
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- `aG ≤ M` gives `M⁻¹ ≤ a⁻¹G⁻¹`, as quadratic forms. -/
lemma inv_form_le {G M : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hM : M.PosDef) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ M *ᵥ x) (w : Fin n → ℝ) : w ⬝ᵥ M⁻¹ *ᵥ w ≤ a⁻¹ * (w ⬝ᵥ G⁻¹ *ᵥ w) := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM.det_pos.ne'
  set z := M⁻¹ *ᵥ w with hz
  have hMz : M *ᵥ z = w := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h1 := quad_cs hG w z
  have h2 := h z
  rw [hMz, dotProduct_comm z w] at h2
  set A := w ⬝ᵥ z
  set B := w ⬝ᵥ G⁻¹ *ᵥ w
  have hB : 0 ≤ B := by have := hG.inv.posSemidef.dotProduct_mulVec_nonneg w; simpa using this
  have hA : 0 ≤ A := by have := hM.inv.posSemidef.dotProduct_mulVec_nonneg w; simpa using this
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h3 : a * A ^ 2 ≤ B * A := by
      calc a * A ^ 2 ≤ a * (B * (z ⬝ᵥ G *ᵥ z)) := mul_le_mul_of_nonneg_left h1 ha.le
        _ = B * (a * (z ⬝ᵥ G *ᵥ z)) := by ring
        _ ≤ B * A := mul_le_mul_of_nonneg_left h2 hB
    have h4 : a * A ≤ B := le_of_mul_le_mul_right (by nlinarith) h0
    rw [inv_mul_eq_div, le_div_iff₀ ha]; linarith

lemma posDef_of_form {G M : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hMt : Mᵀ = M) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ M *ᵥ x) : M.PosDef := (RvKA.inv_diag_le hG hMt ha h).1

end Forms

section Abstract
open Matrix Filter Topology MeasureTheory
variable {n : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Normalised Gram matrix over `C`. -/
def nGram (ν : Measure X) (C : Set X) (t : ℝ) (σ : Fin n → X → ℝ) (ρ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => t * (∫ u in C, σ i u * σ k u ∂ν) / (ρ i * ρ k)

lemma nGram_symm (C : Set X) (t : ℝ) (σ : Fin n → X → ℝ) (ρ : Fin n → ℝ) : (nGram ν C t σ ρ)ᵀ = nGram ν C t σ ρ := by
  ext i k; simp only [transpose_apply, nGram, mul_comm (σ k _), mul_comm (ρ k)]

lemma nGram_form {C : Set X} (t : ℝ) {σ : Fin n → X → ℝ} (ρ : Fin n → ℝ) (hint : ∀ i k, IntegrableOn (fun u => σ i u * σ k u) C ν)
    (x : Fin n → ℝ) : x ⬝ᵥ nGram ν C t σ ρ *ᵥ x = t * ∫ u in C, (∑ i, x i / ρ i * σ i u) ^ 2 ∂ν := by
  have e2 : ∀ ω, (∑ i, x i / ρ i * σ i ω) ^ 2 = ∑ i, ∑ k, (x i / ρ i) * (x k / ρ k) * (σ i ω * σ k ω) := fun ω => by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _, RvKA.quad_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint i k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, nGram]; ring

set_option maxHeartbeats 1000000 in
/-- **Ball inside cell**: symbols `σ_i(N,·)` on a cell `C ⊇ B`; interior indices (`¬ bd i`) converge on `B`, `σ_i → φ_i`, dominated by `Φ_i` on `C`,
`ρ_i² → t∫_Bφ_i²`; at most one boundary index, with `ρ → ∞` and normalised diagonal entry `→ 1`. Then the normalised Gram matrix over
the cell is, eventually, at least `aG` for every `a < 1`, and at most a constant times `G`, `G` the limit matrix over the ball. -/
theorem gram_cell_ball {C B : Set X} (hC : MeasurableSet C) (hB : MeasurableSet B) (hBC : B ⊆ C) (bd : Fin n → Prop) (h1bd : ∀ i k, bd i → bd k → i = k)
    {t : ℝ} (ht : 0 < t) {σ : ℕ → Fin n → X → ℝ} (hσm : ∀ N i, Measurable (σ N i))
    (hint : ∀ᶠ N in atTop, ∀ i k, IntegrableOn (fun u => σ N i u * σ N k u) C ν)
    {φ Φ : Fin n → X → ℝ} (hΦ : ∀ i k, ¬ (bd i ∧ bd k) → IntegrableOn (fun u => Φ i u * Φ k u) C ν)
    (hdom : ∀ᶠ N in atTop, ∀ i, ∀ᵐ u ∂(ν.restrict C), |σ N i u| ≤ Φ i u)
    (hlim : ∀ i, ¬ bd i → ∀ᵐ u ∂(ν.restrict B), Tendsto (fun N => σ N i u) atTop (𝓝 (φ i u)))
    {ρ : ℕ → Fin n → ℝ} (hρ0 : ∀ᶠ N in atTop, ∀ i, 0 < ρ N i)
    (hφ : ∀ i, ¬ bd i → 0 < ∫ u in B, φ i u ^ 2 ∂ν) (hρ : ∀ i, ¬ bd i → Tendsto (fun N => ρ N i ^ 2) atTop (𝓝 (t * ∫ u in B, φ i u ^ 2 ∂ν)))
    (hρb : ∀ i, bd i → Tendsto (fun N => ρ N i) atTop atTop)
    (hdiag : ∀ i, bd i → Tendsto (fun N => nGram ν C t (σ N) (ρ N) i i) atTop (𝓝 1))
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hGi : ∀ i k, ¬ bd i → ¬ bd k → G i k = (∫ u in B, φ i u * φ k u ∂ν) /
      (√(∫ u in B, φ i u ^ 2 ∂ν) * √(∫ u in B, φ k u ^ 2 ∂ν))) (hGb : ∀ i k, bd i ∨ bd k → G i k = if i = k then 1 else 0) :
    (∀ a < 1, ∀ᶠ N in atTop, ∀ x, a * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ nGram ν C t (σ N) (ρ N) *ᵥ x) ∧
    ∃ K > 0, ∀ᶠ N in atTop, ∀ x, x ⬝ᵥ nGram ν C t (σ N) (ρ N) *ᵥ x ≤ K * (x ⬝ᵥ G *ᵥ x) := by
  classical
  set I : Fin n → ℝ := fun i => ∫ u in B, φ i u ^ 2 ∂ν
  have hρlim : ∀ i, ¬ bd i → Tendsto (fun N => ρ N i) atTop (𝓝 (√t * √(I i))) := fun i hi => by
    have := (hρ i hi).sqrt
    rw [Real.sqrt_mul ht.le] at this
    refine this.congr' ?_
    filter_upwards [hρ0] with N hN; exact Real.sqrt_sq (hN i).le
  have hρpos : ∀ i, ¬ bd i → 0 < √t * √(I i) := fun i hi => mul_pos (Real.sqrt_pos.2 ht) (Real.sqrt_pos.2 (hφ i hi))
  -- bounds of the entries over `C`
  have hent : ∀ i k, ¬ (bd i ∧ bd k) → ∀ᶠ N in atTop, |∫ u in C, σ N i u * σ N k u ∂ν| ≤ ∫ u in C, Φ i u * Φ k u ∂ν := fun i k hik => by
    filter_upwards [hdom] with N hN
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hΦ i k hik) ?_
    filter_upwards [hN i, hN k] with u h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  -- cross entries with a boundary index
  have hcross : ∀ i k, bd i → ¬ bd k → Tendsto (fun N => nGram ν C t (σ N) (ρ N) i k) atTop (𝓝 0) := fun i k hi hk => by
    set A := ∫ u in C, Φ i u * Φ k u ∂ν
    have hl : Tendsto (fun N => t * A / (ρ N i * ρ N k)) atTop (𝓝 0) :=
      ((hρb i hi).atTop_mul_pos (hρpos k hk) (hρlim k hk)).const_div_atTop _
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hent i k (fun h => hk h.2), hρ0] with N h1 h2
    have h3 := mul_pos (h2 i) (h2 k)
    rw [nGram, Real.norm_eq_abs, abs_div, abs_of_pos h3, abs_mul, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ht.le) h3.le
  -- the comparison matrix
  set P : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N i k =>
    if ¬ bd i ∧ ¬ bd k then nGram ν B t (σ N) (ρ N) i k else nGram ν C t (σ N) (ρ N) i k
  have hPlim : ∀ i k, Tendsto (fun N => P N i k) atTop (𝓝 (G i k)) := fun i k => by
    by_cases hik : ¬ bd i ∧ ¬ bd k
    · simp only [P, hik, not_false_eq_true, and_self, ite_true]
      have hB' : ∀ N, Measurable fun u => σ N i u * σ N k u := fun N => (hσm N i).mul (hσm N k)
      have h1 : Tendsto (fun N => ∫ u in B, σ N i u * σ N k u ∂ν) atTop (𝓝 (∫ u in B, φ i u * φ k u ∂ν)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => Φ i u * Φ k u) (Eventually.of_forall fun N => (hB' N).aestronglyMeasurable) ?_
          ((hΦ i k fun h => hik.1 h.1).mono_set hBC) ?_
        · filter_upwards [hdom] with N hN
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hBC (hN i), ae_restrict_of_ae_restrict_of_subset hBC (hN k)] with u h1 h2
          rw [norm_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        · filter_upwards [hlim i hik.1, hlim k hik.2] with u h1 h2; exact h1.mul h2
      have h2 := (h1.const_mul t).div ((hρlim i hik.1).mul (hρlim k hik.2)) (mul_pos (hρpos i hik.1) (hρpos k hik.2)).ne'
      rw [hGi i k hik.1 hik.2]
      rw [show √t * √(I i) * (√t * √(I k)) = t * (√(I i) * √(I k)) by rw [mul_mul_mul_comm, Real.mul_self_sqrt ht.le], mul_div_mul_left _ _ ht.ne'] at h2
      exact h2
    · have hb : bd i ∨ bd k := by by_contra h; exact hik (not_or.1 h)
      simp only [P, hik, ite_false]
      rw [hGb i k hb]
      by_cases e : i = k
      · subst e; rw [ite_eq_left rfl]; exact hdiag i (by tauto)
      · rw [ite_eq_right e]
        rcases hb with h | h
        · exact hcross i k h fun h' => e (h1bd _ _ h h')
        · refine (hcross k i h fun h' => e (h1bd _ _ h' h)).congr fun N => ?_
          exact congrFun (congrFun (nGram_symm C t (σ N) (ρ N)) i) k
  have hMP : ∀ᶠ N in atTop, ∀ x, x ⬝ᵥ P N *ᵥ x ≤ x ⬝ᵥ nGram ν C t (σ N) (ρ N) *ᵥ x := by
    filter_upwards [hint] with N hN x
    set y : Fin n → ℝ := fun i => if ¬ bd i then x i else 0
    have hd := nGram_form t (ρ N) (fun i k => (hN i k).mono_set (Set.sdiff_subset (t := B))) y
    have e1 : x ⬝ᵥ nGram ν C t (σ N) (ρ N) *ᵥ x - x ⬝ᵥ P N *ᵥ x = y ⬝ᵥ nGram ν (C \ B) t (σ N) (ρ N) *ᵥ y := by
      rw [RvKA.quad_entry, RvKA.quad_entry, RvKA.quad_entry, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : ¬ bd i ∧ ¬ bd k
      · have h1 := setIntegral_sdiff hB (hN i k) hBC
        simp only [P, y, h, not_false_eq_true, and_self, ite_true, nGram]
        rw [h1]; ring
      · simp only [P, h, ite_false, sub_self]
        have : y i * y k = 0 := by
          rcases not_and_or.1 h with h' | h' <;> simp [y, not_not.1 h']
        rw [show y i * nGram ν (C \ B) t (σ N) (ρ N) i k * y k = y i * y k * nGram ν (C \ B) t (σ N) (ρ N) i k by ring, this, zero_mul]
    have h2 : 0 ≤ y ⬝ᵥ nGram ν (C \ B) t (σ N) (ρ N) *ᵥ y := by
      rw [hd]; exact mul_nonneg ht.le (integral_nonneg fun _ => sq_nonneg _)
    linarith
  refine ⟨fun a ha => ?_, ?_⟩
  · filter_upwards [RvKA.quad_lower_ev hG hPlim ha, hMP] with N h1 h2 x
    exact (h1 x).trans (h2 x)
  · -- upper bound
    have hdb : ∀ i, ∃ K > 0, ∀ᶠ N in atTop, nGram ν C t (σ N) (ρ N) i i ≤ K := fun i => by
      by_cases hi : bd i
      · exact ⟨2, by norm_num, (hdiag i hi).eventually (ge_mem_nhds (by norm_num))⟩
      · set A := ∫ u in C, Φ i u * Φ i u ∂ν
        have hA : 0 ≤ A := integral_nonneg fun u => mul_self_nonneg _
        have hl := tendsto_const_nhds (x := t * A) (f := (atTop : Filter ℕ)) |>.div (hρ i hi) (mul_pos ht (hφ i hi)).ne'
        refine ⟨t * A / (t * I i) + 1, by have := hφ i hi; positivity, ?_⟩
        filter_upwards [hl.eventually (ge_mem_nhds (lt_add_one _)), hent i i (fun h => hi h.1), hρ0] with N h1 h2 h3
        refine le_trans ?_ h1
        show t * _ / (ρ N i * ρ N i) ≤ t * A / ρ N i ^ 2
        rw [← sq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) ht.le) (sq_nonneg _)
    choose Kd hKd0 hKd using hdb
    obtain ⟨m, hm, hlow⟩ := GaussianLean.posDef_quad_lower G hG
    set K := ∑ i, Kd i
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => (hKd0 i).le
    refine ⟨n * K / m + 1, by positivity, ?_⟩
    filter_upwards [eventually_all.2 hKd, hint] with N h1 h2 x
    have hx : m * ∑ i, x i ^ 2 ≤ x ⬝ᵥ G *ᵥ x := by
      have := hlow (WithLp.toLp 2 x)
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa using this
    have hS : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : x ⬝ᵥ nGram ν C t (σ N) (ρ N) *ᵥ x ≤ n * K * ∑ i, x i ^ 2 := by
      rw [nGram_form t (ρ N) h2]
      have h4 : ∫ u in C, (∑ i, x i / ρ N i * σ N i u) ^ 2 ∂ν ≤ ∫ u in C, n * ∑ i, (x i / ρ N i) ^ 2 * (σ N i u * σ N i u) ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
          ((integrable_finsetSum _ fun i _ => (h2 i i).const_mul _).const_mul _) (Eventually.of_forall fun u => ?_)
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => x i / ρ N i * σ N i u)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        refine this.trans (le_of_eq ?_)
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (h2 i i).const_mul _] at h4
      refine (mul_le_mul_of_nonneg_left h4 ht.le).trans ?_
      calc t * (n * ∑ i, ∫ u in C, (x i / ρ N i) ^ 2 * (σ N i u * σ N i u) ∂ν) = n * ∑ i, nGram ν C t (σ N) (ρ N) i i * x i ^ 2 := by
            rw [mul_left_comm, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_const_mul, nGram]; ring
        _ ≤ n * ∑ i, K * x i ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((h1 i).trans ?_) (sq_nonneg _)) (Nat.cast_nonneg _)
            exact Finset.single_le_sum (f := Kd) (fun i _ => (hKd0 i).le) (Finset.mem_univ i)
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hq0 : 0 ≤ x ⬝ᵥ G *ᵥ x := (mul_nonneg hm.le hS).trans hx
    calc _ ≤ n * K * ∑ i, x i ^ 2 := h3
      _ = n * K / m * (m * ∑ i, x i ^ 2) := by field_simp
      _ ≤ n * K / m * (x ⬝ᵥ G *ᵥ x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ _ := by rw [add_mul, one_mul]; linarith
end Abstract


section Symbol
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson Microergodic.C5b
variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

local notation "fE" => MLEJets.ClosedformA2W.foldE

/-- `∂_β f_{μ,β} = ∑_j μ_j ∂_β b_j(·;β)`. -/
def dfB (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (ω : Freq d) : ℝ :=
  ∑ j, μ j * deriv (fun β' => bβ β' j ω) β

/-- The derivative along `β` with `(μ₀^c, μ_1, …, μ_J)` held fixed, `μ₀^c = μ₀ - 2μ₀(β' - β)log N`: `∂_βf + 2μ₀ log N b₀`. -/
def dfC (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ) (ω : Freq d) : ℝ :=
  dfB bβ μ β ω + 2 * μ 0 * Real.log (Nh D N) * bβ β 0 ω

/-- The folded score symbol of `β` in the centred coordinates. -/
def symB (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ) (ω : Freq d) : ℝ :=
  fE (D.h N) (dfC D bβ μ β N) ω / fE (D.h N) f ω

lemma bracket_two {s : ℝ} (hs : 0 ≤ s) {ω : Freq d} (h : ‖ω‖ ≤ 1) : (2 : ℝ) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- `|∂_βf + 2μ₀ log(1+|ω|) b₀| ≤ C(1+|ω|)^{-2β}`. -/
lemma dfB_bound (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C, 0 ≤ C ∧ ∀ ω : Freq d, |dfB bβ μ β ω + 2 * μ 0 * Real.log (1 + ‖ω‖) * bβ β 0 ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * β)) := by
  obtain ⟨-, Ke, hKe0, hKe⟩ := GM.eRem_bound Mo A
  obtain ⟨Kh, hKh0, hKh⟩ := GM.dbeta_hi_bound Mo A
  choose Kd hKd0 hKd using fun j => GM.dbeta_bound Mo A j
  obtain ⟨c₁, c₂, hc₁, hb0⟩ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ bβ β 0 ω ∧ bβ β 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := Mo.basis.b0_asymp
  obtain ⟨Kℓ, hKℓ⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (AssD.ell_continuousOn A 0)
  have hβ0 := Mo.beta_nonneg
  have hg := gam1_pos Mo
  have hμ := Mo.density.mu0_pos
  have hc₂ : 0 ≤ c₂ := by have := (hb0 0).1.trans (hb0 0).2; simp at this; linarith
  have hb0' : ∀ ω, |bβ β 0 ω| ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_nonneg (le_trans (by positivity) (hb0 ω).1)]; exact (hb0 ω).2
  set S := ∑ j, |μ j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKS : 0 ≤ ∑ j, |μ j| * Kd j := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hKd0 j)
  refine ⟨(∑ j, |μ j| * Kd j) * 2 ^ (2 * β) + 2 * μ 0 * Real.log 2 * c₂ + (μ 0 * Ke + S * Kh + μ 0 * (2 * Real.log 2 + |Kℓ|) * c₂), by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity, fun ω => ?_⟩
  have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  set X := (1 + ‖ω‖) ^ (-(2 * β))
  have hX : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hA1 : 0 ≤ (∑ j, |μ j| * Kd j) * 2 ^ (2 * β) + 2 * μ 0 * Real.log 2 * c₂ := by positivity
  have hA2 : 0 ≤ μ 0 * Ke + S * Kh + μ 0 * (2 * Real.log 2 + |Kℓ|) * c₂ := by positivity
  rcases le_total ‖ω‖ 1 with h1 | h1
  · have e1 : |dfB bβ μ β ω| ≤ (∑ j, |μ j| * Kd j) * 2 ^ (2 * β) * X := by
      have h2 : 1 ≤ 2 ^ (2 * β) * X := by
        have := mul_le_mul_of_nonneg_left (bracket_two (s := 2 * β) (by linarith) h1) (by positivity : (0 : ℝ) ≤ 2 ^ (2 * β))
        rwa [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero] at this
      rw [mul_assoc]
      refine le_trans ?_ (le_mul_of_one_le_right hKS h2)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((hKd j ω).trans ?_) (abs_nonneg _)
      exact mul_le_of_le_one_right (hKd0 j) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (by linarith [d_lt_sub_epsL Mo, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
    have e2 : |2 * μ 0 * Real.log (1 + ‖ω‖) * bβ β 0 ω| ≤ 2 * μ 0 * Real.log 2 * c₂ * X := by
      have h3 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
      have h4 : Real.log (1 + ‖ω‖) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * μ 0 * Real.log (1 + ‖ω‖)), mul_assoc (2 * μ 0 * Real.log 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (hb0' ω) (abs_nonneg _) (by positivity)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ((∑ j, |μ j| * Kd j) * 2 ^ (2 * β) + 2 * μ 0 * Real.log 2 * c₂) * X := by rw [add_mul]; exact add_le_add e1 e2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX.le
  · have hω0 : 0 < ‖ω‖ := by linarith
    have hω : ω ≠ 0 := norm_pos_iff.1 hω0
    have hsp : ‖ω‖⁻¹ • ω ∈ sphere (0 : Freq d) 1 := MLEJets.ClosedformA2W.normalize_sphere hω
    have h2 : dfB bβ μ β ω + 2 * μ 0 * Real.log (1 + ‖ω‖) * bβ β 0 ω = μ 0 * eRem bβ ℓ β ω + ∑ j : Fin J, μ j.succ * dbeta bβ β j.succ ω +
        μ 0 * (2 * (Real.log (1 + ‖ω‖) - Real.log ‖ω‖) + ℓ β 0 (‖ω‖⁻¹ • ω)) * bβ β 0 ω := by
      unfold dfB eRem logWeight dbeta
      rw [Fin.sum_univ_succ]; ring
    have hle : ∀ t : ℝ, 0 ≤ t → (1 + ‖ω‖) ^ (-(2 * β + t)) ≤ X := fun t ht =>
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have e1 : |μ 0 * eRem bβ ℓ β ω| ≤ μ 0 * Ke * X := by
      rw [abs_mul, abs_of_pos hμ, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hKe ω h1).trans (mul_le_mul_of_nonneg_left (hle 1 zero_le_one) hKe0)) hμ.le
    have e2 : |∑ j : Fin J, μ j.succ * dbeta bβ β j.succ ω| ≤ S * Kh * X := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j : Fin J, |μ j.succ| * (Kh * X) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hKh j.succ (Fin.succ_pos j) ω h1).trans (mul_le_mul_of_nonneg_left (hle _ (by linarith)) hKh0)) (abs_nonneg _)
        _ ≤ S * (Kh * X) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [S]; rw [Fin.sum_univ_succ (n := J)]; linarith [abs_nonneg (μ 0)]
        _ = _ := by ring
    have e3 : |μ 0 * (2 * (Real.log (1 + ‖ω‖) - Real.log ‖ω‖) + ℓ β 0 (‖ω‖⁻¹ • ω)) * bβ β 0 ω| ≤ μ 0 * (2 * Real.log 2 + |Kℓ|) * c₂ * X := by
      have h3 : 0 ≤ Real.log (1 + ‖ω‖) - Real.log ‖ω‖ := sub_nonneg.2 (Real.log_le_log hω0 (by linarith))
      have h4 : Real.log (1 + ‖ω‖) - Real.log ‖ω‖ ≤ Real.log 2 := by
        rw [← Real.log_div (by positivity) hω0.ne']
        exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hω0]; linarith)
      have h5 : |ℓ β 0 (‖ω‖⁻¹ • ω)| ≤ |Kℓ| := (hKℓ _ hsp).trans (le_abs_self _)
      rw [abs_mul, abs_mul, abs_of_pos hμ, mul_assoc (μ 0 * _)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ h5)) hμ.le) (hb0' ω) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [h2]
    calc _ ≤ _ := abs_add_three _ _ _
      _ ≤ (μ 0 * Ke + S * Kh + μ 0 * (2 * Real.log 2 + |Kℓ|) * c₂) * X := by rw [add_mul, add_mul]; exact add_le_add (add_le_add e1 e2) e3
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX.le

/-- `|log y| ≤ (y^a + y^{-a})/a`. -/
lemma abs_log_le' {y a : ℝ} (hy : 0 < y) (ha : 0 < a) : |Real.log y| ≤ (y ^ a + y ^ (-a)) / a := by
  have h1 := Real.log_le_rpow_div hy.le ha
  have h2 := Real.log_le_rpow_div (inv_pos.2 hy).le ha
  rw [Real.log_inv, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at h2
  have h3 := Real.rpow_nonneg hy.le a; have h4 := Real.rpow_nonneg hy.le (-a)
  rw [add_div]
  rw [abs_le]
  constructor
  · have : 0 ≤ y ^ a / a := by positivity
    linarith
  · have : 0 ≤ y ^ (-a) / a := by positivity
    linarith

/-- The envelope `1 + |w|^{-a} + |w|^a`. -/
def envA (a : ℝ) (w : Freq d) : ℝ := 1 + ‖w‖ ^ (-a) + ‖w‖ ^ a

/-- Uniform envelope of the centred derivative at scale `1/h`. -/
lemma dfC_env (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ N, D.h N ≤ 1 → ∀ w : Freq d, w ≠ 0 →
      |dfC D bβ μ β N ((D.h N)⁻¹ • w)| ≤ C * (1 + ‖(D.h N)⁻¹ • w‖) ^ (-(2 * β)) * envA a w := by
  obtain ⟨C0, hC0, h0⟩ := dfB_bound Mo A
  obtain ⟨c₁, c₂, hc₁, hb0⟩ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ bβ β 0 ω ∧ bβ β 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := Mo.basis.b0_asymp
  have hc₂ : 0 ≤ c₂ := by have := (hb0 0).1.trans (hb0 0).2; simp at this; linarith
  have hμ := Mo.density.mu0_pos
  have hr : 0 < D.c * π := Mo.gcHyp.r_pos
  set r := D.c * π
  set Cl := (r ^ a + r ^ (-a)) * 2 / a
  have hCl : 0 ≤ Cl := by positivity
  refine ⟨C0 + 2 * μ 0 * c₂ * Cl, by positivity, fun N hN w hw => ?_⟩
  have hh : 0 < D.h N := Mo.design.h_pos N
  have hw0 := norm_pos_iff.2 hw
  set ω := (D.h N)⁻¹ • w
  have hωn : ‖ω‖ = (D.h N)⁻¹ * ‖w‖ := by simp only [ω]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le]
  set X := (1 + ‖ω‖) ^ (-(2 * β))
  have hX : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  set x := D.h N * (1 + ‖ω‖)
  have hxe : x = D.h N + ‖w‖ := by simp only [x]; rw [hωn]; field_simp
  have hx : 0 < x := by rw [hxe]; positivity
  have hE1 : 1 ≤ envA a w := by
    have := Real.rpow_nonneg hw0.le (-a); have := Real.rpow_nonneg hw0.le a; unfold envA; linarith
  have hlog : |Real.log (Nh D N) - Real.log (1 + ‖ω‖)| ≤ Cl * envA a w := by
    have e1 : Real.log (Nh D N) - Real.log (1 + ‖ω‖) = Real.log (r / x) := by
      rw [← Real.log_div (by unfold Nh; positivity) (by positivity)]
      congr 1; unfold Nh; simp only [x, r]; field_simp
    rw [e1]
    refine (abs_log_le' (div_pos hr hx) ha).trans ?_
    have p1 : x ^ (-a) ≤ ‖w‖ ^ (-a) := Real.rpow_le_rpow_of_nonpos hw0 (by rw [hxe]; linarith) (by linarith)
    have p2 : x ^ a ≤ 1 + ‖w‖ ^ a := by
      refine (Real.rpow_le_rpow hx.le (by rw [hxe]; linarith : x ≤ 1 + ‖w‖) ha.le).trans ?_
      have := Real.rpow_add_le_add_rpow zero_le_one hw0.le ha.le ha1
      rwa [Real.one_rpow] at this
    have q1 : (r / x) ^ a = r ^ a * x ^ (-a) := by rw [Real.div_rpow hr.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
    have q2 : (r / x) ^ (-a) = r ^ (-a) * x ^ a := by rw [Real.div_rpow hr.le hx.le, Real.rpow_neg hx.le, div_inv_eq_mul]
    rw [q1, q2, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ha.le
    have r1 := Real.rpow_pos_of_pos hr a; have r2 := Real.rpow_pos_of_pos hr (-a)
    have w1 := Real.rpow_nonneg hw0.le (-a); have w2 := Real.rpow_nonneg hw0.le a
    unfold envA
    have s1 := mul_le_mul_of_nonneg_left p1 r1.le
    have s2 := mul_le_mul_of_nonneg_left p2 r2.le
    nlinarith [mul_nonneg r1.le w1, mul_nonneg r1.le w2, mul_nonneg r2.le w1, mul_nonneg r2.le w2]
  have e2 : dfC D bβ μ β N ω = (dfB bβ μ β ω + 2 * μ 0 * Real.log (1 + ‖ω‖) * bβ β 0 ω) +
      2 * μ 0 * (Real.log (Nh D N) - Real.log (1 + ‖ω‖)) * bβ β 0 ω := by unfold dfC; ring
  have hb : |bβ β 0 ω| ≤ c₂ * X := by
    rw [abs_of_nonneg (le_trans (by positivity) (hb0 ω).1)]; exact (hb0 ω).2
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have t1 : |dfB bβ μ β ω + 2 * μ 0 * Real.log (1 + ‖ω‖) * bβ β 0 ω| ≤ C0 * X * envA a w :=
    (h0 ω).trans (le_mul_of_one_le_right (by positivity) hE1)
  have t2 : |2 * μ 0 * (Real.log (Nh D N) - Real.log (1 + ‖ω‖)) * bβ β 0 ω| ≤ 2 * μ 0 * (Cl * envA a w) * (c₂ * X) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * μ 0)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) hb (abs_nonneg _) (by positivity)
  calc _ ≤ C0 * X * envA a w + 2 * μ 0 * (Cl * envA a w) * (c₂ * X) := add_le_add t1 t2
    _ = _ := by ring

/-- Termwise limit. -/
lemma dfC_scale (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) {w : Freq d} (hw : w ≠ 0) :
    Tendsto (fun N => D.h N ^ (-(2 * β)) * dfC D bβ μ β N ((D.h N)⁻¹ • w)) atTop
      (𝓝 (μ 0 * (-2 * Real.log (‖w‖ / (D.c * π)) + ℓ β 0 (‖w‖⁻¹ • w)) * jetTerm (eβ β 0) (2 * β) w)) := by
  obtain ⟨-, Ke, hKe0, hKe⟩ := GM.eRem_bound Mo A
  obtain ⟨Kh, hKh0, hKh⟩ := GM.dbeta_hi_bound Mo A
  have hβ0 := Mo.beta_nonneg
  have hg := gam1_pos Mo
  have hr : 0 < D.c * π := Mo.gcHyp.r_pos
  have hw0 := norm_pos_iff.2 hw
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have h0 : Tendsto D.h atTop (𝓝 0) := Mo.design.h_tendsto
  obtain ⟨δ, hδ, C, hC⟩ := RvKA.b_expansion Mo 0
  have hb := RvKA.jet_scale (g := bβ β 0) hδ hC hh h0 hw
  rw [Mo.gamma_zero, add_zero, one_mul] at hb
  have hn : ∀ N, ‖(D.h N)⁻¹ • w‖ = (D.h N)⁻¹ * ‖w‖ := fun N => by rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hh N)).le]
  have hbig : ∀ᶠ N in atTop, 1 ≤ ‖(D.h N)⁻¹ • w‖ := by
    filter_upwards [h0.eventually (ge_mem_nhds hw0)] with N hN
    rw [hn, inv_mul_eq_div, one_le_div (hh N)]; exact hN
  have hrem : ∀ (g : Freq d → ℝ) (K t : ℝ), 0 ≤ K → 0 < t → (∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + t))) →
      Tendsto (fun N => D.h N ^ (-(2 * β)) * g ((D.h N)⁻¹ • w)) atTop (𝓝 0) := fun g K t hK ht hg' => by
    have hl : Tendsto (fun N => K * ‖w‖ ^ (-(2 * β + t)) * D.h N ^ t) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 t (Or.inr ht.le)).tendsto.comp h0).const_mul (K * ‖w‖ ^ (-(2 * β + t)))
      simpa [Real.zero_rpow ht.ne'] using this
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hbig] with N hN
    have hhN := hh N
    have h1 := hg' _ hN
    have h2 : (1 + ‖(D.h N)⁻¹ • w‖) ^ (-(2 * β + t)) ≤ D.h N ^ (2 * β + t) * ‖w‖ ^ (-(2 * β + t)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith) : _ ≤ ‖(D.h N)⁻¹ • w‖ ^ (-(2 * β + t))).trans (le_of_eq ?_)
      rw [hn, Real.mul_rpow (inv_pos.2 hhN).le hw0.le, Real.inv_rpow hhN.le, Real.rpow_neg hhN.le, inv_inv]
    have h3 : 0 < D.h N ^ (-(2 * β)) := Real.rpow_pos_of_pos hhN _
    have h4 : D.h N ^ (-(2 * β)) * D.h N ^ (2 * β + t) = D.h N ^ t := by rw [← Real.rpow_add hhN]; ring_nf
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h3]
    calc _ ≤ D.h N ^ (-(2 * β)) * (K * (D.h N ^ (2 * β + t) * ‖w‖ ^ (-(2 * β + t)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK)) h3.le
      _ = _ := by rw [← h4]; ring
  have r1 := (hrem (eRem bβ ℓ β) Ke 1 hKe0 one_pos hKe).const_mul (μ 0)
  have r2 : Tendsto (fun N => ∑ j : Fin J, μ j.succ * (D.h N ^ (-(2 * β)) * dbeta bβ β j.succ ((D.h N)⁻¹ • w))) atTop (𝓝 (∑ _j : Fin J, 0)) :=
    tendsto_finsetSum _ fun j _ => by
      have := (hrem (dbeta bβ β j.succ) Kh _ hKh0 (by linarith : 0 < gam1 γ γR / 2) (hKh j.succ (Fin.succ_pos j))).const_mul (μ j.succ)
      rwa [mul_zero] at this
  have r3 := hb.const_mul (μ 0 * (-2 * Real.log (‖w‖ / (D.c * π)) + ℓ β 0 (‖w‖⁻¹ • w)))
  have r := (r1.add r2).add r3
  rw [mul_zero, Finset.sum_const_zero, add_zero, zero_add] at r
  refine r.congr fun N => ?_
  have hhN := hh N
  have hdir : ‖(D.h N)⁻¹ • w‖⁻¹ • ((D.h N)⁻¹ • w) = ‖w‖⁻¹ • w := by
    rw [hn, smul_smul]; congr 1; field_simp
  have hlg : Real.log (Nh D N) = Real.log ‖(D.h N)⁻¹ • w‖ - Real.log (‖w‖ / (D.c * π)) := by
    rw [← Real.log_div (by rw [hn]; positivity) (by positivity)]
    congr 1; rw [hn]; unfold Nh; field_simp
  show _ = D.h N ^ (-(2 * β)) * dfC D bβ μ β N ((D.h N)⁻¹ • w)
  unfold dfC dfB eRem logWeight dbeta
  rw [hdir, hlg, Fin.sum_univ_succ]
  have : ∀ j : Fin J, μ j.succ * (D.h N ^ (-(2 * β)) * deriv (fun β'' => bβ β'' j.succ ((D.h N)⁻¹ • w)) β) =
      D.h N ^ (-(2 * β)) * (μ j.succ * deriv (fun β'' => bβ β'' j.succ ((D.h N)⁻¹ • w)) β) := fun j => by ring
  simp only [this, ← Finset.mul_sum]
  ring

lemma fE_eq (h : ℝ) (g : Freq d → ℝ) (ω : Freq d) : fE h g ω = ∑' q : Fin d → ℤ, g (ω + latticePt d (2 * π / h) q) := by
  unfold MLEJets.ClosedformA2W.foldE; exact tsum_congr fun q => by rw [RvKA.zE_latticePt]

lemma scale_pt {h : ℝ} (u : Freq d) (q : Fin d → ℤ) : h⁻¹ • u + latticePt d (2 * π / h) q = h⁻¹ • (u + latticePt d (2 * π) q) := by
  rw [smul_add, ← RvKA.zE_latticePt, ← RvKA.zE_latticePt, smul_smul, div_eq_inv_mul]

lemma fE_scaled (h : ℝ) (g : Freq d → ℝ) (u : Freq d) : fE h g (h⁻¹ • u) = ∑' q : Fin d → ℤ, g (h⁻¹ • (u + latticePt d (2 * π) q)) := by
  rw [fE_eq]; exact tsum_congr fun q => by rw [scale_pt]

/-- On the cell `|u|_∞ ≤ π`, the aliases are far: `|u + 2πq| ≥ |2πq|/(2√d)` and `≥ 1`, `q ≠ 0`. -/
lemma alias_far (hd : 0 < d) {u : Freq d} (hu : ‖WithLp.ofLp u‖ ≤ π) {q : Fin d → ℤ} (hq : q ≠ 0) :
    ‖latticePt d (2 * π) q‖ / (2 * √d) ≤ ‖u + latticePt d (2 * π) q‖ ∧ 1 ≤ ‖u + latticePt d (2 * π) q‖ := by
  have hπ := Real.pi_gt_three
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set p := WithLp.ofLp (latticePt d (2 * π) q : Freq d)
  have hp : 2 * π ≤ ‖p‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    have h1 : p i = 2 * π * (q i : ℝ) := by
      simp only [p]; rw [← RvKA.zE_latticePt]; simp [zE, zvec]
    have h2 : (1 : ℝ) ≤ |(q i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    calc 2 * π ≤ 2 * π * |(q i : ℝ)| := le_mul_of_one_le_right (by positivity) h2
      _ = ‖p i‖ := by rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      _ ≤ ‖p‖ := norm_le_pi_norm p i
  have h3 : ‖p‖ - π ≤ ‖u + latticePt d (2 * π) q‖ := by
    have h4 := GaussianLean.Poisson.norm_le_norm_toLp (WithLp.ofLp (u + latticePt d (2 * π) q))
    rw [WithLp.toLp_ofLp, WithLp.ofLp_add] at h4
    have h5 := norm_sub_norm_le p (-(WithLp.ofLp u))
    rw [norm_neg, sub_neg_eq_add, add_comm p] at h5
    linarith
  have h6 : ‖latticePt d (2 * π) q‖ ≤ √d * ‖p‖ := by
    have := GaussianLean.norm_toLp_le_sqrt p; rwa [WithLp.toLp_ofLp] at this
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ (by positivity)]
  have : ‖p‖ / 2 ≤ ‖u + latticePt d (2 * π) q‖ := by linarith
  nlinarith

/-- `|s_β^c(u/h)| ≤ K(1 + |u|^{-a})` on the cell. -/
lemma symB_env (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (had : (d : ℝ) < 2 * β - a) :
    ∃ K, 0 ≤ K ∧ ∀ N, D.h N ≤ 1 → ∀ u : Freq d, u ≠ 0 → ‖WithLp.ofLp u‖ ≤ π →
      |symB D bβ f μ β N ((D.h N)⁻¹ • u)| ≤ K * (1 + ‖u‖ ^ (-a)) := by
  obtain ⟨C, hC0, hC⟩ := dfC_env Mo A ha ha1
  obtain ⟨c₁, c₂, hc₁, hf⟩ := Mo.density.asymp
  have hβ0 := Mo.beta_nonneg
  have hd := Mo.d_pos
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_trans (by positivity) (hf x).1
  set κ : ℝ := (2 * √d)⁻¹
  have hκ : 0 < κ := by positivity
  set B : (Fin d → ℤ) → ℝ := fun q => 3 * (κ ^ (-(2 * β - a)) * ‖latticePt d (2 * π) q‖ ^ (-(2 * β - a)))
  have hB : Summable B := ((summable_lattice_rpow_all (d := d) Real.two_pi_pos (by linarith)).mul_left _).mul_left _
  have hB0 : ∀ q, 0 ≤ B q := fun q => by positivity
  set S := ∑' q, B q
  have hS : 0 ≤ S := tsum_nonneg hB0
  set m := (1 + √d * π) ^ (-(2 * β))
  have hm : 0 < m := by positivity
  refine ⟨C / c₁ * (1 + (√d * π) ^ a + S / m), by positivity, fun N hN u hu hcell => ?_⟩
  have hh : 0 < D.h N := Mo.design.h_pos N
  have hu0 := norm_pos_iff.2 hu
  have huR : ‖u‖ ≤ √d * π := by
    have := GaussianLean.norm_toLp_le_sqrt (WithLp.ofLp u); rw [WithLp.toLp_ofLp] at this
    exact this.trans (mul_le_mul_of_nonneg_left hcell hs.le)
  set t := (1 + ‖(D.h N)⁻¹ • u‖) ^ (-(2 * β))
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hhβ : 0 < D.h N ^ (2 * β) := Real.rpow_pos_of_pos hh _
  -- denominator
  have hsumf : Summable fun q : Fin d → ℤ => f ((D.h N)⁻¹ • (u + latticePt d (2 * π) q)) := by
    refine Summable.of_nonneg_of_le (fun q => hf0 _) (fun q => (hf _).2) ?_
    have := (GaussianLean.summable_shift_bracket (d := d) (κ := 2 * π / D.h N) (by positivity) Mo.two_beta ((D.h N)⁻¹ • u)).mul_left c₂
    refine this.congr fun q => ?_
    rw [scale_pt]
  have hden : c₁ * t ≤ fE (D.h N) f ((D.h N)⁻¹ • u) := by
    rw [fE_scaled]
    have h1 := hsumf.le_tsum 0 fun q _ => hf0 _
    rw [show (latticePt d (2 * π) (0 : Fin d → ℤ) : Freq d) = 0 by rw [← RvKA.zE_latticePt]; ext i; simp [zE, zvec], add_zero] at h1
    exact (hf _).1.trans h1
  have htm : D.h N ^ (2 * β) * m ≤ t := by
    have h1 : (1 + ‖(D.h N)⁻¹ • u‖) ≤ (D.h N)⁻¹ * (1 + √d * π) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le, mul_add, mul_one]
      exact add_le_add ((one_le_inv₀ hh).2 hN) (mul_le_mul_of_nonneg_left huR (inv_pos.2 hh).le)
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith))
    rw [Real.mul_rpow (inv_pos.2 hh).le (by positivity), Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv]
  -- numerator
  have hterm : ∀ q : Fin d → ℤ, ‖dfC D bβ μ β N ((D.h N)⁻¹ • (u + latticePt d (2 * π) q))‖ ≤
      (if q = 0 then C * t * envA a u else 0) + C * D.h N ^ (2 * β) * B q := fun q => by
    by_cases hq : q = 0
    · subst hq
      rw [show (latticePt d (2 * π) (0 : Fin d → ℤ) : Freq d) = 0 by rw [← RvKA.zE_latticePt]; ext i; simp [zE, zvec], add_zero, ite_eq_left rfl]
      have := hC N hN u hu
      have h2 : 0 ≤ C * D.h N ^ (2 * β) * B 0 := by have := hB0 0; positivity
      rw [Real.norm_eq_abs]; linarith
    · obtain ⟨h1, h2⟩ := alias_far hd hcell hq
      set w := u + latticePt d (2 * π) q
      have hw0 : 0 < ‖w‖ := by linarith
      have hP : 0 < ‖latticePt d (2 * π) q‖ := by
        have := GaussianLean.two_pi_le_norm_latticePt (d := d) hq; linarith [Real.two_pi_pos]
      rw [ite_eq_right hq, zero_add, Real.norm_eq_abs]
      refine (hC N hN w (norm_pos_iff.1 hw0)).trans ?_
      have h3 : (1 + ‖(D.h N)⁻¹ • w‖) ^ (-(2 * β)) ≤ D.h N ^ (2 * β) * ‖w‖ ^ (-(2 * β)) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith) : _ ≤ ((D.h N)⁻¹ * ‖w‖) ^ (-(2 * β))).trans (le_of_eq ?_)
        rw [Real.mul_rpow (inv_pos.2 hh).le hw0.le, Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv]
      have h4 : envA a w ≤ 3 * ‖w‖ ^ a := by
        have k1 : ‖w‖ ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith)
        have k2 : 1 ≤ ‖w‖ ^ a := Real.one_le_rpow h2 ha.le
        unfold envA; linarith
      have h5 : ‖w‖ ^ (-(2 * β)) * ‖w‖ ^ a = ‖w‖ ^ (-(2 * β - a)) := by rw [← Real.rpow_add hw0]; ring_nf
      have h6 : ‖w‖ ^ (-(2 * β - a)) ≤ κ ^ (-(2 * β - a)) * ‖latticePt d (2 * π) q‖ ^ (-(2 * β - a)) := by
        rw [← Real.mul_rpow hκ.le hP.le]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
        simp only [κ]; rw [inv_mul_eq_div]; exact h1
      have he0 : 0 ≤ envA a w := by unfold envA; positivity
      calc _ ≤ C * (D.h N ^ (2 * β) * ‖w‖ ^ (-(2 * β))) * (3 * ‖w‖ ^ a) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hC0) h4 he0 (by positivity)
        _ = C * D.h N ^ (2 * β) * (3 * (‖w‖ ^ (-(2 * β)) * ‖w‖ ^ a)) := by ring
        _ ≤ C * D.h N ^ (2 * β) * B q := by
            rw [h5]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by norm_num)) (by positivity)
  have hsb : HasSum (fun q : Fin d → ℤ => (if q = 0 then C * t * envA a u else 0) + C * D.h N ^ (2 * β) * B q) (C * t * envA a u + C * D.h N ^ (2 * β) * S) :=
    (hasSum_ite_eq 0 _).add (hB.hasSum.mul_left _)
  have hnum : |fE (D.h N) (dfC D bβ μ β N) ((D.h N)⁻¹ • u)| ≤ C * t * envA a u + C * D.h N ^ (2 * β) * S := by
    rw [fE_scaled]; exact tsum_of_norm_bounded hsb hterm
  have hEu : envA a u ≤ 1 + ‖u‖ ^ (-a) + (√d * π) ^ a := by
    unfold envA; exact add_le_add le_rfl (Real.rpow_le_rpow hu0.le huR ha.le)
  have hua : 0 ≤ ‖u‖ ^ (-a) := by positivity
  have hRa : 0 ≤ (√d * π) ^ a := by positivity
  have hdpos := (mul_pos hc₁ ht).trans_le hden
  unfold symB
  rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
  have k1 : C * D.h N ^ (2 * β) * S ≤ C * (t / m) * S := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) hS
    rw [le_div_iff₀ hm]; exact htm
  calc _ ≤ C * t * (1 + ‖u‖ ^ (-a) + (√d * π) ^ a) + C * (t / m) * S :=
        hnum.trans (add_le_add (mul_le_mul_of_nonneg_left hEu (by positivity)) k1)
    _ = C / c₁ * ((1 + ‖u‖ ^ (-a) + (√d * π) ^ a) + S / m) * (c₁ * t) := by field_simp
    _ ≤ C / c₁ * (1 + (√d * π) ^ a + S / m) * (1 + ‖u‖ ^ (-a)) * (c₁ * t) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_assoc (C / c₁)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ S / m := by positivity
        nlinarith [mul_nonneg hRa hua, mul_nonneg this hua]
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- `s_β^c(u/h) → Φ_β(u)` on the punctured ball. -/
lemma symB_scale (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) {u : Freq d} (hu : u ≠ 0)
    (huc : ‖u‖ ≤ D.c * π) : Tendsto (fun N => symB D bβ f μ β N ((D.h N)⁻¹ • u)) atTop (𝓝 (PhiB (eβ β 0) (ℓ β 0) β D.c u)) := by
  have hr : 0 < D.c * π := Mo.gcHyp.r_pos
  have huπ : ‖u‖ ≤ π := huc.trans Mo.gcHyp.r_le_pi
  have hu0 := norm_pos_iff.2 hu
  have hβ := Mo.two_beta
  have hβ0 := Mo.beta_nonneg
  have hd := Mo.d_pos
  have hμ := Mo.density.mu0_pos
  set a := min 1 ((2 * β - d) / 2)
  have ha : 0 < a := lt_min one_pos (by linarith)
  have ha1 : a ≤ 1 := min_le_left _ _
  have had : (d : ℝ) < 2 * β - a := by have : a ≤ (2 * β - d) / 2 := min_le_right _ _; linarith
  obtain ⟨C, hC0, hC⟩ := dfC_env Mo A ha ha1
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have h0 : Tendsto D.h atTop (𝓝 0) := Mo.design.h_tendsto
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hcell : ‖WithLp.ofLp u‖ ≤ π := by
    have := GaussianLean.Poisson.norm_le_norm_toLp (WithLp.ofLp u); rw [WithLp.toLp_ofLp] at this; exact this.trans huπ
  have hP0 : (latticePt d (2 * π) (0 : Fin d → ℤ) : Freq d) = 0 := by rw [← RvKA.zE_latticePt]; ext i; simp [zE, zvec]
  have hne : ∀ q, u + latticePt d (2 * π) q ≠ 0 := fun q => by
    by_cases hq : q = 0
    · rw [hq, hP0, add_zero]; exact hu
    · exact norm_pos_iff.1 (by linarith [(alias_far hd hcell hq).2])
  set κ : ℝ := (2 * √d)⁻¹
  have hκ : 0 < κ := by positivity
  set b : (Fin d → ℤ) → ℝ := fun q => (if q = 0 then C * (‖u‖ ^ (-(2 * β)) * envA a u) else 0) +
    C * (3 * (κ ^ (-(2 * β - a)) * ‖latticePt d (2 * π) q‖ ^ (-(2 * β - a))))
  have hb : Summable b := (hasSum_ite_eq 0 _).summable.add
    ((((summable_lattice_rpow_all (d := d) Real.two_pi_pos (by linarith)).mul_left _).mul_left _).mul_left _)
  set F : Freq d → ℝ := fun w => (-2 * Real.log (‖w‖ / (D.c * π)) + ℓ β 0 (‖w‖⁻¹ • w)) * jetTerm (eβ β 0) (2 * β) w
  have hbd : ∀ᶠ N in atTop, ∀ q, ‖D.h N ^ (-(2 * β)) * dfC D bβ μ β N ((D.h N)⁻¹ • (u + latticePt d (2 * π) q))‖ ≤ b q := by
    filter_upwards [h0.eventually (ge_mem_nhds one_pos)] with N hN q
    have hhN := hh N
    set w := u + latticePt d (2 * π) q
    have hw0 := norm_pos_iff.2 (hne q)
    have h1 := hC N hN w (hne q)
    have h3 : (1 + ‖(D.h N)⁻¹ • w‖) ^ (-(2 * β)) ≤ D.h N ^ (2 * β) * ‖w‖ ^ (-(2 * β)) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hhN).le]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith) : _ ≤ ((D.h N)⁻¹ * ‖w‖) ^ (-(2 * β))).trans (le_of_eq ?_)
      rw [Real.mul_rpow (inv_pos.2 hhN).le hw0.le, Real.inv_rpow hhN.le, Real.rpow_neg hhN.le, inv_inv]
    have h4 : D.h N ^ (-(2 * β)) * D.h N ^ (2 * β) = 1 := by rw [← Real.rpow_add hhN]; simp
    have hE : 0 ≤ envA a w := by unfold envA; positivity
    have h5 : ‖D.h N ^ (-(2 * β)) * dfC D bβ μ β N ((D.h N)⁻¹ • w)‖ ≤ C * (‖w‖ ^ (-(2 * β)) * envA a w) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hhN _)]
      calc _ ≤ D.h N ^ (-(2 * β)) * (C * (D.h N ^ (2 * β) * ‖w‖ ^ (-(2 * β))) * envA a w) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC0) hE)) (Real.rpow_nonneg hhN.le _)
        _ = _ := by linear_combination (C * ‖w‖ ^ (-(2 * β)) * envA a w) * h4
    refine h5.trans ?_
    by_cases hq : q = 0
    · have : w = u := by simp only [w]; rw [hq, hP0, add_zero]
      simp only [b]; rw [this, ite_eq_left hq]
      have : 0 ≤ C * (3 * (κ ^ (-(2 * β - a)) * ‖latticePt d (2 * π) q‖ ^ (-(2 * β - a)))) := by positivity
      linarith
    · obtain ⟨g1, g2⟩ := alias_far hd hcell hq
      have hP : 0 < ‖latticePt d (2 * π) q‖ := by
        have := GaussianLean.two_pi_le_norm_latticePt (d := d) hq; linarith [Real.two_pi_pos]
      simp only [b]; rw [ite_eq_right hq, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have g4 : envA a w ≤ 3 * ‖w‖ ^ a := by
        have k1 : ‖w‖ ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos g2 (by linarith)
        have k2 : 1 ≤ ‖w‖ ^ a := Real.one_le_rpow g2 ha.le
        unfold envA; linarith
      have g5 : ‖w‖ ^ (-(2 * β)) * ‖w‖ ^ a = ‖w‖ ^ (-(2 * β - a)) := by rw [← Real.rpow_add hw0]; congr 1; ring
      have g6 : ‖w‖ ^ (-(2 * β - a)) ≤ κ ^ (-(2 * β - a)) * ‖latticePt d (2 * π) q‖ ^ (-(2 * β - a)) := by
        rw [← Real.mul_rpow hκ.le hP.le]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
        simp only [κ]; rw [inv_mul_eq_div]; exact g1
      calc _ ≤ ‖w‖ ^ (-(2 * β)) * (3 * ‖w‖ ^ a) := mul_le_mul_of_nonneg_left g4 (by positivity)
        _ = 3 * ‖w‖ ^ (-(2 * β - a)) := by rw [← g5]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g6 (by norm_num)
  have hlim : ∀ q, Tendsto (fun N => D.h N ^ (-(2 * β)) * dfC D bβ μ β N ((D.h N)⁻¹ • (u + latticePt d (2 * π) q))) atTop
      (𝓝 (μ 0 * F (u + latticePt d (2 * π) q))) := fun q => by
    have := dfC_scale Mo A (hne q); rwa [mul_assoc] at this
  have hT := tendsto_tsum_of_dominated_convergence hb hlim hbd
  have hsl : Summable fun q => μ 0 * F (u + latticePt d (2 * π) q) := Summable.of_norm_bounded hb fun q =>
    le_of_tendsto (hlim q).norm (hbd.mono fun N hN => hN q)
  have hsF : Summable fun q => F (u + latticePt d (2 * π) q) := by
    refine (hsl.mul_left (μ 0)⁻¹).congr fun q => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  -- the value of the sum
  have heC : ContinuousOn (eβ β 0) (sphere 0 1) := Mo.basis.e_cont 0
  have hsA : Summable fun p : {p : Fin d → ℤ // p ≠ 0} => GaussianLean.aliasTerm (eβ β 0) (2 * β) p u := GaussianLean.summable_aliasTerm heC hβ huπ
  set Ψ := Microergodic.aliasSum (eβ β 0) (2 * β) u
  set ΨL := aliasSumL (eβ β 0) (ℓ β 0) β u
  set l := Real.log (‖u‖ / (D.c * π))
  have hval : ∑' q, F (u + latticePt d (2 * π) q) = F u + (ΨL - 2 * l * Ψ) := by
    have h1 := (hsF.sum_add_tsum_subtype_compl {0}).symm
    rw [Finset.sum_singleton, hP0, add_zero] at h1
    rw [h1]; congr 1
    have h2 : ∑' p : {q : Fin d → ℤ // q ∉ ({0} : Finset (Fin d → ℤ))}, F (u + latticePt d (2 * π) p) =
        ∑' p : {p : Fin d → ℤ // p ≠ 0}, F (u + latticePt d (2 * π) p) :=
      (Equiv.subtypeEquivRight (fun q => by simp)).tsum_eq (fun p : {p : Fin d → ℤ // p ≠ 0} => F (u + latticePt d (2 * π) p))
    refine h2.trans ?_
    have h3 : Summable fun p : {p : Fin d → ℤ // p ≠ 0} => F (u + latticePt d (2 * π) p) := hsF.subtype _
    have h4 : ∀ p : {p : Fin d → ℤ // p ≠ 0}, (ℓ β 0 (yP u p) - 2 * Real.log (‖u + latticePt d (2 * π) p‖ / ‖u‖)) * eβ β 0 (yP u p) *
        ‖u + latticePt d (2 * π) p‖ ^ (-(2 * β)) = F (u + latticePt d (2 * π) p) + 2 * l * GaussianLean.aliasTerm (eβ β 0) (2 * β) p u := fun p => by
      have hw := norm_pos_iff.2 (hne p)
      have k1 : Real.log (‖u + latticePt d (2 * π) p‖ / ‖u‖) = Real.log (‖u + latticePt d (2 * π) p‖ / (D.c * π)) - l := by
        simp only [l]; rw [Real.log_div hw.ne' hu0.ne', Real.log_div hw.ne' hr.ne', Real.log_div hu0.ne' hr.ne']; ring
      simp only [F, jetTerm, yP, GaussianLean.aliasTerm]; rw [k1]; ring
    have h5 : ΨL = ∑' p : {p : Fin d → ℤ // p ≠ 0}, F (u + latticePt d (2 * π) p) + 2 * l * Ψ := by
      show ∑' p : {p : Fin d → ℤ // p ≠ 0}, _ = _
      rw [tsum_congr h4, h3.tsum_add (hsA.mul_left _), tsum_mul_left]; rfl
    rw [h5]; ring
  rw [tsum_mul_left, hval] at hT
  -- the denominator
  obtain ⟨δ', hδ', C', hC'⟩ := MLEJets.ClosedformA2W.f_expansion Mo
  obtain ⟨c₁, c₂, hc₁, hf⟩ := Mo.density.asymp
  have h2 := RvKA.fold_scale hδ' hβ hC' (fun x => by rw [abs_of_pos (Mo.density.pos x)]; exact (hf x).2) hh h0 hu huπ
  set E0 := jetTerm (eβ β 0) (2 * β) u
  have hE0 : 0 < E0 := mul_pos (Mo.basis.e0_pos _ (MLEJets.ClosedformA2W.normalize_sphere hu)) (Real.rpow_pos_of_pos hu0 _)
  have hΨ : 0 ≤ Ψ := Microergodic.aliasSum_nonneg (fun y hy => (Mo.basis.e0_pos y hy).le) (2 * β) huπ
  have hD : 0 < E0 + Ψ := by linarith
  have h3 := hT.div h2 (mul_pos hμ hD).ne'
  have e1 : μ 0 * (F u + (ΨL - 2 * l * Ψ)) / (μ 0 * (E0 + Ψ)) = PhiB (eβ β 0) (ℓ β 0) β D.c u := by
    have p2 : ‖u‖ ^ (2 * β) * ‖u‖ ^ (-(2 * β)) = 1 := by rw [← Real.rpow_add hu0]; simp
    have hw : 0 < ‖u‖ ^ (2 * β) := Real.rpow_pos_of_pos hu0 _
    have d0 : eβ β 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * Ψ = ‖u‖ ^ (2 * β) * (E0 + Ψ) := by
      simp only [E0, jetTerm]; linear_combination (-(eβ β 0 (‖u‖⁻¹ • u))) * p2
    have dL : ℓ β 0 (‖u‖⁻¹ • u) * eβ β 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * ΨL = ‖u‖ ^ (2 * β) * (ℓ β 0 (‖u‖⁻¹ • u) * E0 + ΨL) := by
      simp only [E0, jetTerm]; linear_combination (-(ℓ β 0 (‖u‖⁻¹ • u) * eβ β 0 (‖u‖⁻¹ • u))) * p2
    rw [mul_div_mul_left _ _ hμ.ne']
    unfold PhiB Lc
    rw [d0, dL, mul_div_mul_left _ _ hw.ne', div_eq_iff hD.ne']
    show F u + (ΨL - 2 * l * Ψ) = -(2 * l - (ℓ β 0 (‖u‖⁻¹ • u) * E0 + ΨL) / (E0 + Ψ)) * (E0 + Ψ)
    rw [neg_mul, sub_mul, div_mul_cancel₀ _ hD.ne']
    simp only [F]; ring
  rw [e1] at h3
  refine h3.congr fun N => ?_
  have p5 : D.h N ^ (-(2 * β)) ≠ 0 := (Real.rpow_pos_of_pos (hh N) _).ne'
  show (∑' q, D.h N ^ (-(2 * β)) * dfC D bβ μ β N ((D.h N)⁻¹ • (u + latticePt d (2 * π) q))) / (D.h N ^ (-(2 * β)) * fE (D.h N) f ((D.h N)⁻¹ • u)) = _
  rw [tsum_mul_left, ← fE_scaled, mul_div_mul_left _ _ p5]; rfl

lemma measurable_symB (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (N : ℕ) :
    Measurable (symB D bβ f μ β N) := by
  have h : ∀ g : Freq d → ℝ, Measurable g → Measurable (fE (D.h N) g) := fun g hg => by
    have e1 : fE (D.h N) g = fun ω => foldSum (D.h N) (fun y => g (WithLp.toLp 2 y)) (WithLp.ofLp ω) := by
      funext ω; exact MLEJets.ClosedformA2W.foldE_toLp (D.h N) g (WithLp.ofLp ω)
    rw [e1]
    exact (measurable_foldSum (hg.comp (WithLp.measurable_toLp _ _)) _).comp (WithLp.measurable_ofLp _ _)
  have hd : Measurable (dfC D bβ μ β N) := by
    have h1 : Measurable (dfB bβ μ β) := by
      have h2 : ∀ j ∈ (Finset.univ : Finset (Fin (J + 1))), Measurable fun ω => μ j * deriv (fun β' => bβ β' j ω) β := fun j _ =>
        ((GM.dbeta_meas_even A j).1).const_mul _
      unfold dfB; fun_prop (disch := assumption)
    exact h1.add ((Mo.basis.meas 0).const_mul _)
  exact (h _ hd).div (h _ Mo.density.meas)
end Symbol


section Main
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson Microergodic.C5b Matrix MLEJets.ClosedformA2W
open scoped Pointwise
variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The folded score symbols in the coordinates `(μ₀^c, μ_1, …, μ_J, β)`: `s_j = (b_j)_h/f_h` and `s_β^c`. -/
def symE (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ) :
    Fin (J + 2) → Freq d → ℝ := Fin.snoc (α := fun _ => Freq d → ℝ) (fun j => whSym (withBasis D (bβ β)) f j N) (symB D bβ f μ β N)

/-- The Whittle information `Ĩ_h` in the centred coordinates, over the whole cell `C_h`. -/
def whMatE (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β V : ℝ) (N : ℕ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := fun i k =>
  V / (2 * (2 * π) ^ d) * ∫ ω in whCell (D.h N), symE D bβ f μ β N i ω * symE D bβ f μ β N k ω

/-- `D^e_{N,ii}`. -/
def dgE (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ) (i : Fin (J + 2)) : ℝ :=
  gramDiag (D.K N) (aE D bβ N μ β) i

/-- The asymptotic covariance of the spectral moment estimator of `(μ₀^c, μ_1, …, μ_J, β)` (companion Theorem 5(b)):
`(D^e)^{-1/2} μ₀²κ_χG_{e,c}⁻¹ (D^e)^{-1/2}`. -/
def avE (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (N : ℕ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := fun i k =>
  μ 0 ^ 2 * kappaChi D.χ D.L * (gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹ i k / (√(dgE D bβ μ β N i) * √(dgE D bβ μ β N k))

lemma dgE_castSucc (N : ℕ) (j : Fin (J + 1)) : dgE D bβ μ β N j.castSucc = gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j := by
  unfold dgE gramDiag aE snoc; simp only [Fin.snoc_castSucc]; rfl

/-- Order of the coordinates: `γ_j`, and `0` for `β`. -/
def gE' (γ : Fin (J + 1) → ℝ) : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) γ 0

/-- Scaled symbols. -/
def sgm (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (N : ℕ)
    (i : Fin (J + 2)) (u : Freq d) : ℝ := D.h N ^ (-(gE' γ i)) * symE D bβ f μ β N i ((D.h N)⁻¹ • u)

def rhoE (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (N : ℕ) (i : Fin (J + 2)) : ℝ :=
  D.h N ^ ((d : ℝ) / 2 - gE' γ i) * √(dgE D bβ μ β N i)

/-- Change of variables `ω = u/h`. -/
lemma whMatE_eq (hh : ∀ N, 0 < D.h N) {V c0 t : ℝ} (hc0 : 0 < c0) (hV : V / (2 * (2 * π) ^ d) = c0 * t) {N : ℕ} (hN : ∀ i, 0 < dgE D bβ μ β N i) :
    whMatE D bβ f μ β V N = diagonal (fun i => √(dgE D bβ μ β N i)) * (c0 • nGram volume (whCell 1) t (sgm D bβ f μ β γ N) (rhoE D bβ μ β γ N)) *
      diagonal (fun i => √(dgE D bβ μ β N i)) := by
  ext i k
  have h0 := hh N
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have h1 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
    (fun w => symE D bβ f μ β N i w * symE D bβ f μ β N k w) (whCell (d := d) 1) (inv_pos.2 h0)
  have hset : (D.h N)⁻¹ • (whCell 1 : Set (Freq d)) = whCell (D.h N) := by
    ext ω
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_pos.2 h0).ne', inv_inv]
    simp only [whCell, Set.mem_ofPred_eq, WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg h0.le, div_one]
    rw [le_div_iff₀ h0, mul_comm]
  rw [hset, hfin, smul_eq_mul, inv_pow, inv_inv] at h1
  have hs1 := (Real.sqrt_pos.2 (hN i)).ne'; have hs2 := (Real.sqrt_pos.2 (hN k)).ne'
  have h2 : ∫ u in whCell 1, sgm D bβ f μ β γ N i u * sgm D bβ f μ β γ N k u = D.h N ^ (-(gE' γ i)) * D.h N ^ (-(gE' γ k)) *
      (D.h N ^ d * ∫ ω in whCell (D.h N), symE D bβ f μ β N i ω * symE D bβ f μ β N k ω) := by
    rw [← h1, ← integral_const_mul]; congr 1; funext u; simp only [sgm]; ring
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, nGram, h2, rhoE, rhoE, whMatE, hV]
  have hp : ∀ x : ℝ, D.h N ^ ((d : ℝ) / 2 - x) = D.h N ^ ((d : ℝ) / 2) * D.h N ^ (-x) := fun x => by rw [← Real.rpow_add h0]; ring_nf
  have hq : D.h N ^ ((d : ℝ) / 2) * D.h N ^ ((d : ℝ) / 2) = D.h N ^ d := by rw [← Real.rpow_add h0, add_halves, Real.rpow_natCast]
  rw [hp, hp, ← hq]
  have p1 := (Real.rpow_pos_of_pos h0 (-(gE' γ i))).ne'; have p2 := (Real.rpow_pos_of_pos h0 (-(gE' γ k))).ne'
  have p3 := (Real.rpow_pos_of_pos h0 ((d : ℝ) / 2)).ne'
  generalize D.h N ^ (-(gE' γ i)) = x1 at p1 ⊢
  generalize D.h N ^ (-(gE' γ k)) = x2 at p2 ⊢
  generalize D.h N ^ ((d : ℝ) / 2) = x3 at p3 ⊢
  generalize √(dgE D bβ μ β N i) = x4 at hs1 ⊢
  generalize √(dgE D bβ μ β N k) = x5 at hs2 ⊢
  generalize (∫ ω in whCell (D.h N), symE D bβ f μ β N i ω * symE D bβ f μ β N k ω) = x6
  field_simp

lemma ofLp_le {u : Freq d} (hu : u ∈ whCell (d := d) 1) : ‖WithLp.ofLp u‖ ≤ π := by simpa [whCell] using hu

lemma integrableOn_rpow_cell (hd : 0 < d) {α K : ℝ} (hα : α < d) : IntegrableOn (fun u : Freq d => K * ‖u‖ ^ (-α)) (whCell 1) volume := by
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have h1 : IntegrableOn (fun u : Freq d => K * ‖u‖ ^ (-α)) (ball 0 (√d * π / 1 + 1)) volume :=
    integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact hd) (C := |K|) (α := α) (by rw [hfin]; exact hα)
      (Eventually.of_forall fun u => by rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)])
      ((measurable_norm.pow_const _).const_mul _).aestronglyMeasurable
  exact h1.mono_set (whCell_subset_closedBall.trans (closedBall_subset_ball (by linarith)))

set_option maxHeartbeats 4000000 in
/-- The normalised information over the cell against `G_{e,c}`. -/
theorem gramE (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    let t := (D.L / (2 * π)) ^ d / 2 * μ 0 ^ 2
    let G := gridGec (eβ β) (ℓ β 0) β γ D.c
    let Mn := fun N => nGram volume (whCell (d := d) 1) t (sgm D bβ f μ β γ N) (rhoE D bβ μ β γ N)
    (∀ᶠ N in atTop, ∀ i, 0 < dgE D bβ μ β N i) ∧
    (∀ a < 1, ∀ᶠ N in atTop, ∀ x, a * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ Mn N *ᵥ x) ∧
    (∃ K > 0, ∀ᶠ N in atTop, ∀ x, x ⬝ᵥ Mn N *ᵥ x ≤ K * (x ⬝ᵥ G *ᵥ x)) ∧
    (∀ᶠ N in atTop, ∀ i k, IntegrableOn (fun u => sgm D bβ f μ β γ N i u * sgm D bβ f μ β γ N k u) (whCell 1) volume) ∧
    ∀ j : Fin (J + 1), γ j = d / 2 → Tendsto (fun N => Mn N j.castSucc j.castSucc) atTop (𝓝 1) := by
  classical
  intro t G Mn
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := RvM.taper_facts_x (χ := D.χ) Mo.design.chi_smooth Mo.design.chi_compact hχD hχ0 hDf
  have heff : 0 < MLEJets.TaperEff.effTap volume D.χ Dd := by unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap D.χ D.L Dd hV hp2 hp4
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have h0 : Tendsto D.h atTop (𝓝 0) := Mo.design.h_tendsto
  have hμ := Mo.density.mu0_pos
  have hL : 0 < D.L := Mo.design.L_pos
  have hd := Mo.d_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := by positivity
  have hr : 0 < D.c * π := Mo.gcHyp.r_pos
  have hℓc := AssD.ell_continuousOn A 0
  have hbd : ∀ j, ¬ γ j < d / 2 → γ j = d / 2 := fun j hj => le_antisymm (Mo.gamma_le j) (not_lt.1 hj)
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have : Tendsto (fun N => 1 / D.h N) atTop atTop := by
      simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp Mo.h_nhdsGT
    exact Real.tendsto_log_atTop.comp this
  -- `ρ²` of the interior coordinates
  set φ : Fin (J + 2) → Freq d → ℝ := Fin.snoc (α := fun _ => Freq d → ℝ) (fun j u => PhiG (eβ β) β γ j u / μ 0) (PhiB (eβ β 0) (ℓ β 0) β D.c)
  have hφ : ∀ i, ¬ bdry (d := d) γ i → 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), φ i u ^ 2 := fun i hi => by
    induction i using Fin.lastCases with
    | last => simp only [φ, Fin.snoc_last]; exact integral_PhiB_sq_pos Mo.gcHyp hℓc Mo.gamma_zero
    | cast j =>
      rw [bdry_castSucc] at hi
      have hj := lt_of_le_of_ne (Mo.gamma_le j) hi
      have hI : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG (eβ β) β γ j u * PhiG (eβ β) β γ j u := Mo.gcHyp.integral_Phi_sq_pos j (by linarith)
      simp only [φ, Fin.snoc_castSucc]
      have e1 : ∀ u, (PhiG (eβ β) β γ j u / μ 0) ^ 2 = (μ 0 ^ 2)⁻¹ * (PhiG (eβ β) β γ j u * PhiG (eβ β) β γ j u) := fun u => by field_simp
      simp only [e1]; rw [integral_const_mul]; exact mul_pos (by positivity) hI
  have hrsq : ∀ N i, 0 ≤ dgE D bβ μ β N i → rhoE D bβ μ β γ N i ^ 2 = D.h N ^ ((d : ℝ) - (gE' γ i + gE' γ i)) * dgE D bβ μ β N i := fun N i h => by
    rw [rhoE, mul_pow, Real.sq_sqrt h, ← Real.rpow_natCast, ← Real.rpow_mul (hh N).le]; congr 2; push_cast; ring
  have hdg0 : ∀ N i, 0 ≤ dgE D bβ μ β N i := fun N i => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hρ : ∀ i, ¬ bdry (d := d) γ i → Tendsto (fun N => rhoE D bβ μ β γ N i ^ 2) atTop (𝓝 (t * ∫ u in closedBall (0 : Freq d) (D.c * π), φ i u ^ 2)) := fun i hi => by
    simp only [hrsq _ _ (hdg0 _ _)]
    induction i using Fin.lastCases with
    | last =>
      have h1 := thm5b'_diag R Mo A
      set I := ∫ u in closedBall (0 : Freq d) (D.c * π), (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
      have hI : ∫ u in closedBall (0 : Freq d) (D.c * π), φ (Fin.last _) u ^ 2 = I := by
        simp only [φ, Fin.snoc_last, I]; congr 1; funext u; simp only [PhiB, neg_sq]
      have hI0 : 0 < I := hI ▸ hφ _ hi
      rw [hI]
      have h2 := h1.mul_const (t * I)
      rw [one_mul] at h2
      refine h2.congr fun N => ?_
      have hhN := hh N
      have e1 : gE' γ (Fin.last (J + 1)) = 0 := by simp [gE']
      rw [e1, add_zero, sub_zero, Real.rpow_natCast]
      show gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) / (μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I) * (t * I) =
        D.h N ^ d * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)
      have e2 : (D.L / (2 * π * D.h N)) ^ d = (D.L / (2 * π)) ^ d / D.h N ^ d := by rw [← div_pow, div_div]
      rw [e2]
      have q1 : (D.L / (2 * π)) ^ d ≠ 0 := by positivity
      have q2 : D.h N ^ d ≠ 0 := by positivity
      simp only [t]
      generalize (D.L / (2 * π)) ^ d = y1 at q1 ⊢
      field_simp
    | cast j =>
      rw [bdry_castSucc] at hi
      have h1 := RvKA.diag_scaled Mo j (lt_of_le_of_ne (Mo.gamma_le j) hi)
      have e1 : gE' γ j.castSucc = γ j := by simp [gE']
      simp only [e1, dgE_castSucc]
      have e2 : ∀ u, (PhiG (eβ β) β γ j u / μ 0) ^ 2 = (μ 0 ^ 2)⁻¹ * (PhiG (eβ β) β γ j u * PhiG (eβ β) β γ j u) := fun u => by field_simp
      have e3 : t * ∫ u in closedBall (0 : Freq d) (D.c * π), φ j.castSucc u ^ 2 =
          (D.L / (2 * π)) ^ d / 2 * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG (eβ β) β γ j u * PhiG (eβ β) β γ j u := by
        simp only [φ, Fin.snoc_castSucc, t, e2]; rw [integral_const_mul]; field_simp
      rw [e3]; exact h1
  -- the boundary coordinate
  have hdB : ∀ j, γ j = d / 2 → ∃ c > 0, ∀ᶠ N in atTop, c * Real.log (1 / D.h N) ≤ dgE D bβ μ β N j.castSucc := fun j hj => by
    have hj0 : j ≠ 0 := fun h => by
      rw [h, Mo.gamma_zero] at hj; linarith
    obtain ⟨c, hc, h⟩ := Mo.gridRegJ.diag_rate_pos j hj0
    refine ⟨c, hc, h.mono fun N hN => ?_⟩
    rw [dgE_castSucc]; simpa [hj, withBasis] using hN
  have hρb : ∀ i, bdry (d := d) γ i → Tendsto (fun N => rhoE D bβ μ β γ N i) atTop atTop := fun i hi => by
    induction i using Fin.lastCases with
    | last => exact absurd hi (bdry_last γ)
    | cast j =>
      rw [bdry_castSucc] at hi
      obtain ⟨c, hc, h⟩ := hdB j hi
      have h1 : Tendsto (fun N => √(c * Real.log (1 / D.h N))) atTop atTop := Real.tendsto_sqrt_atTop.comp (hlog.const_mul_atTop hc)
      refine tendsto_atTop_mono' _ ?_ h1
      filter_upwards [h] with N hN
      have e1 : gE' γ j.castSucc = d / 2 := by simp [gE', hi]
      rw [rhoE, e1, sub_self, Real.rpow_zero, one_mul]; exact Real.sqrt_le_sqrt hN
  have hρ0 : ∀ᶠ N in atTop, ∀ i, 0 < rhoE D bβ μ β γ N i := eventually_all.2 fun i => by
    by_cases hi : bdry (d := d) γ i
    · exact (hρb i hi).eventually_gt_atTop 0
    · filter_upwards [(hρ i hi).eventually (lt_mem_nhds (mul_pos ht (hφ i hi)))] with N hN
      have : 0 ≤ rhoE D bβ μ β γ N i := mul_nonneg (Real.rpow_nonneg (hh N).le _) (Real.sqrt_nonneg _)
      exact lt_of_le_of_ne this fun h => by rw [← h] at hN; simp at hN
  have hdgpos : ∀ᶠ N in atTop, ∀ i, 0 < dgE D bβ μ β N i := hρ0.mono fun N hN i => by
    refine lt_of_le_of_ne (hdg0 N i) fun h => ?_
    have := hN i; rw [rhoE, ← h] at this; simp at this
  -- envelopes
  set a : ℝ := min (min 1 ((2 * β - d) / 2)) (d / 4)
  have hβ2 := Mo.two_beta
  have ha : 0 < a := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have had : (d : ℝ) < 2 * β - a := by have : a ≤ (2 * β - d) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have ha4 : a ≤ d / 4 := min_le_right _ _
  obtain ⟨Kb, hKb0, hKb⟩ := symB_env Mo A ha ha1 had
  choose Ks hKs using fun j => whSym_abs_bound Mo j
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdR
  set Rd := √(d : ℝ) * π
  have hRd : 0 < Rd := by positivity
  set KΦ : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun j => |Ks j|) (Kb * (Rd ^ a + 1))
  set α : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) γ a
  have hKΦ : ∀ i, 0 ≤ KΦ i := fun i => by
    induction i using Fin.lastCases with
    | last => simp only [KΦ, Fin.snoc_last]; positivity
    | cast j => simp only [KΦ, Fin.snoc_castSucc]; positivity
  have hα : ∀ i, 0 ≤ α i ∧ α i ≤ d / 2 ∧ (¬ bdry (d := d) γ i → α i < d / 2) := fun i => by
    induction i using Fin.lastCases with
    | last => simp only [α, Fin.snoc_last]; exact ⟨ha.le, by linarith, fun _ => by linarith⟩
    | cast j =>
      simp only [α, Fin.snoc_castSucc, bdry_castSucc]
      exact ⟨Mo.gamma_nonneg j, Mo.gamma_le j, fun h => lt_of_le_of_ne (Mo.gamma_le j) h⟩
  set Φ : Fin (J + 2) → Freq d → ℝ := fun i u => KΦ i * ‖u‖ ^ (-(α i))
  have hne : ∀ᵐ u ∂(volume.restrict (whCell (d := d) 1)), u ≠ 0 := ae_restrict_of_ae (ae_ne_zero_freq hd)
  have hcellR : ∀ u ∈ whCell (d := d) 1, ‖u‖ ≤ Rd := fun u hu => by
    have := whCell_subset_closedBall hu; rw [mem_closedBall_zero_iff, div_one] at this; exact this
  have hdom : ∀ᶠ N in atTop, ∀ i, ∀ᵐ u ∂(volume.restrict (whCell (d := d) 1)), |sgm D bβ f μ β γ N i u| ≤ Φ i u := by
    filter_upwards [h0.eventually (ge_mem_nhds one_pos)] with N hN i
    have hhN := hh N
    filter_upwards [hne, ae_restrict_mem (measurableSet_whCell _)] with u hu huC
    have hun := norm_pos_iff.2 hu
    induction i using Fin.lastCases with
    | last =>
      have h1 := hKb N hN u hu (ofLp_le huC)
      simp only [sgm, symE, Φ, KΦ, α, gE', Fin.snoc_last, neg_zero, Real.rpow_zero, one_mul]
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hKb0
      have h2 : 1 ≤ Rd ^ a * ‖u‖ ^ (-a) := by
        have h3 := Real.rpow_le_rpow hun.le (hcellR u huC) ha.le
        rw [Real.rpow_neg hun.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hun _)]; exact h3
      linarith
    | cast l =>
      have hmem : (D.h N)⁻¹ • u ∈ whCell (D.h N) := by
        show ‖WithLp.ofLp ((D.h N)⁻¹ • u)‖ ≤ π / D.h N
        rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hhN).le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (ofLp_le huC) hhN.le
      have h1 := hKs l N hN _ hmem
      have hl := Mo.gamma_nonneg l
      have h2 : (1 + ‖(D.h N)⁻¹ • u‖) ^ (-γ l) ≤ D.h N ^ γ l * ‖u‖ ^ (-γ l) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hhN).le]
        refine (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hhN) hun) (by linarith) (by linarith)).trans (le_of_eq ?_)
        rw [Real.mul_rpow (inv_pos.2 hhN).le hun.le, Real.inv_rpow hhN.le, Real.rpow_neg hhN.le, inv_inv]
      have h3 : 0 < D.h N ^ (-γ l) := Real.rpow_pos_of_pos hhN _
      have h4 : D.h N ^ (-γ l) * D.h N ^ γ l = 1 := by rw [← Real.rpow_add hhN]; simp
      simp only [sgm, symE, Φ, KΦ, α, gE', Fin.snoc_castSucc]
      rw [abs_mul, abs_of_pos h3]
      calc _ ≤ D.h N ^ (-γ l) * (|Ks l| * (D.h N ^ γ l * ‖u‖ ^ (-γ l))) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) h3.le
            exact mul_le_mul (le_abs_self _) h2 (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
        _ = _ := by linear_combination (|Ks l| * ‖u‖ ^ (-γ l)) * h4
  have hΦ : ∀ i k, ¬ (bdry (d := d) γ i ∧ bdry (d := d) γ k) → IntegrableOn (fun u => Φ i u * Φ k u) (whCell 1) volume := fun i k hik => by
    have hlt : α i + α k < d := by
      rcases not_and_or.1 hik with h | h
      · have := (hα i).2.2 h; have := (hα k).2.1; linarith
      · have := (hα k).2.2 h; have := (hα i).2.1; linarith
    refine (integrableOn_rpow_cell hd (K := KΦ i * KΦ k) hlt).congr ?_
    filter_upwards [hne] with u hu
    simp only [Φ]; rw [neg_add, Real.rpow_add (norm_pos_iff.2 hu)]; ring
  -- integrability at each stage
  have hσm : ∀ N i, Measurable (sgm D bβ f μ β γ N i) := fun N i => by
    refine Measurable.const_mul ?_ _
    refine Measurable.comp ?_ (measurable_const_smul _)
    induction i using Fin.lastCases with
    | last => simp only [symE, Fin.snoc_last]; exact measurable_symB Mo A N
    | cast j => simp only [symE, Fin.snoc_castSucc]; exact RvKA.measurable_whSym Mo j N
  have hint : ∀ᶠ N in atTop, ∀ i k, IntegrableOn (fun u => sgm D bβ f μ β γ N i u * sgm D bβ f μ β γ N k u) (whCell 1) volume := by
    filter_upwards [hdom, h0.eventually (ge_mem_nhds one_pos)] with N hN hN1 i k
    have hhN := hh N
    by_cases hik : bdry (d := d) γ i ∧ bdry (d := d) γ k
    · -- both are the boundary coordinate: bounded
      have hb : ∀ i, bdry (d := d) γ i → ∃ B, ∀ u ∈ whCell (d := d) 1, |sgm D bβ f μ β γ N i u| ≤ B := fun i hi => by
        induction i using Fin.lastCases with
        | last => exact absurd hi (bdry_last γ)
        | cast l =>
          refine ⟨D.h N ^ (-γ l) * |Ks l|, fun u huC => ?_⟩
          have hmem : (D.h N)⁻¹ • u ∈ whCell (D.h N) := by
            show ‖WithLp.ofLp ((D.h N)⁻¹ • u)‖ ≤ π / D.h N
            rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hhN).le, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (ofLp_le huC) hhN.le
          have h1 := hKs l N hN1 _ hmem
          have h3 : 0 < D.h N ^ (-γ l) := Real.rpow_pos_of_pos hhN _
          simp only [sgm, symE, gE', Fin.snoc_castSucc]
          rw [abs_mul, abs_of_pos h3]
          refine mul_le_mul_of_nonneg_left (h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)).trans ?_)) h3.le
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ((D.h N)⁻¹ • u)]) (by linarith [Mo.gamma_nonneg l]))
      obtain ⟨B1, h1⟩ := hb i hik.1
      obtain ⟨B2, h2⟩ := hb k hik.2
      refine Measure.integrableOn_of_bounded (M := B1 * B2) (MLEJets.ClosedformBJ.volume_whCell_lt_top _).ne ((hσm N i).mul (hσm N k)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_whCell _)] with u hu
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (h1 u hu) (h2 u hu) (abs_nonneg _) ((abs_nonneg _).trans (h1 u hu))
    · refine (hΦ i k hik).mono' ((hσm N i).mul (hσm N k)).aestronglyMeasurable ?_
      filter_upwards [hN i, hN k] with u h1 h2
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hBC : closedBall (0 : Freq d) (D.c * π) ⊆ whCell 1 := by
    have h1 := closedBall_subset_whCell (d := d) (h := 1); rw [div_one] at h1
    exact (closedBall_subset_closedBall Mo.gcHyp.r_le_pi).trans h1
  have hlim : ∀ i, ¬ bdry (d := d) γ i → ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) (D.c * π))),
      Tendsto (fun N => sgm D bβ f μ β γ N i u) atTop (𝓝 (φ i u)) := fun i _ => by
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (ae_ne_zero_freq hd)] with u hu hu0
    have huc := mem_closedBall_zero_iff.1 hu
    induction i using Fin.lastCases with
    | last =>
      simp only [sgm, symE, φ, gE', Fin.snoc_last, neg_zero, Real.rpow_zero, one_mul]
      exact symB_scale Mo A hu0 huc
    | cast j =>
      simp only [sgm, symE, φ, gE', Fin.snoc_castSucc]
      exact RvKA.sym_scale Mo j hu0 huc
  have h1bd : ∀ i k, bdry (d := d) γ i → bdry (d := d) γ k → i = k := fun i k hi hk => by
    induction i using Fin.lastCases with
    | last => exact absurd hi (bdry_last γ)
    | cast i' =>
      induction k using Fin.lastCases with
      | last => exact absurd hk (bdry_last γ)
      | cast k' =>
        rw [bdry_castSucc] at hi hk
        exact congrArg _ (Mo.gamma_mono.injective (hi.trans hk.symm))
  -- the boundary diagonal entry
  set V := volume.real Dd
  set c0 := V / (μ 0 ^ 2 * D.L ^ d)
  have hc0 : 0 < c0 := by positivity
  have hVt : V / (2 * (2 * π) ^ d) = c0 * t := by simp only [c0, t]; rw [div_pow]; field_simp
  have hdiagJ : ∀ j : Fin (J + 1), γ j = d / 2 → Tendsto (fun N => Mn N j.castSucc j.castSucc) atTop (𝓝 1) := fun j hj => by
    have h1 := (RvM.closedform_a2_general_whittle_x Mo j hj hχD hχ0 hD hDf).1
    have hinv : IsUnit (gridGc (eβ β) β γ D.c).det := isUnit_iff_ne_zero.2 Mo.gram_posDef.det_pos.ne'
    have h2 := MLEJets.ClosedformSmall.gridGc_inv_apply_self (eβ β) β γ D.c hj hinv
    have h3 := (h1.inv₀ heff.ne').mul_const (MLEJets.TaperEff.effTap volume D.χ Dd)
    rw [show (MLEJets.TaperEff.effTap volume (withBasis D (bβ β)).χ Dd)⁻¹ * MLEJets.TaperEff.effTap volume D.χ Dd = 1 from inv_mul_cancel₀ heff.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [hdgpos] with N hN
    have hd' := hN j.castSucc
    have e1 := congrFun (congrFun (whMatE_eq (f := f) (γ := γ) hh hc0 hVt hN) j.castSucc) j.castSucc
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at e1
    have e2 : whMatE D bβ f μ β V N j.castSucc j.castSucc = whInfo (withBasis D (bβ β)) f V j N := by
      rw [← whMat_self]; simp only [whMatE, whMat, symE, Fin.snoc_castSucc]; rfl
    rw [e2] at e1
    have e3 : c0 * dgE D bβ μ β N j.castSucc * Mn N j.castSucc j.castSucc = whInfo (withBasis D (bβ β)) f V j N := by
      rw [e1]
      have := Real.mul_self_sqrt hd'.le
      show _ = √(dgE D bβ μ β N j.castSucc) * (c0 * Mn N j.castSucc j.castSucc) * √(dgE D bβ μ β N j.castSucc)
      linear_combination (-(c0 * Mn N j.castSucc j.castSucc)) * this
    have h2' : (gridGc (eβ β) β γ (withBasis D (bβ β)).c)⁻¹ j j = 1 := h2
    show ((whInfo (withBasis D (bβ β)) f V j N)⁻¹ / (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc (eβ β) β γ (withBasis D (bβ β)).c)⁻¹ j j /
      gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j))⁻¹ * MLEJets.TaperEff.effTap volume D.χ Dd = _
    rw [h2', mul_one, hκ, ← dgE_castSucc, ← e3]
    simp only [c0]
    have hz := hd'.ne'
    by_cases hM0 : Mn N j.castSucc j.castSucc = 0
    · rw [hM0]; simp
    · field_simp
  have hGpd : G.PosDef := thm5b_posDef Mo A
  have H := gram_cell_ball (ν := volume) (measurableSet_whCell (d := d) 1) measurableSet_closedBall hBC (bdry (d := d) γ) h1bd ht hσm hint hΦ hdom hlim hρ0 hφ hρ hρb
    (fun i hi => by
      induction i using Fin.lastCases with
      | last => exact absurd hi (bdry_last γ)
      | cast j => exact hdiagJ j ((bdry_castSucc γ j).1 hi))
    hGpd (fun i k hi hk => ?_) (fun i k hik => ?_)
  · exact ⟨hdgpos, H.1, H.2, hint, hdiagJ⟩
  · -- interior entries of `G`
    set c' : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => (μ 0)⁻¹) 1
    have hc' : ∀ i, 0 < c' i := fun i => by
      induction i using Fin.lastCases with
      | last => simp [c']
      | cast j => simp only [c', Fin.snoc_castSucc]; positivity
    have hφc : ∀ i u, φ i u = c' i * PhiE (eβ β) (ℓ β 0) β γ D.c i u := fun i u => by
      induction i using Fin.lastCases with
      | last => simp [φ, c', PhiE]
      | cast j => simp only [φ, c', PhiE, Fin.snoc_castSucc]; rw [div_eq_inv_mul]
    have q1 : ∫ u in closedBall (0 : Freq d) (D.c * π), φ i u * φ k u = c' i * c' k * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiE (eβ β) (ℓ β 0) β γ D.c i u * PhiE (eβ β) (ℓ β 0) β γ D.c k u := by
      rw [← integral_const_mul]; congr 1; funext u; rw [hφc, hφc]; ring
    have q2 : ∀ i, ∫ u in closedBall (0 : Freq d) (D.c * π), φ i u ^ 2 = c' i ^ 2 * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiE (eβ β) (ℓ β 0) β γ D.c i u ^ 2 := fun i => by
      rw [← integral_const_mul]; congr 1; funext u; rw [hφc, mul_pow]
    have q3 : ∀ i, √(c' i ^ 2 * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiE (eβ β) (ℓ β 0) β γ D.c i u ^ 2) = c' i * √(∫ u in closedBall (0 : Freq d) (D.c * π), PhiE (eβ β) (ℓ β 0) β γ D.c i u ^ 2) := fun i => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc' i).le]
    show gridGec (eβ β) (ℓ β 0) β γ D.c i k = _
    rw [q1, q2, q2, q3, q3]
    simp only [gridGec, hi, hk, or_self, ite_false]
    rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _), mul_mul_mul_comm, mul_div_mul_left _ _ (mul_pos (hc' i) (hc' k)).ne']
  · show gridGec (eβ β) (ℓ β 0) β γ D.c i k = _
    simp only [gridGec, hik, ite_true]
end Main


section Final
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson Microergodic.C5b Matrix MLEJets.ClosedformA2W
open scoped Pointwise
variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `I + a E_{0,β}`: the first coordinate gets `a` times the last. -/
def shr (a : ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := 1 + Matrix.single 0 (Fin.last _) a

lemma shr_mul (a b : ℝ) : (shr a : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) * shr b = shr (a + b) := by
  have h : (Fin.last (J + 1)) ≠ 0 := Fin.last_pos.ne'
  unfold shr
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h, add_zero, Matrix.single_add]
  abel

lemma shr_zero : (shr 0 : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) = 1 := by unfold shr; simp

/-- The score symbols in the coordinates `(μ₀ - 2μ₀(β' - β)l, μ_1, …, μ_J, β')`: `l = 0` the raw ones, `l = log N` the centred ones of
the companion paper, `l = log(1/h)` those of the present paper. -/
def symL (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β l : ℝ) (N : ℕ) :
    Fin (J + 2) → Freq d → ℝ := Fin.snoc (α := fun _ => Freq d → ℝ) (fun j => whSym (withBasis D (bβ β)) f j N)
      (fun ω => foldE (D.h N) (fun ω => (∑ j, μ j * deriv (fun β' => bβ β' j ω) β) + 2 * μ 0 * l * bβ β 0 ω) ω / foldE (D.h N) f ω)

/-- The Whittle information matrix `Ĩ_h` over the cell `C_h` in these coordinates (`V = |D|`). -/
def whMatL (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β V l : ℝ) (N : ℕ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := fun i k =>
  V / (2 * (2 * π) ^ d) * ∫ ω in whCell (D.h N), symL D bβ f μ β l N i ω * symL D bβ f μ β l N k ω

/-- The asymptotic covariance of the spectral moment estimator in these coordinates: `avE` (Theorem 5(b), `l = log N`) transported by the
linear change of coordinates. -/
def avL (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (l : ℝ) (N : ℕ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  shr (2 * μ 0 * (Real.log (Nh D N) - l)) * avE D bβ eβ ℓ μ β γ N * (shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ

lemma symE_eq_symL (N : ℕ) : symE D bβ f μ β N = symL D bβ f μ β (Real.log (Nh D N)) N := rfl

/-- Linear change of coordinates of the symbols. -/
lemma symL_eq (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (l l' : ℝ) (N : ℕ) (i : Fin (J + 2)) (ω : Freq d) :
    symL D bβ f μ β l N i ω = ∑ k, symL D bβ f μ β l' N k ω * (shr (2 * μ 0 * (l - l')) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) k i := by
  have hh : 0 < D.h N := Mo.design.h_pos N
  have hc : ∑ k, symL D bβ f μ β l' N k ω * (shr (2 * μ 0 * (l - l')) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) k i =
      symL D bβ f μ β l' N i ω + if i = Fin.last _ then symL D bβ f μ β l' N 0 ω * (2 * μ 0 * (l - l')) else 0 := by
    simp only [shr, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    by_cases hi : i = Fin.last _
    · subst hi
      rw [ite_eq_left rfl, Finset.sum_eq_single 0 (fun k _ hk => by simp [Matrix.single_apply, Ne.symm hk]) (by simp)]
      simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun k _ => by simp [Matrix.single_apply, Ne.symm hi]
  rw [hc]
  induction i using Fin.lastCases with
  | cast j =>
    rw [ite_eq_right (Fin.castSucc_ne_last j), add_zero]
    simp [symL]
  | last =>
    rw [ite_eq_left rfl]
    have h0 : symL D bβ f μ β l' N 0 ω = foldE (D.h N) (bβ β 0) ω / foldE (D.h N) f ω := by
      rw [show (0 : Fin (J + 2)) = Fin.castSucc 0 from rfl]; simp only [symL, Fin.snoc_castSucc]; rfl
    rw [h0]
    simp only [symL, Fin.snoc_last]
    -- summability
    choose Kd hKd0 hKd using fun j => GM.dbeta_bound Mo A j
    obtain ⟨c₁, c₂, hc₁, hb0⟩ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ bβ β 0 ω ∧ bβ β 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := Mo.basis.b0_asymp
    have hS0 : Summable fun q : Fin d → ℤ => bβ β 0 (ω + (2 * π / D.h N) • zE q) := by
      refine Summable.of_nonneg_of_le (fun q => le_trans (by positivity) (hb0 _).1) (fun q => (hb0 _).2) ?_
      have := (GaussianLean.summable_shift_bracket (d := d) (κ := 2 * π / D.h N) (by positivity) Mo.two_beta ω).mul_left c₂
      exact this.congr fun q => by rw [RvKA.zE_latticePt]
    have hS1 : Summable fun q : Fin d → ℤ => ∑ j, μ j * deriv (fun β' => bβ β' j (ω + (2 * π / D.h N) • zE q)) β := by
      refine summable_sum fun j _ => Summable.mul_left _ ?_
      have := (GaussianLean.summable_shift_bracket (d := d) (κ := 2 * π / D.h N) (by positivity) (d_lt_sub_epsL Mo) ω).mul_left (Kd j)
      refine Summable.of_norm_bounded this fun q => ?_
      have h1 := hKd j (ω + (2 * π / D.h N) • zE q)
      rw [RvKA.zE_latticePt] at h1 ⊢; exact h1
    have hf : ∀ l : ℝ, foldE (D.h N) (fun ω => (∑ j, μ j * deriv (fun β' => bβ β' j ω) β) + 2 * μ 0 * l * bβ β 0 ω) ω =
        foldE (D.h N) (fun ω => ∑ j, μ j * deriv (fun β' => bβ β' j ω) β) ω + 2 * μ 0 * l * foldE (D.h N) (bβ β 0) ω := fun l => by
      unfold MLEJets.ClosedformA2W.foldE; rw [hS1.tsum_add (hS0.mul_left _), tsum_mul_left]
    rw [hf, hf]; ring

lemma whMatL_eq (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (V l l' : ℝ) (N : ℕ)
    (hint : ∀ i k, IntegrableOn (fun ω => symL D bβ f μ β l' N i ω * symL D bβ f μ β l' N k ω) (whCell (D.h N)) volume) :
    whMatL D bβ f μ β V l N = (shr (2 * μ 0 * (l - l')))ᵀ * whMatL D bβ f μ β V l' N * shr (2 * μ 0 * (l - l')) := by
  ext i k
  set T : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := shr (2 * μ 0 * (l - l'))
  have h1 : ∀ ω, symL D bβ f μ β l N i ω * symL D bβ f μ β l N k ω = ∑ b, ∑ a, T a i * T b k * (symL D bβ f μ β l' N a ω * symL D bβ f μ β l' N b ω) := fun ω => by
    rw [symL_eq Mo A l l' N i ω, symL_eq Mo A l l' N k ω, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [whMatL, h1]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (hint a b).const_mul _, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (hint a b).const_mul _, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, Matrix.transpose_apply]; simp only [whMatL]; ring

lemma form_conj {n : ℕ} (S M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : v ⬝ᵥ (S * M * Sᵀ) *ᵥ v = (Sᵀ *ᵥ v) ⬝ᵥ M *ᵥ (Sᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

set_option maxHeartbeats 4000000 in
/-- **`cor:closedform`, smoothness unknown** (core form). `Ĩ_h` is the Whittle information of `(μ, β)` in the linear jet model
`f = ∑_jμ_jb_j(·;β)`, in coordinates centred at any `l_N`; `avL` the asymptotic covariance of the spectral moment estimator of companion Theorem 5(b).
As quadratic forms, uniformly in the direction `v`: `Ĩ_h⁻¹ ≥ c·cov` (same rate) and `Ĩ_h⁻¹ ≤ ρ·cov` eventually, for every `ρ > eff_tap`. -/
theorem closedform_unknown (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    let eT := MLEJets.TaperEff.effTap volume D.χ Dd
    let I := whMatL D bβ f μ β (volume.real Dd)
    let C := avL D bβ eβ ℓ μ β γ
    eT < 1 ∧ (∀ᶠ N in atTop, ∀ l, (I l N).PosDef ∧ (C l N).PosDef) ∧
    (∃ c > 0, ∀ᶠ N in atTop, ∀ l v, c * (v ⬝ᵥ C l N *ᵥ v) ≤ v ⬝ᵥ (I l N)⁻¹ *ᵥ v) ∧
    (∀ ρ > eT, ∀ᶠ N in atTop, ∀ l v, v ⬝ᵥ (I l N)⁻¹ *ᵥ v ≤ ρ * (v ⬝ᵥ C l N *ᵥ v)) ∧
    ∀ j : Fin (J + 1), γ j = d / 2 → ∀ l : ℕ → ℝ, Tendsto (fun N => (I (l N) N)⁻¹ j.castSucc j.castSucc / C (l N) N j.castSucc j.castSucc) atTop (𝓝 eT) := by
  classical
  intro eT I C
  have hχ0 : ∃ x, D.χ x ≠ 0 := by obtain ⟨m, hm⟩ := Mo.design.chi_hit 0; exact ⟨_, hm⟩
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := RvM.taper_facts_x (χ := D.χ) Mo.design.chi_smooth Mo.design.chi_compact hχD hχ0 hDf
  have hlt : eT < 1 := MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff
    (RvM.not_flat_x Mo.d_pos Mo.design.chi_smooth.continuous Mo.design.chi_compact hχD hχ0 _)
  have heff : 0 < eT := by simp only [eT]; unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap D.χ D.L Dd hV hp2 hp4
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hμ := Mo.density.mu0_pos
  have hL : 0 < D.L := Mo.design.L_pos
  set V := volume.real Dd
  set c0 := V / (μ 0 ^ 2 * D.L ^ d)
  have hc0 : 0 < c0 := by positivity
  set t := (D.L / (2 * π)) ^ d / 2 * μ 0 ^ 2
  have hVt : V / (2 * (2 * π) ^ d) = c0 * t := by simp only [c0, t]; rw [div_pow]; field_simp
  obtain ⟨hdg, hlow, ⟨K, hK, hup⟩, hint, hJ⟩ := gramE Mo A R hχD hχ0 hD hDf
  set G := gridGec (eβ β) (ℓ β 0) β γ D.c
  have hG : G.PosDef := thm5b_posDef Mo A
  set Mn := fun N => nGram volume (whCell (d := d) 1) t (sgm D bβ f μ β γ N) (rhoE D bβ μ β γ N)
  have hMn : ∀ᶠ N in atTop, (Mn N).PosDef := by
    filter_upwards [hlow (1 / 2) (by norm_num)] with N hN
    exact posDef_of_form hG (nGram_symm _ _ _ _) (by norm_num : (0 : ℝ) < 1 / 2) hN
  set k2 := μ 0 ^ 2 * kappaChi D.χ D.L
  have hck : c0⁻¹ = eT * k2 := by
    have : k2 = μ 0 ^ 2 * (D.L ^ d / (V * eT)) := by simp only [k2]; rw [hκ]
    rw [this]; simp only [c0]; field_simp
  have hk2 : 0 < k2 := by
    have := inv_pos.2 hc0; rw [hck] at this; exact (mul_pos_iff_of_pos_left heff).1 this
  -- centred matrices in the diagonal scale
  set Ti : ℕ → Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := fun N => diagonal fun i => (√(dgE D bβ μ β N i))⁻¹
  have hTit : ∀ N, (Ti N)ᵀ = Ti N := fun N => diagonal_transpose _
  have hav : ∀ N, avE D bβ eβ ℓ μ β γ N = Ti N * (k2 • G⁻¹) * (Ti N)ᵀ := fun N => by
    ext i k; rw [hTit, mul_diagonal, diagonal_mul]; simp only [avE, Matrix.smul_apply, smul_eq_mul]
    show k2 * G⁻¹ i k / _ = _
    rw [div_eq_mul_inv, mul_inv]; ring
  have hWc : ∀ᶠ N in atTop, (I (Real.log (Nh D N)) N)⁻¹ = Ti N * (c0⁻¹ • (Mn N)⁻¹) * (Ti N)ᵀ := by
    filter_upwards [hdg, hMn] with N h1 h2
    have hs : ∀ i, √(dgE D bβ μ β N i) ≠ 0 := fun i => (Real.sqrt_pos.2 (h1 i)).ne'
    have e1 : I (Real.log (Nh D N)) N = _ := whMatE_eq (f := f) (γ := γ) hh hc0 hVt h1
    set T := diagonal fun i => √(dgE D bβ μ β N i)
    have hTT : T * Ti N = 1 := by
      simp only [T, Ti, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs i)
    have hu : IsUnit (Mn N).det := isUnit_iff_ne_zero.2 h2.det_pos.ne'
    refine inv_eq_right_inv ?_
    rw [e1, hTit]
    calc T * (c0 • Mn N) * T * (Ti N * (c0⁻¹ • (Mn N)⁻¹) * Ti N) = T * (c0 • Mn N) * (T * Ti N) * (c0⁻¹ • (Mn N)⁻¹) * Ti N := by simp only [Matrix.mul_assoc]
      _ = T * ((c0 • Mn N) * (c0⁻¹ • (Mn N)⁻¹)) * Ti N := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0.ne', one_smul, mul_nonsing_inv _ hu, Matrix.mul_one, hTT]
  -- general centring
  have hinter : ∀ᶠ N in atTop, ∀ i k, IntegrableOn (fun ω => symL D bβ f μ β (Real.log (Nh D N)) N i ω * symL D bβ f μ β (Real.log (Nh D N)) N k ω) (whCell (D.h N)) volume := by
    filter_upwards [hint] with N hN i k
    have h0 := hh N
    have hset : (whCell (D.h N) : Set (Freq d)) = (D.h N)⁻¹ • (whCell 1 : Set (Freq d)) := by
      ext ω
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_pos.2 h0).ne', inv_inv]
      simp only [whCell, Set.mem_ofPred_eq, WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg h0.le, div_one]
      rw [le_div_iff₀ h0, mul_comm]
    set F : Freq d → ℝ := fun ω => symE D bβ f μ β N i ω * symE D bβ f μ β N k ω
    show IntegrableOn F _ _
    have h1 : IntegrableOn (fun u => F ((D.h N)⁻¹ • u)) (whCell 1) volume := by
      have := (hN i k).const_mul ((D.h N ^ (-(gE' γ i)) * D.h N ^ (-(gE' γ k)))⁻¹)
      refine this.congr (Eventually.of_forall fun u => ?_)
      have p1 := (Real.rpow_pos_of_pos h0 (-(gE' γ i))).ne'; have p2 := (Real.rpow_pos_of_pos h0 (-(gE' γ k))).ne'
      simp only [sgm, F]; field_simp
    rw [← integrable_indicator_iff (measurableSet_whCell _)] at h1 ⊢
    rw [← integrable_comp_smul_iff volume _ (inv_pos.2 h0).ne']
    refine h1.congr (Eventually.of_forall fun u => ?_)
    have hm : u ∈ (whCell 1 : Set (Freq d)) ↔ (D.h N)⁻¹ • u ∈ (whCell (D.h N) : Set (Freq d)) := by
      rw [hset]; exact (Set.smul_mem_smul_set_iff₀ (inv_pos.2 h0).ne' _ _).symm
    by_cases hu : u ∈ (whCell 1 : Set (Freq d))
    · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (hm.1 hu)]
    · simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hm.2 h))]
  have hinv : ∀ᶠ N in atTop, ∀ l, (I l N)⁻¹ = shr (2 * μ 0 * (Real.log (Nh D N) - l)) * (Ti N * (c0⁻¹ • (Mn N)⁻¹) * (Ti N)ᵀ) * (shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ := by
    filter_upwards [hWc, hinter] with N h1 h2 l
    have e1 := whMatL_eq Mo A V l (Real.log (Nh D N)) N h2
    show (whMatL D bβ f μ β V l N)⁻¹ = _
    rw [e1, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    have e2 : (shr (2 * μ 0 * (l - Real.log (Nh D N))) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)⁻¹ = shr (2 * μ 0 * (Real.log (Nh D N) - l)) := by
      refine inv_eq_right_inv ?_
      rw [shr_mul, show 2 * μ 0 * (l - Real.log (Nh D N)) + 2 * μ 0 * (Real.log (Nh D N) - l) = 0 by ring, shr_zero]
    rw [← Matrix.transpose_nonsing_inv, e2, ← h1, Matrix.mul_assoc]
  have hf1 : ∀ᶠ N in atTop, ∀ l v, v ⬝ᵥ (I l N)⁻¹ *ᵥ v = c0⁻¹ * (((Ti N)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ *ᵥ v)) ⬝ᵥ (Mn N)⁻¹ *ᵥ ((Ti N)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ *ᵥ v))) := by
    filter_upwards [hinv] with N h1 l v
    rw [h1 l, form_conj, form_conj, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hf2 : ∀ N l v, v ⬝ᵥ C l N *ᵥ v = k2 * (((Ti N)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ *ᵥ v)) ⬝ᵥ G⁻¹ *ᵥ ((Ti N)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ *ᵥ v))) := fun N l v => by
    show v ⬝ᵥ avL D bβ eβ ℓ μ β γ l N *ᵥ v = _
    rw [avL, hav, form_conj, form_conj, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hinj : ∀ᶠ N in atTop, ∀ l, IsUnit (shr (2 * μ 0 * (Real.log (Nh D N) - l)) * Ti N) := by
    filter_upwards [hdg] with N h1 l
    refine IsUnit.mul ?_ ?_
    · refine IsUnit.of_mul_eq_one (shr (-(2 * μ 0 * (Real.log (Nh D N) - l)))) ?_
      rw [shr_mul, add_neg_cancel, shr_zero]
    · refine (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_)
      simp only [Ti, det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (Real.sqrt_pos.2 (h1 i)).ne'
  have hpd : ∀ᶠ N in atTop, ∀ l, (I l N).PosDef ∧ (C l N).PosDef := by
    filter_upwards [hinv, hinj, hMn] with N h1 h2 h3 l
    set S : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := shr (2 * μ 0 * (Real.log (Nh D N) - l))
    have key : ∀ M : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ, M.PosDef → (S * (Ti N * M * (Ti N)ᵀ) * Sᵀ).PosDef := fun M hM => by
      have := hM.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (h2 l))
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul] at this
      simpa only [Matrix.mul_assoc] using this
    refine ⟨?_, ?_⟩
    · have h4 := key _ (h3.inv.smul (inv_pos.2 hc0))
      rw [← h1 l] at h4
      have h5 := h4.inv
      rwa [nonsing_inv_nonsing_inv _ (by
        have := h4.det_pos.ne'
        rw [det_nonsing_inv] at this
        by_contra hu
        exact this (by rw [Ring.inverse_non_unit _ hu]))] at h5
    · show (avL D bβ eβ ℓ μ β γ l N).PosDef
      rw [avL, hav]; exact key _ (hG.inv.smul hk2)
  refine ⟨hlt, hpd, ⟨eT * K⁻¹, by positivity, ?_⟩, fun ρ hρ => ?_, fun j hj l => ?_⟩
  · filter_upwards [hf1, hup, hMn] with N h1 h2 h3 l v
    rw [h1, hf2, hck]
    set y := (Ti N)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ *ᵥ v)
    have h4 := inv_form_le h3 hG (inv_pos.2 hK) (fun x => by rw [inv_mul_le_iff₀ hK]; exact h2 x) y
    rw [inv_inv] at h4
    calc eT * K⁻¹ * (k2 * (y ⬝ᵥ G⁻¹ *ᵥ y)) ≤ eT * K⁻¹ * (k2 * (K * (y ⬝ᵥ (Mn N)⁻¹ *ᵥ y))) := by gcongr
      _ = _ := by field_simp
  · have hρ0 : 0 < ρ := heff.trans hρ
    have ha : 0 < eT / ρ := by positivity
    filter_upwards [hf1, hlow (eT / ρ) ((div_lt_one hρ0).2 hρ), hMn] with N h1 h2 h3 l v
    rw [h1, hf2, hck]
    set y := (Ti N)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l)))ᵀ *ᵥ v)
    have h4 := inv_form_le hG h3 ha h2 y
    calc eT * k2 * (y ⬝ᵥ (Mn N)⁻¹ *ᵥ y) ≤ eT * k2 * ((eT / ρ)⁻¹ * (y ⬝ᵥ G⁻¹ *ᵥ y)) := by gcongr
      _ = _ := by field_simp
  · -- boundary coordinate: `(Mn⁻¹)_JJ → 1`
    set i : Fin (J + 2) := j.castSucc
    have hj0 : j ≠ 0 := fun h => by
      rw [h, Mo.gamma_zero] at hj; have : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
      linarith
    have hi0 : i ≠ 0 := fun h => hj0 (Fin.castSucc_injective _ h)
    have hGi : ∀ k, G i k = if i = k then 1 else 0 := fun k => by
      have hb : bdry (d := d) γ i := (bdry_castSucc γ j).2 hj
      show gridGec (eβ β) (ℓ β 0) β γ D.c i k = _
      simp only [gridGec, hb, true_or, ite_true]
    have hGinv : G⁻¹ i i = 1 := by
      have h := congrFun (congrFun (mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG.det_pos.ne')) i) i
      rw [Matrix.mul_apply, one_apply_eq] at h
      simpa [hGi] using h
    have hlim : Tendsto (fun N => (Mn N)⁻¹ i i) atTop (𝓝 1) := by
      have hl : ∀ᶠ N in atTop, (Mn N i i)⁻¹ ≤ (Mn N)⁻¹ i i := by
        filter_upwards [hMn] with N h
        have h4 := RvKA.quad_cauchy h i (Pi.single i 1)
        have h5 : (Pi.single i (1 : ℝ) : Fin (J + 2) → ℝ) ⬝ᵥ Mn N *ᵥ Pi.single i 1 = Mn N i i := by simp
        rw [h5] at h4; simp only [Pi.single_eq_same, one_pow] at h4
        rw [inv_le_iff_one_le_mul₀ h.diag_pos]; exact h4
      have h1 : Tendsto (fun N => (Mn N i i)⁻¹) atTop (𝓝 1) := by simpa using (hJ j hj).inv₀ one_ne_zero
      refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
      · filter_upwards [hl, h1.eventually (lt_mem_nhds hx)] with N a b; exact b.trans_le a
      · obtain ⟨y, hy1, hyx⟩ := exists_between hx
        have hy0 : 0 < y := by linarith
        filter_upwards [hlow y⁻¹ (inv_lt_one_of_one_lt₀ hy1)] with N h2
        have h3 := (RvKA.inv_diag_le hG (nGram_symm _ _ _ _) (inv_pos.2 hy0) h2).2 i
        rw [hGinv, mul_one, inv_inv] at h3; exact h3.trans_lt hyx
    have h9 := hlim.const_mul eT
    rw [mul_one] at h9
    refine h9.congr' ?_
    filter_upwards [hf1, hdg] with N h1 h2
    have es : (Pi.single i (1 : ℝ) : Fin (J + 2) → ℝ) ⬝ᵥ (I (l N) N)⁻¹ *ᵥ Pi.single i 1 = (I (l N) N)⁻¹ i i := by simp
    have es' : (Pi.single i (1 : ℝ) : Fin (J + 2) → ℝ) ⬝ᵥ C (l N) N *ᵥ Pi.single i 1 = C (l N) N i i := by simp
    have ev : (shr (2 * μ 0 * (Real.log (Nh D N) - l N)) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)ᵀ *ᵥ Pi.single i 1 = Pi.single i 1 := by
      funext k
      simp only [mulVec_single_one, col_apply, transpose_apply, shr, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Ne.symm hi0, false_and, ite_false, add_zero, Pi.single_apply]
      simp only [eq_comm]
    have ew : (Ti N)ᵀ *ᵥ Pi.single i 1 = Pi.single i ((√(dgE D bβ μ β N i))⁻¹) := by
      rw [hTit]; funext k; simp only [Ti, mulVec_single_one, col_apply, diagonal_apply, Pi.single_apply]
      by_cases hk : k = i <;> simp [hk]
    have ex : ∀ (M : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (x : ℝ), (Pi.single i x : Fin (J + 2) → ℝ) ⬝ᵥ M *ᵥ Pi.single i x = x ^ 2 * M i i := fun M x => by
      rw [single_dotProduct, mulVec_single]; simp; ring
    rw [← es, ← es', h1, hf2, ev, ew, ex, ex, hGinv, hck]
    have hx : ((√(dgE D bβ μ β N i))⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.2 (h2 i)).ne')
    generalize ((√(dgE D bβ μ β N i))⁻¹) ^ 2 = x at hx ⊢
    field_simp

/-- **`cor:closedform`, opening sentence and (a), smoothness unknown**, for the linear jet model `f = ∑_jμ_jb_j(·;β)` (`f` may differ from it by a remainder
beyond the jet), any taper `χ ≢ 0` supported in `D`, under the hypotheses of companion Theorem 5(b) (`GridModelPaperEv`, `AssD`, `RegC2`).
Coordinates `(μ₀ - 2μ₀(β'-β)l_N, μ_1, …, μ_J, β')`, any centring `l_N` (`0`: raw; `log(1/h)`: the paper's). (1) `eff_tap < 1`. (2) For every coordinate `i`,
bound over asymptotic variance stays above a positive constant (same rate) and is eventually at most `ρ`, for every `ρ > eff_tap`; the same
for every linear combination, uniformly. (3) For a coefficient of the boundary order the ratio tends to `eff_tap`. (4) `avL` is the asymptotic covariance: it is
that of Theorem 5(b), which holds from the same stage `N₀` on. -/
theorem cor_closedform_unknown (Mo : GridModelPaperEv (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    let eT := MLEJets.TaperEff.effTap volume D.χ Dd
    let I := whMatL D bβ f μ β (volume.real Dd)
    let C := avL D bβ eβ ℓ μ β γ
    eT < 1 ∧ (∀ᶠ N in atTop, ∀ l, (I l N).PosDef ∧ (C l N).PosDef) ∧
    (∃ c > 0, ∀ᶠ N in atTop, ∀ l, (∀ i, c ≤ (I l N)⁻¹ i i / C l N i i) ∧ ∀ v, c * (v ⬝ᵥ C l N *ᵥ v) ≤ v ⬝ᵥ (I l N)⁻¹ *ᵥ v) ∧
    (∀ ρ > eT, ∀ᶠ N in atTop, ∀ l, (∀ i, (I l N)⁻¹ i i / C l N i i ≤ ρ) ∧ ∀ v, v ⬝ᵥ (I l N)⁻¹ *ᵥ v ≤ ρ * (v ⬝ᵥ C l N *ᵥ v)) ∧
    (∀ j : Fin (J + 1), γ j = d / 2 → ∀ l : ℕ → ℝ, Tendsto (fun N => (I (l N) N)⁻¹ j.castSucc j.castSucc / C (l N) N j.castSucc j.castSucc) atTop (𝓝 eT)) ∧
    ∃ N₀, (∀ N j m, Measurable fun β' => Bh (D.shift N₀) bβ N β' j m) → GridModelPaper (withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR ∧
      Thm5b (D.shift N₀) bβ eβ ℓ f μ β γ γR lo hi := by
  intro eT I C
  obtain ⟨N₀, Ms⟩ := Mo.exists_shift
  have Ms' : GridModelPaper (withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  obtain ⟨h1, h2, ⟨c, hc, h3⟩, h4, h5⟩ := closedform_unknown Ms' A R hχD hD hDf
  have back : ∀ {p : ℕ → Prop}, (∀ᶠ N in atTop, p (N + N₀)) → ∀ᶠ N in atTop, p N := fun {p} h => by
    obtain ⟨a, ha⟩ := eventually_atTop.1 h
    exact eventually_atTop.2 ⟨a + N₀, fun b hb => by have := ha (b - N₀) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩
  have hs : ∀ (M : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) i, (Pi.single i (1 : ℝ) : Fin (J + 2) → ℝ) ⬝ᵥ M *ᵥ Pi.single i 1 = M i i := fun M i => by simp
  have b2 : ∀ᶠ N in atTop, ∀ l, (I l N).PosDef ∧ (C l N).PosDef := back h2
  have b3 : ∀ᶠ N in atTop, ∀ l v, c * (v ⬝ᵥ C l N *ᵥ v) ≤ v ⬝ᵥ (I l N)⁻¹ *ᵥ v := back h3
  refine ⟨h1, b2, ⟨c, hc, ?_⟩, fun ρ hρ => ?_, fun j hj l => ?_, N₀, fun HB => ⟨Ms', thm5b'_of_HB HB R⟩⟩
  · filter_upwards [b2, b3] with N g2 g3 l
    refine ⟨fun i => ?_, g3 l⟩
    have := g3 l (Pi.single i 1)
    rw [hs, hs] at this
    rw [le_div_iff₀ (g2 l).2.diag_pos]; exact this
  · have b4 : ∀ᶠ N in atTop, ∀ l v, v ⬝ᵥ (I l N)⁻¹ *ᵥ v ≤ ρ * (v ⬝ᵥ C l N *ᵥ v) := back (h4 ρ hρ)
    filter_upwards [b2, b4] with N g2 g4 l
    refine ⟨fun i => ?_, g4 l⟩
    have := g4 l (Pi.single i 1)
    rw [hs, hs] at this
    rw [div_le_iff₀ (g2 l).2.diag_pos]; exact this
  · exact (tendsto_add_atTop_iff_nat N₀).1 (h5 j hj fun N => l (N + N₀))
end Final
end RvKP
