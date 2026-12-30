import MLEJets.Bridge.PdDual_56f

/-!
# the Gram matrix of the test vectors of `prop:density`(b), abstract form

* **`core_gram_56f`**: the bound of `c^*G_Uc` in the proof of `prop:density`(b) from the Gram bound of the `q_{ik}` (`lem:pd-gram`),
  the closeness of `p_{ik}` and `q_{ik}` in each cube, the noise bound in each cube and the disjoint supports of the noise parts.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.DensityR56f

lemma sq_sum_disj_56f {ι : Type*} [Fintype ι] (z : ι → ℂ) (h : ∀ i j, i ≠ j → z i = 0 ∨ z j = 0) :
    ‖∑ i, z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  classical
  by_cases h0 : ∀ i, z i = 0
  · simp [h0]
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hz : ∀ j, j ≠ i → z j = 0 := fun j hj => (h j i hj).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp), Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp)]

theorem core_gram_56f {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}
    (p q : ι × κ → H) (a : ι × κ → Fin N → ℂ) {s2 Γ1 Γ2 Γ' ε : ℝ} (hs2 : 0 ≤ s2) (hΓ1 : 0 ≤ Γ1) (hε : 0 ≤ ε) (U : ι → ℝ)
    (hq : ∀ α, 0 < ‖q α‖)
    (g1 : ∀ c : ι × κ → ℂ, ‖∑ α, c α • (((‖q α‖ : ℂ))⁻¹ • q α)‖ ^ 2 ≤ Γ1 * ∑ α, ‖c α‖ ^ 2)
    (g2 : ∀ i, ∀ c : κ → ℂ, ‖∑ k, c k • (((‖q (i, k)‖ : ℂ))⁻¹ • (p (i, k) - q (i, k)))‖ ≤ ε * Real.sqrt (∑ k, ‖c k‖ ^ 2))
    (hΓ2 : (Real.sqrt Γ1 + ε * Real.sqrt (Fintype.card ι)) ^ 2 ≤ Γ2)
    (g3 : ∀ i, ∀ c : κ → ℂ, s2 * ∑ t, ‖∑ k, c k * a (i, k) t‖ ^ 2 ≤ U i * ∑ k, ‖c k‖ ^ 2)
    (hdis : ∀ t i j, i ≠ j → (∀ k, a (i, k) t = 0) ∨ (∀ k, a (j, k) t = 0))
    (Dg : ι × κ → ℝ) (hD : ∀ α, 0 < Dg α) (g4 : ∀ α, Γ2 * ‖q α‖ ^ 2 + U α.1 ≤ Γ' * Dg α) :
    ∀ c : ι × κ → ℂ, ‖∑ α, (c α * ((Real.sqrt (Dg α))⁻¹ : ℝ)) • p α‖ ^ 2 + s2 * ∑ t, ‖∑ α, (c α * ((Real.sqrt (Dg α))⁻¹ : ℝ)) * a α t‖ ^ 2 ≤
      Γ' * ∑ α, ‖c α‖ ^ 2 := by
  classical
  intro c
  set w : ι × κ → ℂ := fun α => c α * ((Real.sqrt (Dg α))⁻¹ : ℝ) with hw
  have hwn : ∀ α, ‖w α‖ ^ 2 = ‖c α‖ ^ 2 / Dg α := fun α => by
    simp only [w]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hD α).le]; rfl
  set c' : ι × κ → ℂ := fun α => w α * (‖q α‖ : ℂ) with hc'
  have hc'n : ∀ α, ‖c' α‖ ^ 2 = ‖w α‖ ^ 2 * ‖q α‖ ^ 2 := fun α => by
    simp only [c']; rw [norm_mul, mul_pow, Complex.norm_real, norm_norm]
  set X := ∑ α, ‖c' α‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  have hq0 : ∀ α, (‖q α‖ : ℂ) ≠ 0 := fun α => by exact_mod_cast (hq α).ne'
  -- the signal part
  have e1 : ∑ α, w α • p α = ∑ α, c' α • (((‖q α‖ : ℂ))⁻¹ • q α) + ∑ i, ∑ k, c' (i, k) • (((‖q (i, k)‖ : ℂ))⁻¹ • (p (i, k) - q (i, k))) := by
    rw [← Fintype.sum_prod_type (f := fun α : ι × κ => c' α • (((‖q α‖ : ℂ))⁻¹ • (p α - q α))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [c']
    rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (hq0 α), mul_one, ← smul_add, add_sub_cancel]
  have h1 : ‖∑ α, c' α • (((‖q α‖ : ℂ))⁻¹ • q α)‖ ≤ Real.sqrt Γ1 * Real.sqrt X := by
    rw [← Real.sqrt_mul hΓ1]; exact Real.le_sqrt_of_sq_le (g1 c')
  have h2 : ‖∑ i, ∑ k, c' (i, k) • (((‖q (i, k)‖ : ℂ))⁻¹ • (p (i, k) - q (i, k)))‖ ≤ ε * Real.sqrt (Fintype.card ι) * Real.sqrt X := by
    calc _ ≤ ∑ i, ε * Real.sqrt (∑ k, ‖c' (i, k)‖ ^ 2) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => g2 i fun k => c' (i, k))
      _ = ε * ∑ i, Real.sqrt (∑ k, ‖c' (i, k)‖ ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ε * (Real.sqrt (Fintype.card ι) * Real.sqrt X) := by
          refine mul_le_mul_of_nonneg_left ?_ hε
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.sqrt (∑ k, ‖c' (i, k)‖ ^ 2))
          rw [Finset.card_univ] at this
          refine this.trans (le_of_eq ?_)
          congr 1
          rw [hX, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
      _ = _ := by ring
  have h3 : ‖∑ α, w α • p α‖ ^ 2 ≤ Γ2 * X := by
    rw [e1]
    have h4 := (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [← add_mul] at h4
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [mul_pow, Real.sq_sqrt hX0]
    exact mul_le_mul_of_nonneg_right hΓ2 hX0
  -- the noise part
  have h5 : s2 * ∑ t, ‖∑ α, w α * a α t‖ ^ 2 ≤ ∑ i, U i * ∑ k, ‖w (i, k)‖ ^ 2 := by
    have e2 : ∀ t, ‖∑ α, w α * a α t‖ ^ 2 = ∑ i, ‖∑ k, w (i, k) * a (i, k) t‖ ^ 2 := by
      intro t
      rw [Fintype.sum_prod_type]
      refine sq_sum_disj_56f _ fun i j hij => ?_
      rcases hdis t i j hij with h | h
      · exact Or.inl (Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero])
      · exact Or.inr (Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero])
    simp_rw [e2]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => g3 i fun k => w (i, k)
  calc _ ≤ Γ2 * X + ∑ i, U i * ∑ k, ‖w (i, k)‖ ^ 2 := add_le_add h3 h5
    _ = ∑ α, ‖w α‖ ^ 2 * (Γ2 * ‖q α‖ ^ 2 + U α.1) := by
        rw [Fintype.sum_prod_type, hX, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hc'n]; ring
    _ ≤ ∑ α, ‖w α‖ ^ 2 * (Γ' * Dg α) := Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (g4 α) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hwn]; have := (hD α).ne'; field_simp

end MLEJets.DensityR56f
