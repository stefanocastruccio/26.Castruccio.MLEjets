import MLEJets.Bridge.PdCore_56f
import MLEJets.Bridge.PdNoise_56f
import MLEJets.Constr2Concrete

/-!
# `lem:lower` for the test vectors of several cubes (`prop:density`(b))

* `form_noise_56f`: `z^*(Σ_f+σ²I)z = ‖∑_tz_t[e^{i⟨t,·⟩}]‖²_{L²(f)} + σ²|z|²`.
* **`trace_lower_56f`**: `∑_{i,k}(r_{ik}σ_{ik})² ≤ Γ' tr(Σ⁻¹M[sf]Σ⁻¹M[sf])` for the test vectors `P_{ik} = (p_{ik}, σa(g_{ik}))`,
  `r_{ik} = ‖p_{ik}‖²/‖P_{ik}‖²`, `σ_{ik} = ⟨su_{ik},u_{ik}⟩`, from the bounds of `core_gram_56f`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.WeightedL2
open scoped ComplexConjugate InnerProductSpace

namespace MLEJets.DensityR56f

variable {d N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_sq_wave_56f {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f) (t : Fin N → E) (a : Fin N → ℂ) :
    ‖∑ j, a j • vec volume f (Christoffel.wave (t j))‖ ^ 2 = ∫ ω, f ω * ‖∑ j, a j * Christoffel.wave (t j) ω‖ ^ 2 := by
  have hm : ∀ j, MemLp (Christoffel.wave (t j)) 2 (wμ volume f) := fun j => WaveCoords.memLp_wave hfi (t j)
  have hM : MemLp (fun ω => ∑ j, a j * Christoffel.wave (t j) ω) 2 (wμ volume f) :=
    memLp_finsetSum Finset.univ fun j _ => (hm j).const_mul (a j)
  rw [← vec_sum_const_mul _ a hm]
  have hi := inner_vec hfm hf0 hM hM
  rw [inner_self_eq_norm_sq_to_K] at hi
  have he : (fun ω => ((f ω : ℝ) : ℂ) * (conj (∑ j, a j * Christoffel.wave (t j) ω) *
      ∑ j, a j * Christoffel.wave (t j) ω)) =
      fun ω => ((f ω * ‖∑ j, a j * Christoffel.wave (t j) ω‖ ^ 2 : ℝ) : ℂ) := by
    funext ω
    rw [Complex.conj_mul', Complex.ofReal_mul]; push_cast; ring
  rw [he, integral_complex_ofReal] at hi
  have h2 := congrArg Complex.re hi
  rw [← RCLike.ofReal_pow] at h2
  exact h2

/-- `z^*(Σ_f+σ²I)z`. -/
lemma form_noise_56f {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f) (hfe : ∀ ω, f (-ω) = f ω)
    (t : Fin N → E) (s2 : ℝ) (z : Fin N → ℂ) :
    (star z ⬝ᵥ (cmap_56f (specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z)).re =
      ‖∑ j, z j • vec volume f (Christoffel.wave (t j))‖ ^ 2 + s2 * ∑ j, ‖z j‖ ^ 2 := by
  classical
  have e : cmap_56f (specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      cmap_56f (specCov volume t f) + (s2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [e, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, Complex.add_re, norm_sq_wave_56f hfm hf0 hfi,
    WaveCoords.re_star_specCov_quad hfi hfe, smul_eq_mul, Complex.re_ofReal_mul, star_dot_self_56f]

/-- The coefficients of a tapered trigonometric polynomial. -/
lemma lprCoef_tvComb_56f {u : Fin N → E → ℝ} {χ : E → ℝ} (hχ : IsTaper χ) (hu : ∀ j, Measurable (u j)) {b : ℝ} (hub : ∀ j x, |u j x| ≤ b)
    (L : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (j : Fin N) :
    lprCoef u (tvComb χ L S c) j = ∑ k ∈ S, c k * lprCoef u (modul (lat L k) (cplx χ)) j := by
  have hi : ∀ k ∈ S, Integrable fun x => c k * ((u j x : ℂ) * modul (lat L k) (cplx χ) x) := by
    intro k _
    refine Integrable.const_mul ?_ _
    have h1 := hχ.cplx.modul (lat L k)
    refine (h1.smooth.continuous.integrable_of_hasCompactSupport h1.compact).bdd_mul (c := b)
      (Complex.measurable_ofReal.comp (hu j)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by simpa using hub j y)
  simp only [lprCoef]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [tvComb, modul, emi, cplx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_mul]; ring

set_option maxHeartbeats 1000000 in
/-- **`lem:lower` for several cubes.** -/
theorem trace_lower_56f {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f) (hfe : ∀ ω, f (-ω) = f ω)
    {g : E → ℝ} (hgi : Integrable fun ω => g ω * f ω) (hge : ∀ ω, g (-ω) = g ω) {t : Fin N → E} {u : Fin N → E → ℝ} {s2 : ℝ} (hs2 : 0 < s2)
    {ι : Type*} [Fintype ι] {χ : ι → E → ℝ} {L : ℝ} {S : Finset (Fin d → ℤ)} {Γ1 Γ2 Γ' ε : ℝ} (hΓ1 : 0 ≤ Γ1) (hε : 0 ≤ ε) (hε1 : ε < 1) (hΓ' : 0 ≤ Γ')
    (U : ι → ℝ) (hq : ∀ i, ∀ k : E, 0 < ‖qVec f (χ i) k‖)
    (g1 : ∀ c : ι → (Fin d → ℤ) → ℂ,
      ‖∑ i, ∑ k ∈ S, c i k • ModelClose.nrmz ℂ (qVec f (χ i) (lat L k))‖ ^ 2 ≤ Γ1 * ∑ i, ∑ k ∈ S, ‖c i k‖ ^ 2)
    (g2 : ∀ i, ∀ c : (Fin d → ℤ) → ℂ, ‖∑ k : ↥S, c k.1 • (((‖qVec f (χ i) (lat L k.1)‖ : ℂ))⁻¹ •
          (pVec f (χ i) t u (lat L k.1) - qVec f (χ i) (lat L k.1)))‖ ≤ ε * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2))
    (hΓ2 : (Real.sqrt Γ1 + ε * Real.sqrt (Fintype.card ι)) ^ 2 ≤ Γ2)
    (g3 : ∀ i, ∀ c : (Fin d → ℤ) → ℂ, s2 * ∑ j, ‖∑ k ∈ S, c k * lprCoef u (modul (lat L k) (cplx (χ i))) j‖ ^ 2 ≤ U i * ∑ k ∈ S, ‖c k‖ ^ 2)
    (hdis : ∀ j i i', i ≠ i' → (∀ k ∈ S, lprCoef u (modul (lat L k) (cplx (χ i))) j = 0) ∨
      (∀ k ∈ S, lprCoef u (modul (lat L k) (cplx (χ i'))) j = 0))
    (g4 : ∀ i, ∀ k ∈ S, Γ2 * ‖qVec f (χ i) (lat L k)‖ ^ 2 + U i ≤
      Γ' * (‖pVec f (χ i) t u (lat L k)‖ ^ 2 + s2 * ∑ j, ‖lprCoef u (modul (lat L k) (cplx (χ i))) j‖ ^ 2)) :
    (∀ i, ∀ k ∈ S, (1 - ε) * ‖qVec f (χ i) (lat L k)‖ ≤ ‖pVec f (χ i) t u (lat L k)‖) ∧
    ∑ i, ∑ k ∈ S, (‖pVec f (χ i) t u (lat L k)‖ ^ 2 /
        (‖pVec f (χ i) t u (lat L k)‖ ^ 2 + s2 * ∑ j, ‖lprCoef u (modul (lat L k) (cplx (χ i))) j‖ ^ 2) *
        ∫ ω, g ω * f ω * ‖∑ j, pCoef f (χ i) t u (lat L k) j * Christoffel.wave (t j) ω‖ ^ 2) ^ 2 ≤
      Γ' * ((specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * specCov volume t (fun ω => g ω * f ω) *
        (specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * specCov volume t (fun ω => g ω * f ω)).trace := by
  classical
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hf.pos ω).le
  set p : ι × ↥S → Lp ℂ 2 (wμ volume f) := fun α => pVec f (χ α.1) t u (lat L α.2.1) with hp
  set Q : ι × ↥S → Lp ℂ 2 (wμ volume f) := fun α => qVec f (χ α.1) (lat L α.2.1) with hQ
  set a : ι × ↥S → Fin N → ℂ := fun α j => lprCoef u (modul (lat L α.2.1) (cplx (χ α.1))) j with ha
  set Dg : ι × ↥S → ℝ := fun α => ‖p α‖ ^ 2 + s2 * ∑ j, ‖a α j‖ ^ 2 with hDg
  have hpq : ∀ i, ∀ k ∈ S, (1 - ε) * ‖qVec f (χ i) (lat L k)‖ ≤ ‖pVec f (χ i) t u (lat L k)‖ := by
    intro i k hk
    have h1 := g2 i (Pi.single k 1)
    have hsum : ∑ k' : ↥S, (Pi.single k 1 : (Fin d → ℤ) → ℂ) k'.1 • (((‖qVec f (χ i) (lat L k'.1)‖ : ℂ))⁻¹ •
        (pVec f (χ i) t u (lat L k'.1) - qVec f (χ i) (lat L k'.1))) =
        ((‖qVec f (χ i) (lat L k)‖ : ℂ))⁻¹ • (pVec f (χ i) t u (lat L k) - qVec f (χ i) (lat L k)) := by
      rw [Finset.sum_eq_single (⟨k, hk⟩ : ↥S) (fun j _ hj => by
        have : j.1 ≠ k := fun h => hj (Subtype.ext h)
        simp [Pi.single_apply, this]) (by simp)]
      simp
    rw [hsum, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h' => absurd hk h')] at h1
    simp only [Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one, mul_one] at h1
    have hq0 := hq i (lat L k)
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hq0] at h1
    have h2 := norm_sub_norm_le (qVec f (χ i) (lat L k)) (pVec f (χ i) t u (lat L k))
    rw [norm_sub_rev] at h2
    linarith
  refine ⟨hpq, ?_⟩
  have hppos : ∀ α, 0 < ‖p α‖ := fun α =>
    lt_of_lt_of_le (mul_pos (by linarith) (hq α.1 _)) (hpq α.1 α.2.1 α.2.2)
  have hDpos : ∀ α, 0 < Dg α := fun α => by
    have := hppos α
    have h2 : 0 ≤ s2 * ∑ j, ‖a α j‖ ^ 2 := by positivity
    simp only [Dg]; positivity
  have hcore := core_gram_56f p Q a hs2.le hΓ1 hε U (fun α => hq _ _) (fun c => ?_) (fun i c => ?_) hΓ2 (fun i c => ?_) (fun j i i' h => ?_) Dg hDpos
    (Γ' := Γ') (fun α => g4 α.1 α.2.1 α.2.2)
  rotate_left
  · -- g1
    set c' : ι → (Fin d → ℤ) → ℂ := fun i k => if h : k ∈ S then c (i, ⟨k, h⟩) else 0
    have hc : ∀ i (k : ↥S), c' i k.1 = c (i, k) := fun i k => by simp only [c']; rw [dite_eq_left_of_eq_true (by simp)]
    have h := g1 c'
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun k _ => by rw [hc]; rfl
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun k _ => by rw [hc]
  · -- g2
    set c' : (Fin d → ℤ) → ℂ := fun k => if h : k ∈ S then c ⟨k, h⟩ else 0
    have hc : ∀ (k : ↥S), c' k.1 = c k := fun k => by simp only [c']; rw [dite_eq_left_of_eq_true (by simp)]
    have h := g2 i c'
    rw [← Finset.sum_coe_sort S] at h
    simp only [hc] at h
    exact h
  · -- g3
    set c' : (Fin d → ℤ) → ℂ := fun k => if h : k ∈ S then c ⟨k, h⟩ else 0
    have hc : ∀ (k : ↥S), c' k.1 = c k := fun k => by simp only [c']; rw [dite_eq_left_of_eq_true (by simp)]
    have h := g3 i c'
    rw [← Finset.sum_coe_sort S (fun k => ‖c' k‖ ^ 2)] at h
    simp only [fun j => (Finset.sum_coe_sort S (fun k => c' k * lprCoef u (modul (lat L k) (cplx (χ i))) j)).symm, hc] at h
    exact h
  · rcases hdis j i i' h with h1 | h1
    · exact Or.inl fun k => h1 k.1 k.2
    · exact Or.inr fun k => h1 k.1 k.2
  -- the vectors
  set b : ι × ↥S → Fin N → ℂ := fun α j => (((Real.sqrt (Dg α))⁻¹ : ℝ) : ℂ) * a α j with hb
  have hpa : ∀ α, p α = ∑ j, a α j • vec volume f (Christoffel.wave (t j)) := fun α => pVec_eq_sum_wave hfi _ _ _ _
  have hSig : (specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    posDef_add_noise (specCov_posSemidef (μ := volume) t hf0 hfi) hs2
  have hform := fun z => form_noise_56f hf.meas hf0 hfi hfe t s2 z
  have hbα : ∀ c : ι × ↥S → ℂ, (star (∑ α, c α • b α) ⬝ᵥ (cmap_56f (specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
      (∑ α, c α • b α))).re = ‖∑ α, (c α * ((Real.sqrt (Dg α))⁻¹ : ℝ)) • p α‖ ^ 2 +
        s2 * ∑ j, ‖∑ α, (c α * ((Real.sqrt (Dg α))⁻¹ : ℝ)) * a α j‖ ^ 2 := by
    intro c
    rw [hform]
    have e1 : ∀ j, (∑ α, c α • b α) j = ∑ α, (c α * ((Real.sqrt (Dg α))⁻¹ : ℝ)) * a α j := by
      intro j
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun α _ => by simp only [Pi.smul_apply, smul_eq_mul, b]; ring
    simp only [e1]
    congr 3
    simp_rw [hpa, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  have h1 : ∀ α, (star (b α) ⬝ᵥ (cmap_56f (specCov volume t f + s2 • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ b α)).re ≤ 1 := by
    intro α
    have h := hbα (Pi.single α 1)
    rw [Finset.sum_eq_single α (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp),
      Finset.sum_eq_single α (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)] at h
    simp only [Pi.single_eq_same, one_smul, one_mul] at h
    rw [h]
    have e2 : ∀ j, ‖∑ α', ((Pi.single α 1 : ι × ↥S → ℂ) α' * ((Real.sqrt (Dg α'))⁻¹ : ℝ)) * a α' j‖ ^ 2 = (Dg α)⁻¹ * ‖a α j‖ ^ 2 := by
      intro j
      rw [Finset.sum_eq_single α (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp only [Pi.single_eq_same, one_mul]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hDpos α).le]
    simp only [e2]
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hDpos α).le, ← Finset.mul_sum]
    refine le_of_eq ?_
    have : (Dg α)⁻¹ * ‖p α‖ ^ 2 + s2 * ((Dg α)⁻¹ * ∑ j, ‖a α j‖ ^ 2) = (Dg α)⁻¹ * Dg α := by simp only [Dg]; ring
    rw [this, inv_mul_cancel₀ (hDpos α).ne']
  have hmain := dual_lower_56f hSig (specCov_symm (μ := volume) t fun ω => g ω * f ω) b hΓ' h1 (fun c => by rw [hbα c]; exact hcore c)
  refine le_trans (le_of_eq ?_) hmain
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [WaveCoords.re_star_specCov_quad hgi (fun ω => by rw [hge, hfe])]
  set α : ι × ↥S := (i, k)
  have hP0 : (‖p α‖ : ℂ) ≠ 0 := by exact_mod_cast (hppos α).ne'
  have e3 : ∀ ω, ‖∑ j, b α j * Christoffel.wave (t j) ω‖ ^ 2 =
      ‖p α‖ ^ 2 / Dg α * ‖∑ j, pCoef f (χ i) t u (lat L k.1) j * Christoffel.wave (t j) ω‖ ^ 2 := by
    intro ω
    have e4 : ∑ j, b α j * Christoffel.wave (t j) ω =
        ((((Real.sqrt (Dg α))⁻¹ * ‖p α‖ : ℝ)) : ℂ) * ∑ j, pCoef f (χ i) t u (lat L k.1) j * Christoffel.wave (t j) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : a α j = (‖p α‖ : ℂ) * pCoef f (χ i) t u (lat L k.1) j := by
        show _ = (‖p α‖ : ℂ) * (((‖p α‖ : ℂ))⁻¹ * a α j)
        rw [← mul_assoc, mul_inv_cancel₀ hP0, one_mul]
      simp only [b]; rw [this]; push_cast; ring
    rw [e4, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hDpos α).le]
    ring
  simp_rw [e3]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [Dg, p, a, α]; ring)

end MLEJets.DensityR56f
