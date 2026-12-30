import MLEJets.Bridge.P2NoisyF5

/-!
# Weighted Christoffel integrals on the noisy space (the `(V3)` input of `lem:gdhs`)

* **`integral_elim_mul_chrW_noisyMeasN_le`** (general): for a symbol `h(ω) ⊕ c` with `h, c ≥ 0` and a basis whose
  Christoffel weight is `≤ Pf(ω)` on the field part and `≤ 1` on the noise atoms,
  `∫(h ⊕ c)Π dν ≤ 2∫hPf dμ + cN` (no integrability of the left side is needed).
* **`chrW_noisyBasisN_inl_le_noise`** (general): on the field part `Π ≤ N w(ω)/s₀` (`gramDensEps_le_noise`), the
  decay half of `Π ≤ min(C₀, N w/s₀)`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {N : ℕ}

/-- **Christoffel weight on the field part, decay bound**: `Π(ω,k) ≤ N w(ω)/s₀`. -/
theorem chrW_noisyBasisN_inl_le_noise {w : V → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 < s0) (hWW : W * Wᵀ = specCov μ x w + s0 • 1)
    (p : V × Fin 2) :
    chrW (noisyBasisN w x W⁻¹ s0) (Sum.inl p) ≤ N * w p.1 / s0 :=
  (chrW_noisyBasisN_inl_le hw x W hWW p).trans (gramDensEps_le_noise x hw hwi hs0 p.1)

/-- **Weighted Christoffel integral on the noisy space**: `∫(h ⊕ c)Π dν ≤ 2∫hPf dμ + cN`. -/
theorem integral_elim_mul_chrW_noisyMeasN_le {k : ℕ} (φ : Fin k → (V × Fin 2) ⊕ ℕ → ℝ) {h Pf : V → ℝ} {c : ℝ}
    (hh : ∀ ω, 0 ≤ h ω) (hc : 0 ≤ c) (hPf : ∀ p, chrW φ (Sum.inl p) ≤ Pf p.1)
    (hPn : ∀ j, chrW φ (Sum.inr j) ≤ 1) (hint : Integrable (fun ω => h ω * Pf ω) μ) :
    ∫ z, Sum.elim (fun p : V × Fin 2 => h p.1) (fun _ => c) z * chrW φ z ∂noisyMeasN μ N ≤
      2 * ∫ ω, h ω * Pf ω ∂μ + c * N := by
  set F : (V × Fin 2) ⊕ ℕ → ℝ := fun z => Sum.elim (fun p : V × Fin 2 => h p.1) (fun _ => c) z * chrW φ z
  have hP0 : ∀ ω, 0 ≤ Pf ω := fun ω => (chrW_nonneg _ _).trans (hPf (ω, 0))
  have hR0 : 0 ≤ 2 * ∫ ω, h ω * Pf ω ∂μ + c * N :=
    add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun ω => mul_nonneg (hh ω) (hP0 ω)))
      (mul_nonneg hc (Nat.cast_nonneg _))
  by_cases hI : Integrable F (noisyMeasN μ N)
  · have hI1 : Integrable (fun p => F (Sum.inl p)) (csMeas μ) :=
      measEmb_inl.integrable_map_iff.1 (hI.mono_measure (Measure.le_add_right le_rfl))
    have hI2 : Integrable (fun j => F (Sum.inr j)) (natMeas N) :=
      measEmb_inr.integrable_map_iff.1 (hI.mono_measure (Measure.le_add_left le_rfl))
    have hf0 : Integrable (fun ω => F (Sum.inl (ω, 0))) μ :=
      (emb 0).integrable_map_iff.1 (hI1.mono_measure (Measure.le_add_right le_rfl))
    have hf1 : Integrable (fun ω => F (Sum.inl (ω, 1))) μ :=
      (emb 1).integrable_map_iff.1 (hI1.mono_measure (Measure.le_add_left le_rfl))
    rw [noisyMeasN, integral_sumMeas hI1 hI2, integral_csMeas hf0 hf1]
    refine add_le_add ?_ ?_
    · rw [← integral_const_mul]
      refine integral_mono (hf0.add hf1) (hint.const_mul 2) fun ω => ?_
      simp only [F, Sum.elim_inl]
      have h0 := mul_le_mul_of_nonneg_left (hPf (ω, 0)) (hh ω)
      have h1 := mul_le_mul_of_nonneg_left (hPf (ω, 1)) (hh ω)
      simp only at h0 h1
      linarith
    · rw [natMeas, measEmb_val.integral_map, integral_fintype Integrable.of_finite]
      simp only [F, Sum.elim_inr]
      calc ∑ j : Fin N, (Measure.count : Measure (Fin N)).real {j} • (c * chrW φ (Sum.inr (j : ℕ)))
          ≤ ∑ _j : Fin N, c := Finset.sum_le_sum fun j _ => by
            rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
            exact (mul_le_mul_of_nonneg_left (hPn _) hc).trans (by rw [mul_one])
        _ = c * N := by simp [mul_comm]
  · rw [integral_undef hI]; exact hR0

end

end MLEJets.Bridge
