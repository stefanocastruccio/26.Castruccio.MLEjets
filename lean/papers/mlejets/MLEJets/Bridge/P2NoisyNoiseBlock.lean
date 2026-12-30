import GaussianLean.Traces.InverseBlocks
import GaussianLean.Traces.DesignInfoSet
import MLEJets.Bridge.P2NoisyCov

/-!
# The noise coordinate of `prop:nlkl`: `tr(G⁻¹XG⁻¹X) ≥ ½t²·n/D² − tr(G⁻¹X_fG⁻¹X_f)`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, the `ℓ²` block (`R_p = r_ϑ ⊕ r_n`, the noise part `r_n` and (ID2)).
For the noisy covariance `Σₙ(u) = Σ[f_u] + σ²(u)I` the perturbation is `X = X_f + tI`, `X_f = Σ[f_u − f₀]`,
`t = σ²(u) − σ₀²`. The noise coordinate is seen by the identity direction:

* `inv_diag_ge`: `G ≻ 0 ⇒ (G⁻¹)ᵢᵢ ≥ 1/Gᵢᵢ` (variational formula `dot_sub_quad_le_inv_quad`);
* `trace_inv_sq_ge`: `Gᵢᵢ ≤ D ⇒ tr(G⁻²) ≥ n/D²`;
* **`trace_noise_lower`**: `½t²tr(G⁻²) − tr(G⁻¹X_fG⁻¹X_f) ≤ tr(G⁻¹(X_f+tI)G⁻¹(X_f+tI))`
  (`trace_inv_sq_add_le` with `δ = 1`, the pinching step);
* **`field_noise_combine`**: from the field bound `T ≥ c₁Q − C₁`, the noise bound `T ≥ N/2 − Y` and (ID2)
  `Y ≤ C₂(Q+1)`, `T ≥ c(Q + N) − C` with `c, C` depending only on `c₁, C₁, C₂`;
* `P2CovData.Sig_sub_zero`, `P2CovData.Sig_zero_diag`, **`P2CovData.trace_noise_lower`**: the same for the noisy
  covariance data, `D = ∫f₀ + σ₀²`.

So the noise coordinate of `htr` reduces to (ID2) for the field part `X_f` (`lem:gdhs`(d)).
No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Matrix GaussianLean GaussianLean.Skeleton

/-- **The diagonal of the inverse**: `G ≻ 0 ⇒ 1/Gᵢᵢ ≤ (G⁻¹)ᵢᵢ`. -/
theorem inv_diag_ge {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (i : Fin n) :
    (G i i)⁻¹ ≤ G⁻¹ i i := by
  have hGi : 0 < G i i := hG.diag_pos
  have h := dot_sub_quad_le_inv_quad hG (Pi.single i 1) ((G i i)⁻¹ • Pi.single i 1)
  have e1 : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ ((G i i)⁻¹ • Pi.single i 1) = (G i i)⁻¹ := by
    rw [dotProduct_smul, smul_eq_mul]; simp
  have e2 : ((G i i)⁻¹ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) ⬝ᵥ (G *ᵥ ((G i i)⁻¹ • Pi.single i 1)) =
      (G i i)⁻¹ := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp [mulVec_single_one]
    field_simp
  have e3 : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (G⁻¹ *ᵥ Pi.single i 1) = G⁻¹ i i := by
    simp [mulVec_single_one]
  rw [e1, e2, e3] at h
  linarith

/-- **`tr(G⁻²) ≥ n/D²`** when every diagonal entry of `G ≻ 0` is at most `D`. -/
theorem trace_inv_sq_ge {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {D : ℝ}
    (hD : ∀ i, G i i ≤ D) : (n : ℝ) / D ^ 2 ≤ (G⁻¹ * G⁻¹).trace := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hD0 : 0 < D := (hG.diag_pos (i := ⟨0, hn⟩)).trans_le (hD _)
  have hsym : ∀ i j, G⁻¹ j i = G⁻¹ i j := fun i j => by
    have := hG.inv.isHermitian.apply i j
    simpa using this
  have htr : (G⁻¹ * G⁻¹).trace = ∑ i, ∑ j, G⁻¹ i j ^ 2 := by
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j]; ring
  rw [htr]
  have hi : ∀ i, (D ^ 2)⁻¹ ≤ ∑ j, G⁻¹ i j ^ 2 := fun i => by
    have h1 : (D ^ 2)⁻¹ ≤ G⁻¹ i i ^ 2 := by
      have hGi : 0 < G i i := hG.diag_pos
      have h2 : D⁻¹ ≤ G⁻¹ i i := (inv_anti₀ hGi (hD i)).trans (inv_diag_ge hG i)
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) h2 2
    exact h1.trans (Finset.single_le_sum (f := fun j => G⁻¹ i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc (n : ℝ) / D ^ 2 = ∑ _i : Fin n, (D ^ 2)⁻¹ := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hi i

/-- **The noise direction (pinching step)**: for `G ≻ 0` and symmetric `X_f`,
`½t²tr(G⁻²) − tr(G⁻¹X_fG⁻¹X_f) ≤ tr(G⁻¹(X_f+tI)G⁻¹(X_f+tI))`. -/
theorem trace_noise_lower {n : ℕ} {G Xf : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hXf : Xfᵀ = Xf) (t : ℝ) :
    1 / 2 * t ^ 2 * (G⁻¹ * G⁻¹).trace - (G⁻¹ * Xf * G⁻¹ * Xf).trace ≤
      (G⁻¹ * (Xf + t • 1) * G⁻¹ * (Xf + t • 1)).trace := by
  have hA : (Xf + t • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = Xf + t • 1 := by
    rw [transpose_add, hXf, transpose_smul, transpose_one]
  have hB : (-Xf)ᵀ = -Xf := by rw [transpose_neg, hXf]
  have h := trace_inv_sq_add_le hG hA hB one_pos
  have e1 : Xf + t • (1 : Matrix (Fin n) (Fin n) ℝ) + -Xf = t • 1 := by abel
  have e2 : (G⁻¹ * (t • (1 : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ * (t • 1)).trace = t ^ 2 * (G⁻¹ * G⁻¹).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]; ring
  have e3 : (G⁻¹ * -Xf * G⁻¹ * -Xf).trace = (G⁻¹ * Xf * G⁻¹ * Xf).trace := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [e1, e2, e3] at h
  norm_num at h
  linarith

/-- **Combining the field and the noise lower bounds** (the pinching of `prop:nlkl`): with the field bound
`T ≥ c₁Q − C₁`, the noise bound `T ≥ N/2 − Y` and (ID2) `Y ≤ C₂(Q+1)`, `T ≥ c(Q + N) − C`. -/
theorem field_noise_combine {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) :
    ∃ c C : ℝ, 0 < c ∧ ∀ T Q N Y : ℝ, c₁ * Q - C₁ ≤ T → N / 2 - Y ≤ T → Y ≤ C₂ * (Q + 1) →
      c * (Q + N) - C ≤ T := by
  set k := (1 + 2 * c₁ + 2 * C₂) / c₁
  have hk : 0 < k := by positivity
  refine ⟨k⁻¹, (C₁ / c₁ + 2 * C₂ * C₁ / c₁ + 2 * C₂) / k, inv_pos.2 hk, fun T Q N Y hF hN hY => ?_⟩
  have hQ : Q ≤ (T + C₁) / c₁ := by rw [le_div_iff₀ hc₁]; linarith
  have hN' : N ≤ 2 * T + 2 * C₂ * Q + 2 * C₂ := by nlinarith
  have hQN : Q + N ≤ k * T + (C₁ / c₁ + 2 * C₂ * C₁ / c₁ + 2 * C₂) := by
    have h2 : 2 * C₂ * Q ≤ 2 * C₂ * ((T + C₁) / c₁) := mul_le_mul_of_nonneg_left hQ (by positivity)
    have ek : k * T = T / c₁ + 2 * T + 2 * C₂ * (T / c₁) := by simp only [k]; field_simp
    have e2 : 2 * C₂ * ((T + C₁) / c₁) = 2 * C₂ * (T / c₁) + 2 * C₂ * C₁ / c₁ := by field_simp
    have e3 : (T + C₁) / c₁ = T / c₁ + C₁ / c₁ := by ring
    rw [ek]; linarith
  have hkT : k⁻¹ * (Q + N) ≤ k⁻¹ * (k * T + (C₁ / c₁ + 2 * C₂ * C₁ / c₁ + 2 * C₂)) :=
    mul_le_mul_of_nonneg_left hQN (inv_pos.2 hk).le
  have e : k⁻¹ * (k * T + (C₁ / c₁ + 2 * C₂ * C₁ / c₁ + 2 * C₂)) =
      T + (C₁ / c₁ + 2 * C₂ * C₁ / c₁ + 2 * C₂) / k := by field_simp
  linarith

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d)

/-- `Σₙ(u) − Σₙ(0) = Σ[f_u − f₀] + (σ²(u) − σ₀²)I` at `η₀`. -/
theorem Sig_sub_zero (n : ℕ) (u : P2Vec q) :
    C.Sig n u C.η0 - C.Sig n 0 C.η0 =
      specCov volume (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω) + (C.nv n u - C.σ0sq) • 1 := by
  rw [specCov_sub' _ (C.F_int n u C.η0) (C.F_int n 0 C.η0)]
  simp only [Sig, C.nv_zero, sub_smul]
  abel

/-- The diagonal of `Σₙ(0)`: `∫f₀ + σ₀²`. -/
theorem Sig_zero_diag (n : ℕ) (i : Fin (C.K n)) :
    C.Sig n 0 C.η0 i i = (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq := by
  simp [Sig, C.nv_zero, specCov]

/-- **The noise direction for the noisy covariance**: with `X = Σₙ(u) − Σₙ(0)`, `X_f = Σ[f_u − f₀]`,
`t = σ²(u) − σ₀²` and `D = ∫f₀ + σ₀²`, `½t²Kₙ/D² − tr(G⁻¹X_fG⁻¹X_f) ≤ tr(G⁻¹XG⁻¹X)`. -/
theorem trace_noise_lower (n : ℕ) (u : P2Vec q) :
    1 / 2 * (C.nv n u - C.σ0sq) ^ 2 * ((C.K n : ℝ) / ((∫ ω, C.F n 0 C.η0 ω) + C.σ0sq) ^ 2) -
        ((C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω) *
          (C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω)).trace ≤
      ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n u C.η0 - C.Sig n 0 C.η0) * (C.Sig n 0 C.η0)⁻¹ *
        (C.Sig n u C.η0 - C.Sig n 0 C.η0)).trace := by
  have hG := C.Sig_pd n 0 C.η0
  have hK := trace_inv_sq_ge hG (D := (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq) fun i => (C.Sig_zero_diag n i).le
  have h := MLEJets.Bridge.trace_noise_lower hG (specCov_symm (μ := volume) (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω)) (C.nv n u - C.σ0sq)
  rw [← C.Sig_sub_zero] at h
  have : 1 / 2 * (C.nv n u - C.σ0sq) ^ 2 * ((C.K n : ℝ) / ((∫ ω, C.F n 0 C.η0 ω) + C.σ0sq) ^ 2) ≤
      1 / 2 * (C.nv n u - C.σ0sq) ^ 2 * ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n 0 C.η0)⁻¹).trace :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  linarith

end P2CovData

end MLEJets.Bridge
