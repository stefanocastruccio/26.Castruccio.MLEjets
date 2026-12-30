import MLEJets.Bridge.QuRemlK51x
import MLEJets.Bridge.P1NuisRemPt51o
import MLEJets.NlBetaQuKEqui51o
import MLEJets.Bridge.P1NuisKMat51o
import MLEJets.Bridge.L2RemlContr
import MLEJets.Bridge.ContrTailL4_51v
import MLEJets.Bridge.ChaosEquiC151o
import MLEJets.Bridge.ChaosC1NuisL4

/-!
# the nuisance remainder `ContrNuisRem` of a covariance experiment, skeleton-free reduction

The 51o reduction of the nuisance remainder (pointwise convergence by Chebyshev for the whitened second chaos, plus
asymptotic equicontinuity over a finite `δ`-net, the latter split into the chaos field `𝒱ₙ` and the deterministic
`𝒦ₙ`) was stated on the skeleton (`AllHyp`/`Rep`). Here it is restated for an arbitrary covariance experiment
`C.toExper` and a compact `H₁`, so that it applies to the contrast experiment `contrCov` of `prop:qureml`:

* `contrNuisRem_of_pt_equi`: `ContrNuisRem E H₁` from pointwise convergence and equicontinuity on `{‖u‖ ≤ T} × H₁`;
* `covNuisRemPt_of_mat`: pointwise convergence at `(u,η)` from `tr Dₙ(u,η)² → 0` and `Kₙ(u,η) → 0`;
* `covNuisRemEqui_of_chaos_kl`: equicontinuity from that of `𝒱ₙ` and of `𝒦ₙ` on `{‖u‖ ≤ T} × H`, `η₀ ∈ H ⊇ H₁`;
* `contrNuisRem_of_mat_equi`: the combination, `ContrNuisRem C.toExper H₁` from three named statements about `C`
  (`CovNuisMatPt`, `CovChaosEqui`, `CovKEqui`);
* compression (`QQᵀ = 1`): `hs2_coiso_conj_le` (`‖QXQᵀ‖_HS ≤ ‖X‖_HS`), `eig_lo_coiso` (spectral lower bound, `c/2`),
  `hs2_nuisDm'_coiso_le`, `abs_klPart_mixed_coiso_le`, `abs_klPart_sub_coiso_le` (the 51o matrix bounds for `QE_•Qᵀ`
  with uncompressed right-hand sides);
* `CovData.trace_nuisDm_eq_l2`, `CovData.nuisK_eq_l2`, `contr_nuisDm_trace_le`, `contr_nuisK_eq`, `contr_klM_eq`:
  the contrast remainder in the coordinates of an `L²` representation of the full data;
* `chaosEqui_contr_L4`: `CovChaosEqui` for the contrast data (`chaosC1_nuis_L4` on `R.contr Q`, `chaosEqui_of_C1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton.LK
open scoped ENNReal


section Compress

open scoped Matrix.Norms.L2Operator

variable {a b : ℕ}

/-- `QᵀQ` has operator norm `≤ 1` when `QQᵀ = 1`. -/
lemma norm_projQ_le {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1) : ‖Qᵀ * Q‖ ≤ 1 := by
  have h1 := opNorm_transpose_le_one hQ
  have h2 : ‖Q‖ ≤ 1 := by
    have e : ‖Q‖ = ‖Qᵀ‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [e]; exact h1
  calc ‖Qᵀ * Q‖ ≤ ‖Qᵀ‖ * ‖Q‖ := l2_opNorm_mul _ _
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

/-- **Hilbert–Schmidt compression**: `‖QXQᵀ‖²_HS ≤ ‖X‖²_HS` when `QQᵀ = 1`. -/
lemma hs2_coiso_conj_le {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1) (X : Matrix (Fin b) (Fin b) ℝ) :
    hs2 (Q * X * Qᵀ) ≤ hs2 X := by
  set P := Qᵀ * Q with hP
  have hPP : P * P = P := by
    simp only [hP]
    rw [show Qᵀ * Q * (Qᵀ * Q) = Qᵀ * (Q * Qᵀ) * Q by simp only [Matrix.mul_assoc], hQ, Matrix.mul_one]
  have hPt : Pᵀ = P := by simp [hP, transpose_mul]
  have m1 : (Q * X * Qᵀ)ᵀ * (Q * X * Qᵀ) = Q * (Xᵀ * P * X * Qᵀ) := by
    simp only [transpose_mul, transpose_transpose, hP, Matrix.mul_assoc]
  have m2 : (P * X * P)ᵀ * (P * X * P) = P * (Xᵀ * (P * P) * X * P) := by
    simp only [transpose_mul, hPt, Matrix.mul_assoc]
  have e : hs2 (Q * X * Qᵀ) = hs2 (P * X * P) := by
    rw [hs2, hs2, m1, m2, hPP, trace_mul_comm Q, trace_mul_comm P,
      show Xᵀ * P * X * P * P = Xᵀ * P * X * (P * P) by simp only [Matrix.mul_assoc], hPP]
    simp only [hP, Matrix.mul_assoc]
  rw [e]
  have hn := norm_projQ_le hQ
  have hn2 : ‖P‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2; simpa using this
  have h1 : hs2 (P * X * P) ≤ hs2 (P * X) * ‖P‖ ^ 2 := hs2_mul_right _ _
  have h2 : hs2 (P * X) ≤ ‖P‖ ^ 2 * hs2 X := hs2_mul_left _ _
  have h0 := hs2_nonneg X
  have h0' := hs2_nonneg (P * X)
  nlinarith

/-- The spectral lower bound passes to the compression (with `c/2`). -/
lemma eig_lo_coiso {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1) {E : Matrix (Fin b) (Fin b) ℝ}
    (hE : E.IsHermitian) (hE' : (Q * E * Qᵀ).IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i) (i : Fin a) : c / 2 ≤ 1 + hE'.eigenvalues i := by
  refine eig_lo_of_quad hE' (fun x => ?_) i
  have hzz : (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hq := quad_lo_of_eig hE hc h (Qᵀ *ᵥ x)
  have e1 : x ⬝ᵥ ((1 + Q * E * Qᵀ) *ᵥ x) = x ⬝ᵥ x + (Qᵀ *ᵥ x) ⬝ᵥ (E *ᵥ (Qᵀ *ᵥ x)) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have e2 : (Qᵀ *ᵥ x) ⬝ᵥ ((1 + E) *ᵥ (Qᵀ *ᵥ x)) =
      (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) + (Qᵀ *ᵥ x) ⬝ᵥ (E *ᵥ (Qᵀ *ᵥ x)) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  rw [e1]
  rw [e2, hzz] at hq
  linarith

/-- **The chaos half of the nuisance remainder after compression**: for `QQᵀ = 1` and the compressed matrices
`QE_•Qᵀ`, the Hilbert–Schmidt bound of `hs2_nuisDm'_le` holds with the **uncompressed** increments (and `c/2`). -/
theorem hs2_nuisDm'_coiso_le {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1)
    {Ea Eb Ec : Matrix (Fin b) (Fin b) ℝ} (ha : Ea.IsHermitian) (hb : Eb.IsHermitian)
    (hc : Ec.IsHermitian) {c : ℝ} (hc0 : 0 < c) (hsa : ∀ i, c ≤ 1 + ha.eigenvalues i)
    (hsb : ∀ i, c ≤ 1 + hb.eigenvalues i) (hsc : ∀ i, c ≤ 1 + hc.eigenvalues i) :
    hs2 (-(1 + Q * Ea * Qᵀ)⁻¹ + (1 + Q * Eb * Qᵀ)⁻¹ + (1 + Q * Ec * Qᵀ)⁻¹ - 1) ≤
      4 * ((c / 2)⁻¹ ^ 4 * ‖Ec‖ ^ 2 * hs2 (Ea - Ec)) + 4 * ((c / 2)⁻¹ ^ 2 * hs2 (Ea - Ec - Eb)) +
        2 * ((c / 2)⁻¹ ^ 4 * ‖Ea - Eb‖ ^ 2 * hs2 Eb) := by
  have hH : ∀ {E : Matrix (Fin b) (Fin b) ℝ}, E.IsHermitian → (Q * E * Qᵀ).IsHermitian := fun {E} hE => by
    unfold Matrix.IsHermitian at hE ⊢
    rw [conjTranspose_eq_transpose_of_trivial] at hE ⊢
    simp only [transpose_mul, transpose_transpose, hE, Matrix.mul_assoc]
  have hc2 : 0 < c / 2 := half_pos hc0
  have h := hs2_nuisDm'_le (hH ha) (hH hb) (hH hc) hc2 (eig_lo_coiso hQ ha (hH ha) hc0 hsa)
    (eig_lo_coiso hQ hb (hH hb) hc0 hsb) (eig_lo_coiso hQ hc (hH hc) hc0 hsc)
  refine h.trans ?_
  have d1 : Q * Ea * Qᵀ - Q * Ec * Qᵀ = Q * (Ea - Ec) * Qᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have d2 : Q * Ea * Qᵀ - Q * Ec * Qᵀ - Q * Eb * Qᵀ = Q * (Ea - Ec - Eb) * Qᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  have d3 : Q * Ea * Qᵀ - Q * Eb * Qᵀ = Q * (Ea - Eb) * Qᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [d2, d1, d3]
  have n1 : ‖Q * Ec * Qᵀ‖ ^ 2 ≤ ‖Ec‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (L2Rep.norm_coiso_conj_le hQ _) 2
  have n3 : ‖Q * (Ea - Eb) * Qᵀ‖ ^ 2 ≤ ‖Ea - Eb‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (L2Rep.norm_coiso_conj_le hQ _) 2
  have s1 := hs2_coiso_conj_le hQ (Ea - Ec)
  have s2 := hs2_coiso_conj_le hQ (Ea - Ec - Eb)
  have s3 := hs2_coiso_conj_le hQ Eb
  have hci : 0 ≤ (c / 2)⁻¹ := by positivity
  have hc4 : 0 ≤ (c / 2)⁻¹ ^ 4 := by positivity
  have k1 : (c / 2)⁻¹ ^ 4 * ‖Q * Ec * Qᵀ‖ ^ 2 * hs2 (Q * (Ea - Ec) * Qᵀ) ≤
      (c / 2)⁻¹ ^ 4 * ‖Ec‖ ^ 2 * hs2 (Ea - Ec) :=
    mul_le_mul (mul_le_mul_of_nonneg_left n1 hc4) s1 (hs2_nonneg _) (by positivity)
  have k2 : (c / 2)⁻¹ ^ 2 * hs2 (Q * (Ea - Ec - Eb) * Qᵀ) ≤ (c / 2)⁻¹ ^ 2 * hs2 (Ea - Ec - Eb) :=
    mul_le_mul_of_nonneg_left s2 (by positivity)
  have k3 : (c / 2)⁻¹ ^ 4 * ‖Q * (Ea - Eb) * Qᵀ‖ ^ 2 * hs2 (Q * Eb * Qᵀ) ≤
      (c / 2)⁻¹ ^ 4 * ‖Ea - Eb‖ ^ 2 * hs2 Eb :=
    mul_le_mul (mul_le_mul_of_nonneg_left n3 hc4) s3 (hs2_nonneg _) (by positivity)
  linarith

/-- **The mean shift of the nuisance remainder after compression**: `abs_klPart_mixed_le` for the compressed
matrices `QE_•Qᵀ`, `QB₁Qᵀ`, with the **uncompressed** Hilbert–Schmidt, operator and trace-norm quantities (and
`c/2`). -/
theorem abs_klPart_mixed_coiso_le {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1)
    {Ea Eb Ec B1 : Matrix (Fin b) (Fin b) ℝ} (ha : Ea.IsHermitian) (hb : Eb.IsHermitian)
    (hc : Ec.IsHermitian) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hsa : ∀ i, c ≤ 1 + ha.eigenvalues i)
    (hsb : ∀ i, c ≤ 1 + hb.eigenvalues i) (hsc : ∀ i, c ≤ 1 + hc.eigenvalues i) {S T : ℝ}
    (hSb : hs2 Eb ≤ S) (hSc : hs2 Ec ≤ S) (hSM : hs2 (Ea - Eb - Ec) ≤ S) (hT0 : 0 ≤ T)
    (hT : ∀ Y : Matrix (Fin b) (Fin b) ℝ, |(B1 * Y).trace| ≤ T * ‖Y‖) :
    |klPart (Q * Ea * Qᵀ) - klPart (Q * Eb * Qᵀ) - klPart (Q * Ec * Qᵀ)| ≤
      (1 + 2 / (c / 2)) ^ 3 * (3 * (Real.sqrt S * Real.sqrt (hs2 (Ea - Eb - Ec))) +
        Real.sqrt S * Real.sqrt (hs2 (Eb - B1)) + T * ‖Ec‖) := by
  have hH : ∀ {E : Matrix (Fin b) (Fin b) ℝ}, E.IsHermitian → (Q * E * Qᵀ).IsHermitian := fun {E} hE => by
    unfold Matrix.IsHermitian at hE ⊢
    rw [conjTranspose_eq_transpose_of_trivial] at hE ⊢
    simp only [transpose_mul, transpose_transpose, hE, Matrix.mul_assoc]
  have hc2 : 0 < c / 2 := half_pos hc0
  have hc21 : c / 2 ≤ 1 := by linarith
  have dM : Q * Ea * Qᵀ - Q * Eb * Qᵀ - Q * Ec * Qᵀ = Q * (Ea - Eb - Ec) * Qᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  have dB : Q * Eb * Qᵀ - Q * B1 * Qᵀ = Q * (Eb - B1) * Qᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hSM' : hs2 (Q * Ea * Qᵀ - Q * Eb * Qᵀ - Q * Ec * Qᵀ) ≤ S := by
    rw [dM]; exact (hs2_coiso_conj_le hQ _).trans hSM
  have hQt : ‖Qᵀ‖ ≤ 1 := opNorm_transpose_le_one hQ
  have hQn : ‖Q‖ ≤ 1 := by
    have e : ‖Q‖ = ‖Qᵀ‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [e]; exact hQt
  have hT' : ∀ Y : Matrix (Fin a) (Fin a) ℝ, |(Q * B1 * Qᵀ * Y).trace| ≤ T * ‖Y‖ := fun Y => by
    have e : (Q * B1 * Qᵀ * Y).trace = (B1 * (Qᵀ * Y * Q)).trace := by
      rw [show Q * B1 * Qᵀ * Y = Q * (B1 * (Qᵀ * Y)) by simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (hT _).trans (mul_le_mul_of_nonneg_left ?_ hT0)
    calc ‖Qᵀ * Y * Q‖ ≤ ‖Qᵀ * Y‖ * ‖Q‖ := l2_opNorm_mul _ _
      _ ≤ (‖Qᵀ‖ * ‖Y‖) * 1 := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (1 * ‖Y‖) * 1 := by gcongr
      _ = ‖Y‖ := by ring
  have h := abs_klPart_mixed_le (hH ha) (hH hb) (hH hc) hc2 hc21 (eig_lo_coiso hQ ha (hH ha) hc0 hsa)
    (eig_lo_coiso hQ hb (hH hb) hc0 hsb) (eig_lo_coiso hQ hc (hH hc) hc0 hsc)
    ((hs2_coiso_conj_le hQ _).trans hSb) ((hs2_coiso_conj_le hQ _).trans hSc) hSM' hT0 hT'
  refine h.trans ?_
  rw [dM, dB]
  have hS0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have s1 : Real.sqrt (hs2 (Q * (Ea - Eb - Ec) * Qᵀ)) ≤ Real.sqrt (hs2 (Ea - Eb - Ec)) :=
    Real.sqrt_le_sqrt (hs2_coiso_conj_le hQ _)
  have s2 : Real.sqrt (hs2 (Q * (Eb - B1) * Qᵀ)) ≤ Real.sqrt (hs2 (Eb - B1)) :=
    Real.sqrt_le_sqrt (hs2_coiso_conj_le hQ _)
  have s3 : ‖Q * Ec * Qᵀ‖ ≤ ‖Ec‖ := L2Rep.norm_coiso_conj_le hQ _
  have hK0 : 0 ≤ (1 + 2 / (c / 2)) ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have := mul_le_mul_of_nonneg_left s1 hS0
  have := mul_le_mul_of_nonneg_left s2 hS0
  have := mul_le_mul_of_nonneg_left s3 hT0
  linarith

/-- **Hilbert–Schmidt Lipschitz bound for `𝒦` after compression**: `abs_klPart_sub_le` for `QAQᵀ`, `QBQᵀ` with the
uncompressed quantities (and `c/2`). -/
theorem abs_klPart_sub_coiso_le {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1)
    {A B : Matrix (Fin b) (Fin b) ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian) {c : ℝ}
    (hc0 : 0 < c) (hsa : ∀ i, c ≤ 1 + ha.eigenvalues i) (hsb : ∀ i, c ≤ 1 + hb.eigenvalues i) {S : ℝ}
    (hSa : hs2 A ≤ S) (hSb : hs2 B ≤ S) :
    |klPart (Q * B * Qᵀ) - klPart (Q * A * Qᵀ)| ≤ 2 * (2 / (c / 2)) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (B - A)) := by
  have hH : ∀ {E : Matrix (Fin b) (Fin b) ℝ}, E.IsHermitian → (Q * E * Qᵀ).IsHermitian := fun {E} hE => by
    unfold Matrix.IsHermitian at hE ⊢
    rw [conjTranspose_eq_transpose_of_trivial] at hE ⊢
    simp only [transpose_mul, transpose_transpose, hE, Matrix.mul_assoc]
  have h := abs_klPart_sub_le (hH ha) (hH hb) (half_pos hc0) (eig_lo_coiso hQ ha (hH ha) hc0 hsa)
    (eig_lo_coiso hQ hb (hH hb) hc0 hsb) ((hs2_coiso_conj_le hQ _).trans hSa) ((hs2_coiso_conj_le hQ _).trans hSb)
  refine h.trans ?_
  have d : Q * B * Qᵀ - Q * A * Qᵀ = Q * (B - A) * Qᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [d]
  have hS0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hs2_coiso_conj_le hQ _)) (by positivity)

end Compress

section Generic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
  [NormedSpace ℝ N]

/-- **`ContrNuisRem` from pointwise convergence and equicontinuity** (finite `δ`-net of the compact
`{‖u‖ ≤ T} × H₁`; the argument of `lkNuisRem_of_pt_equi` without the skeleton). -/
theorem contrNuisRem_of_pt_equi {E : Exper Ω q N} {H₁ : Set N} (hH₁ : IsCompact H₁)
    (hpt : ∀ (u : Fin q → ℝ), ∀ η ∈ H₁, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => Pb E E.η₀ n {ω | ε ≤ |nuisRem E n u η ω|}) atTop (𝓝 0))
    (hequi : ∀ (T t : ℝ) (ε : ℝ≥0∞), 0 < t → 0 < ε →
      ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
        ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          dist w w' < δ ∧ t ≤ |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ≤ ε) :
    ContrNuisRem E H₁ := by
  intro T ε hε
  have hKc : IsCompact (Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁) := (isCompact_closedBall _ _).prod hH₁
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  have hε2 : (0 : ℝ≥0∞) < ε' / 2 := ENNReal.half_pos hε'.ne'
  obtain ⟨δ, hδ, hM⟩ := hequi T (ε / 2) (ε' / 2) (half_pos hε) hε2
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hKc hδ
  have hsum : Tendsto (fun n => ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum htf.toFinset (fun w hw =>
      hpt w.1 w.2 (htK ((Set.Finite.mem_toFinset htf).1 hw)).2 (ε / 2) (half_pos hε))
    simpa using this
  filter_upwards [hM, hsum.eventually (ge_mem_nhds hε2)] with n h1 h2
  calc Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
        ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}
      ≤ Pb E E.η₀ n ({ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
            dist w w' < δ ∧ ε / 2 ≤ |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ∪
          ⋃ w ∈ htf.toFinset, {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨u, hu, η, hη, hεu⟩ := hω
        have hw0 : (u, η) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁ :=
          ⟨mem_closedBall_zero_iff.2 hu, hη⟩
        obtain ⟨w, hwt, hwd⟩ := mem_iUnion₂.1 (hcov hw0)
        have hd : dist (u, η) w < δ := Metric.mem_ball.1 hwd
        by_cases hbad : ε / 2 ≤ |nuisRem E n (u, η).1 (u, η).2 ω - nuisRem E n w.1 w.2 ω|
        · exact Or.inl ⟨(u, η), hw0, w, htK hwt, hd, hbad⟩
        · refine Or.inr (mem_iUnion₂.2 ⟨w, (Set.Finite.mem_toFinset htf).2 hwt, ?_⟩)
          rw [not_le] at hbad
          have htri := abs_sub_abs_le_abs_sub (nuisRem E n u η ω) (nuisRem E n w.1 w.2 ω)
          show ε / 2 ≤ |nuisRem E n w.1 w.2 ω|
          have : ε ≤ |nuisRem E n u η ω| := hεu
          simp only at hbad
          linarith
    _ ≤ Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
            dist w w' < δ ∧ ε / 2 ≤ |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} +
          ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ε' / 2 + ε' / 2 := add_le_add h1 h2
    _ = ε' := ENNReal.add_halves ε'

end Generic

section Cov

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Pointwise nuisance remainder of a covariance experiment from its matrix form** (Chebyshev for the whitened
second chaos; the argument of `lkNuisRemPt_of_mat` at one `(u,η)`, without the skeleton). -/
theorem covNuisRemPt_of_mat {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper X C) (u : Fin q → ℝ) (η : N)
    (hD : Tendsto (fun n => (nuisDm C n u η * nuisDm C n u η).trace) atTop (𝓝 0))
    (hK : Tendsto (fun n => nuisK C n u η) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pb X X.η₀ n {y | ε ≤ |nuisRem X n u η y|}) atTop (𝓝 0) := by
  set B := fun n => C.wh n C.η₀
  set Mn := fun n => (B n)ᵀ * nuisDm C n u η * B n
  have hMs : ∀ n, (Mn n)ᵀ = Mn n := fun n => by
    simp only [Mn, transpose_mul, transpose_transpose, nuisDm_transpose, Matrix.mul_assoc]
  have htr : ∀ n, (Mn n * C.Sig n 0 C.η₀).trace = (nuisDm C n u η).trace := fun n => by
    have hw : B n * C.Sig n 0 C.η₀ * (B n)ᵀ = 1 := C.wh_whiten n C.η₀
    simp only [Mn]
    calc ((B n)ᵀ * nuisDm C n u η * B n * C.Sig n 0 C.η₀).trace
        = ((B n)ᵀ * (nuisDm C n u η * (B n * C.Sig n 0 C.η₀))).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η * (B n * C.Sig n 0 C.η₀) * (B n)ᵀ).trace := trace_mul_comm _ _
      _ = (nuisDm C n u η * (B n * C.Sig n 0 C.η₀ * (B n)ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η).trace := by rw [hw, Matrix.mul_one]
  have htr2 : ∀ n, (Mn n * C.Sig n 0 C.η₀ * Mn n * C.Sig n 0 C.η₀).trace =
      (nuisDm C n u η * nuisDm C n u η).trace := fun n => by
    have hw : B n * C.Sig n 0 C.η₀ * (B n)ᵀ = 1 := C.wh_whiten n C.η₀
    simp only [Mn]
    have e : (B n)ᵀ * nuisDm C n u η * B n * C.Sig n 0 C.η₀ * ((B n)ᵀ * nuisDm C n u η * B n) * C.Sig n 0 C.η₀ =
        (B n)ᵀ * (nuisDm C n u η * (B n * C.Sig n 0 C.η₀ * (B n)ᵀ) * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀) := by
      simp only [Matrix.mul_assoc]
    rw [e, hw, Matrix.mul_one]
    calc ((B n)ᵀ * (nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀)).trace
        = ((B n)ᵀ * ((nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀) * (B n)ᵀ).trace := trace_mul_comm _ _
      _ = ((nuisDm C n u η * nuisDm C n u η) * (B n * C.Sig n 0 C.η₀ * (B n)ᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η * nuisDm C n u η).trace := by rw [hw, Matrix.mul_one]
  -- the Chebyshev bound
  have hcheb : ∀ n, Pb X X.η₀ n {y | ε / 2 ≤ |(1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace)|} ≤
      ENNReal.ofReal (AsymptoticStats.chaosConst 2) * ENNReal.ofReal (2 * (nuisDm C n u η * nuisDm C n u η).trace) /
        ENNReal.ofReal (ε ^ 2) := fun n => by
    have hPb : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
      simp only [Pb, hX.P_eq, hX.η₀_eq]
    rw [hPb]
    have hS : (C.Sig n 0 C.η₀).PosSemidef := (C.Sig_pd n 0 C.η₀).posSemidef
    obtain ⟨h2, hp⟩ := AsymptoticStats.chaos_moment_le hS (hMs n) (p := 2) two_pos
    rw [h2, htr2 n, htr n] at hp
    have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hsub : {y : EuclideanSpace ℝ (Fin (m n)) | ε / 2 ≤ |(1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace)|} ⊆
        {y | ENNReal.ofReal (ε ^ 2) ≤ ‖quadForm (Mn n) y - (nuisDm C n u η).trace‖ₑ ^ (2 : ℝ)} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hy
      have h1 : ε ≤ |quadForm (Mn n) y - (nuisDm C n u η).trace| := by linarith
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ hε.le h1 2
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div ?_ hε2 ENNReal.ofReal_ne_top).trans ?_)
    · exact (((continuous_quadForm _).sub continuous_const).measurable.eNorm.pow_const _).aemeasurable
    · refine ENNReal.div_le_div_right (hp.trans (le_of_eq ?_)) _
      congr 1
      have h0 : 0 ≤ 2 * (nuisDm C n u η * nuisDm C n u η).trace := by
        rw [← htr2 n]
        have := (AsymptoticStats.chaos_moment_le hS (hMs n) (p := 2) two_pos).1
        rw [← this]; exact integral_nonneg fun _ => sq_nonneg _
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two, Real.sq_sqrt h0]
  have hlim : Tendsto (fun n => ENNReal.ofReal (AsymptoticStats.chaosConst 2) * ENNReal.ofReal (2 * (nuisDm C n u η *
      nuisDm C n u η).trace) / ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (2 * (nuisDm C n u η * nuisDm C n u η).trace)) atTop (𝓝 0) := by
      have := (hD.const_mul 2)
      rw [mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (AsymptoticStats.chaosConst 2))
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.div_const (b := ENNReal.ofReal (ε ^ 2)) h2 (Or.inr (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity))
    rw [ENNReal.zero_div] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hK.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hn
  refine (measure_mono fun y hy => ?_).trans (hcheb n)
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have e : nuisRem X n u η y = (1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace) - nuisK C n u η := by
    simp only [nuisRem, hX.L_eq, hX.η₀_eq, Mn, B]
    exact logLik_nuisRem_eq C n u η y
  rw [e] at hy
  have hn' : |nuisK C n u η| < ε / 2 := by simpa [Real.dist_eq] using hn
  have h' := abs_sub ((1 / 2) * (quadForm (Mn n) y - (nuisDm C n u η).trace)) (nuisK C n u η)
  linarith


/-- **Equicontinuity of the nuisance remainder of a covariance experiment from that of `𝒱ₙ` and `𝒦ₙ`** on
`{‖u‖ ≤ T} × H`, `η₀ ∈ H`, `H₁ ⊆ H` (the argument of `lkNuisRemEqui_of_chaos_kl` without the skeleton). -/
theorem covNuisRemEqui_of_chaos_kl {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper X C) {H H₁ : Set N} (hη0 : X.η₀ ∈ H) (hH₁H : H₁ ⊆ H)
    (hV : ∀ (T t : ℝ) (ε : ℝ≥0∞), 0 < t → 0 < ε →
      ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, Pb X X.η₀ n {y | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
        ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
          dist w w' < δ ∧ t ≤ |chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y|} ≤ ε)
    (hK : ∀ (T t : ℝ), 0 < t →
      ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
        ∀ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, dist w w' < δ →
          |C.klM n w.1 w.2 - C.klM n w'.1 w'.2| < t)
    (T t : ℝ) (ε : ℝ≥0∞) (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, Pb X X.η₀ n {y | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
        ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          dist w w' < δ ∧ t ≤ |nuisRem X n w.1 w.2 y - nuisRem X n w'.1 w'.2 y|} ≤ ε := by
  have ht8 : 0 < t / 8 := by positivity
  obtain ⟨δV, hδV, hVn⟩ := hV T (t / 8) ε ht8 hε
  obtain ⟨δK, hδK, hKn⟩ := hK T (t / 8) ht8
  refine ⟨min δV δK, lt_min hδV hδK, ?_⟩
  filter_upwards [hVn, hKn] with n hVn hKn
  refine (measure_mono fun y hy => ?_).trans hVn
  obtain ⟨w, hw, w', hw', hd, htw⟩ := hy
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hw.1)
  have h0B : (0 : Fin q → ℝ) ∈ Metric.closedBall (0 : Fin q → ℝ) T := Metric.mem_closedBall_self hT0
  have hwH : w.2 ∈ H := hH₁H hw.2
  have hw'H : w'.2 ∈ H := hH₁H hw'.2
  have hdV : dist w w' < δV := lt_of_lt_of_le hd (min_le_left _ _)
  have hdK : dist w w' < δK := lt_of_lt_of_le hd (min_le_right _ _)
  have hd1 : dist ((0 : Fin q → ℝ), w.2) (0, w'.2) ≤ dist w w' := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le (le_max_of_le_left dist_nonneg) (le_max_right _ _)
  have hd2 : dist (w.1, X.η₀) (w'.1, X.η₀) ≤ dist w w' := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le (le_max_left _ _) (le_max_of_le_left dist_nonneg)
  -- the four pairs
  have m1 : w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw.1, hwH⟩
  have m1' : w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw'.1, hw'H⟩
  have m2 : ((0 : Fin q → ℝ), w.2) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨h0B, hwH⟩
  have m2' : ((0 : Fin q → ℝ), w'.2) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨h0B, hw'H⟩
  have m3 : (w.1, X.η₀) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw.1, hη0⟩
  have m3' : (w'.1, X.η₀) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw'.1, hη0⟩
  by_contra hno
  have n1 : |chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y| < t / 8 :=
    lt_of_not_ge fun h => hno ⟨w, m1, w', m1', hdV, h⟩
  have n2 : |chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y| < t / 8 :=
    lt_of_not_ge fun h => hno ⟨(0, w.2), m2, (0, w'.2), m2', lt_of_le_of_lt hd1 hdV, h⟩
  have n3 : |chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y| < t / 8 :=
    lt_of_not_ge fun h => hno ⟨(w.1, X.η₀), m3, (w'.1, X.η₀), m3', lt_of_le_of_lt hd2 hdV, h⟩
  have k1 := hKn w m1 w' m1' hdK
  have k2 := hKn _ m2 _ m2' (lt_of_le_of_lt hd1 hdK)
  have k3 := hKn _ m3 _ m3' (lt_of_le_of_lt hd2 hdK)
  have hL : ∀ u η, X.L n u η y = chaosV C n u η y - C.klM n u η := fun u η => by
    rw [hX.L_eq, C.logLik_eq_chaos_sub_kl]; rfl
  have e : nuisRem X n w.1 w.2 y - nuisRem X n w'.1 w'.2 y =
      (chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y) - (chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y) -
        (chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y) -
        ((C.klM n w.1 w.2 - C.klM n w'.1 w'.2) - (C.klM n 0 w.2 - C.klM n 0 w'.2) -
          (C.klM n w.1 X.η₀ - C.klM n w'.1 X.η₀)) := by
    simp only [nuisRem, hL]; ring
  simp only at k2 k3
  rw [e] at htw
  have a1 := abs_le.1 n1.le
  have a2 := abs_le.1 n2.le
  have a3 := abs_le.1 n3.le
  have b1 := abs_lt.1 k1
  have b2 := abs_lt.1 k2
  have b3 := abs_lt.1 k3
  have := abs_le.2 (⟨by linarith, by linarith⟩ :
    -(6 * (t / 8)) ≤ (chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y) - (chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y) -
        (chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y) -
        ((C.klM n w.1 w.2 - C.klM n w'.1 w'.2) - (C.klM n 0 w.2 - C.klM n 0 w'.2) -
          (C.klM n w.1 X.η₀ - C.klM n w'.1 X.η₀)) ∧
      (chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y) - (chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y) -
        (chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y) -
        ((C.klM n w.1 w.2 - C.klM n w'.1 w'.2) - (C.klM n 0 w.2 - C.klM n 0 w'.2) -
          (C.klM n w.1 X.η₀ - C.klM n w'.1 X.η₀)) ≤ 6 * (t / 8))
  linarith

end Cov

section L2Coord

open GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
  [MeasurableSpace X]

/-- **The chaos matrix of the nuisance remainder in the coordinates of any `L²` representation** of `C`
(`R.WhitensCov C.Sig V`, `R.η₀ = C.η₀`): `tr Dₙ(u,η)² = ‖−(1+E_a)⁻¹ + (1+E_b)⁻¹ + (1+E_c)⁻¹ − 1‖²_HS`,
`E_a = E(u,η)`, `E_b = E(0,η)`, `E_c = E(u,η₀)` (`trace_nuisDm_eq` without the concrete representation). -/
theorem CovData.trace_nuisDm_eq_l2 (C : CovData m q N) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (nuisDm C n u η * nuisDm C n u η).trace =
      hs2 (-(1 + R.Eη n u η)⁻¹ + (1 + R.Eη n 0 η)⁻¹ + (1 + R.Eη n u C.η₀)⁻¹ - 1) := by
  obtain ⟨hQ, -⟩ := C.Ef_eq_cj_l2 hW hη n 0 C.η₀
  set Q := C.wh n C.η₀ * V n
  have hN : ∀ v ξ, C.chaosMat n v ξ = cj Q (1 - (1 + R.Eη n v ξ)⁻¹) := fun v ξ => by
    have hE := (C.Ef_eq_cj_l2 hW hη n v ξ).2
    rw [chaosMat_eq_one_sub_inv, C.St_eq, hE, ← cj_one hQ, ← cj_add, cj_inv hQ, ← cj_sub, cj_one hQ]
  have hX : nuisDm C n u η = cj Q (-(1 + R.Eη n u η)⁻¹ + (1 + R.Eη n 0 η)⁻¹ +
      (1 + R.Eη n u C.η₀)⁻¹ - 1) := by
    simp only [nuisDm, hN]
    have h0 : R.Eη n 0 C.η₀ = 0 := by rw [← hη]; exact R.E_zero n
    have hc0 : cj Q (0 : Matrix (Fin (m n)) (Fin (m n)) ℝ) = 0 := by simp [cj]
    rw [h0, add_zero, inv_one, sub_self, hc0, add_zero, ← cj_sub, ← cj_sub]
    congr 1
    abel
  rw [hX, trace_mul_self_cj hQ]
  have hs : ∀ v ξ, ((1 + R.Eη n v ξ)⁻¹)ᵀ = (1 + R.Eη n v ξ)⁻¹ := fun v ξ =>
    inv_one_add_transpose (R.Eη_symm n v ξ)
  refine (hs2_of_symm ?_).symm
  simp only [transpose_sub, transpose_add, transpose_neg, transpose_one, hs]

/-- **`Kₙ(u,η)` in the coordinates of an `L²` representation**: `klPart(E_a) − klPart(E_b) − klPart(E_c)`
(`klPart 0 = 0`). -/
theorem CovData.nuisK_eq_l2 (C : CovData m q N) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    nuisK C n u η = klPart (R.Eη n u η) - klPart (R.Eη n 0 η) - klPart (R.Eη n u C.η₀) +
      klPart (R.Eη n 0 C.η₀) := by
  simp only [nuisK, C.klM_eq_klPart_l2Mat hW hη]

/-- **The chaos half for the contrast experiment, bounded by uncompressed quantities**: with `R` an `L²`
representation of `C`, `Q = (AᵀΣ₀A)^{-1/2}AᵀV` and the spectra of `1 + E(•)` at least `c > 0` at the three points,
`tr (Dᴬₙ)² ≤ 4(c/2)⁻⁴‖E_c‖²‖E_a − E_c‖²_HS + 4(c/2)⁻²‖E_a − E_c − E_b‖²_HS + 2(c/2)⁻⁴‖E_a − E_b‖²‖E_b‖²_HS`
for the contrast data `contrCov C A` (the trace-norm/HS compression of 51x applied to `hs2_nuisDm'_le`). -/
theorem contr_nuisDm_trace_le (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) {R : L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀)
    (hint : ∀ n u η, R.IntSymb n (R.r n u η)) (n : ℕ) (u : Fin q → ℝ) (η : N) {c : ℝ} (hc0 : 0 < c)
    (hsa : ∀ i, c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i)
    (hsb : ∀ i, c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i)
    (hsc : ∀ i, c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u C.η₀)).eigenvalues i) :
    (nuisDm (contrCov C A hA) n u η * nuisDm (contrCov C A hA) n u η).trace ≤
      4 * ((c / 2)⁻¹ ^ 4 * ‖R.Eη n u C.η₀‖ ^ 2 * hs2 (R.Eη n u η - R.Eη n u C.η₀)) +
        4 * ((c / 2)⁻¹ ^ 2 * hs2 (R.Eη n u η - R.Eη n u C.η₀ - R.Eη n 0 η)) +
        2 * ((c / 2)⁻¹ ^ 4 * ‖R.Eη n u η - R.Eη n 0 η‖ ^ 2 * hs2 (R.Eη n 0 η)) := by
  have hQ := contrQ_mul_transpose_l2 C A hA hW hη
  have hWA := R.whitens_contr C A hA hW hη hint
  have hηA : (R.contr (contrQ C A hA V) hQ).η₀ = (contrCov C A hA).η₀ := hη
  rw [(contrCov C A hA).trace_nuisDm_eq_l2 hWA hηA n u η]
  have e : ∀ v ξ, (R.contr (contrQ C A hA V) hQ).Eη n v ξ =
      contrQ C A hA V n * R.Eη n v ξ * (contrQ C A hA V n)ᵀ := fun v ξ => R.contr_l2Mat (hint n v ξ)
  have hη' : (contrCov C A hA).η₀ = C.η₀ := rfl
  rw [e, e, e, hη']
  exact hs2_nuisDm'_coiso_le (hQ n) _ _ _ hc0 hsa hsb hsc

/-- **`Kᴬₙ(u,η)` for the contrast data in the coordinates of an `L²` representation of the full data**:
`klPart(QE_aQᵀ) − klPart(QE_bQᵀ) − klPart(QE_cQᵀ)`, `Q = (AᵀΣ₀A)^{-1/2}AᵀV`. -/
theorem contr_nuisK_eq (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) {R : L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀)
    (hint : ∀ n u η, R.IntSymb n (R.r n u η)) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    nuisK (contrCov C A hA) n u η =
      klPart (contrQ C A hA V n * R.Eη n u η * (contrQ C A hA V n)ᵀ) -
        klPart (contrQ C A hA V n * R.Eη n 0 η * (contrQ C A hA V n)ᵀ) -
        klPart (contrQ C A hA V n * R.Eη n u C.η₀ * (contrQ C A hA V n)ᵀ) := by
  have hQ := contrQ_mul_transpose_l2 C A hA hW hη
  have hWA := R.whitens_contr C A hA hW hη hint
  have hηA : (R.contr (contrQ C A hA V) hQ).η₀ = (contrCov C A hA).η₀ := hη
  rw [(contrCov C A hA).nuisK_eq_l2 hWA hηA n u η]
  have e : ∀ v ξ, (R.contr (contrQ C A hA V) hQ).Eη n v ξ =
      contrQ C A hA V n * R.Eη n v ξ * (contrQ C A hA V n)ᵀ := fun v ξ => R.contr_l2Mat (hint n v ξ)
  have hη' : (contrCov C A hA).η₀ = C.η₀ := rfl
  have h0 : R.Eη n 0 C.η₀ = 0 := by rw [← hη]; exact R.E_zero n
  rw [e, e, e, e, hη', h0, Matrix.mul_zero, Matrix.zero_mul]
  have hk0 : klPart (0 : Matrix (Fin (k n)) (Fin (k n)) ℝ) = 0 := by simp [klPart]
  rw [hk0, add_zero]

/-- **`𝒦ᴬₙ(u,η)` for the contrast data in the coordinates of an `L²` representation of the full data**:
`klPart(QE(u,η)Qᵀ)`. -/
theorem contr_klM_eq (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) {R : L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀)
    (hint : ∀ n u η, R.IntSymb n (R.r n u η)) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (contrCov C A hA).klM n u η = klPart (contrQ C A hA V n * R.Eη n u η * (contrQ C A hA V n)ᵀ) := by
  have hQ := contrQ_mul_transpose_l2 C A hA hW hη
  have hWA := R.whitens_contr C A hA hW hη hint
  have hηA : (R.contr (contrQ C A hA V) hQ).η₀ = (contrCov C A hA).η₀ := hη
  rw [(contrCov C A hA).klM_eq_klPart_l2Mat hWA hηA n u η]
  exact congrArg klPart (R.contr_l2Mat (hint n u η))

end L2Coord

section Combined

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Pointwise matrix form of the nuisance remainder on `H₁`** (named, deterministic): for every `u` and `η ∈ H₁`,
`tr Dₙ(u,η)² → 0` and `Kₙ(u,η) → 0` (the matrix content of thm:lk-main(c1)–(c2) at `η`). -/
def CovNuisMatPt (C : CovData m q N) (H₁ : Set N) : Prop :=
  ∀ (u : Fin q → ℝ), ∀ η ∈ H₁, Tendsto (fun n => (nuisDm C n u η * nuisDm C n u η).trace) atTop (𝓝 0) ∧
    Tendsto (fun n => nuisK C n u η) atTop (𝓝 0)

/-- **Asymptotic equicontinuity in probability of the whitened chaos field `𝒱ₙ` on `{‖u‖ ≤ T} × H`** (named; as
`LkChaosEqui` without the skeleton). -/
def CovChaosEqui (C : CovData m q N) (H : Set N) : Prop :=
  ∀ (T t : ℝ) (ε : ℝ≥0∞), 0 < t → 0 < ε →
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, Pb C.toExper C.toExper.η₀ n {y | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
      ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
        dist w w' < δ ∧ t ≤ |chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y|} ≤ ε

/-- **Uniform equicontinuity of `𝒦ₙ` on `{‖u‖ ≤ T} × H`** (named, deterministic; as `LkKEqui` without the
skeleton). -/
def CovKEqui (C : CovData m q N) (H : Set N) : Prop :=
  ∀ (T t : ℝ), 0 < t →
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
      ∀ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, dist w w' < δ →
        |C.klM n w.1 w.2 - C.klM n w'.1 w'.2| < t

/-- **`ContrNuisRem` for a covariance experiment from the pointwise matrix statements and the equicontinuity of
`𝒱ₙ` and `𝒦ₙ`** (`H₁` closed inside the compact `H ∋ η₀`). -/
theorem contrNuisRem_of_mat_equi (C : CovData m q N) {H H₁ : Set N} (hHc : IsCompact H) (hη0 : C.η₀ ∈ H)
    (hH₁H : H₁ ⊆ H) (hH₁c : IsClosed H₁) (hpt : CovNuisMatPt C H₁) (hV : CovChaosEqui C H) (hK : CovKEqui C H) :
    ContrNuisRem C.toExper H₁ := by
  have hX := C.isCovExper_toExper
  refine contrNuisRem_of_pt_equi (hHc.of_isClosed_subset hH₁c hH₁H)
    (fun u η hη ε hε => covNuisRemPt_of_mat hX u η (hpt u η hη).1 (hpt u η hη).2 ε hε) ?_
  intro T t ε ht hε
  exact covNuisRemEqui_of_chaos_kl hX (by rw [hX.η₀_eq]; exact hη0) hH₁H hV hK T t ε ht hε

end Combined

section ChaosContr

open GaussianLean.L2Compression

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
  [MeasurableSpace X]

set_option maxHeartbeats 1000000 in
/-- **Equicontinuity of the contrast chaos field, unbounded envelopes**: `chaosC1_nuis_L4` on the compressed
representation (`Q = (AᵀΣ₀A)^{-1/2}AᵀV`) and lem:lk-sup on `ρ`-cells (`chaosEqui_of_C1`); the inputs are those of
`tailHSBody_contr_L4` for the full data. -/
theorem chaosEqui_contr_L4 [FiniteDimensional ℝ N] {C : CovData m q N}
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    {𝒰 : ℕ → Set (Fin q → ℝ)}
    (h𝒰c : ∀ n, Convex ℝ (𝒰 n)) (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {H : Set N} (hHc : Convex ℝ H) (hHk : IsCompact H)
    (hH0 : C.η₀ ∈ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hF1 : R.SpecOn 𝒰 H c₁ C₁) (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hE : R.HE 𝒰 H)
    (Gη : ℕ → (Fin q → ℝ) → N → X → (N →L[ℝ] ℝ)) (Kη : ℕ → X → ℝ)
    (hj : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      HasFDerivAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x)
        ((R.Dr n u η x).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N) +
          (Gη n u η x).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)) (u, η))
    (hGm : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, AEStronglyMeasurable (Gη n u η) (R.ν n))
    (hGb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ‖Gη n u η x‖ ≤ Kη n x)
    (hKm : ∀ n, AEStronglyMeasurable (Kη n) (R.ν n))
    (hKi : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun x => Kη n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, Kη n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ CK)
    (hDc : ∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => R.Dr n w.1 w.2 x) (𝒰 n ×ˢ H))
    (hGc : ∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => Gη n w.1 w.2 x) (𝒰 n ×ˢ H))
    (hdiff : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      Integrable (fun x => (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cd) :
    CovChaosEqui (contrCov C A hA) H := by
  set Q := contrQ C A hA V with hQdef
  have hQ : ∀ n, Q n * (Q n)ᵀ = 1 := contrQ_mul_transpose_l2 C A hA hW hη
  set RA := R.contr Q hQ with hRA
  have hWA : RA.WhitensCov (contrCov C A hA).Sig (contrW C A hA) := R.whitens_contr C A hA hW hη hint
  have hIA : ∀ᶠ n in atTop, RA.EnvInt n := by
    filter_upwards [hI] with n hn
    refine ⟨hn.1, fun a => ⟨?_, ?_⟩⟩
    · exact (R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => sq_nonneg _) ((hn.1 a).pow 2) (hn.2 a).1).1
    · exact (R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _) ((hn.1 a).pow 4) (hn.2 a).2).1
  have hKiA : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun x => Kη n x ^ 2 * chrW (RA.φ n) x) (RA.ν n) ∧
      ∫ x, Kη n x ^ 2 * chrW (RA.φ n) x ∂RA.ν n ≤ CK := by
    obtain ⟨CK, hCK⟩ := hKi
    refine ⟨CK, ?_⟩
    filter_upwards [hCK] with n hn
    obtain ⟨h1, h2⟩ := R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => sq_nonneg (Kη n x))
      ((hKm n).pow 2) hn.1
    exact ⟨h1, h2.trans hn.2⟩
  have hdiffA : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      Integrable (fun x => (RA.r n u η x - RA.r n u RA.η₀ x) ^ 2 * chrW (RA.φ n) x) (RA.ν n) ∧
      ∫ x, (RA.r n u η x - RA.r n u RA.η₀ x) ^ 2 * chrW (RA.φ n) x ∂RA.ν n ≤ Cd := by
    obtain ⟨Cd, hCd⟩ := hdiff
    refine ⟨Cd, ?_⟩
    filter_upwards [hCd] with n hn u hu η hη
    obtain ⟨h1, h2⟩ := R.integrable_contr_chrW (Q := Q) (hQ := hQ)
      (fun x => sq_nonneg (R.r n u η x - R.r n u R.η₀ x)) (((hrm n u η).sub (hrm n u R.η₀)).pow 2)
      (hn u hu η hη).1
    exact ⟨h1, h2.trans (hn u hu η hη).2⟩
  have hdata := L2Rep.chaosC1_nuis_L4 (R := RA) (C := contrCov C A hA) (V := contrW C A hA) hWA hη h𝒰c h𝒰b hHc hHk
    hH0 hc₁ (R.specOn_contr hint hF1) (R.hF4_contr_L4 h4 hI) hMm hIA hrm hE Gη Kη hj hGm hGb hKm hKiA hDc hGc
    hdiffA
  have hX := (contrCov C A hA).isCovExper_toExper
  intro T t ε ht hε
  obtain ⟨δ, hδ, hev⟩ := chaosEqui_of_C1 h𝒰b hdata T t ε ht hε
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  have hPb : Pb (contrCov C A hA).toExper (contrCov C A hA).toExper.η₀ n =
      multivariateGaussian 0 ((contrCov C A hA).Sig n 0 (contrCov C A hA).η₀) := by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hPb]
  exact hn

end ChaosContr

end MLEJets.Bridge
