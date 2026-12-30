import GaussianLean.Matrices.L2CosSin
import GaussianLean.Traces.DesignInfoSet

/-!
# The `L²` representation of a spectral covariance with measurement error

For a spectral covariance with white noise, `Σ = Σ[F] + sI` (`specCov`), the trace representation of the paper
(`supp/part2.tex`, Section `sec:tr-rep` with noise) is in `ℋ = L²(f) ⊕ ℓ²(T_n)`: on `X = (V × Fin 2) ⊕ Fin N` with
`ν = (μ ⊗ count) ⊕ count` (`noisyMeas`), the functions `φᵢ = (∑ₛBᵢₛψₛ, s₀^{1/2}Bᵢ·)` (`noisyBasis`, `ψₛ` the
cosine/sine waves of `csBasis`), and the symbol `R = (F/w - 1) ⊕ (s/s₀ - 1)`:

* `l2Mat_sumMeas`: `l2Mat` on a direct sum of measures is the sum of the two compressions;
* `l2Mat_noisyBasis`: `l2Mat ν φ (g ⊕ c) = B(Σ[gw] + c s₀ I)Bᵀ`;
* `l2Ortho_noisyBasis`: `B(Σ[w] + s₀I)Bᵀ = 1` ⇒ `(φᵢ)` orthonormal in `L²(ν)`;
* **`whiten_noisyBasis`**: for `WWᵀ = Σ[w] + s₀I`, `w > 0`, `s₀ ≠ 0`:
  `W⁻¹(Σ[F] + sI)W⁻ᵀ = 1 + l2Mat ν φ R`, `φ = noisyBasis w x W⁻¹ s₀`, `R = (F/w - 1) ⊕ (s/s₀ - 1)`.

All class 1.
-/

namespace GaussianLean.L2Noisy

open MeasureTheory Matrix GaussianLean.L2Compression GaussianLean.L2CosSin

section Sum

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}

lemma measEmb_inl : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

lemma measEmb_inr : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

/-- The direct sum `ν₁ ⊕ ν₂` of two measures, on `X ⊕ Y`. -/
noncomputable def sumMeas (ν₁ : Measure X) (ν₂ : Measure Y) : Measure (X ⊕ Y) :=
  ν₁.map Sum.inl + ν₂.map Sum.inr

variable {ν₁ : Measure X} {ν₂ : Measure Y}

lemma integrable_sumMeas {f : X ⊕ Y → ℝ} (h1 : Integrable (fun x => f (Sum.inl x)) ν₁)
    (h2 : Integrable (fun y => f (Sum.inr y)) ν₂) : Integrable f (sumMeas ν₁ ν₂) :=
  (measEmb_inl.integrable_map_iff.2 h1).add_measure (measEmb_inr.integrable_map_iff.2 h2)

lemma integral_sumMeas {f : X ⊕ Y → ℝ} (h1 : Integrable (fun x => f (Sum.inl x)) ν₁)
    (h2 : Integrable (fun y => f (Sum.inr y)) ν₂) :
    ∫ z, f z ∂sumMeas ν₁ ν₂ = ∫ x, f (Sum.inl x) ∂ν₁ + ∫ y, f (Sum.inr y) ∂ν₂ := by
  rw [sumMeas, integral_add_measure (measEmb_inl.integrable_map_iff.2 h1) (measEmb_inr.integrable_map_iff.2 h2),
    measEmb_inl.integral_map, measEmb_inr.integral_map]

lemma memLp_sumMeas {f : X ⊕ Y → ℝ} (h1 : MemLp (fun x => f (Sum.inl x)) 2 ν₁)
    (h2 : MemLp (fun y => f (Sum.inr y)) 2 ν₂) : MemLp f 2 (sumMeas ν₁ ν₂) :=
  (measEmb_inl.memLp_map_measure_iff.2 h1).add_measure (measEmb_inr.memLp_map_measure_iff.2 h2)

/-- **`l2Mat` on a direct sum of measures** is the sum of the compressions. -/
theorem l2Mat_sumMeas (φ₁ : Fin k → X → ℝ) (φ₂ : Fin k → Y → ℝ) (g₁ : X → ℝ) (g₂ : Y → ℝ)
    (h1 : ∀ i l, Integrable (fun x => g₁ x * (φ₁ i x * φ₁ l x)) ν₁)
    (h2 : ∀ i l, Integrable (fun y => g₂ y * (φ₂ i y * φ₂ l y)) ν₂) :
    l2Mat (sumMeas ν₁ ν₂) (fun i => Sum.elim (φ₁ i) (φ₂ i)) (Sum.elim g₁ g₂) = l2Mat ν₁ φ₁ g₁ + l2Mat ν₂ φ₂ g₂ := by
  ext i l
  simp only [l2Mat, of_apply, Matrix.add_apply]
  exact integral_sumMeas (f := fun z => Sum.elim g₁ g₂ z * (Sum.elim (φ₁ i) (φ₂ i) z * Sum.elim (φ₁ l) (φ₂ l) z))
    (h1 i l) (h2 i l)

end Sum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {N : ℕ} {w : V → ℝ}

/-- `ν = (μ ⊗ count) ⊕ count` on `(V × Fin 2) ⊕ Fin N`. -/
noncomputable def noisyMeas (μ : Measure V) (N : ℕ) : Measure ((V × Fin 2) ⊕ Fin N) :=
  sumMeas (csMeas μ) Measure.count

/-- `φᵢ = (∑ₛBᵢₛψₛ, s₀^{1/2}Bᵢ·)`. -/
noncomputable def noisyBasis (w : V → ℝ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (s0 : ℝ) (i : Fin N) :
    (V × Fin 2) ⊕ Fin N → ℝ :=
  Sum.elim (csBasis w x B i) (fun j => Real.sqrt s0 * B i j)

lemma integrable_symb_csBasis (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hgw : Integrable (fun ω => g ω * w ω) μ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (i l : Fin N) :
    Integrable (fun p => g p.1 * (csBasis w x B i p * csBasis w x B l p)) (csMeas μ) := by
  have hexp : (fun p : V × Fin 2 => g p.1 * (csBasis w x B i p * csBasis w x B l p)) =
      fun p => ∑ t, ∑ s, B i s * B l t * (g p.1 * (csWave w (x s) p * csWave w (x t) p)) := by
    funext p
    simp only [csBasis, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hexp]
  exact integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ =>
    (integrable_symb_csWave hw hwm hgm hgw (x s) (x t)).const_mul _

lemma l2Mat_count (B : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0) (c : ℝ) :
    l2Mat Measure.count (fun i (j : Fin N) => Real.sqrt s0 * B i j) (fun _ => c) = (c * s0) • (B * Bᵀ) := by
  ext i l
  simp only [l2Mat, of_apply, integral_count, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := Real.mul_self_sqrt hs0
  calc c * (Real.sqrt s0 * B i j * (Real.sqrt s0 * B l j)) = c * (Real.sqrt s0 * Real.sqrt s0) * (B i j * B l j) := by
        ring
    _ = _ := by rw [h]

/-- **`l2Mat ν φ (g ⊕ c) = B(Σ[gw] + c s₀ I)Bᵀ`** for the noisy basis. -/
theorem l2Mat_noisyBasis (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hgw : Integrable (fun ω => g ω * w ω) μ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0)
    (c : ℝ) :
    l2Mat (noisyMeas μ N) (noisyBasis w x B s0) (Sum.elim (fun p => g p.1) fun _ => c) =
      B * (specCov μ x (fun ω => g ω * w ω) + (c * s0) • 1) * Bᵀ := by
  have h := l2Mat_sumMeas (ν₁ := csMeas μ) (ν₂ := Measure.count) (csBasis w x B)
    (fun i (j : Fin N) => Real.sqrt s0 * B i j) (fun p => g p.1) (fun _ => c)
    (integrable_symb_csBasis hw hwm hgm hgw x B) (fun _ _ => Integrable.of_finite)
  have e : (fun i => Sum.elim (csBasis w x B i) fun j : Fin N => Real.sqrt s0 * B i j) = noisyBasis w x B s0 := rfl
  rw [noisyMeas, ← e, h, l2Mat_csBasis hw hwm hgm hgw, l2Mat_count B hs0, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- **Orthonormality**: `B(Σ[w] + s₀I)Bᵀ = 1` ⇒ the noisy basis is orthonormal in `L²(ν)`. -/
theorem l2Ortho_noisyBasis (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (B : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0) (hB : B * (specCov μ x w + s0 • 1) * Bᵀ = 1) :
    L2Ortho (noisyMeas μ N) (noisyBasis w x B s0) where
  memLp i := memLp_sumMeas (by
      show MemLp (csBasis w x B i) 2 (csMeas μ)
      unfold csBasis
      exact memLp_finsetSum _ fun s _ => (memLp_csWave hw hwm hwi (x s)).const_mul _) (MemLp.of_discrete)
  orth i l := by
    have h := l2Mat_noisyBasis (μ := μ) hw hwm (g := fun _ => 1) aestronglyMeasurable_const (by simpa using hwi) x B
      hs0 1
    simp only [one_mul] at h
    have := congrFun (congrFun h i) l
    simp only [l2Mat, of_apply, one_mul] at this
    have e1 : (Sum.elim (fun _ : V × Fin 2 => (1 : ℝ)) fun _ : Fin N => (1 : ℝ)) = fun _ => 1 := by
      funext z; cases z <;> rfl
    rw [e1] at this
    simp only [one_mul] at this
    rw [this, show (fun ω => w ω) = w from rfl, hB, Matrix.one_apply]

/-- **Whitening with measurement error**: for `WWᵀ = Σ[w] + s₀I` (`w > 0`, `s₀ > 0`),
`W⁻¹(Σ[F] + sI)W⁻ᵀ = 1 + l2Mat ν φ R` with `φ = noisyBasis w x W⁻¹ s₀` and the noisy symbol
`R = (F/w - 1) ⊕ (s/s₀ - 1)`. -/
theorem whiten_noisyBasis (hw : ∀ ω, 0 < w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) {s0 : ℝ} (hs0 : 0 < s0) (hWW : W * Wᵀ = specCov μ x w + s0 • 1)
    {F : V → ℝ} (hFi : Integrable F μ) (s : ℝ) :
    W⁻¹ * (specCov μ x F + s • 1) * W⁻¹ᵀ =
      1 + l2Mat (noisyMeas μ N) (noisyBasis w x W⁻¹ s0) (Sum.elim (fun p => F p.1 / w p.1 - 1) fun _ => s / s0 - 1) := by
  have hgw : (fun ω => (F ω / w ω - 1) * w ω) = fun ω => F ω - w ω := by
    funext ω; field_simp [(hw ω).ne']
  have hl := l2Mat_noisyBasis (μ := μ) (fun ω => (hw ω).le) hwm (g := fun ω => F ω / w ω - 1)
    ((hFi.1.aemeasurable.div hwm.aemeasurable).aestronglyMeasurable.sub aestronglyMeasurable_const)
    (by rw [hgw]; exact hFi.sub hwi) x W⁻¹ hs0.le (s / s0 - 1)
  have hc : (s / s0 - 1) * s0 = s - s0 := by field_simp
  rw [hl, hgw, specCov_sub' x hFi hwi, hc]
  have key : specCov μ x F - specCov μ x w + (s - s0) • (1 : Matrix (Fin N) (Fin N) ℝ) =
      (specCov μ x F + s • 1) - W * Wᵀ := by
    rw [hWW, sub_smul]; abel
  rw [key, Matrix.mul_sub, Matrix.sub_mul]
  have h1 : W⁻¹ * (W * Wᵀ) * W⁻¹ᵀ = 1 := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW, Matrix.one_mul, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hW, Matrix.transpose_one]
  rw [h1]; abel

/-! ### The same on a sample space independent of `N`: `ℓ²(T_n) ⊆ ℓ²(ℕ)` -/

lemma measEmb_val : MeasurableEmbedding (Fin.val : Fin N → ℕ) :=
  ⟨Fin.val_injective, measurable_of_countable _, fun _ _ => MeasurableSet.of_discrete⟩

/-- `count` on `Fin N`, carried to `ℕ` by `Fin.val`. -/
noncomputable def natMeas (N : ℕ) : Measure ℕ := (Measure.count : Measure (Fin N)).map Fin.val

/-- Extension by zero of `v : Fin N → ℝ` to `ℕ`. -/
noncomputable def finExt (v : Fin N → ℝ) : ℕ → ℝ := fun j => if h : j < N then v ⟨j, h⟩ else 0

@[simp] lemma finExt_val (v : Fin N → ℝ) (j : Fin N) : finExt v (j : ℕ) = v j := by
  simp [finExt, j.isLt]

/-- `ν = (μ ⊗ count) ⊕ count_{T_n}` on `(V × Fin 2) ⊕ ℕ`, a space that does not depend on `N`. -/
noncomputable def noisyMeasN (μ : Measure V) (N : ℕ) : Measure ((V × Fin 2) ⊕ ℕ) :=
  sumMeas (csMeas μ) (natMeas N)

/-- `φᵢ = (∑ₛBᵢₛψₛ, s₀^{1/2}Bᵢ·)` on `(V × Fin 2) ⊕ ℕ`. -/
noncomputable def noisyBasisN (w : V → ℝ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (s0 : ℝ) (i : Fin N) :
    (V × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (csBasis w x B i) (finExt fun j => Real.sqrt s0 * B i j)

lemma integrable_natMeas (f : ℕ → ℝ) : Integrable f (natMeas N) :=
  measEmb_val.integrable_map_iff.2 Integrable.of_finite

lemma l2Mat_natMeas (B : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0) (c : ℝ) :
    l2Mat (natMeas N) (fun i => finExt fun j => Real.sqrt s0 * B i j) (fun _ => c) = (c * s0) • (B * Bᵀ) := by
  rw [← l2Mat_count B hs0 c]
  ext i l
  simp only [l2Mat, of_apply, natMeas]
  rw [measEmb_val.integral_map]
  simp only [finExt_val]

theorem l2Mat_noisyBasisN (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hgw : Integrable (fun ω => g ω * w ω) μ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0)
    (c : ℝ) :
    l2Mat (noisyMeasN μ N) (noisyBasisN w x B s0) (Sum.elim (fun p => g p.1) fun _ => c) =
      B * (specCov μ x (fun ω => g ω * w ω) + (c * s0) • 1) * Bᵀ := by
  have h := l2Mat_sumMeas (ν₁ := csMeas μ) (ν₂ := natMeas N) (csBasis w x B)
    (fun i => finExt fun j => Real.sqrt s0 * B i j) (fun p => g p.1) (fun _ => c)
    (integrable_symb_csBasis hw hwm hgm hgw x B) (fun _ _ => integrable_natMeas _)
  rw [noisyMeasN, show noisyBasisN w x B s0 = fun i => Sum.elim (csBasis w x B i)
    (finExt fun j => Real.sqrt s0 * B i j) from rfl, h, l2Mat_csBasis hw hwm hgm hgw, l2Mat_natMeas B hs0,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- **Orthonormality** of `noisyBasisN`. -/
theorem l2Ortho_noisyBasisN (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (B : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0) (hB : B * (specCov μ x w + s0 • 1) * Bᵀ = 1) :
    L2Ortho (noisyMeasN μ N) (noisyBasisN w x B s0) where
  memLp i := memLp_sumMeas (by
      show MemLp (csBasis w x B i) 2 (csMeas μ)
      unfold csBasis
      exact memLp_finsetSum _ fun s _ => (memLp_csWave hw hwm hwi (x s)).const_mul _)
    (measEmb_val.memLp_map_measure_iff.2 MemLp.of_discrete)
  orth i l := by
    have h := l2Mat_noisyBasisN (μ := μ) hw hwm (g := fun _ => 1) aestronglyMeasurable_const (by simpa using hwi) x
      B hs0 1
    simp only [one_mul] at h
    have := congrFun (congrFun h i) l
    simp only [l2Mat, of_apply] at this
    have e1 : (Sum.elim (fun _ : V × Fin 2 => (1 : ℝ)) fun _ : ℕ => (1 : ℝ)) = fun _ => 1 := by
      funext z; cases z <;> rfl
    rw [e1] at this
    simp only [one_mul] at this
    rw [this, show (fun ω => w ω) = w from rfl, hB, Matrix.one_apply]

/-- **Whitening with measurement error** on `(V × Fin 2) ⊕ ℕ`: for `WWᵀ = Σ[w] + s₀I`,
`W⁻¹(Σ[F] + sI)W⁻ᵀ = 1 + l2Mat ν φ R`, `R = (F/w - 1) ⊕ (s/s₀ - 1)`. -/
theorem whiten_noisyBasisN (hw : ∀ ω, 0 < w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) {s0 : ℝ} (hs0 : 0 < s0) (hWW : W * Wᵀ = specCov μ x w + s0 • 1)
    {F : V → ℝ} (hFi : Integrable F μ) (s : ℝ) :
    W⁻¹ * (specCov μ x F + s • 1) * W⁻¹ᵀ =
      1 + l2Mat (noisyMeasN μ N) (noisyBasisN w x W⁻¹ s0)
        (Sum.elim (fun p => F p.1 / w p.1 - 1) fun _ => s / s0 - 1) := by
  rw [whiten_noisyBasis hw hwm hwi x W hW hs0 hWW hFi s]
  congr 1
  have hgw : (fun ω => (F ω / w ω - 1) * w ω) = fun ω => F ω - w ω := by
    funext ω; field_simp [(hw ω).ne']
  have hgm : AEStronglyMeasurable (fun ω => F ω / w ω - 1) μ :=
    (hFi.1.aemeasurable.div hwm.aemeasurable).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hgi : Integrable (fun ω => (F ω / w ω - 1) * w ω) μ := by rw [hgw]; exact hFi.sub hwi
  rw [l2Mat_noisyBasis (fun ω => (hw ω).le) hwm hgm hgi x _ hs0.le,
    l2Mat_noisyBasisN (fun ω => (hw ω).le) hwm hgm hgi x _ hs0.le]

end GaussianLean.L2Noisy
