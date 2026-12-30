import MLEJets.LowerTestVecC
import GaussianLean.Traces.SubdesignMono
import MLEJets.Bridge.P2NaturalNorm

/-!
# `lem:tv-sum`(d) with noise components (Construction 2 for `prop:nlorders`)

Paper: `supp/part2.tex`, proof of Propositions `prop:nlorders` and `prop:nlboundary`, paragraph *The construction*:
the test vectors are `P_k = (p_k, σ a(g_k)) ∈ L²(f₀) ⊕ ℝ^{T'}`, and `Π` is the projection onto the span of the
noisy feature vectors `φ_i = (e_{x_i}, σ e_i)`, `i ∈ T'`.

In the whitened coordinates of the sub-design (`Σ_f = WWᵀ`, the `csBasis` coordinates of the noiseless chain),
the feature matrix is `Φ = [Wᵀ; 0; σI]` (signal coordinates `T' ⊕ M'`, noise coordinates `T'`). With `Σ' = WWᵀ + σ²I`
(the noisy covariance) and `B = WMWᵀ` (`M` the compression of `s_v`), `tr{Π(M⊕0)Π(M⊕0)} = tr(Σ'⁻¹BΣ'⁻¹B)`. The
complex test vectors of `Constr2HypC` are realified (`rvec`, as in `subHSLowerHyp_of_constr2C`); the noise
component of `u_k` is `σ√r_k W⁻ᵀu_k` (`W⁻ᵀu_k = a(g_k)/‖p_k‖`), so that (`lem:tv-noise`) the hypothesis `hW` of
`tv_sum_d` is `‖∑_k c_k W⁻ᵀu_k‖² ≤ ε_N²∑|c_k|²` with `ε_W = |σ|ε_N`.

* `rangeProj`: `Φ(ΦᵀΦ)⁻¹Φᵀ`, idempotent, symmetric, fixes the range, `tr(ΠgΠg) = tr(G⁻¹(ΦᵀgΦ)G⁻¹(ΦᵀgΦ))`.
* `noisyFeat`: the realified feature matrix; its Gram matrix and sandwich are block diagonal.
* **`noisy_tv_sum_d`**: `lem:tv-sum`(d) for the noisy Construction 2 at one `n`:
  `κ_U(|σ|ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(Σ'⁻¹BΣ'⁻¹B)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open Matrix

section RangeProj

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- The orthogonal projection `Φ(ΦᵀΦ)⁻¹Φᵀ` onto the column space of `Φ`. -/
def rangeProj (Φ : Matrix X ι ℝ) : Matrix X X ℝ := Φ * (Φᵀ * Φ)⁻¹ * Φᵀ

lemma rangeProj_transpose (Φ : Matrix X ι ℝ) : (rangeProj Φ)ᵀ = rangeProj Φ := by
  unfold rangeProj
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

lemma rangeProj_mul_self (Φ : Matrix X ι ℝ) (h : IsUnit (Φᵀ * Φ).det) :
    rangeProj Φ * rangeProj Φ = rangeProj Φ := by
  unfold rangeProj
  have e : (Φᵀ * Φ)⁻¹ * (Φᵀ * Φ) = 1 := nonsing_inv_mul _ h
  calc Φ * (Φᵀ * Φ)⁻¹ * Φᵀ * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ)
      = Φ * ((Φᵀ * Φ)⁻¹ * (Φᵀ * Φ)) * (Φᵀ * Φ)⁻¹ * Φᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e, Matrix.mul_one]

lemma rangeProj_mulVec (Φ : Matrix X ι ℝ) (h : IsUnit (Φᵀ * Φ).det) (c : ι → ℝ) :
    rangeProj Φ *ᵥ (Φ *ᵥ c) = Φ *ᵥ c := by
  unfold rangeProj
  rw [mulVec_mulVec]
  congr 1
  calc Φ * (Φᵀ * Φ)⁻¹ * Φᵀ * Φ = Φ * ((Φᵀ * Φ)⁻¹ * (Φᵀ * Φ)) := by simp only [Matrix.mul_assoc]
    _ = Φ := by rw [nonsing_inv_mul _ h, Matrix.mul_one]

lemma trace_rangeProj_sq (Φ : Matrix X ι ℝ) (g : Matrix X X ℝ) :
    (rangeProj Φ * g * rangeProj Φ * g).trace =
      ((Φᵀ * Φ)⁻¹ * (Φᵀ * g * Φ) * (Φᵀ * Φ)⁻¹ * (Φᵀ * g * Φ)).trace := by
  unfold rangeProj
  set G := (Φᵀ * Φ)⁻¹
  have e : Φ * G * Φᵀ * g * (Φ * G * Φᵀ) * g = Φ * (G * (Φᵀ * g * Φ) * G * (Φᵀ * g)) := by
    simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc]

end RangeProj

section NoisyFeat

variable {σt κ : Type*} [Fintype σt] [Fintype κ] [DecidableEq κ] [DecidableEq σt]

/-- The realified noisy feature matrix `[A ⊕ A; s I]` on `(σt ⊕ σt) ⊕ (κ ⊕ κ)`. -/
def noisyFeat (A : Matrix σt κ ℝ) (s : ℝ) : Matrix ((σt ⊕ σt) ⊕ (κ ⊕ κ)) (κ ⊕ κ) ℝ :=
  fromRows (fromBlocks A 0 0 A) (s • 1)

lemma noisyFeat_gram (A : Matrix σt κ ℝ) (s : ℝ) :
    (noisyFeat A s)ᵀ * noisyFeat A s = fromBlocks (Aᵀ * A + s ^ 2 • 1) 0 0 (Aᵀ * A + s ^ 2 • 1) := by
  unfold noisyFeat
  rw [transpose_fromRows, fromCols_mul_fromRows, fromBlocks_transpose, fromBlocks_multiply]
  ext (i | i) (j | j) <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, sq]

/-- The block `(gp ⊕ gp) ⊕ 0` on `(σt ⊕ σt) ⊕ (κ ⊕ κ)`. -/
def gBlk (gp : Matrix σt σt ℝ) : Matrix ((σt ⊕ σt) ⊕ (κ ⊕ κ)) ((σt ⊕ σt) ⊕ (κ ⊕ κ)) ℝ :=
  fromBlocks (fromBlocks gp 0 0 gp) 0 0 0

lemma noisyFeat_sandwich (A : Matrix σt κ ℝ) (s : ℝ) (gp : Matrix σt σt ℝ) :
    (noisyFeat A s)ᵀ * gBlk (κ := κ) gp * noisyFeat A s =
      fromBlocks (Aᵀ * gp * A) 0 0 (Aᵀ * gp * A) := by
  unfold noisyFeat gBlk
  rw [Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows, fromBlocks_transpose]
  simp [fromBlocks_multiply, Matrix.mul_assoc]

lemma noisyFeat_mulVec_rvec (A : Matrix σt κ ℝ) (s : ℝ) (z : κ → ℂ) :
    noisyFeat A s *ᵥ rvec z = Sum.elim (rvec (A.map (fun x : ℝ => (x : ℂ)) *ᵥ z)) (s • rvec z) := by
  unfold noisyFeat
  rw [fromRows_mulVec, smul_mulVec, one_mulVec]
  congr 1
  ext (i | i) <;>
    simp [rvec, mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

lemma inv_fromBlocks_diag (S : Matrix κ κ ℝ) (hS : IsUnit S.det) :
    (fromBlocks S 0 0 S : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ)⁻¹ = fromBlocks S⁻¹ 0 0 S⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [fromBlocks_multiply]
  simp [nonsing_inv_mul _ hS, fromBlocks_one]

lemma noisyFeat_unit (A : Matrix σt κ ℝ) (s : ℝ) (hS : IsUnit (Aᵀ * A + s ^ 2 • 1).det) :
    IsUnit ((noisyFeat A s)ᵀ * noisyFeat A s).det := by
  rw [noisyFeat_gram, det_fromBlocks_zero₂₁]
  exact hS.mul hS

/-- **The noisy trace identity**: `tr{Π(g⊕0)Π(g⊕0)} = 2tr(Σ'⁻¹(AᵀgA)Σ'⁻¹(AᵀgA))` for `Π` the projection onto
the range of `noisyFeat A s` and `Σ' = AᵀA + s²I`. -/
theorem noisyFeat_trace (A : Matrix σt κ ℝ) (s : ℝ) (hS : IsUnit (Aᵀ * A + s ^ 2 • 1).det)
    (gp : Matrix σt σt ℝ) :
    (rangeProj (noisyFeat A s) * gBlk (κ := κ) gp * rangeProj (noisyFeat A s) * gBlk gp).trace =
      2 * ((Aᵀ * A + s ^ 2 • 1)⁻¹ * (Aᵀ * gp * A) * (Aᵀ * A + s ^ 2 • 1)⁻¹ * (Aᵀ * gp * A)).trace := by
  rw [trace_rangeProj_sq, noisyFeat_gram, noisyFeat_sandwich, inv_fromBlocks_diag _ hS]
  simp [fromBlocks_multiply, trace_fromBlocks, two_mul]

end NoisyFeat

end GaussianLean

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression

section Concrete

variable {k M' : ℕ}

/-- The signal block of the feature matrix in the whitened coordinates: `Wᵀ` on `T'`, `0` on the model
coordinates `M'`. -/
def sigFeat (W : Matrix (Fin k) (Fin k) ℝ) (M' : ℕ) : Matrix (Fin k ⊕ Fin M') (Fin k) ℝ :=
  fromRows Wᵀ 0

lemma sigFeat_gram (W : Matrix (Fin k) (Fin k) ℝ) : (sigFeat W M')ᵀ * sigFeat W M' = W * Wᵀ := by
  unfold sigFeat
  rw [transpose_fromRows, fromCols_mul_fromRows]
  simp

lemma sigFeat_sandwich (W M : Matrix (Fin k) (Fin k) ℝ) :
    (sigFeat W M')ᵀ * fromBlocks M 0 0 (0 : Matrix (Fin M') (Fin M') ℝ) * sigFeat W M' = W * M * Wᵀ := by
  unfold sigFeat
  rw [Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [Matrix.mul_assoc]

lemma sigFeat_mulVec (W Wi : Matrix (Fin k) (Fin k) ℝ) (hWi : Wi * W = 1) (u : Fin k → ℂ) :
    (sigFeat W M').map (fun x : ℝ => (x : ℂ)) *ᵥ (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u) =
      Sum.elim u (0 : Fin M' → ℂ) := by
  have hWt : Wᵀ * Wiᵀ = 1 := by rw [← transpose_mul, hWi, transpose_one]
  have hWtc : Wᵀ.map (fun x : ℝ => (x : ℂ)) * Wiᵀ.map (fun x : ℝ => (x : ℂ)) = 1 := by
    rw [show (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealHom from rfl, ← Matrix.map_mul, hWt]
    simp
  unfold sigFeat
  rw [fromRows_map, fromRows_mulVec, mulVec_mulVec, hWtc, one_mulVec]
  simp

lemma realify_cBlock_eq (M : Matrix (Fin k) (Fin k) ℝ) :
    realify (cBlock (γ := Fin M') M) =
      fromBlocks (fromBlocks M 0 0 0) 0 0 (fromBlocks M 0 0 0) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [realify, cBlock]

lemma rvec_real_smul {ι : Type*} (a : ℝ) (z : ι → ℂ) : rvec ((a : ℂ) • z) = a • rvec z := by
  ext (i | i) <;> simp [rvec]

lemma rvec_dot_self_nonneg {ι : Type*} [Fintype ι] (z : ι → ℂ) : 0 ≤ (star z ⬝ᵥ z).re := by
  rw [← rvec_dot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

end Concrete

section Core

variable {d : ℕ}

/-- **`lem:tv-sum`(d) for the noisy Construction 2 at one `n`** (constants first; paragraph *The construction* of
the proof of `prop:nlorders`): for complex unit vectors `u_k ∈ ℂ^{T'}` in the whitened coordinates (`Σ_f = WWᵀ`,
`W⁻¹ = Wi`) whose noise coefficients satisfy `‖∑_k c_kW⁻ᵀu_k‖² ≤ ε_N²∑|c_k|²` (`lem:tv-noise`), real model vectors
`ũ` for the realified family with the Gram bound `γ̃` and closeness `ε_U`, and Rayleigh quotients of the compression
`M` close to `c + g'(k)`:
`κ_U(|σ|ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(Σ'⁻¹BΣ'⁻¹B)` with `Σ' = WWᵀ + σ²I`,
`B = WMWᵀ`. The projection is `Π = rangeProj (noisyFeat (sigFeat W M') σ)`, the noise components are
`σ√r_k W⁻ᵀu_k` with `r_k = (1 + σ²‖W⁻ᵀu_k‖²)⁻¹`. -/
theorem noisy_tv_sum_d {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ), Wi * W = 1 → ∀ σ : ℝ, (W * Wᵀ + σ ^ 2 • 1).PosDef →
      ∀ (M : Matrix (Fin k) (Fin k) ℝ), Mᵀ = M →
      ∀ (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M') → ℝ)
        (εN εU γt : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → 0 ≤ εU → 0 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) ≤ γt * ∑ p, c p ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - ut p)) ⬝ᵥ
          (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - ut p)) ≤
            εU ^ 2 * ∑ p, c p ^ 2) →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (u i) ⬝ᵥ (M.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re - (c + g' (lcPt d (2 * Real.pi / L) i.1))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) i.1) + dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      kappaU (|σ| * εN) εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        ((W * Wᵀ + σ ^ 2 • 1)⁻¹ * (W * M * Wᵀ) * (W * Wᵀ + σ ^ 2 • 1)⁻¹ * (W * M * Wᵀ)).trace := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif_pair hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun k M' ρ Kb R hR hRρ hrρ hρ1 W Wi hWi σ hSpd M hMt u ut εN εU γt hu1 hnoise
    hεN hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hσ η hη0 hη1 => ?_⟩
  set A := sigFeat W M'
  set S := W * Wᵀ + σ ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) with hSdef
  have hAS : Aᵀ * A + σ ^ 2 • 1 = S := by rw [sigFeat_gram]
  have hSu : IsUnit (Aᵀ * A + σ ^ 2 • 1).det := by
    rw [hAS]; exact (Matrix.isUnit_iff_isUnit_det S).1 hSpd.isUnit
  set Φ := GaussianLean.noisyFeat A σ
  have hΦu := GaussianLean.noisyFeat_unit A σ hSu
  set Pi := GaussianLean.rangeProj Φ
  set z : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin k → ℂ := fun i => Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i
  set nz : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ := fun i => (star (z i) ⬝ᵥ z i).re
  have hnz : ∀ i, 0 ≤ nz i := fun i => rvec_dot_self_nonneg _
  set r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ := fun p => (1 + σ ^ 2 * nz p.1)⁻¹
  have hden : ∀ p : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2, 1 ≤ 1 + σ ^ 2 * nz p.1 := fun p => by
    have := hnz p.1; nlinarith [sq_nonneg σ]
  have hr0 : ∀ p, 0 < r p := fun p => inv_pos.2 (by linarith [hden p])
  have hr1 : ∀ p, r p ≤ 1 := fun p => inv_le_one_of_one_le₀ (hden p)
  set U : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ)))
  set w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → Fin k ⊕ Fin k → ℝ :=
    fun p => (σ * Real.sqrt (r p)) • rvec (unitTwo p.2 • z p.1)
  have hUu : ∀ p, U p ⬝ᵥ U p = 1 := fun p => by
    simp only [U, dot_realify_unit, hu1 p.1, Complex.one_re]
  have hww : ∀ p, w p ⬝ᵥ w p = σ ^ 2 * r p * nz p.1 := fun p => by
    simp only [w]
    rw [smul_dotProduct, dotProduct_smul, rvec_dot, star_smul_dot_smul, star_unitTwo_mul_self, one_mul,
      smul_eq_mul, smul_eq_mul]
    have := Real.mul_self_sqrt (hr0 p).le
    simp only [nz]
    linear_combination (σ ^ 2 * (star (z p.1) ⬝ᵥ z p.1).re) * this
  have hU1 : ∀ p, testVec (r p) (U p) (w p) ⬝ᵥ testVec (r p) (U p) (w p) = 1 := fun p => by
    rw [testVec_dot _ (hr0 p).le, hUu p, hww p]
    have h1 : (1 + σ ^ 2 * nz p.1) * r p = 1 := mul_inv_cancel₀ (by linarith [hden p])
    linarith
  have hV : ∀ p, Pi *ᵥ testVec (r p) (U p) (w p) = testVec (r p) (U p) (w p) := fun p => by
    have e : testVec (r p) (U p) (w p) =
        Φ *ᵥ rvec (unitTwo p.2 • (((Real.sqrt (r p) : ℝ) : ℂ) • z p.1)) := by
      rw [GaussianLean.noisyFeat_mulVec_rvec, mulVec_smul, mulVec_smul]
      simp only [z, A]
      rw [sigFeat_mulVec W Wi hWi (u p.1), testVec]
      congr 1
      · rw [smul_comm, rvec_real_smul]
      · simp only [w]
        rw [smul_comm (unitTwo p.2), rvec_real_smul, smul_smul]
    rw [e]
    exact GaussianLean.rangeProj_mulVec Φ hΦu _
  have hW : ∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
      (∑ p, (c p / Real.sqrt (r p)) • w p) ⬝ᵥ (∑ p, (c p / Real.sqrt (r p)) • w p) ≤
        (|σ| * εN) ^ 2 * ∑ p, c p ^ 2 := by
    intro c
    have e : ∑ p, (c p / Real.sqrt (r p)) • w p = σ • rvec (∑ i, pairCplx c i • z i) := by
      rw [← rvec_sum_unitTwo, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [w, smul_smul]
      congr 1
      have := (Real.sqrt_pos.2 (hr0 p)).ne'
      field_simp
    rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, rvec_dot, ← sum_norm_sq_pair]
    have h := hnoise (pairCplx c)
    have hσ2 : σ * σ = |σ| ^ 2 := by rw [sq_abs]; ring
    calc σ * (σ * (star (∑ i, pairCplx c i • z i) ⬝ᵥ ∑ i, pairCplx c i • z i).re)
        = |σ| ^ 2 * (star (∑ i, pairCplx c i • z i) ⬝ᵥ ∑ i, pairCplx c i • z i).re := by
          rw [← hσ2]; ring
      _ ≤ |σ| ^ 2 * (εN ^ 2 * ∑ i, ‖pairCplx c i‖ ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hUt' : ∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
      (∑ p, c p • (U p - ut p)) ⬝ᵥ (∑ p, c p • (U p - ut p)) ≤ εU ^ 2 * ∑ p, c p ^ 2 := hUt
  have h := hT (α := (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M')) (β := Fin k ⊕ Fin k) ρ Kb R hR hRρ hrρ hρ1 Pi
    (GaussianLean.rangeProj_mul_self Φ hΦu) (GaussianLean.rangeProj_transpose Φ) (realify (cBlock M))
    (realify_cBlock_transpose M hMt) r U ut w (|σ| * εN) εU γt hr0 hr1 hUu hU1 hV hW
    (mul_nonneg (abs_nonneg _) hεN) hεU hγt hGt hUt' c ε' g' m o dk hgm hmm hom henv hdk
    (fun p => by
      simp only [U]
      rw [rayleigh_realify_blockOne]
      exact hσ p.1) η hη0 hη1
  have htr : (Pi * Matrix.fromBlocks (realify (cBlock (γ := Fin M') M)) 0 0 0 * Pi *
      Matrix.fromBlocks (realify (cBlock (γ := Fin M') M)) 0 0 0).trace = 2 * (S⁻¹ * (W * M * Wᵀ) * S⁻¹ *
        (W * M * Wᵀ)).trace := by
    rw [realify_cBlock_eq]
    have := GaussianLean.noisyFeat_trace A σ hSu (fromBlocks M 0 0 (0 : Matrix (Fin M') (Fin M') ℝ))
    rw [hAS, sigFeat_sandwich] at this
    exact this
  rw [htr] at h
  linarith

end Core

end MLEJets.Part1Lower

namespace GaussianLean

open Matrix

/-- **The noisy sub-design link** (matrix form): for `G ≻ 0`, `B` symmetric, an injective `e : T' → T`, and a
whitening `W` (`W⁻¹ = Wi`) with `WWᵀ + σ²I = G_e`, the compression `M = W⁻¹B_eW⁻ᵀ` satisfies
`tr(G_e⁻¹(WMWᵀ)G_e⁻¹(WMWᵀ)) ≤ tr(G⁻¹BG⁻¹B)` (`trace_info_submatrix_le`). -/
theorem noisy_sub_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (G B : Matrix ι ι ℝ) (hG : G.PosDef)
    (hB : Bᵀ = B) (e : Fin k → ι) (he : Function.Injective e) (W Wi : Matrix (Fin k) (Fin k) ℝ)
    (hWi' : W * Wi = 1) (s2 : ℝ) (hW : W * Wᵀ + s2 • 1 = G.submatrix e e) :
    ((W * Wᵀ + s2 • 1)⁻¹ * (W * (Wi * B.submatrix e e * Wiᵀ) * Wᵀ) * (W * Wᵀ + s2 • 1)⁻¹ *
        (W * (Wi * B.submatrix e e * Wiᵀ) * Wᵀ)).trace ≤ (G⁻¹ * B * G⁻¹ * B).trace := by
  have hWt : Wiᵀ * Wᵀ = 1 := by rw [← transpose_mul, hWi', transpose_one]
  have e1 : W * (Wi * B.submatrix e e * Wiᵀ) * Wᵀ = B.submatrix e e := by
    calc W * (Wi * B.submatrix e e * Wiᵀ) * Wᵀ = (W * Wi) * B.submatrix e e * (Wiᵀ * Wᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWi', hWt, Matrix.one_mul, Matrix.mul_one]
  rw [e1, hW]
  exact trace_info_submatrix_le G B hG hB e he

end GaussianLean

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Matrix GaussianLean GaussianLean.Skeleton

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- `D_v = ∑_a v_a Σ'ₐ`. -/
def rawDSv (n : ℕ) (v : Fin (q + 1) → ℝ) : Matrix (Fin (K n)) (Fin (K n)) ℝ := ∑ a, v a • P.rawDS K x n a

lemma rawDS_symm (n : ℕ) (a : Fin (q + 1)) : (P.rawDS K x n a)ᵀ = P.rawDS K x n a := by
  simp only [rawDS, transpose_add, transpose_smul, transpose_one, specCov_symm]

lemma rawDSv_symm (n : ℕ) (v : Fin (q + 1) → ℝ) : (P.rawDSv K x n v)ᵀ = P.rawDSv K x n v := by
  simp only [rawDSv, transpose_sum, transpose_smul, rawDS_symm]

lemma S0_posDef (hσ : 0 < σ0sq) (n : ℕ) : (P.S0 K x σ0sq n).PosDef :=
  posDef_add_noise (specCov_posSemidef (μ := volume) (x n) (fun ω => (Real.exp_pos _).le)
    (P.integrable_exp P.θ0 P.η0)) hσ

/-- **The noisy information dominates the sub-design compression** (`prop:nlorders`, proof, the reduction to the
separated subset `T'`): for a sub-design `e : T' → Tₙ` and a whitening `WWᵀ = Σ_f(T')`, `W⁻¹ = Wi`, with
`M = W⁻¹(D_v)_{T'}W⁻ᵀ`, `tr(Σ'⁻¹(WMWᵀ)Σ'⁻¹(WMWᵀ)) ≤ 2vᵀIₙv`, `Σ' = WWᵀ + σ₀²I`. -/
theorem rawInfo_quad_ge_sub (hσ : 0 < σ0sq) (n : ℕ) (v : Fin (q + 1) → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
    (he : Function.Injective e) (W Wi : Matrix (Fin k) (Fin k) ℝ) (hWi' : W * Wi = 1)
    (hW : W * Wᵀ = specCov volume (x n ∘ e) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))) :
    ((W * Wᵀ + σ0sq • 1)⁻¹ * (W * (Wi * (P.rawDSv K x n v).submatrix e e * Wiᵀ) * Wᵀ) *
        (W * Wᵀ + σ0sq • 1)⁻¹ * (W * (Wi * (P.rawDSv K x n v).submatrix e e * Wiᵀ) * Wᵀ)).trace ≤
      2 * (v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v)) := by
  have hq : v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) =
      ((P.S0 K x σ0sq n)⁻¹ * P.rawDSv K x n v * (P.S0 K x σ0sq n)⁻¹ * P.rawDSv K x n v).trace / 2 :=
    quad_info_eq _ _ v
  rw [hq]
  have hsub : W * Wᵀ + σ0sq • 1 = (P.S0 K x σ0sq n).submatrix e e := by
    rw [hW, S0, specCov_comp]
    ext i j
    simp [Matrix.one_apply, he.eq_iff]
  have h := noisy_sub_trace_le (P.S0 K x σ0sq n) (P.rawDSv K x n v) (P.S0_posDef K x σ0sq hσ n)
    (P.rawDSv_symm K x n v) e he W Wi hWi' σ0sq hsub
  linarith

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **`eq:pb-lower` at one `n`, before the asymptotics** (`lem:tv-sum`(d) for the noisy Construction 2 on the
sub-design `T'`, combined with `rawInfo_quad_ge_sub`): with the hypotheses of `noisy_tv_sum_d` for the compression
`M = W⁻¹(D_v)_{T'}W⁻ᵀ` of `D_v = ∑_a v_aΣ'ₐ` (whitening `WWᵀ = Σ_f(T')`),
`κ_U(σ₀ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv` for the noisy information `Iₙ`. -/
theorem noisy_tv_rawInfo (hσ : 0 < σ0sq) {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (v : Fin (q + 1) → ℝ) (k : ℕ) (e : Fin k → Fin (K n)),
      Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ), Wi * W = 1 → W * Wi = 1 →
      W * Wᵀ = specCov volume (x n ∘ e) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M') → ℝ)
        (εN εU γt : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → 0 ≤ εU → 0 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) ≤ γt * ∑ p, c p ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - ut p)) ⬝ᵥ
          (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - ut p)) ≤
            εU ^ 2 * ∑ p, c p ^ 2) →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (u i) ⬝ᵥ ((Wi * (P.rawDSv K x n v).submatrix e e * Wiᵀ).map (fun x : ℝ => (x : ℂ)) *ᵥ
          u i)).re - (c + g' (lcPt d (2 * Real.pi / L) i.1))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) i.1) + dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      kappaU (Real.sqrt σ0sq * εN) εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        2 * (v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v)) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := noisy_tv_sum_d hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun n v k e he W Wi hWi hWi' hW M' ρ Kb R hR hRρ hrρ hρ1 u ut εN εU γt hu1 hnoise
    hεN hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hσr η hη0 hη1 => ?_⟩
  set σ := Real.sqrt σ0sq
  have hσ2 : σ ^ 2 = σ0sq := Real.sq_sqrt hσ.le
  have hsub : W * Wᵀ + σ0sq • 1 = (P.S0 K x σ0sq n).submatrix e e := by
    rw [hW, S0, specCov_comp]
    ext i j
    simp [Matrix.one_apply, he.eq_iff]
  have hpd : (W * Wᵀ + σ ^ 2 • 1).PosDef := by
    rw [hσ2, hsub]; exact (P.S0_posDef K x σ0sq hσ n).submatrix he
  set M := Wi * (P.rawDSv K x n v).submatrix e e * Wiᵀ
  have hMt : Mᵀ = M := by
    simp only [M, transpose_mul, transpose_transpose, transpose_submatrix, rawDSv_symm, Matrix.mul_assoc]
  have h1 := hT k M' ρ Kb R hR hRρ hrρ hρ1 W Wi hWi σ hpd M hMt u ut εN εU γt hu1 hnoise hεN hεU hγt hGt hUt
    c ε' g' m o dk hgm hmm hom henv hdk hσr η hη0 hη1
  rw [abs_of_nonneg (Real.sqrt_nonneg _), hσ2] at h1
  exact h1.trans (P.rawInfo_quad_ge_sub K x σ0sq hσ n v e he W Wi hWi' hW)

/-- On the jet span (`v_e = 0`), `D_v = Σ[∑_a v_a∂_{θ_a}ℓ₀f₀]`. -/
lemma rawDSv_jet (hint : ∀ a, Integrable (P.rawDF a)) (n : ℕ) {v : Fin (q + 1) → ℝ} (hv : v (Fin.last q) = 0) :
    P.rawDSv K x n v = specCov volume (x n) (fun ω => ∑ a, v a * P.rawDF a ω) := by
  rw [specCov_finsetSum _ _ _ _ (fun a _ => hint a)]
  simp only [rawDSv, rawDS, smul_add, Finset.sum_add_distrib]
  have h0 : ∑ a, v a • (if a = Fin.last q then (1 : ℝ) else 0) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · subst h; rw [hv, zero_smul]
    · rw [zero_smul, smul_zero]
  rw [h0, add_zero]

open GaussianLean.L2CosSin GaussianLean.L2Compression in
/-- **The compression in the `L²(f₀)` coordinates of the sub-design**: on the jet span, with `g f₀ = ∑_a v_a
∂_{θ_a}ℓ₀ f₀` (`g = s_v`), `W⁻¹(D_v)_{T'}W⁻ᵀ = l2Mat(csBasis f₀ T' W⁻¹)(s_v)`, the matrix `M_v` of
`Constr2HypC`. -/
lemma compress_eq_l2Mat (hint : ∀ a, Integrable (P.rawDF a)) (n : ℕ) {v : Fin (q + 1) → ℝ}
    (hv : v (Fin.last q) = 0) {k : ℕ} (e : Fin k → Fin (K n)) (Wi : Matrix (Fin k) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hgm : Measurable g)
    (hg : ∀ ω, g ω * Real.exp (P.ℓ P.θ0 P.η0 ω) = ∑ a, v a * P.rawDF a ω) :
    Wi * (P.rawDSv K x n v).submatrix e e * Wiᵀ =
      l2Mat (csMeas volume) (csBasis (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) (x n ∘ e) Wi) (fun p => g p.1) := by
  have hgi : Integrable (fun ω => g ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
    simp_rw [hg]
    exact integrable_finsetSum _ fun a _ => (hint a).const_mul _
  rw [l2Mat_csBasis (fun ω => (Real.exp_pos _).le) (P.meas P.θ0 P.η0).exp hgm.aestronglyMeasurable hgi, specCov_comp,
    P.rawDSv_jet K x hint n hv]
  have hfun : (fun ω => ∑ a, v a * P.rawDF a ω) = fun ω => g ω * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    funext fun ω => (hg ω).symm
  rw [hfun]

end MLEJets.Bridge.P1ScoreFamily

