import MLEJets.Bridge.FarUBlocks
import MLEJets.NlBracketsCube
import MLEJets.FarBoxCover

/-!
# (FR1) of `cor:far`(c) for noisy design covariances: the cover with brackets, and `FarBlockData` from (FR1)+(FR2)+(FR3)

Paper: `supp/tool_far.tex`, proof of `cor:far`(c), step (FR1) (`lem:nlbrackets`) and the cover by cubes of side `ρ`.
General: any covariance family `Σ_θ = Σ[f_{φ(θ)}] + nv(φ(θ))I` (`specCov` on an arbitrary design `x`, measurement
error `nv`) on a far set `Θ_far`, read through raw coordinates `φ : Θ → ℝ^q`.

* `FarFR1`: the cover by cubes with the brackets `Σ⁻_Q ≤ Σ_θ ≤ Σ⁺_Q` (`θ ∈ Q`), `Σ⁺_Q ≤ e^δΣ⁻_Q`, `Σ^±_Q ≻ 0`.
* `FarFR1.toBlockData`: a `FarBlockData` from `FarFR1` and (FR2)/(FR3) data for a splitting `Σ⁺_Q = Σ_sig,Q + Σ_n,Q`
  (the blocks `FarBlock S₀ Σ_sig,Q Σ_n,Q`, the labels, the separation).
* **`farFR1_noisy`**: `FarFR1` for `Σ_θ = Σ[f_{φ(θ)}] + nv(φ(θ))I`, `φ(Θ_far) ⊆ S ⊆ U ∩ [-R,R]^q`, from the
  log-score bound of `f` on the convex `U` (`far_brackets_i_pointwise`), the power bound of `f` on `S`, the modulus
  of `nv`, `σ_lo ≤ nv` on `S` and the constants of `nlbrackets_matrix`: cubes `{φ(θ) : |φ(θ) - c_k|_∞ ≤ ρ/2}`,
  `k ∈ ℤ^q`, `𝒩 ≤ (4R/ρ + 2)^q`, `δ = C'ρ log n`, and the explicit `Σ^±_Q`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.FarBlocks

open MeasureTheory Matrix Real Finset GaussianLean

/-- **(FR1) of `cor:far` with the cover**: cubes covering `Θ_far` with lower/upper brackets `Sm Q ≤ Σ_θ ≤ Sp Q` and
`Sp Q ≤ e^δ Sm Q`. -/
structure FarFR1 (Θ ι : Type*) {dim : ℕ} (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ) (Θfar : Set Θ) where
  s : Finset ι
  hs : s.Nonempty
  cube : ι → Set Θ
  hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q
  Sm : ι → Matrix (Fin dim) (Fin dim) ℝ
  Sp : ι → Matrix (Fin dim) (Fin dim) ℝ
  hSm : ∀ Q, (Sm Q).PosDef
  hSp : ∀ Q, (Sp Q).PosDef
  δ : ℝ
  hδ0 : 0 ≤ δ
  hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef
  hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sp Q - Sig θ).PosSemidef
  hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - Sp Q).PosSemidef

namespace FarFR1

variable {Θ ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} {dim : ℕ} {S₀ : Matrix (Fin dim) (Fin dim) ℝ}
  {Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ} {Θfar : Set Θ}

/-- **`FarBlockData` from (FR1) and the (FR2)/(FR3) data** for a splitting `Sp Q = Ssig Q + Sn Q`. -/
def toBlockData (A : FarFR1 Θ ι Sig Θfar) (Ssig Sn : ι → Matrix (Fin dim) (Fin dim) ℝ)
    (hsplit : ∀ Q, Ssig Q + Sn Q = A.Sp Q) (δ' ε ε' L : ℝ) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20)
    (K : Finset κ') (xp xc : ι → κ' → ℝ) (hδ' : ∀ Q ∈ A.s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ A.s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1)
    (bp bm : (Q : ι) → FarBlock S₀ (Ssig Q) (Sn Q) ε ε')
    (hplus : ∀ Q ∈ A.s, ∀ i, (bp Q).d₀ i ≤ exp 1 * (bp Q).dg i)
    (hminus : ∀ Q ∈ A.s, ∀ j, (bm Q).dg j ≤ exp (-1) * (bm Q).d₀ j)
    (kp : (Q : ι) → Fin (bp Q).m → κ') (km : (Q : ι) → Fin (bm Q).m → κ')
    (hkp : ∀ Q ∈ A.s, ∀ i, kp Q i ∈ K) (hkm : ∀ Q ∈ A.s, ∀ j, km Q j ∈ K)
    (hcard : ∀ Q ∈ A.s, ∀ k ∈ K,
      (univ.filter fun i => kp Q i = k).card + (univ.filter fun j => km Q j = k).card = 2)
    (hx : ∀ Q ∈ A.s, ∀ i, Real.log ((bp Q).dg i / (bp Q).d₀ i) = xp Q (kp Q i)) :
    FarBlockData Θ ι κ' c₀ S₀ Sig Θfar where
  s := A.s
  hs := A.hs
  cube := A.cube
  hcover := A.hcover
  Sm := A.Sm
  Ssig := Ssig
  Sn := Sn
  hSm := A.hSm
  hSp Q := by rw [hsplit]; exact A.hSp Q
  δ := A.δ
  δ' := δ'
  ε := ε
  ε' := ε'
  L := L
  hδ0 := A.hδ0
  h0 := h0
  h0' := h0'
  hε := hε
  hbr1 := A.hbr1
  hbr2 Q hQ θ hθ := by rw [hsplit]; exact A.hbr2 Q hQ θ hθ
  hbrδ Q hQ := by rw [hsplit]; exact A.hbrδ Q hQ
  K := K
  xp := xp
  xc := xc
  hδ' := hδ'
  hsep := hsep
  bp := bp
  bm := bm
  hplus := hplus
  hminus := hminus
  kp := kp
  km := km
  hkp := hkp
  hkm := hkm
  hcard := hcard
  hx := hx

end FarFR1

open scoped InnerProductSpace

/-- **(FR1) for noisy design covariances** `Σ_θ = Σ[f_{φ(θ)}] + nv(φ(θ))I` on `Θ_far` (`lem:nlbrackets` on each cube of
the cover of `φ(Θ_far) ⊆ S`): there is a `FarFR1` with `δ = C'ρ log n`, at most `(4R/ρ + 2)^q` cubes, centres
`c_k ∈ S`, `Σ⁻_k = Σ[f_{c_k}e^{-C₄ρX}] + (nv(c_k) - ρ)I`, `Σ⁺_k = Σ[f_{c_k}e^{C₄ρX}] + (nv(c_k) + ρ)I`
(`C₄ = qM/2`, `X(ω) = 1 + log(1+|ω|)`). -/
theorem farFR1_noisy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure] {dim : ℕ} (x : Fin dim → V)
    {q : ℕ} {f : (Fin q → ℝ) → V → ℝ} (hf : ∀ p ω, 0 < f p ω)
    {U : Set (Fin q → ℝ)} (hfi : ∀ p ∈ U, Integrable (f p) μ) (hU : Convex ℝ U)
    {F' : V → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    (hF : ∀ ω, ∀ y ∈ U, HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω y) U y) {M : ℝ} (hM : 0 ≤ M)
    (hscore : ∀ ω, ∀ y ∈ U, ∀ a, |F' ω y (Pi.single a 1)| ≤ M * (1 + Real.log (1 + ‖ω‖)))
    {nv : (Fin q → ℝ) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hnv : ∀ p ∈ U, ∀ p' ∈ U, ‖p - p'‖ ≤ ρ / 2 → |nv p - nv p'| ≤ ρ)
    {S : Set (Fin q → ℝ)} (hSU : S ⊆ U) (hS0 : S.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hSR : ∀ p ∈ S, ∀ i, |p i| ≤ R)
    {C₀ s₀ s : ℝ} (hC₀ : 0 ≤ C₀) (hfS : ∀ p ∈ S, ∀ ω, f p ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀))
    (hρ1 : q * M / 2 * ρ ≤ 1) (hρs : q * M / 2 * ρ ≤ s₀ - s) (hs : (Module.finrank ℝ V : ℝ) < s)
    {n C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (dim : ℝ)) (hnn : n = dim) (hC₂ : 0 ≤ C₂)
    (hσlo : 0 < σlo) (hσ : ∀ p ∈ S, σlo ≤ nv p) (hρσ : ρ ≤ σlo / 2)
    (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * (q * M / 2) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - Module.finrank ℝ V))
    (hnK : 4 * (C₀ * exp 1 * Module.finrank ℝ V * μ.real (Metric.ball (0 : V) 1) / (s - Module.finrank ℝ V)) /
      (C' * σlo) ≤ n)
    {Θ : Type*} (φ : Θ → (Fin q → ℝ)) (Θfar : Set Θ) (hφ : ∀ θ ∈ Θfar, φ θ ∈ S)
    (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ) (hSig : ∀ θ ∈ Θfar, Sig θ = specCov μ x (f (φ θ)) + nv (φ θ) • 1) :
    ∃ A : FarFR1 Θ (Fin q → ℤ) Sig Θfar, A.δ = C' * ρ * Real.log n ∧
      (A.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ q ∧
      ∃ c : (Fin q → ℤ) → (Fin q → ℝ), (∀ k, c k ∈ S) ∧
        (∀ k, A.Sm k = specCov μ x (fun ω => f (c k) ω * exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))))) +
          (nv (c k) - ρ) • 1) ∧
        (∀ k, A.Sp k = specCov μ x (fun ω => f (c k) ω * exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (nv (c k) + ρ) • 1) := by
  obtain ⟨sc, c, hsc, hcS, hcov, hcard⟩ := box_cover_all S hS0 (half_pos hρ) hR hSR
  have hcard' : (sc.card : ℝ) ≤ (4 * R / ρ + 2) ^ q := by
    have : 2 * R / (ρ / 2) = 4 * R / ρ := by field_simp; ring
    rwa [this] at hcard
  have hcn : (Fintype.card (Fin dim) : ℝ) = dim := by simp
  have key : ∀ k, _ := fun k =>
    nlbrackets_cube μ (innerSL ℝ) x hf hfi hU hF hM hscore (hSU (hcS k)) (nv := nv)
      (fun p hp hpq => hnv p hp (c k) (hSU (hcS k)) hpq) hC₀ (hfS (c k) (hcS k)) hρ1 hρs hs
      (hcn ▸ hn) (hcn ▸ hnn) hC₂ hσlo (hσ (c k) (hcS k)) (by linarith [hσ (c k) (hcS k)]) hρn hC' hC'σ hexp hnK
  refine ⟨{ s := sc
            hs := hsc
            cube := fun k => {θ | θ ∈ Θfar ∧ ‖φ θ - c k‖ ≤ ρ / 2}
            hcover := fun θ hθ => by
              obtain ⟨k, hk, hθk⟩ := hcov (φ θ) (hφ θ hθ)
              exact ⟨k, hk, hθ, hθk⟩
            Sm := fun k => specCov μ x (fun ω => f (c k) ω * exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))))) +
              (nv (c k) - ρ) • 1
            Sp := fun k => specCov μ x (fun ω => f (c k) ω * exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) +
              (nv (c k) + ρ) • 1
            hSm := fun k => by simpa only [specCov_eq_covMat] using (key k).2.2.1
            hSp := fun k => by simpa only [specCov_eq_covMat] using (key k).2.2.2.1
            δ := C' * ρ * Real.log n
            hδ0 := ?_
            hbr1 := fun k _ θ hθ => ?_
            hbr2 := fun k _ θ hθ => ?_
            hbrδ := fun k _ => by simpa only [specCov_eq_covMat] using (key k).2.1 },
    rfl, hcard', c, hcS, fun _ => rfl, fun _ => rfl⟩
  · have hn0 : (1 : ℝ) ≤ n := by rw [hnn]; linarith
    have hC'0 : 0 ≤ C' := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    exact mul_nonneg (mul_nonneg hC'0 hρ.le) (Real.log_nonneg hn0)
  · rw [hSig θ hθ.1, specCov_eq_covMat, specCov_eq_covMat]
    exact ((key k).1 (φ θ) (hSU (hφ θ hθ.1)) hθ.2).1
  · rw [hSig θ hθ.1, specCov_eq_covMat, specCov_eq_covMat]
    exact ((key k).1 (φ θ) (hSU (hφ θ hθ.1)) hθ.2).2

end MLEJets.FarBlocks
