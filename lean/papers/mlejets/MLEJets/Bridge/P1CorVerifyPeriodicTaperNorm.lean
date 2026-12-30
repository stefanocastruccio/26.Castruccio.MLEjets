import MLEJets.Bridge.P1CorVerifyPeriodicTaperNum

/-!
# `cor:verify`(b), periodic designs, part 27: normalising the taper blocks by `G'_h(k)^{-1/2}`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.472): "orthonormalising `{u_{k,r}}_r` with
`G'_h(k)^{-1/2}`". Instead of the square root we use any whitening matrix `S` with `S^*G'_h(k)S = 1` (e.g.
`S = UΛ^{-1/2}` from the spectral theorem), and the coefficient vectors `y = D(k)Sz`: then `y' = D(k)^*y = Sz` and
`Q_k(y') = |z|²`, so the diagonal bound of `taperQuad_fam` becomes `≈ A^{-2}∫|𝓕χ|²·|z|²` and the off-diagonal bound of
`taperBlock_fam` becomes `C(1+|k-l|)^{-a}|z||w| + err`, the input of `schur_lattice_two`.

General:
* **`exists_whiten`**: a positive definite complex matrix `A` has `S` with `S^*AS = 1` (spectral theorem).

Pattern-level (`MLEJets.Periodic.PerPattern`):
* `Dph_conj_mul`: `D(ω)^*D(ω) = 1`;
* **`quad_whiten`**: if `S^*G'_h(k)S = 1` then `Re((D(k)^*D(k)Sz)^*G'_h(k)(D(k)^*D(k)Sz)) = |z|²`;
* **`exists_whiten_Gp`**: such an `S` exists for `G'_h[f](k)`, `f > 0` on the aliases, `Distinct` pattern;
* `taperVec_neg`, `taperVecY_neg`: for real `χ`, the tapers at `-k` are the conjugates (the `U^⊤ΣU` part).

Paper-specific (`P1ScoreFamily`):
* **`taperBlock_fam_whiten`**, **`taperQuad_fam_whiten`**: the block bounds with `Q_k = |z|²`;
* **`taperGram_schur_whiten`**: the Schur bound of the whitened Gram form over `k ∈ (2π/L)ℤ^d` (crude constant).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Matrix
open scoped ComplexOrder

/-- **Whitening** (spectral theorem): a positive definite complex matrix `A` has `S` with `S^*AS = 1`. -/
theorem exists_whiten {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ S : Matrix n n ℂ, Sᴴ * A * S = 1 := by
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  have hdiag : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    have := hA.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  set μ : n → ℂ := fun i => ((hA.1.eigenvalues i) ^ (-(1 / 2 : ℝ)) : ℝ)
  refine ⟨U * diagonal μ, ?_⟩
  have hμ : (diagonal μ)ᴴ = diagonal μ := by
    rw [diagonal_conjTranspose]; congr 1
  calc (U * diagonal μ)ᴴ * A * (U * diagonal μ)
      = diagonal μ * (Uᴴ * A * U) * diagonal μ := by
        rw [conjTranspose_mul, hμ]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hdiag, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i
        have hp := hA.eigenvalues_pos i
        have hr : (hA.1.eigenvalues i) ^ (-(1 / 2 : ℝ)) * hA.1.eigenvalues i *
            (hA.1.eigenvalues i) ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [mul_comm _ (hA.1.eigenvalues i ^ _), ← mul_assoc, ← Real.rpow_add hp]
          norm_num
          rw [Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']
        simp only [μ, Function.comp_apply]
        have : ((RCLike.ofReal (hA.1.eigenvalues i) : ℂ)) = ((hA.1.eigenvalues i : ℝ) : ℂ) := rfl
        rw [this, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hr, Complex.ofReal_one]

namespace PerPattern

variable {d p : ℕ} (P : PerPattern d p)

lemma Dph_conj_mul (h : ℝ) (ω : Fin d → ℝ) : (P.Dph h ω)ᴴ * P.Dph h ω = 1 :=
  mul_eq_one_comm.1 (P.Dph_mul_conj h ω)

/-- **Normalised coefficient vectors**: if `S^*G'_h(k)S = 1` and `y = D(k)Sz`, then `Q_k(D(k)^*y) = |z|²`. -/
theorem quad_whiten {h : ℝ} {f : (Fin d → ℝ) → ℝ} {k : Fin d → ℝ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : Sᴴ * P.Gp h f k * S = 1) (z : Fin p → ℂ) :
    (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ z))) ⬝ᵥ
      (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ z))))).re = (star z ⬝ᵥ z).re := by
  rw [mulVec_mulVec, P.Dph_conj_mul, one_mulVec, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec, mulVec_mulVec, hS, one_mulVec]

/-- A whitening matrix of `G'_h[f](k)` exists for a `Distinct` pattern and `f > 0` summable on the aliases. -/
theorem exists_whiten_Gp (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {k : Fin d → ℝ}
    (hs : Summable fun q => f (P.als h k q)) (hpos : ∀ q, 0 < f (P.als h k q)) :
    ∃ S : Matrix (Fin p) (Fin p) ℂ, Sᴴ * P.Gp h f k * S = 1 :=
  exists_whiten (P.Gp_posDef hD hh hs hpos)

/-- **Tapers at `-k` are the conjugate tapers** (for real-valued `χ`): `u_{-k,r} = \bar u_{k,r}`. So the `U^⊤ΣU` part
of `rowsum_realGram_le` is the Gram form of the tapers at the frequencies `-k`. -/
lemma taperVec_neg {h : ℝ} {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ∀ x, (starRingEnd ℂ) (χ x) = χ x)
    (r₀ : Fin p) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (j : Fin n) :
    P.taperVec h χ r₀ (-k) rr lam j = (starRingEnd ℂ) (P.taperVec h χ r₀ k rr lam j) := by
  unfold taperVec
  split_ifs
  · rw [map_mul, hχ, ← Complex.exp_conj, neg_dotProduct]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  · simp

/-- `v_{\bar y}(-k) = \overline{v_y(k)}` for real-valued `χ`. -/
lemma taperVecY_neg {h : ℝ} {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ∀ x, (starRingEnd ℂ) (χ x) = χ x)
    (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (y : Fin p → ℂ) (j : Fin n) :
    P.taperVecY h χ (-k) rr lam (fun r => (starRingEnd ℂ) (y r)) j =
      (starRingEnd ℂ) (P.taperVecY h χ k rr lam y j) := by
  unfold taperVecY
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [P.taperVec_neg hχ, map_mul]

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Matrix Set GaussianLean MLEJets.Periodic GaussianLean.Taper GaussianLean.Poisson
open scoped ComplexOrder

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The normalised off-diagonal blocks** (l.472-474): with whitening matrices `S_k^*G'_h(k)S_k = 1` and
coefficient vectors `y = D(k)S_kz`, `w = D(l)S_lz'`, the block bound of `taperBlock_fam` reads
`|Re(v_y^{k*}Σ[f₀]v_w^l)| ≤ A^{-2}(C₀/c₀)C_χ²2^{a+1}I_a(1+|k-l|)^{-a}·√(|z|²|z'|²) + err`. -/
theorem taperBlock_fam_whiten (Pat : PerPattern d p) (hD : Pat.Distinct)
    {χ : E → ℂ} (hc : Continuous χ) {Nd r Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ Nd) (hN : (d : ℝ) < Nd)
    (hg : Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd)) (ha : (d : ℝ) < Nd - P.s / 2)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k l : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h)
    (hl : ‖(WithLp.toLp 2 l : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h)
    {Sk Sl : Matrix (Fin p) (Fin p) ℂ} (hSk : Skᴴ * Pat.Gp h P.f0R k * Sk = 1)
    (hSl : Slᴴ * Pat.Gp h P.f0R l * Sl = 1) (z z' : Fin p → ℂ) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam (Pat.Dph h k *ᵥ (Sk *ᵥ z)) j) *
        Pat.taperVecY h χ l rr lam (Pat.Dph h l *ᵥ (Sl *ᵥ z')) j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re| ≤
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (P.C0 / P.c0) * Cχ ^ 2 *
        (2 ^ (Nd - P.s / 2 + 1) * (∫ ξ : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(Nd - P.s / 2))) *
          (1 + ‖(WithLp.toLp 2 (k - l) : E)‖) ^ (-(Nd - P.s / 2))) *
        √((star z ⬝ᵥ z).re * (star z' ⬝ᵥ z').re) +
      (PerPattern.nrm1 (Pat.Dph h k *ᵥ (Sk *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 (Pat.Dph h l *ᵥ (Sl *ᵥ z')) * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) +
          PerPattern.nrm1 (Pat.Dph h l *ᵥ (Sl *ᵥ z')) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 (Pat.Dph h k *ᵥ (Sk *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) *
          (PerPattern.nrm1 (Pat.Dph h l *ᵥ (Sl *ᵥ z')) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) * ∫ ω, |P.f0R ω| := by
  have H := P.taperBlock_fam Pat hD hc hr hrN hN hg hFc hCχ hF ha hh hh1 rr lam hcov hinj hk hl
    (Pat.Dph h k *ᵥ (Sk *ᵥ z)) (Pat.Dph h l *ᵥ (Sl *ᵥ z'))
  rwa [Pat.quad_whiten hSk, Pat.quad_whiten hSl] at H

/-- **The normalised diagonal blocks** (l.472, "`⟨ũ_{k,j}, ũ_{k,j'}⟩ → δ_{jj'}`" up to the factor `A^{-2}∫|𝓕χ|²`):
`taperQuad_fam` with `y = D(k)Sz`, `S^*G'_h(k)S = 1`, so that `Q_k = |z|²`. -/
theorem taperQuad_fam_whiten (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    {χ : E → ℂ} (hc : Continuous χ) {Nd r Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ Nd) (hN : (d : ℝ) < Nd)
    (hg : Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd)) (hs2 : (d : ℝ) < 2 * Nd - P.s)
    (R η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, ∀ h, 0 < h → h ≤ 1 → R ≤ π / (2 * √(frob Pat.Bᵀ)) / h →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ k : Fin d → ℝ, k ∈ Pat.cell h → ρ + R ≤ ‖(WithLp.toLp 2 k : E)‖ →
      ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h → ∀ S : Matrix (Fin p) (Fin p) ℂ, Sᴴ * Pat.Gp h P.f0R k * S = 1 → ∀ z : Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam (Pat.Dph h k *ᵥ (S *ᵥ z)) j) * Pat.taperVecY h χ k rr lam (Pat.Dph h k *ᵥ (S *ᵥ z)) j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * ((star z ⬝ᵥ z).re *
        ((1 + η) * (∫ ξ, ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2) + P.C0 / P.c0 *
          ∫ ξ, {ξ : Fin d → ℝ | R < ‖(WithLp.toLp 2 ξ : E)‖}.indicator
            (fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ P.s) ξ)) +
      (PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) + PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) * (PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |P.f0R ω| ∧
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * ((star z ⬝ᵥ z).re *
        ∫ ξ, {ξ : Fin d → ℝ | ‖(WithLp.toLp 2 ξ : E)‖ ≤ R}.indicator
          (fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2) ξ) -
      (1 + η) * ((PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) + PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) * (PerPattern.nrm1 (Pat.Dph h k *ᵥ (S *ᵥ z)) * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |P.f0R ω|) ≤ (1 + η) *
      (∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam (Pat.Dph h k *ᵥ (S *ᵥ z)) j) * Pat.taperVecY h χ k rr lam (Pat.Dph h k *ᵥ (S *ᵥ z)) j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re := by
  obtain ⟨ρ, hρ⟩ := P.taperQuad_fam Pat hslow hc hr hrN hN hg hFc hCχ hF hs2 R η hη
  refine ⟨ρ, fun h hh hh1 hR n rr lam hcov hinj k hk hkρ hkc S hS z => ?_⟩
  have H := hρ h hh hh1 hR rr lam hcov hinj k hk hkρ hkc (Pat.Dph h k *ᵥ (S *ᵥ z))
  rwa [Pat.quad_whiten hS] at H

/-- **Schur test for the whitened taper Gram form over the frequency lattice** (l.472-476, `gd-lem:taperc`(3) in the
crude form): for lattice frequencies `k_m = (2π/L)m`, `m ∈ K`, with `|k_m| ≤ c₀/h`, whitening matrices `S_m`
(`S_m^*G'_h(k_m)S_m = 1`) and coefficients `z_m`, with `y_m = D(k_m)S_mz_m`,
`|Σ_{m,l∈K}Re(v_{y_m}^{k_m*}Σ[f₀]v_{y_l}^{k_l})| ≤ C_blk·T_a·Σ|z_m|² + ε_h|K|Σ‖y_m‖₁²`,
`C_blk = A^{-2}(C₀/c₀)C_χ²2^{a+1}I_a`, `T_a = Σ_{m∈ℤ^d}(1+|(2π/L)m|)^{-a}`, `ε_h = (e(M+e) + Me)∫|f₀|` with
`e = O(h^{N-r})` the alias error and `M = A^{-1}C_χ`. -/
theorem taperGram_schur_whiten (Pat : PerPattern d p) (hD : Pat.Distinct)
    {χ : E → ℂ} (hc : Continuous χ) {Nd r Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ Nd) (hN : (d : ℝ) < Nd)
    (hg : Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd)) (ha : (d : ℝ) < Nd - P.s / 2)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {L : ℝ} (hL : 0 < L)
    (K : Finset (Fin d → ℤ))
    (hK : ∀ m ∈ K, ‖latticePt d (2 * π / L) m‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h)
    (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (hS : ∀ m ∈ K, (S m)ᴴ * Pat.Gp h P.f0R (WithLp.ofLp (latticePt d (2 * π / L) m)) * S m = 1)
    (z : (Fin d → ℤ) → Fin p → ℂ) :
    |∑ m ∈ K, ∑ l ∈ K, (∑ j, ∑ j',
        (starRingEnd ℂ) (Pat.taperVecY h χ (WithLp.ofLp (latticePt d (2 * π / L) m)) rr lam
          (Pat.Dph h (WithLp.ofLp (latticePt d (2 * π / L) m)) *ᵥ (S m *ᵥ z m)) j) *
        Pat.taperVecY h χ (WithLp.ofLp (latticePt d (2 * π / L) l)) rr lam
          (Pat.Dph h (WithLp.ofLp (latticePt d (2 * π / L) l)) *ᵥ (S l *ᵥ z l)) j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re| ≤
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (P.C0 / P.c0) * Cχ ^ 2 *
          (2 ^ (Nd - P.s / 2 + 1) * (∫ ξ : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(Nd - P.s / 2)))) *
        (∑' m : Fin d → ℤ, (1 + ‖latticePt d (2 * π / L) m‖) ^ (-(Nd - P.s / 2))) *
        ∑ m ∈ K, √((star (z m) ⬝ᵥ z m).re) ^ 2 +
      ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) *
          ((h ^ d * |Pat.B.det|)⁻¹ * Cχ + (h ^ d * |Pat.B.det|)⁻¹ *
            (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
              (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
        (h ^ d * |Pat.B.det|)⁻¹ * Cχ * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) * (∫ ω, |P.f0R ω|) * K.card *
        ∑ m ∈ K, PerPattern.nrm1 (Pat.Dph h (WithLp.ofLp (latticePt d (2 * π / L) m)) *ᵥ (S m *ᵥ z m)) ^ 2 := by
  set e := (h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
    (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set M := (h ^ d * |Pat.B.det|)⁻¹ * Cχ
  have hN0 : 0 ≤ Nd := (Nat.cast_nonneg d).trans hN.le
  have hA : 0 < h ^ d * |Pat.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 Pat.B_det)
  have hM : 0 ≤ M := by positivity
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
    positivity
  have hI : 0 ≤ ∫ ξ : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(Nd - P.s / 2)) :=
    MeasureTheory.integral_nonneg fun ξ => by positivity
  have hC0 : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_nonneg P.c0_pos.le
  set α : (Fin d → ℤ) → ℝ := fun m => √((star (z m) ⬝ᵥ z m).re)
  set β : (Fin d → ℤ) → ℝ := fun m =>
    PerPattern.nrm1 (Pat.Dph h (WithLp.ofLp (latticePt d (2 * π / L) m)) *ᵥ (S m *ᵥ z m))
  have hre : ∀ m, 0 ≤ (star (z m) ⬝ᵥ z m).re := fun m =>
    (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (z m))).1
  refine (schur_lattice_two (a := 2 * π / L) (s := Nd - P.s / 2)
    (C := (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (P.C0 / P.c0) * Cχ ^ 2 *
      (2 ^ (Nd - P.s / 2 + 1) * (∫ ξ : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(Nd - P.s / 2)))))
    (ε := (e * (M + e) + M * e) * ∫ ω, |P.f0R ω|) (by positivity) ha (by positivity)
    (by have := MeasureTheory.integral_nonneg (μ := MeasureTheory.volume) (fun ω => abs_nonneg (P.f0R ω)); positivity) K α β _ ?_).trans_eq (by ring)
  intro m hm l hl
  have H := P.taperBlock_fam_whiten Pat hD hc hr hrN hN hg hFc hCχ hF ha hh hh1 rr lam hcov hinj
    (by rw [WithLp.toLp_ofLp]; exact hK m hm)
    (by rw [WithLp.toLp_ofLp]; exact hK l hl) (hS m hm) (hS l hl) (z m) (z l)
  rw [WithLp.toLp_sub, WithLp.toLp_ofLp, WithLp.toLp_ofLp, Real.sqrt_mul (hre m)] at H
  refine H.trans (le_of_eq ?_)
  simp only [α, β, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (PerPattern.nrm1_nonneg _)]
  ring

end MLEJets.Bridge.P1ScoreFamily
