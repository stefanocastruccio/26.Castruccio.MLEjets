import MLEJets.Bridge.P1CorVerifyPeriodicNumEnv

/-!
# `cor:verify`(b), periodic designs, part 66: the taper bound with a separate dominating density for the score

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478). The numerator chain
`trace_blockX_main_sep` → `taperCols_num_main_sep` uses `f` only as the dominating density of `g`; the denominator
(`taperCols_info_ge_sharp_diag`) uses only the covariance density `f`. Here the two roles are split: `g` is dominated by
`φ` (`DensityRatio φ`, `|g| ≤ S_gφ`, `g` slowly varying relative to `φ`), and the blocks carry weights `w_m` with
`G'_h[φ](k_m) ≤ w_mG'_h[f](k_m)`. The per-block numerator error becomes `A^{-2}(C(1+t)^{-M'}+η)w_mΣ_i|λ_i|`, and the
relative-error condition `(κ√(p|K|) + A^{-2}(C(1+t)^{-M'}+η)√(pΣ_mw_m²))√T ≤ εaT` replaces `… √(p|K|T) ≤ εaT`. With
`φ = m_af₀`, `w_m = m_a(k_m)` (`quad_Gp_envD_le`) this is the envelope-relative taper bound: `Σ_mw_m²ν ≲ ∫m_a²`
(`sum_wN_sq_cells_le`) is comparable to `T·ν ≈ ∫trI`, so a fixed `η` suffices also when `γ_a > 0`.

* **`trace_blockX_main_dom`**, **`taperCols_num_main_dom`**: the numerator with the dominating density `φ`;
* `sum_w_abs_eig_le`, **`numErr_le_dom`**: the total numerator error;
* **`taperCols_info_ge_main_dom`**, **`taperCols_info_ge_rel_dom`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The per-block numerator with a dominating density `φ` for `g`**: as `trace_blockX_main_whiten_sep`, with `S`
whitening the covariance block `G'_h[f](k)` and `G'_h[φ](k) ≤ wG'_h[f](k)`: the error term is
`A^{-2}(C(1+t)^{-M'}+η)wΣ_i|λ_i|`. -/
theorem trace_blockX_main_dom {f φ g : (Fin d → ℝ) → ℝ} {Cφ Mφ : ℝ}
    (hφ : DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * φ ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * φ (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : GaussianLean.Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ), Sᴴ * P.Gp h f k * S = 1 →
      ∀ {w : ℝ}, (∀ y : Fin p → ℂ, (star y ⬝ᵥ (P.Gp h φ k *ᵥ y)).re ≤ w * (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re) →
      ∀ {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) * w *
          ∑ i, |hB.eigenvalues i| := by
  obtain ⟨C, hC0, hA⟩ := P.trace_blockX_main_sep hφ hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 k {t} ht hK hkq hsφ {n} rr lam hcov hinj S hS {w} hw Bk hB => ?_⟩
  refine (hρ hh hh1 k ht hK hkq hsφ rr lam hcov hinj S hB).trans (add_le_add le_rfl ?_)
  set A2 := (h ^ d * |P.B.det|)⁻¹ ^ 2
  have hA2 : 0 ≤ A2 := by positivity
  have hct : 0 ≤ C * (1 + t) ^ (-M') + η := by
    have : 0 ≤ (1 + t) ^ (-M') := Real.rpow_nonneg (by linarith) _
    positivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hw (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)
  rw [re_whiten_eigvec hS hB i, mul_one] at h1
  calc |hB.eigenvalues i| * (A2 * ((C * (1 + t) ^ (-M') + η) *
        (star (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) ⬝ᵥ
          (P.Gp h φ k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))).re)) ≤
      |hB.eigenvalues i| * (A2 * ((C * (1 + t) ^ (-M') + η) * w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hct) hA2)
          (abs_nonneg _)
    _ = _ := by ring

/-- **The numerator summed over the blocks, with a dominating density** (`taperCols_num_main_sep` with `φ`, `w_m`). -/
theorem taperCols_num_main_dom {f φ g : (Fin d → ℝ) → ℝ} {Cφ Mφ : ℝ}
    (hφ : DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * φ ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * φ (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : GaussianLean.Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (L : ℝ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ}
        (e : Fin M ≃ K × Fin p) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ m ∈ K, ∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      ∀ w : (Fin d → ℤ) → ℝ, (∀ m ∈ K, ∀ y : Fin p → ℂ,
        (star y ⬝ᵥ (P.Gp h φ (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
          w m * (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      |(blkSym K e Bm * ((P.taperCols h χ L rr lam K S e)ᴴ *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => g (WithLp.ofLp ω))).map (fun x : ℝ => (x : ℂ)) * P.taperCols h χ L rr lam K S e)).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) *
            ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re| ≤
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix _ _ ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) * w m *
            ∑ i, |(hBm m).eigenvalues i|) := by
  obtain ⟨C, hC0, hA⟩ :=
    P.trace_blockX_main_dom (f := f) hφ hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 hsf {n} rr lam hcov hinj L K S {M} e Bm hBm {t} ht hK hKρ hSw w hw => ?_⟩
  rw [P.trace_blkSym_taperCols, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact hρ hh hh1 _ ht (hK m hm) (hKρ m hm) hsf rr lam hcov hinj (S m) (hSw m hm) (hw m hm) (hBm m)

omit P in
/-- Weighted Cauchy–Schwarz over the blocks: `Σ_mw_mΣ_i|λ_{m,i}| ≤ √(pΣ_mw_m²·Σ_mRe tr𝔅_m²)`. -/
lemma sum_w_abs_eig_le (K : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ) {Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ}
    (hBm : ∀ m, (Bm m).IsHermitian) :
    ∑ m ∈ K, w m * ∑ i, |(hBm m).eigenvalues i| ≤
      √(p * (∑ m ∈ K, w m ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq K w (fun m => ∑ i, |(hBm m).eigenvalues i|)
  calc _ ≤ _ := h1
    _ ≤ (∑ m ∈ K, w m ^ 2) * ∑ m ∈ K, (p : ℝ) * (Bm m * Bm m).trace.re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => sum_abs_eig_sq_le (hBm m))
          (Finset.sum_nonneg fun m _ => sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **The total numerator error with block weights**: with `G'_h[f](k_m) ⪰ c`, `S_m` whitening, `w_m ≥ 0`,
`Err ≤ (p/c)qKapS∫|g|·√(p|K|T) + A^{-2}(C(1+t)^{-M'}+η)·√(pΣ_mw_m²·T)`, `T = Σ_mRe tr𝔅_m²`. -/
theorem numErr_le_dom {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {f g : (Fin d → ℝ) → ℝ} {r N Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    {t C M' η : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hη : 0 ≤ η) (L : ℝ) (K : Finset (Fin d → ℤ))
    (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1)
    (hA : ∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian) (w : (Fin d → ℤ) → ℝ) :
    ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) * w m *
            ∑ i, |(hBm m).eigenvalues i|) ≤
      p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) * √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) +
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
          √(p * (∑ m ∈ K, w m ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) := by
  have hg0 : 0 ≤ ∫ ω, |g ω| := integral_nonneg fun _ => abs_nonneg _
  have hb : 0 ≤ 1 + t := by linarith
  set κ := p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|)
  set X := (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)
  have hκ : 0 ≤ κ := by
    have := P.qKapS_nonneg (r := r) (N := N) hh hCχ ht
    positivity
  have hX : 0 ≤ X := by
    have := Real.rpow_nonneg hb (-M')
    positivity
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have h1 : ∑ m ∈ K, ∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) ≤ ∑ m ∈ K, ∑ i, |(hBm m).eigenvalues i| * κ :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (P.qErrS_eigvec_le (r := r) (N := N) hh hc hCχ ht _ (hS m hm) (hA m hm) (hBm m) i)
          hg0) (abs_nonneg _)
    refine h1.trans ?_
    simp only [← Finset.sum_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sum_sum_abs_eig_le K hBm) hκ
  · have e : ∑ m ∈ K, X * w m * ∑ i, |(hBm m).eigenvalues i| = X * ∑ m ∈ K, w m * ∑ i, |(hBm m).eigenvalues i| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (sum_w_abs_eig_le K w hBm) hX

/-- **`taperCols_info_ge_main_diag` with a dominating density `φ` for `g` and block weights `w_m`.** -/
theorem taperCols_info_ge_main_dom {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {φ : (Fin d → ℝ) → ℝ} {Cφ Mφ : ℝ} (hφ : DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * φ ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * φ (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef →
      ∀ w : (Fin d → ℤ) → ℝ, (∀ m ∈ K, ∀ y : Fin p → ℂ,
        (star y ⬝ᵥ (P.Gp h φ (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
          w m * (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) * w m *
            ∑ i, |(hBm m).eigenvalues i|) ≤
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re →
      ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re -
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) * w m *
            ∑ i, |(hBm m).eigenvalues i|)) ^ 2 /
        (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
          (P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t * ∑ m ∈ K, (Bm m * Bm m).trace.re)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, hA⟩ := P.taperCols_num_main_dom (f := f) hφ hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := hA η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.taperCols_info_ge_sharp_diag hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨max ρ₁ ρ₂, fun {h} hh hh1 hs hsa hsφ {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD w hw
    Bm hBm hBmK hT hG0 hG1 hErr => ?_⟩
  have hI := hρ₂ hh hh1 hs hsa rr lam hcov hinj K ht hK (fun q m hm => (le_max_right _ _).trans (hKρ q m hm)) hc0 S hS
    hSc e hPD (GaussianLean.specCov_symm (μ := (volume : Measure E)) (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E)) (fun ω => g (WithLp.ofLp ω))) Bm hBm hT hG0 hG1
  have hX := hρ₁ hh hh1 hsφ rr lam hcov hinj L K S e Bm hBm ht hK
    (fun m hm q => by
      have := (le_max_left _ _).trans (hKρ q m hm)
      simpa only [PerPattern.als, WithLp.toLp_add, WithLp.toLp_ofLp] using this) hS w hw
  have hmain : ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re =
      ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    Finset.sum_congr rfl fun m hm => by rw [hBmK m hm]
  rw [hmain] at hX
  exact sq_div_le_of_abs_sub_le_diag (by simpa only [mul_assoc] using hX) (by simpa only [mul_assoc] using hErr)
    hT.le hG0.le hG1.le hI

/-- **`taperCols_info_ge_rel_diag` with a dominating density**: the relative-error condition with block weights
`w_m` gives `(1−ε)²a²T/(sharpGS·sharpG1) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem taperCols_info_ge_rel_dom {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {φ : (Fin d → ℝ) → ℝ} {Cφ Mφ : ℝ} (hφ : DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * φ ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * φ (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef →
      ∀ w : (Fin d → ℤ) → ℝ, (∀ m ∈ K, ∀ y : Fin p → ℂ,
        (star y ⬝ᵥ (P.Gp h φ (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
          w m * (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) * √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, w m ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
          P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_main_dom hf hii hfm hfi hfe hφ hgm hSg hgf hslow hgi hge hχ hne a hL hsupp
    hB hr hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa hsφ {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD w hw
    Bm hBm hBmK hT hG0 hG1 {ε} hε hrel => ?_⟩
  have ha : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hErr := (P.numErr_le_dom (r := r) (N := N) (g := g) hh hc0 hCχ ht.le hC0 hη.le L K S hS hSc Bm hBm w
    (M' := M')).trans hrel
  have hε0 : ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    mul_le_of_le_one_left (mul_nonneg ha hT.le) hε
  exact (rel_err_le_diag hErr hε ha hT hG0.le hG1.le).trans (hρ hh hh1 hs hsa hsφ rr lam hcov hinj K ht hK hKρ hc0 S
    hS hSc e hPD w hw Bm hBm hBmK hT hG0 hG1 (hErr.trans hε0))

end MLEJets.Periodic.PerPattern
