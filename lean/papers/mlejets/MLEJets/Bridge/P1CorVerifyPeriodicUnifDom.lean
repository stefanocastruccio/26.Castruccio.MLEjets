import MLEJets.Bridge.P1CorVerifyPeriodicTaperDom
import MLEJets.Bridge.P1CorVerifyPeriodicUnifNum

/-!
# `cor:verify`(b), periodic designs: the dominated taper bound, uniform in `(φ, g)`

Paper: `supp/part1.tex`, l.474-478 and l.494-497. The lemmas of `P1CorVerifyPeriodicTaperDom` with all constants
(`C`, and `ρ, R, δ` for the numerator) chosen **before** the dominating density `φ` and the signed density `g`; only
`(C_φ, M_φ, S_g)` and the fixed covariance density `f` enter. Slow variation of `g` is required only locally, at the
aliases of the block frequencies (`|g(ζ+k_q) − g(k_q)| ≤ δφ(k_q)`, `|ζ| ≤ R`). This is what is needed to apply the
taper chain to the family `g_ϑ = r_ϑf₀`, `φ_ϑ = m̄_{ϑ−ϑ₀}f₀`, uniformly in `ϑ`.

* **`trace_blockX_main_dom_loc`**, **`taperCols_num_main_dom_loc`**,
  **`taperCols_info_ge_main_dom_loc`**, **`taperCols_info_ge_rel_dom_loc`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Per-block numerator with a dominating density, uniform in `(φ, g)`** (`trace_blockX_main_dom`). -/
theorem trace_blockX_main_dom_loc {f : (Fin d → ℝ) → ℝ} (Cφ Mφ : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : GaussianLean.Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {φ g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ → Measurable g → (∀ ω, |g ω| ≤ Sg * φ ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ∀ ζ : E, ‖ζ‖ ≤ R → |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h k q))) - g (P.als h k q)| ≤
        ε * φ (P.als h k q)) →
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
  obtain ⟨C, hC0, hA⟩ := P.trace_blockX_main_loc Cφ Mφ hSg hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, ε, hε, hρ0⟩ := hA η hη
  refine ⟨R0, ε, hε, fun {φ g} hφ hgm hgf hgi hge {h} hh hh1 k {t} ht hK hkq hsφ {n} rr lam hcov hinj S hS {w} hw Bk hB => ?_⟩
  have hρ := @hρ0 φ g hφ hgm hgf hgi hge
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

/-- **Numerator summed over the blocks, dominating density, uniform in `(φ, g)`** (`taperCols_num_main_dom`). -/
theorem taperCols_num_main_dom_loc {f : (Fin d → ℝ) → ℝ} (Cφ Mφ : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : GaussianLean.Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {φ g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ → Measurable g → (∀ ω, |g ω| ≤ Sg * φ ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (L : ℝ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ}
        (e : Fin M ≃ K × Fin p) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ m ∈ K, ∀ q, ∀ ζ : E, ‖ζ‖ ≤ R →
        |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q))) -
          g (P.als h (WithLp.ofLp (lat L m)) q)| ≤ ε * φ (P.als h (WithLp.ofLp (lat L m)) q)) →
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
    P.trace_blockX_main_dom_loc (f := f) Cφ Mφ hSg hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, ε, hε, hρ0⟩ := hA η hη
  refine ⟨R0, ε, hε, fun {φ g} hφ hgm hgf hgi hge {h} hh hh1 hsf {n} rr lam hcov hinj L K S {M} e Bm hBm {t} ht hK hKρ hSw w hw => ?_⟩
  have hρ := @hρ0 φ g hφ hgm hgf hgi hge
  rw [P.trace_blkSym_taperCols, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact hρ hh hh1 _ ht (hK m hm) (hKρ m hm) hsf rr lam hcov hinj (S m) (hSw m hm) (hw m hm) (hBm m)

/-- **`taperCols_info_ge_main_dom`, uniform in `(φ, g)`.** -/
theorem taperCols_info_ge_main_dom_loc {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (Cφ Mφ : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ R δ : ℝ, 0 < δ ∧ ∀ {φ g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ → Measurable g → (∀ ω, |g ω| ≤ Sg * φ ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      (∀ m ∈ K, ∀ q, ∀ ζ : E, ‖ζ‖ ≤ R →
        |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q))) -
          g (P.als h (WithLp.ofLp (lat L m)) q)| ≤ δ * φ (P.als h (WithLp.ofLp (lat L m)) q)) →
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
  obtain ⟨C, hC0, hA⟩ := P.taperCols_num_main_dom_loc (f := f) Cφ Mφ hSg hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, δ, hδ, hρ₀⟩ := hA η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.taperCols_info_ge_sharp_diag hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ₂, R0, δ, hδ, fun {φ g} hφ hgm hgf hgi hge {h} hh hh1 hs hsa hsφ {n} rr lam hcov hinj K {t} ht hK hKρ hloc
    {c} hc0 S hS hSc {M} e hPD w hw Bm hBm hBmK hT hG0 hG1 hErr => ?_⟩
  have hρ₁ := @hρ₀ φ g hφ hgm hgf hgi hge
  have hI := hρ₂ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS
    hSc e hPD (GaussianLean.specCov_symm (μ := (volume : Measure E)) (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E)) (fun ω => g (WithLp.ofLp ω))) Bm hBm hT hG0 hG1
  have hX := hρ₁ hh hh1 hsφ rr lam hcov hinj L K S e Bm hBm ht hK hloc hS w hw
  have hmain : ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re =
      ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    Finset.sum_congr rfl fun m hm => by rw [hBmK m hm]
  rw [hmain] at hX
  exact sq_div_le_of_abs_sub_le_diag (by simpa only [mul_assoc] using hX) (by simpa only [mul_assoc] using hErr)
    hT.le hG0.le hG1.le hI

/-- **`taperCols_info_ge_rel_dom`, uniform in `(φ, g)`**: `(1−ε)²a²T/(sharpGS·sharpG1) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem taperCols_info_ge_rel_dom_loc {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (Cφ Mφ : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ R δ : ℝ, 0 < δ ∧ ∀ {φ g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => φ (WithLp.ofLp x)) Cφ Mφ → Measurable g → (∀ ω, |g ω| ≤ Sg * φ ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      (∀ ω, Summable fun q => φ (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      (∀ m ∈ K, ∀ q, ∀ ζ : E, ‖ζ‖ ≤ R →
        |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q))) -
          g (P.als h (WithLp.ofLp (lat L m)) q)| ≤ δ * φ (P.als h (WithLp.ofLp (lat L m)) q)) →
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
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_main_dom_loc hf hii hfm hfi hfe Cφ Mφ hSg hχ hne a hL hsupp
    hB hr hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, R0, δ, hδ, hρ0⟩ := H η hη
  refine ⟨ρ, R0, δ, hδ, fun {φ g} hφ hgm hgf hgi hge {h} hh hh1 hs hsa hsφ {n} rr lam hcov hinj K {t} ht hK hKρ hloc
    {c} hc0 S hS hSc {M} e hPD w hw Bm hBm hBmK hT hG0 hG1 {ε} hε hrel => ?_⟩
  have hρ := @hρ0 φ g hφ hgm hgf hgi hge
  have ha : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hErr := (P.numErr_le_dom (r := r) (N := N) (g := g) hh hc0 hCχ ht.le hC0 hη.le L K S hS hSc Bm hBm w
    (M' := M')).trans hrel
  have hε0 : ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    mul_le_of_le_one_left (mul_nonneg ha hT.le) hε
  exact (rel_err_le_diag hErr hε ha hT hG0.le hG1.le).trans (hρ hh hh1 hs hsa hsφ rr lam hcov hinj K ht hK hKρ hloc hc0 S
    hS hSc e hPD w hw Bm hBm hBmK hT hG0 hG1 (hErr.trans hε0))

end MLEJets.Periodic.PerPattern
