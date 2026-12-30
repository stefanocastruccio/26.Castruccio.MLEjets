import MLEJets.Bridge.P1CorVerifyPeriodicTaperDiagSharp

/-!
# `cor:verify`(b), periodic designs, part 52: the rate form with the diagonal-block constant

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478). `taperCols_info_ge_main_sep`,
`_rel_sep`, `_rate_sep` with the denominator `sharpGS²` replaced by `sharpGS·sharpG1`
(`taperCols_info_ge_sharp_diag`):
`(1−ε)²(A^{-2}(2π)^d∫χ²)²T/(sharpGS·sharpG1) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. Since
`A^{-2}(2π)^d∫χ²/sharpG1 → 1/(1+η)` and `A^{-2}(2π)^d∫χ²/sharpGS → ∫χ²/((L^dB² + η∫χ²)(1+η))`, the right
side is asymptotically `∫χ²/(B²L^d)·T`, i.e. `(∫χ²/B²)(2π)^{-d}∫tr𝔅²` after the Riemann sum: the factor
`∫χ²/sup χ² → |D|` for tapers `χ ↑ 1_D` of a general domain `D`.

* `sq_div_le_of_abs_sub_le_diag`, `rel_err_le_diag`;
* **`taperCols_info_ge_main_diag`**, **`taperCols_info_ge_rel_diag`**, **`taperCols_info_ge_rate_diag`**;
* **`taperCols_info_ge_rate_diag_trI`**: the same with `T = Σ_{m∈K}trI_h(f,g,g)(k_m)` (whitened blocks);
* `tendsto_tailES`, **`tendsto_ratio_sharpG1`** (`A^{-2}(2π)^d∫χ²/sharpG1 → 1/(1+η)`).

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

omit P in
lemma sq_div_le_of_abs_sub_le_diag {X a T Er G G1 I : ℝ} (hX : |X - a * T| ≤ Er) (hE : Er ≤ a * T)
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hG1 : 0 ≤ G1) (hI : X ^ 2 / (G * (G1 * T)) ≤ I) :
    (a * T - Er) ^ 2 / (G * (G1 * T)) ≤ I := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hI
  have h0' : 0 ≤ a * T - Er := by linarith
  have h1 : a * T - Er ≤ |X| := by
    have := (abs_sub_le_iff.mp hX).2
    linarith [le_abs_self X]
  calc (a * T - Er) ^ 2 ≤ |X| ^ 2 := pow_le_pow_left₀ h0' h1 2
    _ = X ^ 2 := sq_abs X

omit P in
lemma rel_err_le_diag {a T ε Er G G1 : ℝ} (hE : Er ≤ ε * (a * T)) (hε : ε ≤ 1) (ha : 0 ≤ a) (hT : 0 < T)
    (hG : 0 ≤ G) (hG1 : 0 ≤ G1) :
    (1 - ε) ^ 2 * a ^ 2 * T / (G * G1) ≤ (a * T - Er) ^ 2 / (G * (G1 * T)) := by
  have h0 : 0 ≤ (1 - ε) * (a * T) := mul_nonneg (by linarith) (mul_nonneg ha hT.le)
  have h1 : (1 - ε) * (a * T) ≤ a * T - Er := by linarith
  have h2 : ((1 - ε) * (a * T)) ^ 2 ≤ (a * T - Er) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (1 - ε) ^ 2 * a ^ 2 * T / (G * G1) = ((1 - ε) * (a * T)) ^ 2 / (G * (G1 * T)) := by
    rcases eq_or_ne (G * G1) 0 with hG0 | hG0
    · have : G * (G1 * T) = 0 := by rw [← mul_assoc, hG0, zero_mul]
      rw [hG0, this, div_zero, div_zero]
    · have hGT : G * (G1 * T) ≠ 0 := by rw [← mul_assoc]; exact mul_ne_zero hG0 hT.ne'
      field_simp
  rw [h3]
  exact div_le_div_of_nonneg_right h2 (by positivity)

theorem taperCols_info_ge_main_diag {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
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
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) ≤
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re →
      ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re -
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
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
  obtain ⟨C, hC0, hA⟩ := P.taperCols_num_main_sep hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := hA η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.taperCols_info_ge_sharp_diag hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨max ρ₁ ρ₂, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 hG1 hErr => ?_⟩
  have hI := hρ₂ hh hh1 hs hsa rr lam hcov hinj K ht hK (fun q m hm => (le_max_right _ _).trans (hKρ q m hm)) hc0 S hS
    hSc e hPD (GaussianLean.specCov_symm (μ := (volume : Measure E)) (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E)) (fun ω => g (WithLp.ofLp ω))) Bm hBm hT hG0 hG1
  have hX := hρ₁ hh hh1 hs rr lam hcov hinj L K S e Bm hBm ht hK
    (fun m hm q => by
      have := (le_max_left _ _).trans (hKρ q m hm)
      simpa only [PerPattern.als, WithLp.toLp_add, WithLp.toLp_ofLp] using this) hS
  have hmain : ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re =
      ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    Finset.sum_congr rfl fun m hm => by rw [hBmK m hm]
  rw [hmain] at hX
  exact sq_div_le_of_abs_sub_le_diag (by simpa only [mul_assoc] using hX) (by simpa only [mul_assoc] using hErr)
    hT.le hG0.le hG1.le hI

theorem taperCols_info_ge_rel_diag {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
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
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) *
        √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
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
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_main_diag hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 hG1 {ε} hε hrel => ?_⟩
  have ha : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hErr := (P.numErr_le_sep (r := r) (N := N) (g := g) hh hc0 hCχ ht.le hC0 hη.le L K S hS hSc Bm hBm (M' := M')).trans hrel
  have hε0 : ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    mul_le_of_le_one_left (mul_nonneg ha hT.le) hε
  exact (rel_err_le_diag hErr hε ha hT hG0.le hG1.le).trans (hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD Bm hBm hBmK
    hT hG0 hG1 (hErr.trans hε0))

/-- **`taperCols_info_ge_rel` with the rate hypothesis**: if `T = Σ_{m∈K} tr𝔅_m² ≥ τ|K|` (`τ > 0`) and
`coef·√p ≤ ε·a·√τ` with `a = A^{-2}(2π)^d Iχ` (Plancherel), then `(1−ε)²a²T/sharpG² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem taperCols_info_ge_rate_diag {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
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
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∀ {ε τ : ℝ}, ε ≤ 1 → 0 < τ → τ * K.card ≤ ∑ m ∈ K, (Bm m * Bm m).trace.re →
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) * √(p : ℝ) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) * √τ →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) ^ 2 *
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
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rel_diag hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 hG1 {ε τ} hε hτ hTτ hrel => ?_⟩
  have hPl := integral_norm_sq_angFT_cplx hχ
  rw [← hPl] at hrel ⊢
  have hcoef : 0 ≤ p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) := by
    have h1 : 0 ≤ P.qKapS h r N Cχ t := P.qKapS_nonneg hh hCχ ht.le
    have h2 : 0 ≤ ∫ ω, |g ω| := integral_nonneg fun _ => abs_nonneg _
    have h3 : 0 ≤ (1 + t) ^ (-M') :=
      Real.rpow_nonneg (by linarith [ht.le]) _
    have h4 : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 := by positivity
    have h5 : 0 ≤ (p : ℝ) / c := by positivity
    have := mul_nonneg (mul_nonneg h5 h1) h2
    have := mul_nonneg h4 (add_nonneg (mul_nonneg hC0 h3) hη.le)
    linarith
  exact hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD Bm hBm hBmK hT hG0 hG1 hε
    (rel_of_T_ge hcoef (Nat.cast_nonneg p) hτ (Nat.cast_nonneg _) hTτ hrel)


/-- **`taperCols_info_ge_rate_diag` with the lattice sum of the `Ĩ^per` integrand**: for the whitened blocks
`𝔅_m = S_m^*G'_h[g](k_m)S_m`, `Re tr𝔅_m² = trI_h(f,g,g)(k_m)` (`trace_wBlk_sq_eq_trI`), so
`(1−ε)²a²Σ_{m∈K}trI_h(k_m)/(sharpGS·sharpG1) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `a = A^{-2}(2π)^d∫χ²`. -/
theorem taperCols_info_ge_rate_diag_trI {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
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
      0 < ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m)) →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∀ {ε τ : ℝ}, ε ≤ 1 → 0 < τ → τ * K.card ≤ ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m)) →
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) * √(p : ℝ) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) * √τ →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) ^ 2 *
          (∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m))) /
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
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rate_diag hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε τ} hε hτ hTτ hrel => ?_⟩
  have hsum : ∑ m ∈ K, (P.wBlk h g L S m * P.wBlk h g L S m).trace.re =
      ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m)) :=
    Finset.sum_congr rfl fun m hm => P.trace_wBlk_sq_eq_trI h f g L S m (hS m hm)
  have hT' : 0 < ∑ m ∈ K, (P.wBlk h g L S m * P.wBlk h g L S m).trace.re := by rw [hsum]; exact hT
  have hTτ' : τ * K.card ≤ ∑ m ∈ K, (P.wBlk h g L S m * P.wBlk h g L S m).trace.re := by rw [hsum]; exact hTτ
  have H1 := hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD (P.wBlk h g L S)
    (P.wBlk_isHermitian h g L S) (fun m _ => rfl) hT' hG0 hG1 hε hτ hTτ' hrel
  rw [hsum] at H1
  exact H1

/-- `e_n = tailES(κ/h_n) → 0` (`N > r`). -/
theorem tendsto_tailES {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    {κ r N Cχ : ℝ} (hκ : 0 < κ) (hNr : r < N) :
    Filter.Tendsto (fun n => P.tailES r N Cχ (κ / h n)) Filter.atTop (nhds 0) := by
  have hlim := (tendsto_rpow_of_tendsto_zero hh0 (sub_pos.2 hNr)).const_mul
    (Cχ * κ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  rw [mul_zero] at hlim
  exact hlim.congr fun n => (P.tailES_div_eq hκ (hh n) r N Cχ).symm

/-- **The one-block ratio**: `A_n^{-2}(2π)^dIχ/sharpG1_n → (2π)^dIχ/((1+η)(2π)^dIχ) = 1/(1+η)` for
`t_n = κ/h_n`, `N > r`. -/
theorem tendsto_ratio_sharpG1 {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    {κ r N Cχ : ℝ} (hκ : 0 < κ) (hNr : r < N) (Iχ η If c : ℝ) (hpos : 0 < (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Filter.Tendsto (fun n => (h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ) /
        P.sharpG1 (h n) r N Cχ Iχ η If c (κ / h n)) Filter.atTop
      (nhds (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ)))) := by
  set C0 := (1 + η) * ((2 * Real.pi) ^ d * Iχ)
  have he := P.tendsto_tailES hh hh0 (Cχ := Cχ) hκ hNr
  have h1 : Filter.Tendsto (fun n => (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n)) Filter.atTop
      (nhds 0) := by
    have h2 := he.mul (he.const_add (2 * Cχ))
    rw [zero_mul] at h2
    exact h2.congr fun n => (P.A_sq_mul_qKapS (hh n) r N Cχ _).symm
  have hden : Filter.Tendsto (fun n => C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) *
      (If * (p / c))) Filter.atTop (nhds C0) := by
    have := (h1.mul_const (If * (p / c))).const_add C0
    simpa using this
  have hlim := (tendsto_const_nhds (x := (2 * Real.pi) ^ d * Iχ)).div hden hpos.ne'
  refine hlim.congr fun n => ?_
  have hA : 0 < h n ^ d * |P.B.det| := mul_pos (pow_pos (hh n) d) (abs_pos.2 P.B_det)
  have hA2 : (h n ^ d * |P.B.det|)⁻¹ ^ 2 ≠ 0 := by positivity
  have e : P.sharpG1 (h n) r N Cχ Iχ η If c (κ / h n) = (h n ^ d * |P.B.det|)⁻¹ ^ 2 *
      (C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * (If * (p / c))) := by
    have hX : (h n ^ d * |P.B.det|)⁻¹ ^ 2 * (h n ^ d * |P.B.det|) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    simp only [sharpG1, C0]
    linear_combination (-(P.qKapS (h n) r N Cχ (κ / h n) * If * (p / c))) * hX
  simp only [Pi.div_apply]
  rw [e, mul_div_mul_left _ _ hA2]

end MLEJets.Periodic.PerPattern
