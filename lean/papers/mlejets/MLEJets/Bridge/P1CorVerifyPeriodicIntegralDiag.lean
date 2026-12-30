import MLEJets.Bridge.P1CorVerifyPeriodicScoreInputs

/-!
# `cor:verify`(b), periodic designs, part 56: the taper lower bound in integral form

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478): the fixed-`h` information lower
bound with the lattice sum replaced by the cell integral of the `Ĩ^per` integrand (`integral_trI_cells_le`).

* **`taperCols_info_ge_integral_diag`**;
* **`tendsto_const_integral_diag`**: `a²/(sharpGS·sharpG1) → (2π)^dIχ/(C_η(1+η))` (`t = κ/h`).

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

/-- **The taper lower bound in integral form** (fixed `h`, general domain, shrunken cell): combining
`taperCols_info_ge_rate_diag_trI` with `integral_trI_cells_le` on cells `Q_m ∋ ω` around `k_m` where the
slow-variation bounds hold, `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≥ (1−ε)²a²/(sharpGS·sharpG1)·((ν(1+η')²)⁻¹∫_{⋃Q_m}trI_h −
(1+δ⁻¹)ε'²p|K|)/(1+δ)`. -/
theorem taperCols_info_ge_integral_diag {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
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
      ∀ (Q : (Fin d → ℤ) → Set (Fin d → ℝ)), (∀ m ∈ K, MeasurableSet (Q m)) → Set.PairwiseDisjoint (↑K) Q →
      ∀ {ν : ℝ}, 0 < ν → (∀ m ∈ K, volume.real (Q m) = ν) → (∀ m ∈ K, volume (Q m) < ⊤) →
      (∀ m ∈ K, IntegrableOn (P.trI h f g g) (Q m)) → ∀ {η' ε' δ : ℝ}, 0 ≤ η' → 0 ≤ ε' → 0 < δ →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ, (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        (1 + η') * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re) →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' * (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) ^ 2 /
          (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
            P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t) *
        (((∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω) / (ν * (1 + η') ^ 2) -
          (1 + δ⁻¹) * (ε' ^ 2 * p) * K.card) / (1 + δ)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rate_diag_trI hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε τ} hε hτ hTτ hrel Q hQm hQd {ν} hν0 hν hQf hQi {η' ε' δ} hη' hε' hδ hGs hMs => ?_⟩
  have H1 := hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD hT hG0 hG1 hε hτ hTτ hrel
  have H2 := P.integral_trI_cells_le h f g K Q hQm hQd hν hQf hQi (fun m => WithLp.ofLp (lat L m)) S hS hη' hε' hδ
    hGs hMs
  set T := ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m))
  set I := ∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω
  set a := (h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)
  set GG := P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
    P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t
  have hGG : 0 < GG := mul_pos hG0 hG1
  have hsum : ∑ m ∈ K, (1 + η') ^ 2 * ((1 + δ) * P.trI h f g g (WithLp.ofLp (lat L m)) + (1 + δ⁻¹) * (ε' ^ 2 * p)) =
      (1 + η') ^ 2 * ((1 + δ) * T + (1 + δ⁻¹) * (ε' ^ 2 * p) * K.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum] at H2
  have h1η : 0 < (1 + η') ^ 2 := by positivity
  have hT' : (I / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * (ε' ^ 2 * p) * K.card) / (1 + δ) ≤ T := by
    rw [div_le_iff₀ (by linarith), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [H2]
  have hc : 0 ≤ (1 - ε) ^ 2 * a ^ 2 / GG := by positivity
  calc (1 - ε) ^ 2 * a ^ 2 / GG * ((I / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * (ε' ^ 2 * p) * K.card) / (1 + δ))
      ≤ (1 - ε) ^ 2 * a ^ 2 / GG * T := mul_le_mul_of_nonneg_left hT' hc
    _ = (1 - ε) ^ 2 * a ^ 2 * T / GG := by ring
    _ ≤ _ := H1

/-- **The constant of the integral-form bound**: along `h_n → 0` with `t_n = κ/h_n` (`κ > 0`), `|K_n|h_n^d ≤ C_K`,
`N − r > d`, `a_n²/(sharpGS_n·sharpG1_n) → (2π)^dIχ/(C_η(1+η))`, `C_η = (L^dB²/Iχ+η)(1+η)(2π)^dIχ`,
`a_n = A_n^{-2}(2π)^dIχ`. -/
theorem tendsto_const_integral_diag {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    {κ r N Cχ : ℝ} (hκ : 0 < κ) (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) (L Bχ Iχ η If c : ℝ)
    (hpos : 0 < (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ))
    (hpos1 : 0 < (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Filter.Tendsto (fun n => ((h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ)) ^ 2 /
        (P.sharpGS (h n) r N Cχ L Bχ Iχ η If (Kc n) c (κ / h n) *
          P.sharpG1 (h n) r N Cχ Iχ η If c (κ / h n))) Filter.atTop
      (nhds (((2 * Real.pi) ^ d * Iχ) / ((L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) *
        (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ))))) := by
  have hNr' : r < N := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have H := (P.tendsto_ratio_sharpGS hh hh0 hκ hCχ hNr hK L Bχ Iχ η If c hpos).mul
    (P.tendsto_ratio_sharpG1 hh hh0 (Cχ := Cχ) hκ hNr' Iχ η If c hpos1)
  refine H.congr fun n => ?_
  rw [div_mul_div_comm, ← sq]

end MLEJets.Periodic.PerPattern
