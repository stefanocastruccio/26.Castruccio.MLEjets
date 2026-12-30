import MLEJets.Bridge.P1CorVerifyPeriodicAssembleSep

/-!
# `cor:verify`(b), periodic designs, part 47: the rate form of the taper lower bound on the shrunken cell

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-478).

* **`taperCols_info_ge_rate_sep`**: `taperCols_info_ge_rate` for blocks `k_m` with `KIn h t k_m` (the shrunken
  Voronoi cell, `KIn_of_smul_cell`) instead of the ball `|k_m| ≤ c₀/h`, with `qKapS`, `sharpGS` (constant `t`);
* `tailES`, **`A_sq_mul_qKapS`** (`A²qKapS = e(2C_χ + e)`), `tailES_div_eq` (`t = κ/h`: `e = O(h^{N−r})`);
* **`tendsto_A_sq_qKapS_card`**, **`tendsto_ratio_sharpGS`**: along `h_n → 0` with `t_n = κ/h_n` (`κ > 0`),
  `|K_n|h_n^d` bounded and `N − r > d`: `A_n²qKapS_n|K_n| → 0` and
  `A_n^{-2}(2π)^dIχ/sharpGS_n → 1/((L^dB²/Iχ+η)(1+η))`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix Filter Topology
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`taperCols_info_ge_rel` with the rate hypothesis**: if `T = Σ_{m∈K} tr𝔅_m² ≥ τ|K|` (`τ > 0`) and
`coef·√p ≤ ε·a·√τ` with `a = A^{-2}(2π)^d Iχ` (Plancherel), then `(1−ε)²a²T/sharpG² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem taperCols_info_ge_rate_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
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
      ∀ {ε τ : ℝ}, ε ≤ 1 → 0 < τ → τ * K.card ≤ ∑ m ∈ K, (Bm m * Bm m).trace.re →
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) * √(p : ℝ) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) * √τ →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t ^ 2 ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rel_sep hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 {ε τ} hε hτ hTτ hrel => ?_⟩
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
  exact hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD Bm hBm hBmK hT hG0 hε
    (rel_of_T_ge hcoef (Nat.cast_nonneg p) hτ (Nat.cast_nonneg _) hTτ hrel)


/-- The alias-tail factor with constant `t`: `e = C_χt^{-(N−r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
def tailES (r N Cχ t : ℝ) : ℝ :=
  Cχ * t ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)

lemma A_sq_mul_qKapS {h : ℝ} (hh : 0 < h) (r N Cχ t : ℝ) :
    (h ^ d * |P.B.det|) ^ 2 * P.qKapS h r N Cχ t = P.tailES r N Cχ t * (2 * Cχ + P.tailES r N Cχ t) := by
  have hd : |P.B.det| ≠ 0 := abs_ne_zero.2 P.B_det
  have hhd : h ^ d ≠ 0 := (pow_pos hh d).ne'
  unfold qKapS tailES
  rw [mul_inv]
  field_simp
  ring

lemma tailES_div_eq {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (r N Cχ : ℝ) :
    P.tailES r N Cχ (κ / h) =
      Cχ * κ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) * h ^ (N - r) := by
  unfold tailES
  rw [rpow_c0_eq hκ hh]
  ring

theorem tendsto_tailES_mul_card {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {κ r N Cχ : ℝ}
    (hκ : 0 < κ) (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) :
    Tendsto (fun n => P.tailES r N Cχ (κ / h n) * Kc n) atTop (𝓝 0) := by
  set K0 := Cχ * κ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)
  have hK0 : 0 ≤ K0 := by
    have := GaussianLean.foldOneConst_nonneg (s := r) (d := d) zero_le_one
    have := Real.rpow_nonneg hκ.le (-(N - r))
    positivity
  have hlim : Tendsto (fun n => K0 * CK * h n ^ (N - r - d)) atTop (𝓝 0) := by
    have := (tendsto_rpow_of_tendsto_zero hh0 (sub_pos.2 hNr)).const_mul (K0 * CK)
    simpa using this
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · rw [P.tailES_div_eq hκ (hh n)]; have := hh n; positivity
  · rw [P.tailES_div_eq hκ (hh n)]
    have hn := hh n
    have e : h n ^ (N - r) = h n ^ (N - r - d) * h n ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn]; ring_nf
    rw [e]
    have h1 : 0 ≤ h n ^ (N - r - d) := by positivity
    calc K0 * (h n ^ (N - r - d) * h n ^ d) * Kc n = K0 * h n ^ (N - r - d) * (Kc n * h n ^ d) := by ring
      _ ≤ K0 * h n ^ (N - r - d) * CK := mul_le_mul_of_nonneg_left (hK n) (by positivity)
      _ = K0 * CK * h n ^ (N - r - d) := by ring

/-- **`A_n²qKapS_n|K_n| → 0`** with `t_n = κ/h_n`. -/
theorem tendsto_A_sq_qKapS_card {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {κ r N Cχ : ℝ}
    (hκ : 0 < κ) (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) :
    Tendsto (fun n => (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * Kc n) atTop (𝓝 0) := by
  have h1 := P.tendsto_tailES_mul_card hh hh0 hκ hCχ hNr hK
  have he : Tendsto (fun n => P.tailES r N Cχ (κ / h n)) atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_of_tendsto_zero hh0 (show 0 < N - r by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)).const_mul
      (Cχ * κ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
    rw [mul_zero] at hlim
    exact hlim.congr fun n => (P.tailES_div_eq hκ (hh n) r N Cχ).symm
  have h2 := h1.mul (he.const_add (2 * Cχ))
  rw [zero_mul] at h2
  refine h2.congr fun n => ?_
  rw [P.A_sq_mul_qKapS (hh n)]; ring

/-- **The sharp ratio on the shrunken cell**: `A_n^{-2}(2π)^dIχ/sharpGS_n → (2π)^dIχ/C_η`,
`C_η = (L^dB²/Iχ+η)(1+η)(2π)^dIχ`, for `t_n = κ/h_n`, `|K_n|h_n^d` bounded, `N − r > d`. -/
theorem tendsto_ratio_sharpGS {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {κ r N Cχ : ℝ}
    (hκ : 0 < κ) (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) (L Bχ Iχ η If c : ℝ)
    (hpos : 0 < (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Tendsto (fun n => (h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ) /
        P.sharpGS (h n) r N Cχ L Bχ Iχ η If (Kc n) c (κ / h n)) atTop
      (𝓝 (((2 * Real.pi) ^ d * Iχ) / ((L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)))) := by
  set C0 := (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)
  have h1 := P.tendsto_A_sq_qKapS_card hh hh0 hκ hCχ hNr hK
  have hden : Tendsto (fun n => C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * Kc n *
      (If * (p / c))) atTop (𝓝 C0) := by
    have := (h1.mul_const (If * (p / c))).const_add C0
    simpa using this
  have hlim := (tendsto_const_nhds (x := (2 * Real.pi) ^ d * Iχ)).div hden hpos.ne'
  refine hlim.congr fun n => ?_
  have hA : 0 < h n ^ d * |P.B.det| := mul_pos (pow_pos (hh n) d) (abs_pos.2 P.B_det)
  have hA2 : (h n ^ d * |P.B.det|)⁻¹ ^ 2 ≠ 0 := by positivity
  have e : P.sharpGS (h n) r N Cχ L Bχ Iχ η If (Kc n) c (κ / h n) = (h n ^ d * |P.B.det|)⁻¹ ^ 2 *
      (C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * Kc n * (If * (p / c))) := by
    have hX : (h n ^ d * |P.B.det|)⁻¹ ^ 2 * (h n ^ d * |P.B.det|) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    rw [P.sharpGS_eq]
    simp only [C0]
    linear_combination (-(P.qKapS (h n) r N Cχ (κ / h n) * Kc n * If * (p / c))) * hX
  simp only [Pi.div_apply]
  rw [e, mul_div_mul_left _ _ hA2]

end MLEJets.Periodic.PerPattern
