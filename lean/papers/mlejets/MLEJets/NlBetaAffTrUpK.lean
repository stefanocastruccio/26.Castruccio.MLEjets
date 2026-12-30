import MLEJets.NlBetaAffID2Four
import MLEJets.NlBetaAffNearK
import MLEJets.Bridge.L2TailHSL4

/-!
# Hilbert–Schmidt growth of the compressed symbol of `affModelK` on the near region (input `(b)` of `TailHSBody`)

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID2) and the noise block. For `affCNat`,
`X = Σₙ(u) − Σₙ(0) = X_f + tI`, `t = σ₀²(e^{Δₑuₑ/σ₀²} − 1)`, and `tr(Eₙ(u)²) = tr(G⁻¹XG⁻¹X)`.
By `(a+b)² ≤ 2a² + 2b²` in the `G⁻¹`-trace (`trace_inv_sq_add_le`, `δ = 1`),
`tr(Eₙ(u)²) ≤ 2tr(G⁻¹X_fG⁻¹X_f) + 2t²tr(G⁻²)`, and `t²tr(G⁻²) = 2t²Iₑₑ ≤ 2e^{2T₂}Δₑ²uₑ²Iₑₑ = 2e^{2T₂}uₑ²`
(natural norming `Δₑ²Iₑₑ = 1`). With (ID2) this is the growth `tr(Eₙ(u)²) ≤ C(1+‖u‖)²`; through
`trace_chaosMat_sq_le_gen` it is the `(b)` bound `tr N² ≤ C_g(1+‖u‖)²` of `TailHSBody` at `η₀`.

* `NlBetaFamily.natΔ_last_sq_mul_trace_inv_sq`: `Δₑ²tr(Σ₀⁻²) = 2` (natural noise norming);
* **`affL2RepNat_trE_le_of_ID2`**: on sets with `|Δₑuₑ| ≤ B₂`, (ID2) gives `tr(Eₙ(u)²) ≤ C(1+‖u‖)²`;
* **`affL2RepNat_trE_le_near`**: the same on `P2near(1, L, 2, box)`, (ID2) by `affID2_near`, no named input;
* `affCovK_trace_chaosMat_sq_le`: `tr N'² ≤ c₁⁻²tr(Eₙ(u)²)` for `affCovK.comp ψ 0`, `ψ = 0·p + η₀` on `ℝ⁰`;
* **`affCovK_trace_chaosMat_sq_le_near`**, `…_near'` (sup norm), and the `P2near(1, L, 4, box)` versions
  `affL2RepNat_trE_le_near4`, **`affCovK_trace_chaosMat_sq_le_near4'`** (via `affID2_near4`): the `(b)` input of
  `TailHSBody affCovK` at `η₀`, no named input;
* `affNatΔ_last_sq_mul_le`, **`affNatΔ_small`**: `Δₙₐ → 0`, `|Δₙ₁|Lₙ ≤ 2` eventually;
* **`affCovK_trace_chaosMat_sq_le_cyl`**: the `(b)` clause of `TailHSBody affCovK (P2near(1, L, 2, box)) {η₀}` on the
  cylinders around the lattice centres `ctrOf`, no named input;
* **`affCovK_tailHSBody_of_der`**: `TailHSBody affCovK (P2near(1, L, 2, box)) {η₀}` from `(a)` (`hC1`) and `(c)`
  (`hder`) only.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- **`Δₑ²tr(Σ₀⁻²) = 2`** for the noisy covariance with the natural norming (`Iₑₑ = ½tr(Σ₀⁻²)`, `Δₑ²Iₑₑ = 1`). -/
theorem natΔ_last_sq_mul_trace_inv_sq (hσ : 0 < σ0sq) (n : ℕ) (hK : 0 < K n) :
    let C := P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 * ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n 0 C.η0)⁻¹).trace = 2 := by
  intro C
  have hS : C.Sig n 0 C.η0 = P.rawS0 K xd σ0sq n := P.noisyCov_Sig_zero L K xd _ _ σ0sq hσ n
  have hG := C.Sig_pd n 0 C.η0
  set D := (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq
  have hD : 0 < D := by
    have : 0 ≤ ∫ ω, C.F n 0 C.η0 ω := integral_nonneg fun ω => C.F_nonneg n 0 C.η0 ω
    have : 0 < C.σ0sq := C.σ0sq_pos
    simp only [D]; linarith
  have hlow := trace_inv_sq_ge hG (D := D) fun i => (C.Sig_zero_diag n i).le
  have hKr : (0 : ℝ) < K n := by exact_mod_cast hK
  have hI : P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) =
      ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n 0 C.η0)⁻¹).trace / 2 := by
    rw [hS]; simp only [rawInfo, Matrix.of_apply, rawDS_last, Matrix.mul_one]; rfl
  have hpos : 0 < P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) := by
    rw [hI]
    have : 0 < (C.K n : ℝ) / D ^ 2 := by
      have : (C.K n : ℝ) = K n := rfl
      rw [this]; positivity
    linarith
  have h1 := P.natΔ_sq_mul L K xd σ0sq hpos
  rw [hI] at h1
  linarith

end NlBetaFamily

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **Upper growth of `tr(Eₙ(u)²)` from (ID2)** (the noise block of `prop:nlkl`, upper side): on sets `Uₙ` with
`|Δₙₑuₑ| ≤ B₂`, (ID2) `tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(u₀² + u₁² + 1)` gives `tr(Eₙ(u)²) ≤ C(1+‖u‖)²`. -/
theorem affL2RepNat_trE_le_of_ID2 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (U : ℕ → Set (P2Vec (2 + 1))) {B2 : ℝ}
    (hU2 : ∀ n, ∀ u ∈ U n, |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2| ≤ B2)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hK : ∀ᶠ n in atTop, 0 < K n)
    (hID2 : ∀ᶠ n in atTop, ∀ u ∈ U n,
      (((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω) *
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω)).trace ≤ C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1)) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace ≤ Cg * (1 + ‖u‖) ^ 2 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  set T2 := B2 / σ0sq
  refine ⟨2 * C₂ + 4 * Real.exp (2 * T2), by positivity, ?_⟩
  filter_upwards [hK, hID2] with n hKn hIn u hu
  have hT := affL2RepNat_trE_eq a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n u.ofLp
  simp only [WithLp.toLp_ofLp] at hT
  have hη : C.η0 = η0 := rfl
  rw [hη] at hT
  rw [hT]
  have hG := C.Sig_pd n 0 C.η0
  have hXs := specCov_symm (μ := volume) (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω)
  set t := C.nv n u - C.σ0sq
  have hB : (t • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ))ᵀ = t • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hadd := trace_inv_sq_add_le hG hXs hB one_pos
  rw [← C.Sig_sub_zero] at hadd
  rw [hη] at hadd
  have e2 : ((C.Sig n 0 η0)⁻¹ * (t • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)) * (C.Sig n 0 η0)⁻¹ *
      (t • 1)).trace = t ^ 2 * ((C.Sig n 0 η0)⁻¹ * (C.Sig n 0 η0)⁻¹).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e2] at hadd
  have hY := hIn u hu
  -- the noise block: `t²tr(G⁻²) ≤ 2e^{2T₂}u₂²`
  have hΔ := P.natΔ_last_sq_mul_trace_inv_sq L K xd σ0sq hσ n hKn
  set Δe := P.natΔ L K xd σ0sq n 2
  have hΔe : Δe = P.natΔ L K xd σ0sq n (Fin.last 2) := rfl
  rw [← hΔe] at hΔ
  set τr := ((C.Sig n 0 η0)⁻¹ * (C.Sig n 0 η0)⁻¹).trace
  have hΔ' : Δe ^ 2 * τr = 2 := hΔ
  have ht : t = σ0sq * (Real.exp (Δe * u 2 / σ0sq) - 1) := by
    show σ0sq * Real.exp (Δe * u 2 / σ0sq) - σ0sq = _
    ring
  have hs : |Δe * u 2 / σ0sq| ≤ T2 := by
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hU2 n u hu) hσ.le
  have ht2 : t ^ 2 ≤ Real.exp (2 * T2) * (Δe * u 2) ^ 2 := by
    have h0 := abs_exp_sub_one_le_exp_abs (Δe * u 2 / σ0sq)
    have h1 : Real.exp |Δe * u 2 / σ0sq| ≤ Real.exp T2 := Real.exp_le_exp.2 hs
    have h2 : |Real.exp (Δe * u 2 / σ0sq) - 1| ≤ Real.exp T2 * |Δe * u 2 / σ0sq| :=
      h0.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    have h3 : (Real.exp (Δe * u 2 / σ0sq) - 1) ^ 2 ≤ (Real.exp T2 * |Δe * u 2 / σ0sq|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have e : (Real.exp T2 * |Δe * u 2 / σ0sq|) ^ 2 = Real.exp (2 * T2) * (Δe * u 2) ^ 2 / σ0sq ^ 2 := by
      rw [mul_pow, sq_abs, div_pow, ← Real.exp_natCast_mul]; push_cast; ring
    rw [e] at h3
    rw [ht, mul_pow]
    have hσ2 : 0 < σ0sq ^ 2 := by positivity
    calc σ0sq ^ 2 * (Real.exp (Δe * u 2 / σ0sq) - 1) ^ 2
        ≤ σ0sq ^ 2 * (Real.exp (2 * T2) * (Δe * u 2) ^ 2 / σ0sq ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hσ2.le
      _ = Real.exp (2 * T2) * (Δe * u 2) ^ 2 := by field_simp
  have hτ0 : 0 ≤ τr := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg Δe]
  have hN : t ^ 2 * τr ≤ 2 * Real.exp (2 * T2) * u 2 ^ 2 := by
    calc t ^ 2 * τr ≤ Real.exp (2 * T2) * (Δe * u 2) ^ 2 * τr := mul_le_mul_of_nonneg_right ht2 hτ0
      _ = Real.exp (2 * T2) * u 2 ^ 2 * (Δe ^ 2 * τr) := by ring
      _ = 2 * Real.exp (2 * T2) * u 2 ^ 2 := by rw [hΔ']; ring
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hu1 : ‖u‖ ^ 2 + 1 ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
  have hE0 : 0 ≤ Real.exp (2 * T2) := (Real.exp_pos _).le
  have hfin : 2 * (C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1)) + 2 * (2 * Real.exp (2 * T2) * u 2 ^ 2) ≤
      (2 * C₂ + 4 * Real.exp (2 * T2)) * (‖u‖ ^ 2 + 1) := by
    rw [hnorm]
    nlinarith [mul_nonneg hC₂ (sq_nonneg (u 2)), mul_nonneg hE0 (sq_nonneg (u 0)),
      mul_nonneg hE0 (sq_nonneg (u 1))]
  have hC0 : 0 ≤ 2 * C₂ + 4 * Real.exp (2 * T2) := by positivity
  have hY' : (1 + 1) * ((C.Sig n 0 η0)⁻¹ *
      specCov volume (C.x n) (fun ω => C.F n u η0 ω - C.F n 0 η0 ω) * (C.Sig n 0 η0)⁻¹ *
      specCov volume (C.x n) (fun ω => C.F n u η0 ω - C.F n 0 η0 ω)).trace ≤ 2 * (C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1)) := by
    norm_num; exact hY
  have hN' : (1 + (1 : ℝ)⁻¹) * (t ^ 2 * τr) ≤ 2 * (2 * Real.exp (2 * T2) * u 2 ^ 2) := by
    norm_num; linarith
  calc _ ≤ _ := hadd
    _ ≤ 2 * (C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1)) + 2 * (2 * Real.exp (2 * T2) * u 2 ^ 2) := add_le_add hY' hN'
    _ ≤ (2 * C₂ + 4 * Real.exp (2 * T2)) * (‖u‖ ^ 2 + 1) := hfin
    _ ≤ (2 * C₂ + 4 * Real.exp (2 * T2)) * (1 + ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left hu1 hC0

set_option maxHeartbeats 800000 in
/-- **Growth of `tr(Eₙ(u)²)` on the near region** (no named input): `affL2RepNat_trE_le_of_ID2` with (ID2) from
`affID2_near` and `|Δₑuₑ| ≤ B₂` from the box. -/
theorem affL2RepNat_trE_le_near (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace ≤ Cg * (1 + ‖u‖) ^ 2 := by
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  exact affL2RepNat_trE_le_of_ID2 a ha hdm hmβ τ0 η0 L K xd σ0sq hσ _ (B2 := B 2) (fun n u hu => hu.1 2) hC₂
    (hK.eventually_gt_atTop 0) hID2

/-- **The `(b)` bound of `TailHSBody` for `affCovK` at `η₀`** (nuisance parametrized by `ℝ⁰`, `L = 0`): on sets
where (F1) `c₁ ≤ 1 + λᵢ(Eₙ(u))` and `tr(Eₙ(u)²) ≤ C_g(1+‖u‖)²` hold, the chaos matrix of the reparametrized data
satisfies `tr N'² ≤ c₁⁻²C_g(1+‖u‖)²` (`L2Rep.trace_chaosMat_comp_sq_le_Eη`). -/
theorem affCovK_trace_chaosMat_sq_le (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) {n : ℕ} {u : Fin (2 + 1) → ℝ} {c₁ Cg : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).ν n)
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).φ n)
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).r n u η0)).eigenvalues i)
    (htr : ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u).trace ≤ Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2)
    (p : EuclideanSpace ℝ (Fin 0)) :
    let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
      (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
      c₁⁻¹ ^ 2 * Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
  intro C
  set R := affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  have hW : R.WhitensCov C.Sig (affBNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).W :=
    affL2RepNat_whitens a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  have hη : R.η₀ = C.η₀ := rfl
  have e0 : (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀ = η0 := by simp; rfl
  have h := R.trace_chaosMat_comp_sq_le_Eη hW hη (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) (n := n) (u := u)
    (p := p) hc₁ (by rw [e0]; exact hsp)
  rw [e0] at h
  calc _ ≤ _ := h
    _ ≤ c₁⁻¹ ^ 2 * (Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **The `(b)` bound of `TailHSBody` for `affCovK` on the near region at `η₀`** (no named input): (F1) from
`affModelK_hypF1_near` (`specLo` is the least eigenvalue of `I + Eₙ(u)`), `tr(Eₙ(u)²) ≤ C(1+‖u‖)²` from
`affL2RepNat_trE_le_near`; then `affCovK_trace_chaosMat_sq_le`. -/
theorem affCovK_trace_chaosMat_sq_le_near (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ p : EuclideanSpace ℝ (Fin 0),
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
        Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
  intro C
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨c1, C1, hc1, hF⟩ := affModelK_hypF1_near a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (calU := P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) (T0 := B 0)
    (T2 := B 2 / σ0sq) (Eventually.of_forall fun n u hu => ⟨hu 0, by
      rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
  obtain ⟨Cg, hCg0, htr⟩ := affL2RepNat_trE_le_near a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill w Cn (B := B)
  refine ⟨c1⁻¹ ^ 2 * Cg, by positivity, ?_⟩
  filter_upwards [hF, htr, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0] with n hFn htrn hLn u hu p
  have hu4 : WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L (2 * 2)
      (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n :=
    ⟨hu.1, lt_of_lt_of_le hu.2 (div_le_div_of_nonneg_right (by norm_num) hLn.le)⟩
  have hlo := (hFn _ hu4 η0 rfl).1
  exact affCovK_trace_chaosMat_sq_le a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn hc1
    (fun i => hlo.trans (ciInf_le (Finite.bddBelow_range _) i)) (htrn _ hu) p

/-- `‖u‖₂ ≤ 2‖u‖_∞` on `ℝ³`. -/
lemma norm_toLp_le_two_mul (u : Fin (2 + 1) → ℝ) : ‖WithLp.toLp 2 u‖ ≤ 2 * ‖u‖ := by
  have h2 : ‖WithLp.toLp 2 u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hi : ∀ i, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2 + 1))) i‖ ^ 2 ≤ ‖u‖ ^ 2 := fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    nlinarith [hi 0, hi 1, hi 2, sq_nonneg ‖u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- **The `(b)` bound of `TailHSBody` for `affCovK` on the near region, sup norm** (the norm of `TailHSBody`). -/
theorem affCovK_trace_chaosMat_sq_le_near' (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ p : EuclideanSpace ℝ (Fin 0),
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
        Cg * (1 + ‖u‖) ^ 2 := by
  intro C
  obtain ⟨Cg, hCg0, h⟩ := affCovK_trace_chaosMat_sq_le_near a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn (B := B)
  refine ⟨4 * Cg, by positivity, ?_⟩
  filter_upwards [h] with n hn u hu p
  have h1 := hn u hu p
  have h2 : (1 + ‖WithLp.toLp 2 u‖) ^ 2 ≤ 4 * (1 + ‖u‖) ^ 2 := by
    have := norm_toLp_le_two_mul u
    have h0 : 0 ≤ ‖WithLp.toLp 2 u‖ := norm_nonneg _
    nlinarith [norm_nonneg u]
  calc _ ≤ _ := h1
    _ ≤ Cg * (4 * (1 + ‖u‖) ^ 2) := mul_le_mul_of_nonneg_left h2 hCg0
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **Growth of `tr(Eₙ(u)²)` on `P2near(1, L, 4, box)`** (no named input): `affL2RepNat_trE_le_of_ID2` with (ID2) from
`affID2_near` and `|Δₑuₑ| ≤ B₂` from the box. -/
theorem affL2RepNat_trE_le_near4 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace ≤ Cg * (1 + ‖u‖) ^ 2 := by
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near4 a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  exact affL2RepNat_trE_le_of_ID2 a ha hdm hmβ τ0 η0 L K xd σ0sq hσ _ (B2 := B 2) (fun n u hu => hu.1 2) hC₂
    (hK.eventually_gt_atTop 0) hID2

set_option maxHeartbeats 800000 in
/-- **The `(b)` bound of `TailHSBody` for `affCovK` on `P2near(1, L, 4, box)` at `η₀`** (no named input): (F1) from
`affModelK_hypF1_near` (`specLo` is the least eigenvalue of `I + Eₙ(u)`), `tr(Eₙ(u)²) ≤ C(1+‖u‖)²` from
`affL2RepNat_trE_le_near`; then `affCovK_trace_chaosMat_sq_le`. -/
theorem affCovK_trace_chaosMat_sq_le_near4 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ p : EuclideanSpace ℝ (Fin 0),
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
        Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
  intro C
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨c1, C1, hc1, hF⟩ := affModelK_hypF1_near a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (calU := P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) (T0 := B 0)
    (T2 := B 2 / σ0sq) (Eventually.of_forall fun n u hu => ⟨hu 0, by
      rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
  obtain ⟨Cg, hCg0, htr⟩ := affL2RepNat_trE_le_near4 a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill w Cn (B := B)
  refine ⟨c1⁻¹ ^ 2 * Cg, by positivity, ?_⟩
  filter_upwards [hF, htr, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0] with n hFn htrn hLn u hu p
  have hu4 : WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L (2 * 2)
      (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n :=
    ⟨hu.1, lt_of_lt_of_le hu.2 (by norm_num)⟩
  have hlo := (hFn _ hu4 η0 rfl).1
  exact affCovK_trace_chaosMat_sq_le a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn hc1
    (fun i => hlo.trans (ciInf_le (Finite.bddBelow_range _) i)) (htrn _ hu) p

/-- **The `(b)` bound of `TailHSBody` for `affCovK` on `P2near(1, L, 4, box)`, sup norm** (the norm of `TailHSBody`). -/
theorem affCovK_trace_chaosMat_sq_le_near4' (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ p : EuclideanSpace ℝ (Fin 0),
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
        Cg * (1 + ‖u‖) ^ 2 := by
  intro C
  obtain ⟨Cg, hCg0, h⟩ := affCovK_trace_chaosMat_sq_le_near4 a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn (B := B)
  refine ⟨4 * Cg, by positivity, ?_⟩
  filter_upwards [h] with n hn u hu p
  have h1 := hn u hu p
  have h2 : (1 + ‖WithLp.toLp 2 u‖) ^ 2 ≤ 4 * (1 + ‖u‖) ^ 2 := by
    have := norm_toLp_le_two_mul u
    have h0 : 0 ≤ ‖WithLp.toLp 2 u‖ := norm_nonneg _
    nlinarith [norm_nonneg u]
  calc _ ≤ _ := h1
    _ ≤ Cg * (4 * (1 + ‖u‖) ^ 2) := mul_le_mul_of_nonneg_left h2 hCg0
    _ = _ := by ring

/-- `|xₐ − yₐ| ≤ 1` for two points of the same unit lattice cube. -/
lemma abs_sub_le_one_of_cube {q : ℕ} {k : Fin q → ℤ} {x y : Fin q → ℝ}
    (hx : ∀ i, (k i : ℝ) ≤ x i ∧ x i ≤ k i + 1) (hy : ∀ i, (k i : ℝ) ≤ y i ∧ y i ≤ k i + 1) (a : Fin q) :
    |x a - y a| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [(hx a).1, (hx a).2, (hy a).1, (hy a).2]

/-- `Δₙₑ²Kₙ ≤ 2D²`, `D = ∫f₀ + σ₀²` (natural noise norming; `tr(Σ₀⁻²) ≥ Kₙ/D²`). -/
theorem affNatΔ_last_sq_mul_le (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (hK : 0 < K n) :
    (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 ^ 2 * (K n : ℝ) ≤
      2 * ((∫ ω, (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) + σ0sq) ^ 2 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  have hΔ := P.natΔ_last_sq_mul_trace_inv_sq L K xd σ0sq hσ n hK
  have hG := C.Sig_pd n 0 C.η0
  set D := (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq
  have hD : 0 < D := by
    have : 0 ≤ ∫ ω, C.F n 0 C.η0 ω := integral_nonneg fun ω => C.F_nonneg n 0 C.η0 ω
    have : 0 < C.σ0sq := C.σ0sq_pos
    simp only [D]; linarith
  have hlow := trace_inv_sq_ge hG (D := D) fun i => (C.Sig_zero_diag n i).le
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hDe : D = (∫ ω, P.f0 ω) + σ0sq := by simp only [D]; rw [hF0]; rfl
  have hKC : ((C.K n : ℕ) : ℝ) = K n := rfl
  rw [hKC] at hlow
  set Δe := P.natΔ L K xd σ0sq n 2
  have hΔ' : Δe ^ 2 * ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n 0 C.η0)⁻¹).trace = 2 := hΔ
  rw [← hDe]
  have h1 : Δe ^ 2 * ((K n : ℝ) / D ^ 2) ≤ 2 := by
    rw [← hΔ']; exact mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
  have hD2 : 0 < D ^ 2 := by positivity
  have e : Δe ^ 2 * ((K n : ℝ) / D ^ 2) = Δe ^ 2 * (K n : ℝ) / D ^ 2 := by ring
  rw [e, div_le_iff₀ hD2] at h1
  linarith

/-- **The natural normings of `affCNat`**: `Δₙₐ → 0` for every coordinate and `|Δₙ₁|Lₙ ≤ 2` eventually
(`linkNlBeta_natΔ_orders`: `Δₙⱼ log Nₙ → 0` for the field coordinates; `Δₙₑ² ≤ 2D²/Kₙ` for the noise). -/
theorem affNatΔ_small (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∀ b, Tendsto (fun n => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b) atTop
      (𝓝 0)) ∧
    ∀ᶠ n in atTop, |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1| * L n ≤ 2 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  have hLn : ∀ n, L n = Real.log (noiseFreq β0 (K n)) := fun n => by rw [hL n]; rfl
  have hLT := tendsto_L_of_K hβ0 hL hK
  have hpos : ∀ n b, 0 < P.natΔ L K xd σ0sq n b := fun n b => P.natΔ_pos L K xd σ0sq n b
  -- field coordinates: `Δ ≤ Δ·L` once `L ≥ 1`
  have hfield : ∀ j : Fin 2, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc j)) atTop (𝓝 0) := fun j => by
    have h := hlog j
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n _).le) ?_ h
    filter_upwards [hLT.eventually_ge_atTop 1] with n hn
    rw [← hLn n]
    exact le_mul_of_one_le_right (hpos n _).le hn
  -- the noise coordinate
  set Dc := 2 * ((∫ ω, P.f0 ω) + σ0sq) ^ 2
  have hnoise : Tendsto (fun n => P.natΔ L K xd σ0sq n 2) atTop (𝓝 0) := by
    have hK' : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
    have hsq : Tendsto (fun n => Real.sqrt (Dc / (K n : ℝ))) atTop (𝓝 0) := by
      have := (hK'.const_div_atTop Dc)
      have h0 := (Real.continuous_sqrt.tendsto 0).comp this
      rwa [Real.sqrt_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n _).le) ?_ hsq
    filter_upwards [hK.eventually_gt_atTop 0] with n hn
    have h1 := affNatΔ_last_sq_mul_le a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n hn
    have hKr : (0 : ℝ) < K n := by exact_mod_cast hn
    rw [Real.le_sqrt (hpos n _).le (by positivity), le_div_iff₀ hKr]
    exact h1
  refine ⟨fun b => ?_, ?_⟩
  · fin_cases b
    · exact hfield 0
    · exact hfield 1
    · exact hnoise
  · have h := hlog 1
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with n hn
    rw [abs_of_pos (hpos n 1), hLn n]
    exact hn.le

set_option maxHeartbeats 800000 in
/-- **The `(b)` clause of `TailHSBody affCovK (P2near(1, L, 2, box)) {η₀}`** (`ℝ⁰`-parametrization `L = 0`, centres
`ctrOf`, any `Hc`): the cylinders around the lattice centres lie in `P2near(1, L, 4, 2·box)` eventually
(`cyl_ctrOf_subset`; `Δₙₐ ≤ Bₐ` and `|Δₙ₁|Lₙ ≤ 2` eventually by `affNatΔ_small`), where `affCovK_trace_chaosMat_sq_le_near4'` applies. -/
theorem affCovK_trace_chaosMat_sq_le_cyl (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    (Hc : Set (EuclideanSpace ℝ (Fin 0))) :
    let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) Hc,
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n z.1 z.2 *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n z.1 z.2).trace ≤
        Cg * (1 + ‖z.1‖) ^ 2 := by
  intro C
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨hΔ0, hΔL⟩ := affNatΔ_small a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨Cg, hCg0, h⟩ := affCovK_trace_chaosMat_sq_le_near4' a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD
    hx A0 hK hfill w Cn (B := fun b => 2 * B b)
  refine ⟨Cg, hCg0, ?_⟩
  set Δ := (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hsmall : ∀ b, ∀ᶠ n in atTop, |Δ n b| ≤ B b := fun b =>
    ((hΔ0 b).abs.eventually (gt_mem_nhds (by simpa using hB b))).mono fun n hn => by simpa using hn.le
  filter_upwards [h, eventually_all.2 hsmall, hΔL, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0]
    with n hn hsn hΔLn hLn j z hz
  have hΔ1 : |Δ n 1| ≤ 2 / L n := by rw [le_div_iff₀ hLn]; exact hΔLn
  have h24 : 2 / L n + 2 / L n = 4 / L n := by ring
  have hb : Metric.closedBall (0 : Fin (2 + 1) → ℝ) 1 ⊆ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    intro u hu
    have hu1 : ∀ a, |u a| ≤ 1 := fun a => by
      have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hu) a
      rwa [Real.norm_eq_abs] at this
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| := fun a => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu1 a)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2 * B a
      linarith [hle a, hsn a, hB a]
    · show |Δ n 1 * u 1| < 4 / L n
      have : 0 < 2 / L n := by positivity
      linarith [hle 1]
  have hh : cubeHull {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n} ⊆
      {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    rintro x ⟨k, hkx, y, hy, hky⟩
    have hxy := abs_sub_le_one_of_cube hkx hky
    have hle : ∀ a, |Δ n a * x a| ≤ |Δ n a * y a| + |Δ n a| := fun a => by
      have e : Δ n a * x a = Δ n a * y a + Δ n a * (x a - y a) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxy a)
    have hyb : ∀ a, |Δ n a * y a| ≤ B a := hy.1
    have hyn : |Δ n 1 * y 1| < 2 / L n := hy.2
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * x a| ≤ 2 * B a
      linarith [hle a, hsn a, hyb a]
    · show |Δ n 1 * x 1| < 4 / L n
      linarith [hle 1]
  have hz' := cyl_ctrOf_subset hb hh Hc j hz
  exact hn z.1 hz'.1 z.2

set_option maxHeartbeats 800000 in
/-- **`TailHSBody affCovK (P2near(1, L, 2, box)) {η₀}` from `(a)` and `(c)`** (`r = 0`, `L = 0`, `H₁' = {0}`,
`Hc = ℝ⁰`, `s = 5`, centres `ctrOf`): the cover and lattice tail are the library's (`exists_norm_sub_ctrOf_le`,
`tsum_ctrOf_le`, `exists_tail_cubeCtr_le`), the `(b)` bound is `affCovK_trace_chaosMat_sq_le_cyl`. Still named:
`hC1` (the `C¹` of the chaos matrix on the cylinders, derivative field `Np'`) and `hder` (`tr (∂ᵢN)² ≤ C_d`). -/
theorem affCovK_tailHSBody_of_der (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    (Np' : ∀ n, (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) →
      Fin ((affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      Fin ((affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) →L[ℝ] ℝ) {Cd : ℝ}
    (hC1 : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
      (fun z => ((affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (Np' n) (fun _ => 0) (fun _ => 0))
    (hder : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ,
      ∀ i, (dirMat (Np' n z) (stdBasis (2 + 1) 0 i) * dirMat (Np' n z) (stdBasis (2 + 1) 0 i)).trace ≤ Cd) :
    TailHSBody (affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n}) {η0} := by
  obtain ⟨Cb, hCb0, hb⟩ := affCovK_trace_chaosMat_sq_le_cyl a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn hB univ
  have hsq : ((2 + 1 : ℕ) : ℝ) < 5 := by norm_num
  refine ⟨0, 0, {0}, univ, 5, fun n j => GaussianLean.TailLattice.ctrOf
    {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j, Np', max Cb Cd, ?h1, ?h2, ?h3, ?h4, ?h5,
    ?h6, ?h7, ?h8, ?h9, ?h10, ?h11⟩
  case h1 =>
    intro η hη
    rw [mem_singleton_iff.1 hη]
    exact ⟨0, rfl, by simp; rfl⟩
  case h2 => exact subset_univ _
  case h3 => exact convex_univ
  case h4 => exact (Set.subsingleton_of_subsingleton).isCompact
  case h5 => exact ⟨0, by rw [interior_univ]; exact mem_univ _⟩
  case h6 => norm_num
  case h7 => norm_num
  case h8 => exact Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu
  case h9 => exact hC1
  case h10 =>
    filter_upwards [hb, hder] with n hbn hdn j z hz
    exact ⟨(hbn j z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      fun i => (hdn j z hz i).trans (le_max_right _ _)⟩
  case h11 =>
    intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le _ (by linarith)).trans hT⟩

end MLEJets.NlBeta
