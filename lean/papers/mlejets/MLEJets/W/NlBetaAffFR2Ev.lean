import MLEJets.NlBetaAffFR2Ev
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffFR2Parts
import MLEJets.W.NlBetaAffFarAssembly
import GaussianLean.Approximation.LPRSeparated

/-!
# `affModelK`: the rates of (FR2) along the sequence; `hFR2` from the upper-bracket bound (iii) alone

Paper: `supp/tool_far.tex`, `lem:nlsparse`(a) in the proof of `cor:far`(c) (`K = N_n𝓛^{-κ₁}`, `2β₀κ₁ > 1`), for
the affine-link family of `thm:part2`(c). Paper-specific.

* `affKf_eq_nlK`: `K^f = e^{Lₙ}Lₙ^{-κ₁} = nlK β₀ κ₁ Kₙ`.
* `affNu_le`: the noise level of `affFR2_of_fplus` with `h = C_hK^{-1/d}`, `κ = κ_m h^d` is `≤ C_νLₙ^{-2β₀κ₁}`.
* **`affK_hFR2_of_up`**: the hypothesis `hFR2` of `affFamilyK_nlbeta_c_box_FR2` (with `sₙ = 2π⌈Lₙ⌉/L_χ`) from
  - a taper `χ` supported in a cube and in a closed ball `B(c,r)` with `B(c,2r) ⊆ D`,
  - the fill-distance hypothesis on `D` (LPR weights on a separated sub-design, `exists_isLPRWeights_sub`),
  - (iii) the upper-bracket bound `C_up Lₙ^{-2β₀κ₁}` at every `f⁺_p` for every such LPR sub-design.
* **`affFamilyK_nlbeta_c_box_up`**: `thm:part2`(c) on `H = {η₀}` with (iii) as the only far-region input.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open GaussianLean.Taper
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- `K^f = e^{Lₙ}Lₙ^{-κ₁} = (𝓛^{κ₁})^{-1}Kₙ^{1/(2β₀)}` (`Lₙ = 𝓛 = log Kₙ/(2β₀)`). -/
theorem affKf_eq_nlK (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n)) (κ₁ : ℝ) (n : ℕ)
    (hK : 0 < (K n : ℝ)) (hL0 : 0 ≤ L n) : affKf L κ₁ n = nlK β0 κ₁ (K n) := by
  have hLn : nlLsc β0 (K n) = L n := by rw [hL n, Lsc_eq]; rfl
  unfold affKf nlK
  rw [hLn, Real.rpow_neg hL0, Real.rpow_def_of_pos hK, mul_comm]
  congr 2
  rw [hL n, Lsc_eq]
  ring

/-- `(1+K^f)^{2β₀} ≤ 2^{2β₀}Kₙ Lₙ^{-2β₀κ₁}` for `K^f = e^{Lₙ}Lₙ^{-κ₁} ≥ 1`. -/
theorem one_add_Kf_rpow_le (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n)) (hβ0 : 0 < β0) (κ₁ : ℝ)
    (n : ℕ) (hK : 0 < (K n : ℝ)) (hL0 : 0 ≤ L n) (hKf : 1 ≤ affKf L κ₁ n) :
    (1 + affKf L κ₁ n) ^ (2 * β0) ≤ 2 ^ (2 * β0) * ((K n : ℝ) * L n ^ (-(2 * β0 * κ₁))) := by
  have hKf0 : 0 ≤ affKf L κ₁ n := by linarith
  calc (1 + affKf L κ₁ n) ^ (2 * β0) ≤ (2 * affKf L κ₁ n) ^ (2 * β0) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    _ = 2 ^ (2 * β0) * affKf L κ₁ n ^ (2 * β0) := Real.mul_rpow (by norm_num) hKf0
    _ = 2 ^ (2 * β0) * ((K n : ℝ) * L n ^ (-(2 * β0 * κ₁))) := by
        congr 1
        unfold affKf
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hL0 _), ← Real.exp_mul, ← Real.rpow_mul hL0]
        congr 1
        · rw [hL n, Lsc_eq, show Real.log (K n) / (2 * β0) * (2 * β0) = Real.log (K n) by field_simp,
            Real.exp_log hK]
        · ring_nf

/-- **The noise level of (FR2) along the sequence**: with `h = C_hKₙ^{-1/d}`, `κ = κ_m h^d`,
`ν ≤ C_νLₙ^{-2β₀κ₁}`. -/
theorem affNu_le (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n)) (hβ0 : 0 < β0) (κ₁ : ℝ)
    (n : ℕ) (hK : 0 < (K n : ℝ)) (hL0 : 0 ≤ L n) (hKf : 1 ≤ affKf L κ₁ n) {Lχ Ch cf T κm : ℝ}
    (hLχ : 0 < Lχ) (hCh : 0 < Ch) (hcf : 0 < cf) (hT : 0 < T) (hκm : 0 ≤ κm) :
    2 * (Lχ ^ d * 1 ^ 2 * (κm * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) /
        (cf * (1 + affKf L κ₁ n) ^ (-(2 * β0)))) / T ≤
      2 * Lχ ^ d * κm * Ch ^ d * 2 ^ (2 * β0) / (cf * T) * L n ^ (-(2 * β0 * κ₁)) := by
  have hd0 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hpow : (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d = Ch ^ d * (K n : ℝ)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast ((K n : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul hK.le,
      show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
  have hX0 : 0 < (1 + affKf L κ₁ n) ^ (2 * β0) := Real.rpow_pos_of_pos (by linarith) _
  have e : 2 * (Lχ ^ d * 1 ^ 2 * (κm * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) /
        (cf * (1 + affKf L κ₁ n) ^ (-(2 * β0)))) / T =
      2 * Lχ ^ d * κm * Ch ^ d / (cf * T) * (K n : ℝ)⁻¹ * (1 + affKf L κ₁ n) ^ (2 * β0) := by
    rw [hpow, Real.rpow_neg (by linarith)]
    field_simp
  rw [e]
  have hA : 0 ≤ 2 * Lχ ^ d * κm * Ch ^ d / (cf * T) * (K n : ℝ)⁻¹ := by positivity
  calc 2 * Lχ ^ d * κm * Ch ^ d / (cf * T) * (K n : ℝ)⁻¹ * (1 + affKf L κ₁ n) ^ (2 * β0)
      ≤ 2 * Lχ ^ d * κm * Ch ^ d / (cf * T) * (K n : ℝ)⁻¹ *
          (2 ^ (2 * β0) * ((K n : ℝ) * L n ^ (-(2 * β0 * κ₁)))) :=
        mul_le_mul_of_nonneg_left (one_add_Kf_rpow_le L K hL hβ0 κ₁ n hK hL0 hKf) hA
    _ = _ := by field_simp

/-- `Pₙ = φ(Θ_far)`: the raw far set of `affFamilyK_nlbeta_c_box_FR2`. -/
abbrev affPset (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (B : Fin (2 + 1) → ℝ) (n : ℕ) : Set (Fin 3 → ℝ) :=
  (fun θ : (Fin (2 + 1) → ℝ) × P2Vec r =>
    affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1) ''
    affAf η0 ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L B n

set_option maxHeartbeats 4000000 in
/-- **`hFR2` of `affFamilyK_nlbeta_c_box_FR2` from the upper-bracket bound (iii)**, at the lattice step
`sₙ = 2π⌈Lₙ⌉/L_χ`: items (i) (signal at `f₀`, `lem_nlsparse_a` via `nlsparse_rows_band`) and (ii) (noise,
`nlsparse_noise_rows_band`) and all rates proved, for the rows of `lem:nlsparse`(a) built from a taper `χ` and LPR
weights on a separated sub-design (`exists_isLPRWeights_sub`, from the fill distance on `D ⊇ B(c,2r)`). -/
theorem affK_hFR2_of_up (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) {D : Set (EuclideanSpace ℝ (Fin d))} {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (c : EuclideanSpace ℝ (Fin d)) {rr : ℝ} (hrr : 0 < rr) (hχK : ∀ x, x ∉ Metric.closedBall c rr → χ x = 0)
    (hD : Metric.closedBall c (2 * rr) ⊆ D) (m : ℕ) (hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v)
    (hUp : ∃ Cup : ℝ, 0 ≤ Cup ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} (e : Fin k → Fin (K n)), Function.Injective e →
      ∀ u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c rr) (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
        (lprCW d m) (lprKappa d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) m →
      ∀ R : ℕ, nlLsc β0 (K n) ≤ R →
      ∀ p ∈ affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n,
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ Wq τ0 η0 L n (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Cup * L n ^ (-(2 * β0 * κ₁))) :
    ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        AffFR2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n (affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n)
          (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) (2 * Real.pi * (⌈L n⌉₊ : ℕ) / Lχ) (affKf L κ₁ n) H wr cN ε ε' := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by linarith
  have hκ : 0 < 2 * β0 * κ₁ := by linarith
  have hκ₁0 : 0 < κ₁ := by
    by_contra hc; push Not at hc
    have : 2 * β0 * κ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  obtain ⟨C, n₀, hC, HF⟩ := affFR2_of_fplus a ha hdm hmβ Wq τ0 η0 hd hχ hne a0 hLχ h1 hsupp (lprCW d m) m hβm
    (κ₂ := 2 * β0 * κ₁) (κ₁ := κ₁) (Ch := Ch) (ph := 0) hκ hCh hm
  obtain ⟨Cup, hCup, hev⟩ := hUp
  set cf : ℝ := Real.exp τ0 * (max (a η0) 1) ^ (-β0) with hcfdef
  have hcf : 0 < cf := by
    have : 0 < max (a η0) 1 := lt_max_of_lt_right one_pos
    positivity
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  set κm : ℝ := lprKappa d m with hκmdef
  have hκm : 0 ≤ κm := by
    have := one_le_markovConst (d := d) (m := m)
    have : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measureReal_nonneg
    simp only [hκmdef, lprKappa, lprCm]
    positivity
  set Cν : ℝ := 2 * Lχ ^ d * κm * Ch ^ d * 2 ^ (2 * β0) / (cf * tN2 χ) with hCνdef
  have hCν : 0 ≤ Cν := by positivity
  set Rσ : ℝ := σ0sq * Real.exp (B 2 / σ0sq)
  have hRσ : 0 ≤ Rσ := by positivity
  set C2 : ℝ := Cup + C + (σ0sq + Rσ + 1) * Cν with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨C2 ^ 2, 2 * (2 * β0 * κ₁) - 2, by positivity, by linarith, ?_⟩
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hKt : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have E1 : ∀ᶠ n in atTop, 1 ≤ L n := hLt.eventually (eventually_ge_atTop 1)
  have E2 : ∀ᶠ n in atTop, 1 ≤ affKf L κ₁ n := by
    filter_upwards [hLt.eventually (ev_rpow_exp_le (0 + κ₁) 1 (1 / 1) one_pos (by norm_num)), E1] with n hn hn1
    have := le_exp_rpow_of (x := L n) (κ := κ₁) (j := 0) (M := 1) (by linarith) one_pos hn
    rw [Real.rpow_zero, mul_one] at this
    exact this
  have E3 : ∀ᶠ n in atTop, max n₀ 1 ≤ (K n : ℝ) := hKt.eventually (eventually_ge_atTop _)
  have E4 : ∀ᶠ n in atTop, 4 * markovConst d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) < rr := by
    have h0 : Tendsto (fun n => (K n : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp hKt
    have h0' := (h0.const_mul Ch).const_mul (4 * markovConst d m)
    rw [mul_zero, mul_zero] at h0'
    exact (tendsto_order.1 h0').2 rr hrr
  have E5 : ∀ᶠ n in atTop, C2 * L n ^ (-(2 * β0 * κ₁)) < 1 / 20 := by
    have h0 : Tendsto (fun n => L n ^ (-(2 * β0 * κ₁))) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hκ).comp hLt
    have h0' := h0.const_mul C2
    rw [mul_zero] at h0'
    exact (tendsto_order.1 h0').2 _ (by norm_num)
  filter_upwards [E1, E2, E3, E4, E5, hfill, hev] with n hL1 hKf1 hKn hhr hsmall hfn hup
  have hKn1 : (1 : ℝ) ≤ K n := (le_max_right _ _).trans hKn
  have hK0 : 0 < (K n : ℝ) := by linarith
  have hL0 : 0 ≤ L n := by linarith
  have hLn : nlLsc β0 (K n) = L n := by rw [hL n, Lsc_eq]; rfl
  have hKfeq := affKf_eq_nlK L K hL κ₁ n hK0 hL0
  set h : ℝ := Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) with hhdef
  have hh0 : 0 < h := by positivity
  have hball : ∀ x ∈ Metric.closedBall c rr, Metric.closedBall x (4 * markovConst d m * h) ⊆ D := by
    intro x hx y hy
    apply hD
    rw [Metric.mem_closedBall] at hx hy ⊢
    linarith [dist_triangle y x c]
  obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (xd n) hh0 (Metric.closedBall c rr) D
    Metric.isClosed_closedBall.measurableSet hfn hball
  set R : ℕ := ⌈L n⌉₊ with hRdef
  have hR : 0 < R := Nat.ceil_pos.mpr (by linarith)
  have hRL : nlLsc β0 (K n) ≤ R := by rw [hLn]; exact Nat.le_ceil _
  set ρ : ℝ := affRho a η0 d L K ((κ₁ + 2) * d + 4) n with hρdef
  have hC4 : 9 / 2 ≤ affC4 a η0 L n := affC4_ge a η0 L n
  have hρ0 : 0 ≤ ρ := by
    simp only [hρdef, affRho]
    have : 0 ≤ L n ^ (-((κ₁ + 2) * d + 4)) := Real.rpow_nonneg hL0 _
    have : 0 < affC4 a η0 L n := by linarith
    positivity
  have hρ1 : ρ ≤ 1 := by
    simp only [hρdef, affRho]
    have hexp : Real.exp (d * L n) ≤ K n := by
      calc Real.exp (d * L n) ≤ Real.exp (Real.log (K n)) := by
            refine Real.exp_le_exp.2 ?_
            rw [hL n, Lsc_eq]
            have hlog : 0 ≤ Real.log (K n) := Real.log_nonneg hKn1
            rw [mul_div_assoc']
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ = K n := Real.exp_log hK0
    have hq : Real.exp (d * L n) / K n ≤ 1 := (div_le_one hK0).2 hexp
    have hp : L n ^ (-((κ₁ + 2) * d + 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by nlinarith)
    have hq0 : 0 ≤ Real.exp (d * L n) / K n := by positivity
    have hp0 : 0 ≤ L n ^ (-((κ₁ + 2) * d + 4)) := Real.rpow_nonneg hL0 _
    rw [div_le_one (by linarith)]
    calc Real.exp (d * L n) / K n * L n ^ (-((κ₁ + 2) * d + 4)) ≤ 1 * 1 :=
          mul_le_mul hq hp hp0 zero_le_one
      _ ≤ _ := by linarith
  have hnlK : 0 ≤ nlK β0 κ₁ (K n) := by rw [← hKfeq]; linarith
  set ν : ℝ := 2 * (Lχ ^ d * 1 ^ 2 * (κm * h ^ d) /
      (cf * (1 + nlK β0 κ₁ (K n)) ^ (-(2 * β0)))) / tN2 χ with hνdef
  have hν : ν ≤ Cν * L n ^ (-(2 * β0 * κ₁)) := by
    have := affNu_le hd L K hL hβ0 κ₁ n hK0 hL0 hKf1 hLχ hCh hcf htN hκm
    rw [hKfeq] at this
    exact this
  have hν0 : 0 ≤ ν := by
    have : 0 < 1 + nlK β0 κ₁ (K n) := by linarith
    simp only [hνdef]
    positivity
  set Lk : ℝ := L n ^ (-(2 * β0 * κ₁)) with hLkdef
  have hLk0 : 0 ≤ Lk := Real.rpow_nonneg hL0 _
  set ε : ℝ := (Cup + C) * Lk + σ0sq * ν with hεdef
  set ε' : ℝ := (Rσ + 1) * ν with hε'def
  have hP : ∀ p ∈ affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n, 0 ≤ p 2 + ρ ∧ p 2 + ρ ≤ Rσ + 1 := by
    rintro p ⟨θ, hθ, rfl⟩
    have hraw2 : affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2 =
        σ0sq * Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * θ.1 2 / σ0sq) := by
      simp [affRaw]
    show 0 ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2 + ρ ∧
      affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2 + ρ ≤ Rσ + 1
    rw [hraw2]
    constructor
    · positivity
    · have : σ0sq * Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * θ.1 2 /
          σ0sq) ≤ Rσ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hσ.le
        exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hθ.2.1 2)) hσ.le
      linarith
  have hfin := HF L K xd σ0sq hσ n (affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n) ρ e he u
    (Metric.closedBall c rr) h (κm * h ^ d) hW hχK ((le_max_left _ _).trans hKn)
    (by rw [Real.rpow_zero, mul_one]) R hR hRL hnlK H v hH (ε := ε) (ε' := ε') (Rn := Rσ + 1) hP
    (fun p hp S hS => (hup e he u hW R hRL p hp S hS).trans (by
      have : 0 ≤ C * Lk := mul_nonneg hC hLk0
      have : 0 ≤ σ0sq * ν := mul_nonneg hσ.le hν0
      simp only [hεdef]; nlinarith))
    (by rw [hLn]; simp only [hεdef, hε'def]
        have : 0 ≤ Cup * Lk := mul_nonneg hCup hLk0
        have : 0 ≤ (Rσ + 1) * ν := by positivity
        nlinarith)
    le_rfl
  have hsum : ε + ε' ≤ C2 * Lk := by
    have : (σ0sq + Rσ + 1) * ν ≤ (σ0sq + Rσ + 1) * (Cν * Lk) := mul_le_mul_of_nonneg_left hν (by positivity)
    simp only [hεdef, hε'def, hC2def]
    nlinarith
  have hε0 : 0 ≤ ε := by simp only [hεdef]; positivity
  have hε'0 : 0 ≤ ε' := by simp only [hε'def]; positivity
  refine ⟨extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k), tN2 χ / 2, ε, ε', by positivity, hε0, hε'0, by linarith, ?_, ?_⟩
  · calc (ε + ε') ^ 2 ≤ (C2 * Lk) ^ 2 := pow_le_pow_left₀ (by linarith) hsum 2
      _ = C2 ^ 2 * L n ^ (-2 - (2 * (2 * β0 * κ₁) - 2)) := by
        rw [mul_pow, hLkdef, ← Real.rpow_natCast (L n ^ (-(2 * β0 * κ₁))) 2, ← Real.rpow_mul hL0]
        congr 2
        push_cast
        ring
  · rw [hKfeq]
    exact hfin

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c) on `H = {η₀}` with the upper-bracket bound (iii) as the only far-region input**:
`affFamilyK_nlbeta_c_box_FR2` at the lattice step `sₙ = 2π⌈Lₙ⌉/L_χ`, with `hFR2` from `affK_hFR2_of_up` (items (i),
(ii) of (FR2) and all its rates proved). Inputs beyond those of `affFamilyK_nlbeta_c_box_FR2`: `2β₀κ₁ > 1` (paper:
`2β₀κ₁ > 2`), a taper `χ` supported in a cube and in `B(c,r)`, `B(c,2r) ⊆ D`, the LPR degree `m` of
`lem:nlsparse`(a), and (iii). -/
theorem affFamilyK_nlbeta_c_box_up (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hBβ : max (B 0) (B 1) ≤ Wq.h) (hCh : 0 < Ch) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (c : EuclideanSpace ℝ (Fin d)) {rr : ℝ} (hrr : 0 < rr) (hχK : ∀ x, x ∉ Metric.closedBall c rr → χ x = 0)
    (hDc : Metric.closedBall c (2 * rr) ⊆ D) (m : ℕ) (hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v)
    (hUp : ∃ Cup : ℝ, 0 ≤ Cup ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} (e : Fin k → Fin (K n)), Function.Injective e →
      ∀ u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c rr) (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
        (lprCW d m) (lprKappa d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) m →
      ∀ R : ℕ, nlLsc β0 (K n) ≤ R →
      ∀ p ∈ affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n,
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ Wq τ0 η0 L n (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Cup * L n ^ (-(2 * β0 * κ₁)))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hβ0 : 0 < β0 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                          linarith
  have hκ₁0 : 0 ≤ κ₁ := by
    by_contra hc; push Not at hc
    have : 2 * β0 * κ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc.le
    linarith
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hsp : ∀ᶠ n in atTop, 0 < 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ∧
      2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ≤ 4 * Real.pi / Lχ * L n := by
    filter_upwards [hLt.eventually (eventually_ge_atTop 1)] with n hn
    have hc0 : (0 : ℝ) < ((⌈L n⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈L n⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hc1 : ((⌈L n⌉₊ : ℕ) : ℝ) ≤ 2 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L n by linarith)
      linarith
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hLχ]
    nlinarith [Real.pi_pos]
  exact affFamilyK_nlbeta_c_box_FR2 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK'
    hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hBβ hCh hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp H v hH
    (fun _ _ => affK_hFR2_of_up a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hK hCh hfill hB hκ₁ hχ hne a0 hLχ h1 hsupp
      c hrr hχK hDc m hβm hm H v hH hUp) hb hdes

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c) on `H = {η₀}`, (iii) for every taper as the only far-region input**: as
`affFamilyK_nlbeta_c_box_up`, with the taper `χ` and the ball `B(c,r)`, `B(c,2r) ⊆ D`, chosen in the proof
(`exists_taper_ball_cube`, `c ∈ int D`); (iii) is asked for every such taper (as `lem:nlsparse`(a) is stated). -/
theorem affFamilyK_nlbeta_c_box_up' (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hBβ : max (B 0) (B 1) ≤ Wq.h) (hCh : 0 < Ch) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    (m : ℕ) (hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v)
    (hUp : ∀ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a0 : Fin d → ℝ) (Lχ : ℝ) (c : EuclideanSpace ℝ (Fin d)) (rr : ℝ),
      IsTaper χ → (∃ x, χ x ≠ 0) → 0 < Lχ → (∀ x, |χ x| ≤ 1) → Function.support χ ⊆ cube a0 Lχ → 0 < rr →
      (∀ x, x ∉ Metric.closedBall c rr → χ x = 0) → Metric.closedBall c (2 * rr) ⊆ D →
      ∃ Cup : ℝ, 0 ≤ Cup ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} (e : Fin k → Fin (K n)), Function.Injective e →
      ∀ u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c rr) (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
        (lprCW d m) (lprKappa d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) m →
      ∀ R : ℕ, nlLsc β0 (K n) ≤ R →
      ∀ p ∈ affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n,
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ Wq τ0 η0 L n (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Cup * L n ^ (-(2 * β0 * κ₁)))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hrr : 0 < ε / 4 := by positivity
  have hDc : Metric.closedBall c (2 * (ε / 4)) ⊆ D := fun y hy =>
    interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hy))
  obtain ⟨χ, hχ, hne, h1, hsupp, hχK⟩ := exists_taper_ball_cube c hrr
  have hL2 : (0 : ℝ) < 2 * (ε / 4) := by positivity
  exact affFamilyK_nlbeta_c_box_up a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD ⟨c, hc⟩ hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hBβ hCh hκ₁ hχ hne _ hL2 h1 hsupp c hrr hχK hDc m hβm hm H v hH
    (hUp χ _ _ c _ hχ hne hL2 h1 hsupp hrr hχK hDc) hb hdes

end MLEJets.NlBetaW
