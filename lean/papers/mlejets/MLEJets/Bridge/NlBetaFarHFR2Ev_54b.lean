import MLEJets.Bridge.NlBetaFarHUp_54b
import MLEJets.Bridge.NlBetaFarHBlocks_54b
import MLEJets.Bridge.NlBetaFarFR2Ev_53h

/-!
# `cor:far`(c) over `Θ × H` for a general `NlBetaFamily` — (FR2) along the sequence

Paper: `supp/tool_far.tex`, (FR2) in the proof of `cor:far`(c) with the rates of (c), centres in `Θ × H`
(the copy of 53h's `hFR2_seq_53h`; the class constants are uniform over `Θ' × H'`, `classGe_54b`).

* **`NlBetaAss_52m.hFR2_seqH_54b`** (the `hFR2` input of `blocksEvH_54b`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

set_option maxHeartbeats 8000000 in
/-- **(FR2) for the general family along the sequence, centres in `Θ × H`** (the copy of `hFR2_seq_53h`), on any
centre sets `PSₙ ⊆ ℝ^{q+1+r}` with `ϑ(p) ∈ Θ'`, `η(p) ∈ H'` and `0 ≤ p_e ≤ R_σ`. -/
theorem NlBetaAss_52m.hFR2_seqH_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) {D : Set (EuclideanSpace ℝ (Fin d))} {Ch : ℝ}
    (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {PS : ℕ → Set (Fin (q + 1 + r) → ℝ)} {Rσ : ℝ} (hRσ0 : 0 ≤ Rσ)
    (hPS : ∀ n, ∀ p ∈ PS n, Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) ∧
      jH_54b p (Fin.last q) ≤ Rσ)
    {κ₁ : ℝ} (hκ₁ : 1 < 2 * P.β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (c0 : EuclideanSpace ℝ (Fin d)) {rr : ℝ} (hrr : 0 < rr) (hχK : ∀ x, x ∉ Metric.closedBall c0 rr → χ x = 0)
    (hD : Metric.closedBall c0 (2 * rr) ⊆ D) (m : ℕ) (hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * P.β0) < (m + 1) * (1 / d - 1 / (2 * P.β0)))
    (Hs : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike Hs v) :
    ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        P.GenFR2H_54b L K xd Δ hΔ σ0sq hσ n (PS n)
          (C4H_54b q r C * rhoG_53h d L K ((κ₁ + 2) * d + 4) n) (rhoG_53h d L K ((κ₁ + 2) * d + 4) n)
          (2 * Real.pi * (⌈L n⌉₊ : ℕ) / Lχ) (affKf L κ₁ n) Hs wr cN ε ε' := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hdβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  set κ₂ : ℝ := 2 * P.β0 * κ₁ with hκ₂def
  have hκ : 0 < κ₂ := by linarith
  have hκ₁0 : 0 < κ₁ := by
    by_contra hc; push_neg at hc
    have : 2 * P.β0 * κ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hc := h.c_pos
  have hC := h.C_nonneg_52m
  have hβlo := h.βlo_gt
  obtain ⟨Cn, n₀, hCn, HF⟩ := h.fr2_oneH_54b hd hχ hne a0 hLχ h1 hsupp (lprCW d m) m hβm (κ₂ := κ₂) (κ₁ := κ₁)
    (Ch := Ch) (ph := 0) hκ hCh hm
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  set κm : ℝ := lprKappa d m with hκmdef
  have hκm : 0 ≤ κm := by
    have := one_le_markovConst (d := d) (m := m)
    have : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measureReal_nonneg
    simp only [hκmdef, lprKappa, lprCm]
    positivity
  set Cν : ℝ := 2 * Lχ ^ d * κm * Ch ^ d * 2 ^ (2 * P.β0) / (c * tN2 χ) with hCνdef
  have hCν : 0 ≤ Cν := by positivity
  set C4 : ℝ := C4H_54b q r C
  have hC40 : 0 ≤ C4 := C4H_nonneg_54b hC
  set C2 : ℝ := 2 + 3 * Cn + (σ0sq + Rσ + 1) * Cν with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨C2 ^ 2, 2 * κ₂ - 2, by positivity, by linarith, ?_⟩
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hKt : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  set κ₃ : ℝ := (κ₁ + 2) * d + 4 with hκ₃
  set b : ℝ := 2 * P.β0 - d with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set g2 : ℝ := min 1 (βlo - d / 2) with hg2
  have hg20 : 0 < g2 := lt_min one_pos (by linarith)
  -- eventualities in `x = Lₙ`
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
  have E5 : ∀ᶠ n in atTop, C2 * L n ^ (-κ₂) < 1 / 20 := by
    have h0 : Tendsto (fun n => L n ^ (-κ₂)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hκ).comp hLt
    have h0' := h0.const_mul C2
    rw [mul_zero] at h0'
    exact (tendsto_order.1 h0').2 _ (by norm_num)
  have F2 := hLt.eventually (ev_rpow_exp_le (κ₂ - κ₃) b (1 / (C4 + 1)) hb0 (by positivity))
  have F3 := hLt.eventually (ev_rpow_exp_le (-κ₃) b (min 1 (g2 / (C4 + 1))) hb0
    (lt_min one_pos (by positivity)))
  have F4 := hLt.eventually (ev_rpow_exp_le (1 - κ₃) b (1 / (2 * (C4 + 1))) hb0 (by positivity))
  have F5 : ∀ᶠ n in atTop, Cn * L n ^ (-κ₂) ≤ 1 := by
    have := ((tendsto_rpow_neg_atTop hκ).comp hLt).const_mul Cn
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 1 one_pos |>.mono fun _ h => h.le
  filter_upwards [E1, E2, E3, E4, E5, hfill, affK_hN hβ0 L K hL hK, F2, F3, F4, F5] with n hL1 hKf1 hKn hhr hsmall
    hfn hKN hF2 hF3 hF4 hF5
  set x := L n with hxdef
  have hKn1 : (1 : ℝ) ≤ K n := (le_max_right _ _).trans hKn
  have hK0 : 0 < (K n : ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ x := hx0.le
  have hLn : nlLsc P.β0 (K n) = x := by rw [hxdef, hL n, Lsc_eq]; rfl
  have hKfeq : affKf L κ₁ n = nlK P.β0 κ₁ (K n) := affKf_eq_nlK L K hL κ₁ n hK0 hL0
  set hh : ℝ := Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) with hhdef
  have hh0 : 0 < hh := by positivity
  have hball : ∀ y ∈ Metric.closedBall c0 rr, Metric.closedBall y (4 * markovConst d m * hh) ⊆ D := by
    intro y hy z hz
    apply hD
    rw [Metric.mem_closedBall] at hy hz ⊢
    linarith [dist_triangle z y c0]
  obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (xd n) hh0 (Metric.closedBall c0 rr) D
    Metric.isClosed_closedBall.measurableSet hfn hball
  set R : ℕ := ⌈L n⌉₊ with hRdef
  have hR : 0 < R := Nat.ceil_pos.mpr (by linarith)
  have hRL : nlLsc P.β0 (K n) ≤ R := by rw [hLn]; exact Nat.le_ceil _
  -- the cell width and the bracket exponent
  set ρ : ℝ := rhoG_53h d L K κ₃ n with hρdef
  have hρr : ρ = x ^ (-κ₃) * Real.exp (-b * x) := by
    rw [hρdef, rhoG_53h, hKN]; rw [exp_div_exp_rpow d (2 * P.β0) κ₃ x]
  have hρ0 : 0 ≤ ρ := by rw [hρr]; positivity
  set t : ℝ := C4 * ρ with htdef
  have hC41 : 0 < C4 + 1 := by linarith
  have ht0 : 0 ≤ t := mul_nonneg hC40 hρ0
  have htC : ∀ y : ℝ, 0 ≤ y → ρ ≤ y / (C4 + 1) → t ≤ y := fun y hy hρy => by
    rw [le_div_iff₀ hC41] at hρy
    have : C4 * ρ ≤ (C4 + 1) * ρ := by nlinarith
    simp only [htdef]; nlinarith
  have hρ1 : ρ ≤ 1 := by rw [hρr]; exact hF3.trans (min_le_left _ _)
  have ht1 : t ≤ g2 := htC g2 hg20.le (by rw [hρr]; exact hF3.trans (min_le_right _ _))
  have htx : t ≤ x ^ (-κ₂) := by
    refine htC _ (by positivity) ?_
    rw [hρr]
    have hsplit : x ^ (-κ₃) = x ^ (-κ₂) * x ^ (κ₂ - κ₃) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [hsplit, mul_assoc]
    calc x ^ (-κ₂) * (x ^ (κ₂ - κ₃) * Real.exp (-b * x)) ≤ x ^ (-κ₂) * (1 / (C4 + 1)) :=
          mul_le_mul_of_nonneg_left hF2 (by positivity)
      _ = x ^ (-κ₂) / (C4 + 1) := by ring
  have hxt : (x + 1) * t ≤ 1 := by
    have h2 : x * ρ ≤ 1 / (2 * (C4 + 1)) := by
      rw [hρr]
      have hsplit : x ^ (1 - κ₃) = x * x ^ (-κ₃) := by
        rw [show 1 - κ₃ = 1 + -κ₃ by ring, Real.rpow_add hx0, Real.rpow_one]
      rw [← mul_assoc, ← hsplit]; exact hF4
    have h3 : ρ ≤ 1 / (2 * (C4 + 1)) := by nlinarith
    have : (x + 1) * ρ ≤ 1 / (C4 + 1) := by
      have e : 1 / (2 * (C4 + 1)) + 1 / (2 * (C4 + 1)) = 1 / (C4 + 1) := by field_simp; ring
      nlinarith
    rw [le_div_iff₀ hC41] at this
    simp only [htdef]; nlinarith
  have hnlK : 0 ≤ nlK P.β0 κ₁ (K n) := by rw [← hKfeq]; linarith
  have hDn : (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp 1 := by
    have hKf : affKf L κ₁ n ≤ Real.exp x := by
      unfold affKf
      rw [← hxdef]
      have : x ^ (-κ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have := Real.exp_pos x
      nlinarith
    have hbase : 1 + nlK P.β0 κ₁ (K n) ≤ Real.exp (x + 1) := by
      rw [← hKfeq, Real.exp_add]
      have : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      nlinarith
    calc (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp (x + 1) ^ t := Real.rpow_le_rpow (by linarith) hbase ht0
      _ = Real.exp ((x + 1) * t) := by rw [← Real.exp_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 hxt
  -- the noise rows
  set ν : ℝ := 2 * (Lχ ^ d * 1 ^ 2 * (κm * hh ^ d) /
      (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ with hνdef
  have hν : ν ≤ Cν * x ^ (-κ₂) := by
    have := affNu_le hd L K hL hβ0 κ₁ n hK0 hL0 hKf1 hLχ hCh hc htN hκm
    rw [hKfeq] at this
    exact this
  have hν0 : 0 ≤ ν := by
    have : 0 < 1 + nlK P.β0 κ₁ (K n) := by linarith
    simp only [hνdef]
    positivity
  set Lk : ℝ := x ^ (-κ₂) with hLkdef
  have hLk0 : 0 ≤ Lk := Real.rpow_nonneg hL0 _
  set ε : ℝ := (2 + 3 * Cn) * Lk + σ0sq * ν with hεdef
  set ε' : ℝ := (Rσ + 1) * ν with hε'def
  have hP : ∀ p ∈ PS n, Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) + ρ ∧
      jH_54b p (Fin.last q) + ρ ≤ Rσ + 1 := fun p hp =>
    ⟨(hPS n p hp).1, (hPS n p hp).2.1, by linarith [(hPS n p hp).2.2.1], by linarith [(hPS n p hp).2.2.2]⟩
  have hεt : Real.exp t * (1 + Cn * nlLsc P.β0 (K n) ^ (-κ₂)) - 1 ≤ ε := by
    rw [hLn]
    have hε1 : Cn * Lk ≤ 1 := hF5
    have hexp : Real.exp t ≤ 1 + 2 * t := by
      have h := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t) (by
        rw [abs_of_nonneg ht0]; exact ht1.trans (min_le_left _ _)))
      have : t ^ 2 ≤ t := by nlinarith [ht1.trans (min_le_left _ _)]
      linarith [h.2]
    have ht1' : t ≤ 1 := ht1.trans (min_le_left _ _)
    have hCnLk : 0 ≤ Cn * Lk := mul_nonneg hCn hLk0
    calc Real.exp t * (1 + Cn * Lk) - 1 ≤ (1 + 2 * t) * (1 + Cn * Lk) - 1 := by gcongr
      _ = 2 * t + Cn * Lk + 2 * t * (Cn * Lk) := by ring
      _ ≤ 2 * Lk + Cn * Lk + 2 * (Cn * Lk) := by nlinarith
      _ ≤ ε := by simp only [hεdef]; nlinarith [mul_nonneg hσ.le hν0]
  have hfin := HF L K xd Δ hΔ σ0sq hσ n (PS n) ρ t e he u (Metric.closedBall c0 rr) hh (κm * hh ^ d) hW hχK
    ((le_max_left _ _).trans hKn) (by rw [Real.rpow_zero, mul_one]) R hR hRL hnlK Hs v hH (ε := ε) (ε' := ε')
    (Rn := Rσ + 1) hP ht0 ht1 hDn (by rw [hLn]; exact hF5) hεt
    (by rw [hLn]; simp only [hεdef, hε'def]
        have : 0 ≤ (Rσ + 1) * ν := by positivity
        nlinarith [mul_nonneg hCn hLk0])
    le_rfl
  have hsum : ε + ε' ≤ C2 * Lk := by
    have : (σ0sq + Rσ + 1) * ν ≤ (σ0sq + Rσ + 1) * (Cν * Lk) := mul_le_mul_of_nonneg_left hν (by positivity)
    simp only [hεdef, hε'def, hC2def]
    nlinarith
  have hε0 : 0 ≤ ε := by simp only [hεdef]; positivity
  have hε'0 : 0 ≤ ε' := by simp only [hε'def]; positivity
  refine ⟨extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k), tN2 χ / 2, ε, ε', by positivity, hε0,
    hε'0, by linarith, ?_, ?_⟩
  · calc (ε + ε') ^ 2 ≤ (C2 * Lk) ^ 2 := pow_le_pow_left₀ (by linarith) hsum 2
      _ = C2 ^ 2 * L n ^ (-2 - (2 * κ₂ - 2)) := by
        rw [mul_pow, hLkdef, ← Real.rpow_natCast (x ^ (-κ₂)) 2, ← Real.rpow_mul hL0]
        congr 2
        push_cast
        ring
  · rw [hKfeq]
    exact hfin

end NlBetaFamily

end MLEJets.NlBeta
