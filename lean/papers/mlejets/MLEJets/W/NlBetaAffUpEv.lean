import MLEJets.NlBetaAffUpEv
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffUpSmooth
import MLEJets.W.NlBetaAffFR2EvAsym

/-!
# FR2 (iii) along the sequence: `hUp` of `affFamilyK_nlbeta_c_box_up'_asym` is proved

* `affC4_mul_affRho`: `C₄ρₙ = Lₙ^{-κ₃}e^{-(2β₀-d)Lₙ}` (`Lₙ = log Kₙ/(2β₀)`).
* **`affK_hUp`**: the hypothesis `hUp` (the bound at the upper brackets `f⁺_p`, `p ∈ φ(Θ_far)`, with rate
  `C_upLₙ^{-2β₀κ₁}`), for every admissible taper, when `2(β₀ + B₁) < 2m + 2 + d` (`affFplus_up`).
* **`affFamilyK_nlbeta_c_box_up''_asym`**: `thm:part2`(c) on `H = {η₀}` with no far-region input left.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

theorem affC4_mul_affRho (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n)) (hβ0 : 0 < β0) (κ₃ : ℝ) (n : ℕ)
    (hK : 0 < (K n : ℝ)) :
    affC4 a η0 L n * affRho a η0 d L K κ₃ n = L n ^ (-κ₃) * Real.exp (-(2 * β0 - d) * L n) := by
  have hC4 : 0 < affC4 a η0 L n := by unfold affC4; positivity
  have hKe : (K n : ℝ) = Real.exp (2 * β0 * L n) := by
    rw [hL n, Lsc_eq, show 2 * β0 * (Real.log (K n) / (2 * β0)) = Real.log (K n) by field_simp, Real.exp_log hK]
  unfold affRho
  rw [hKe, mul_div_cancel₀ _ hC4.ne', exp_div_exp_rpow]

set_option maxHeartbeats 8000000 in
/-- **`hUp` of `affFamilyK_nlbeta_c_box_up'_asym`, proved** (FR2 (iii) along the sequence): for a taper `χ` vanishing
off `B̄(c, r)`, when `d < 2(β₀ − B₁)` and `2(β₀ + B₁) < 2m + 2 + d` (any `β`-range `[β₀ − B₁, β₀ + B₁]` with
`β₋ > d/2` and `2β₊ < 2m + 2 + d`: wider than the `B₁ ≤ (β₀ − β_m)/2` of the far-region chain), there is `C_up` such that eventually, for every LPR sub-design weight
`u` (on `B̄(c,r)`, `h = C_hK^{-1/d}`), every `R ≥ 𝓛`, `p ∈ φ(Θ_far)` and `S ⊆ 𝒦`, the normalized bound at `f⁺_p` is
`≤ C_up Lₙ^{-2β₀κ₁}`. -/
theorem affK_hUp (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hL : ∀ n, L n = Lsc β0 (K n)) (hK : Tendsto K atTop atTop) {Ch : ℝ} (hCh : 0 < Ch)
    {B : Fin (2 + 1) → ℝ} (hBd : (d : ℝ) < 2 * (β0 - B 1)) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (c : EuclideanSpace ℝ (Fin d)) {rr : ℝ} (hχK : ∀ x, x ∉ Metric.closedBall c rr → χ x = 0) (m : ℕ)
    (hβmB : 2 * (β0 + B 1) < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v) :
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
          Cup * L n ^ (-(2 * β0 * κ₁)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β0 := by linarith
  have hdβ : (d : ℝ) < 2 * β0 := by linarith
  have hκ₁0 : 0 < κ₁ := by
    by_contra hc; push Not at hc; nlinarith
  set γ₂ : ℝ := ((β0 - B 1) - d / 2) / 2 with hγ₂
  have hγ₂0 : 0 < γ₂ := by rw [hγ₂]; linarith
  set κ₂ : ℝ := 2 * β0 * κ₁ with hκ₂
  have hκ₂0 : 0 < κ₂ := by linarith
  set κ₃ : ℝ := (κ₁ + 2) * d + 4 with hκ₃
  obtain ⟨C, n₀, hC, HN⟩ := affFplus_up a ha hdm hmβ Wq τ0 η0 hd hχ hne a0 hLχ h1 hsupp (lprCW d m) m
    (ν₁ := β0 - B 1) (ν₂ := β0 + B 1) hγ₂0.le (by rw [hγ₂]; linarith) hβmB (Real.exp_pos 1) hκ₂0 hCh hm
    (κ₁ := κ₁) (ph := 0)
  set b : ℝ := 2 * β0 - d with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  -- eventualities in `x = Lₙ`
  have E2 := ev_rpow_exp_le (κ₂ - κ₃) b 1 hb0 one_pos
  have E3 := ev_rpow_exp_le (-κ₃) b (min 1 (2 * γ₂)) hb0 (lt_min one_pos (by linarith))
  have E4 := ev_rpow_exp_le (1 - κ₃) b (1 / 2) hb0 (by norm_num)
  have E5 : ∀ᶠ x : ℝ in atTop, C * x ^ (-κ₂) ≤ 1 := by
    have := ((tendsto_rpow_neg_atTop hκ₂0).const_mul C)
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 1 one_pos |>.mono fun _ h => h.le
  have hKr : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hLt : Tendsto L atTop atTop := by
    have e : L = fun n => Real.log (K n) / (2 * β0) := funext fun n => by rw [hL n, Lsc_eq]
    rw [e]
    exact (Real.tendsto_log_atTop.comp hKr).atTop_div_const (by positivity)
  have hev := (hLt.eventually ((((eventually_ge_atTop (1 : ℝ)).and E2).and E3).and (E4.and E5))).and
    ((hKr.eventually (eventually_ge_atTop n₀)).and (hKr.eventually (eventually_ge_atTop (1 : ℝ))))
  refine ⟨2 + 3 * C, by positivity, hev.mono fun n hn => ?_⟩
  obtain ⟨⟨⟨⟨hx1, hE2⟩, hE3⟩, hE4, hE5⟩, hn₀, hK1⟩ := hn
  intro k e he u hW R hRL p hp S hS
  set x := L n with hxdef
  have hx0 : 0 < x := by linarith
  have hKpos : (0 : ℝ) < K n := by linarith
  have hLn : nlLsc β0 (K n) = x := by rw [hxdef, hL n, Lsc_eq]; rfl
  set ρ := affRho a η0 d L K κ₃ n with hρdef
  have hC4 := affC4_ge a η0 L n
  have ht : affC4 a η0 L n * ρ = x ^ (-κ₃) * Real.exp (-b * x) := by
    rw [hρdef, affC4_mul_affRho a η0 L K hL hβ0 κ₃ n hKpos]
  have hρ0 : 0 ≤ ρ := by
    have h0 : 0 ≤ affC4 a η0 L n * ρ := by rw [ht]; positivity
    by_contra hc; push Not at hc
    have : affC4 a η0 L n * ρ < 0 := mul_neg_of_pos_of_neg (by linarith) hc
    linarith
  set t := affC4 a η0 L n * ρ with htdef
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ min 1 (2 * γ₂) := by rw [ht]; exact hE3
  have htx : t ≤ x ^ (-κ₂) := by
    rw [ht]
    have hsplit : x ^ (-κ₃) = x ^ (-κ₂) * x ^ (κ₂ - κ₃) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [hsplit, mul_assoc]
    have : 0 ≤ x ^ (-κ₂) := by positivity
    calc x ^ (-κ₂) * (x ^ (κ₂ - κ₃) * Real.exp (-b * x)) ≤ x ^ (-κ₂) * 1 :=
          mul_le_mul_of_nonneg_left hE2 this
      _ = x ^ (-κ₂) := mul_one _
  have hxt : (x + 1) * t ≤ 1 := by
    rw [ht]
    have hsplit : x ^ (1 - κ₃) = x * x ^ (-κ₃) := by
      rw [show 1 - κ₃ = 1 + -κ₃ by ring, Real.rpow_add hx0, Real.rpow_one]
    have h2 : x * x ^ (-κ₃) * Real.exp (-b * x) ≤ 1 / 2 := by rw [← hsplit]; exact hE4
    have : 0 ≤ x ^ (-κ₃) * Real.exp (-b * x) := by positivity
    nlinarith
  have hDn : (1 + nlK β0 κ₁ (K n)) ^ t ≤ Real.exp 1 := by
    have hnlK : nlK β0 κ₁ (K n) = affKf L κ₁ n := (affKf_eq_nlK L K hL κ₁ n hKpos hx0.le).symm
    have hKf : affKf L κ₁ n ≤ Real.exp x := by
      unfold affKf
      rw [← hxdef]
      have : x ^ (-κ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      have := Real.exp_pos x
      nlinarith
    have hKf0 : 0 ≤ affKf L κ₁ n := by unfold affKf; positivity
    have hbase : 1 + nlK β0 κ₁ (K n) ≤ Real.exp (x + 1) := by
      rw [hnlK, Real.exp_add]
      have := Real.add_one_le_exp x
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
      nlinarith
    calc (1 + nlK β0 κ₁ (K n)) ^ t ≤ Real.exp (x + 1) ^ t :=
          Real.rpow_le_rpow (by rw [hnlK]; linarith) hbase ht0
      _ = Real.exp ((x + 1) * t) := by rw [← Real.exp_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 hxt
  have hε1 : C * nlLsc β0 (K n) ^ (-κ₂) ≤ 1 := by rw [hLn]; exact hE5
  have hR : 0 < R := by
    have : (1 : ℝ) ≤ R := by rw [hLn] at hRL; linarith
    exact_mod_cast (show (0 : ℝ) < R by linarith)
  obtain ⟨θ, hθ, hθp⟩ := hp
  have hp1 : |p 1| ≤ B 1 := by
    rw [← hθp]
    simpa [affRaw] using hθ.2.1 1
  have hh : Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
  have key := HN L K xd n ρ p e u (Metric.closedBall c rr) _ _ hW hχK hn₀ hh
    (by linarith [(abs_le.1 hp1).1]) (by linarith [(abs_le.1 hp1).2]) hρ0
    (ht1.trans (min_le_right _ _)) hDn hε1 R hR hRL H v hH S hS
  refine key.trans ?_
  rw [hLn]
  set ε := C * x ^ (-κ₂)
  have hε0 : 0 ≤ ε := by positivity
  have hexp : Real.exp t ≤ 1 + 2 * t := by
    have h := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht0]; exact ht1.trans (min_le_left _ _)))
    have : t ^ 2 ≤ t := by nlinarith [ht1.trans (min_le_left _ _)]
    linarith [h.2]
  have hxk : 0 ≤ x ^ (-κ₂) := by positivity
  calc Real.exp t * (1 + ε) - 1 ≤ (1 + 2 * t) * (1 + ε) - 1 := by gcongr
    _ = 2 * t + ε + 2 * t * ε := by ring
    _ ≤ 2 * t + ε + 2 * ε := by nlinarith [ht1.trans (min_le_left _ _)]
    _ ≤ (2 + 3 * C) * x ^ (-κ₂) := by simp only [ε]; nlinarith

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c) on `H = {η₀}` with no far-region input left**: `affFamilyK_nlbeta_c_box_up'_asym` with `hUp`
discharged by `affK_hUp` (FR2 (iii) via the smoothed bracket `f̃⁺_p` and `lem:nlsparse`(a) uniform over the
`β`-range `[β₀ − B₁, β₀ + B₁]`). New hypothesis: `2(β₀ + B₁) < 2m + 2 + d` (the paper assumes the stronger
`2m + 2 + d > 2(β₊ + 1)`). -/
theorem affFamilyK_nlbeta_c_box_up''_asym (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (hBβ : B 1 ≤ Wq.h) (hCh : 0 < Ch) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    (m : ℕ)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v)
    (hβmB : 2 * (β0 + B 1) < 2 * (m : ℝ) + 2 + d)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_up'_asym a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hBβ hCh hκ₁ m (by have := hB 1; linarith) hm H v hH
    (fun χ a0 Lχ c rr hχ hne hL2 h1 hsupp hrr hχK hDc =>
      affK_hUp a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hL hK hCh (by (have := Wq.pos; have := Wq.lt; linarith)) hκ₁ hχ hne a0 hL2 h1 hsupp c hχK m hβmB hm H v hH)
    hb hdes

end MLEJets.NlBetaW
