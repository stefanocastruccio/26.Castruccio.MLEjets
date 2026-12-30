import MLEJets.W.NlBetaAffUpEv

/-!
# FR2 for `affModelK` on any set of raw far centres

Paper: `supp/tool_far.tex`, proof of `cor:far`(c) ((FR2) from `lem:nlsparse`(a) and the noise rows), for the
affine-link family of `thm:part2`(c). Paper-specific.

`affK_hUp` / `affK_hFR2_of_up` were stated for the centres `affPset B` of a centred box. Their proofs use only
`β − β₀ = p₁ ∈ [−B₁, B₁]` (for (iii)) and `0 ≤ σ_ε² = p₂ ≤ R_σ` (for (ii)). Here the centre sets are arbitrary
(`PS n`) with those two bounds, and the `β` range is asymmetric (`[β₀ − b₋, β₀ + b₊]`, `d < 2(β₀ − b₋)`,
`2(β₀ + b₊) < 2m + 2 + d`):

* **`affK_hUp_gen`**, **`affK_hFR2_of_up_gen`**.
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

set_option maxHeartbeats 8000000 in
/-- **`hUp` of `affFamilyK_nlbeta_c_box_up'_asym`, proved** (FR2 (iii) along the sequence): for a taper `χ` vanishing
off `B̄(c, r)`, when `d < 2(β₀ − B₁)` and `2(β₀ + B₁) < 2m + 2 + d` (any `β`-range `[β₀ − B₁, β₀ + B₁]` with
`β₋ > d/2` and `2β₊ < 2m + 2 + d`: wider than the `B₁ ≤ (β₀ − β_m)/2` of the far-region chain), there is `C_up` such that eventually, for every LPR sub-design weight
`u` (on `B̄(c,r)`, `h = C_hK^{-1/d}`), every `R ≥ 𝓛`, `p ∈ φ(Θ_far)` and `S ⊆ 𝒦`, the normalized bound at `f⁺_p` is
`≤ C_up Lₙ^{-2β₀κ₁}`. -/
theorem affK_hUp_gen (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hL : ∀ n, L n = Lsc β0 (K n)) (hK : Tendsto K atTop atTop) {Ch : ℝ} (hCh : 0 < Ch)
    {blo bhi : ℝ} (hBd : (d : ℝ) < 2 * (β0 - blo))
    {PS : ℕ → Set (Fin 3 → ℝ)} (hPS : ∀ n, ∀ p ∈ PS n, -blo ≤ p 1 ∧ p 1 ≤ bhi) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (c : EuclideanSpace ℝ (Fin d)) {rr : ℝ} (hχK : ∀ x, x ∉ Metric.closedBall c rr → χ x = 0) (m : ℕ)
    (hβmB : 2 * (β0 + bhi) < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v) :
    ∃ Cup : ℝ, 0 ≤ Cup ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} (e : Fin k → Fin (K n)), Function.Injective e →
      ∀ u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c rr) (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
        (lprCW d m) (lprKappa d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) m →
      ∀ R : ℕ, nlLsc β0 (K n) ≤ R →
      ∀ p ∈ PS n,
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
  set γ₂ : ℝ := ((β0 - blo) - d / 2) / 2 with hγ₂
  have hγ₂0 : 0 < γ₂ := by rw [hγ₂]; linarith
  set κ₂ : ℝ := 2 * β0 * κ₁ with hκ₂
  have hκ₂0 : 0 < κ₂ := by linarith
  set κ₃ : ℝ := (κ₁ + 2) * d + 4 with hκ₃
  obtain ⟨C, n₀, hC, HN⟩ := affFplus_up a ha hdm hmβ Wq τ0 η0 hd hχ hne a0 hLχ h1 hsupp (lprCW d m) m
    (ν₁ := β0 - blo) (ν₂ := β0 + bhi) hγ₂0.le (by rw [hγ₂]; linarith) hβmB (Real.exp_pos 1) hκ₂0 hCh hm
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
  obtain ⟨hp1l, hp1u⟩ := hPS n p hp
  have hh : Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
  have key := HN L K xd n ρ p e u (Metric.closedBall c rr) _ _ hW hχK hn₀ hh
    (by linarith) (by linarith) hρ0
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
/-- **`hFR2` of `affFamilyK_nlbeta_c_box_FR2` from the upper-bracket bound (iii)**, at the lattice step
`sₙ = 2π⌈Lₙ⌉/L_χ`: items (i) (signal at `f₀`, `lem_nlsparse_a` via `nlsparse_rows_band`) and (ii) (noise,
`nlsparse_noise_rows_band`) and all rates proved, for the rows of `lem:nlsparse`(a) built from a taper `χ` and LPR
weights on a separated sub-design (`exists_isLPRWeights_sub`, from the fill distance on `D ⊇ B(c,2r)`). -/
theorem affK_hFR2_of_up_gen (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) {D : Set (EuclideanSpace ℝ (Fin d))} {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {PS : ℕ → Set (Fin 3 → ℝ)} {Rσ : ℝ} (hRσ0 : 0 ≤ Rσ)
    (hPS : ∀ n, ∀ p ∈ PS n, 0 ≤ p 2 ∧ p 2 ≤ Rσ) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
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
      ∀ p ∈ PS n,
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
        AffFR2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n (PS n)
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
  have hRσ : 0 ≤ Rσ := hRσ0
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
  have hP : ∀ p ∈ PS n, 0 ≤ p 2 + ρ ∧ p 2 + ρ ≤ Rσ + 1 := fun p hp =>
    ⟨by linarith [(hPS n p hp).1], by linarith [(hPS n p hp).2]⟩
  have hfin := HF L K xd σ0sq hσ n (PS n) ρ e he u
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

end MLEJets.NlBetaW
