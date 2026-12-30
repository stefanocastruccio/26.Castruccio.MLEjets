import MLEJets.Bridge.P2CFarHFR2_52w

/-!
# `FarBlockData` for `affModelK` on a far set in `Θ × H`

Paper: `supp/tool_far.tex`, proof of `cor:far`(c), on `𝒫 = Θ × H × S`: (FR1) by cubes in `(raw θ, a(η))`
(`affK_farFR1_H_52w`), (FR2) at the centres (`AffFR2H_52w`), (FR3) separation on the band. The separation is uniform in
`a(η)`: with `y = (p₀+2Lₙp₁) − p₁log(p₃+|ω|²)` (separated by `log_affine_sep`, any `p₃ ≤ 4K²/9`), the centre value is
`x = log(f_p/f₀) = y − β₀log((p₃+|ω|²)/(a(η₀)+|ω|²))`, and the correction is `O(|ω|⁻²) = O(K⁻²)` on the band
(`|min(x²,1) − min(y²,1)| ≤ 3|x−y|`).

* `min_sq_one_le_52w`, `abs_log_add_sub_le_52w`;
* **`affK_blockData_H_52w`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

/-- `min(y²,1) ≤ min((y−e)²,1) + 3E` for `|e| ≤ E ≤ 1`. -/
lemma min_sq_one_le_52w {y e E : ℝ} (he : |e| ≤ E) (hE : E ≤ 1) :
    min (y ^ 2) 1 ≤ min ((y - e) ^ 2) 1 + 3 * E := by
  have hE0 : 0 ≤ E := (abs_nonneg e).trans he
  have hm : ∀ z : ℝ, min (z ^ 2) 1 = (min |z| 1) ^ 2 := fun z => by
    rcases le_total |z| 1 with h | h
    · rw [min_eq_left h, sq_abs, min_eq_left (by nlinarith [abs_nonneg z, sq_abs z])]
    · rw [min_eq_right h, one_pow, min_eq_right (by nlinarith [abs_nonneg z, sq_abs z])]
  rw [hm, hm]
  have h1 : min |y| 1 ≤ min |y - e| 1 + |e| := by
    have : |y| ≤ |y - e| + |e| := by
      calc |y| = |(y - e) + e| := by ring_nf
        _ ≤ |y - e| + |e| := abs_add_le _ _
    rcases le_total |y - e| 1 with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans this
    · rw [min_eq_right h]; linarith [min_le_right |y| 1, abs_nonneg e]
  have h0 : 0 ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
  have h0' : 0 ≤ min |y - e| 1 := le_min (abs_nonneg _) zero_le_one
  have h1' : min |y - e| 1 ≤ 1 := min_le_right _ _
  have he1 : |e| ≤ 1 := he.trans hE
  calc (min |y| 1) ^ 2 ≤ (min |y - e| 1 + |e|) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (min |y - e| 1) ^ 2 + |e| * (2 * min |y - e| 1 + |e|) := by ring
    _ ≤ (min |y - e| 1) ^ 2 + E * 3 := by
        have : 2 * min |y - e| 1 + |e| ≤ 3 := by linarith
        have := abs_nonneg e
        nlinarith
    _ = _ := by ring

/-- `|log(A+t) − log(B+t)| ≤ |A−B|/t` for `A, B ≥ 0`, `t > 0`. -/
lemma abs_log_add_sub_le_52w {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) :
    |Real.log (A + t) - Real.log (B + t)| ≤ |A - B| / t := by
  have hAt : 0 < A + t := by linarith
  have hBt : 0 < B + t := by linarith
  have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → Real.log (X + t) - Real.log (Y + t) ≤ |X - Y| / t := by
    intro X Y hX hY
    have hXt : 0 < X + t := by linarith
    have hYt : 0 < Y + t := by linarith
    rw [← Real.log_div hXt.ne' hYt.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hXt hYt)).trans ?_
    rw [div_sub_one hYt.ne', show X + t - (Y + t) = X - Y by ring]
    calc (X - Y) / (Y + t) ≤ |X - Y| / (Y + t) := div_le_div_of_nonneg_right (le_abs_self _) hYt.le
      _ ≤ |X - Y| / t := div_le_div_of_nonneg_left (abs_nonneg _) ht (by linarith)
  rw [abs_le]
  constructor
  · have := key B A hB hA; rw [abs_sub_comm] at this; linarith
  · exact key A B hA hB

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 3200000 in
/-- **`FarBlockData` for `affModelK` on a far set in `Θ × H`** (as `affK_blockData_raw`, with the cells in the range
`a(η) ∈ [a₋, a₊]`): (FR1) from `affK_farFR1_H_52w`, (FR2) the input `AffFR2H_52w` at the centres, (FR3) from
`log_affine_sep` with the range correction `≤ E_b` (`β₀(a₊+a(η₀))·4/K² ≤ E_b ≤ 1`). -/
theorem affK_blockData_H_52w (hd : 1 ≤ d) :
    ∃ C₀s cs c' Cs : ℝ, 0 < C₀s ∧ 0 < cs ∧ 0 < c' ∧ 0 ≤ Cs ∧
    ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Θfar : Set ((Fin (2 + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty)
    {R₀ R₁ R₁u Rσ alo ahi : ℝ} (hR0 : 0 ≤ R₀) (hR1 : 0 ≤ R₁) (hRβ : R₁ ≤ Wq.h) (halo : 0 < alo)
    (hΘ : ∀ θ ∈ Θfar,
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0| ≤ R₀ ∧
      (-R₁ ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ∧
        affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ≤ R₁u) ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2| ≤ Rσ ∧
      alo ≤ a θ.2 ∧ a θ.2 ≤ ahi)
    {Tτ : ℝ} (hTau : ∀ θ ∈ Θfar,
      affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0 +
        2 * L n * affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ≤ Tτ)
    {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ1 : C4H_52w L n alo ahi (β0 + R₁u) * ρ ≤ 1)
    (hρs : C4H_52w L n alo ahi (β0 + R₁u) * ρ ≤ 2 * (β0 - R₁) - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hσl : ∀ θ ∈ Θfar,
      σlo ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * C4H_52w L n alo ahi (β0 + R₁u) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (Real.exp (τ0 + Tτ) * (2 / min alo 1) ^ (β0 + R₁u) * Real.exp 1 * d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) / (C' * σlo) ≤ n')
    (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H u)
    (Kf sp : ℝ) (hKf1 : 1 ≤ Kf) (hsp : 0 < sp) (hspK : sp ≤ Kf / C₀s) (hspd : √d * sp ≤ Kf / 4)
    (haK : ahi ≤ 4 * Kf ^ 2 / 9) (hKfn : Kf ≤ n')
    {bβ : ℝ} (hbβ0 : 0 ≤ bβ)
    (hbβ : ∀ θ ∈ Θfar,
      bβ ≤ |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1|)
    {c₀ Lb Eb : ℝ} (hEb1 : Eb ≤ 1) (hEb : β0 * (ahi + a η0) * 4 / Kf ^ 2 ≤ Eb)
    (hc₀ : c₀ / Lb ^ 2 + 3 * Eb / 2 ≤ c' * (bandCv d * min ((bβ * Real.log (3 / 2) / 2) ^ 2) 1 -
      Cs * (sp / Kf + 8 * max R₁ R₁u / Kf * sp)))
    (w : (Fin d → ℤ) → Fin (K n) → ℂ) {cN ε ε' : ℝ} (hcN : 0 < cN) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (hε : ε + ε' ≤ 1 / 20)
    (hFR2 : AffFR2H_52w a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n
      (phiH_52w a ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n '' Θfar)
      (C4H_52w L n alo ahi (β0 + R₁u) * ρ) ρ sp Kf H w cN ε ε'),
    ∃ B : FarBlockData ((Fin (2 + 1) → ℝ) × P2Vec r) (Fin 4 → ℤ) (Fin d → ℤ) c₀
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0)
        (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      B.δ = C' * ρ * Real.log n' ∧ B.δ' = 3 * C4H_52w L n alo ahi (β0 + R₁u) * ρ * Real.log n' ∧
      B.ε = ε ∧ B.ε' = ε' ∧
      B.L = Lb ∧ B.K = bandIdx d sp Kf H ∧
      (B.s.card : ℝ) ≤ (4 * max (max R₀ (max R₁ R₁u)) (max Rσ ahi) / ρ + 2) ^ 4 ∧
      cs * Kf ^ d / sp ^ d ≤ 2 * (B.K.card : ℝ) := by
  have hd0 : 0 < d := hd
  obtain ⟨C₀s, cs, Cb, c', Cs, hC₀s, hcs, hCb, hc', hCs, HS⟩ := log_affine_sep (d := d) hd0
  refine ⟨C₀s, cs, c', Cs, hC₀s, hcs, hc', hCs, fun L K xd σ0sq hσ n Θfar hne R₀ R₁ R₁u Rσ alo ahi hR0 hR1 hRβ
    halo hΘ Tτ hTau ρ s hρ hρ1 hρs hs n' C₂ C' Cρ σlo hn hnn hC₂ hσlo hσl hρσ hρn hC' hC'σ hexp hnK H u hH Kf sp
    hKf1 hsp hspK hspd haK hKfn bβ hbβ0 hbβ c₀ Lb Eb hEb1 hEb hc₀ w cN ε ε' hcN h0 h0' hε hFR2 => ?_⟩
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set C4 : ℝ := C4H_52w L n alo ahi (β0 + R₁u) with hC4def
  have hC40 : 0 ≤ C4 := by
    have hR1u : -R₁ ≤ R₁u := by
      obtain ⟨θ, hθ⟩ := hne
      have := (hΘ θ hθ).2.1; linarith
    have hBν : 0 ≤ β0 + R₁u := by have := Wq.pos; have := Wq.lt; linarith
    have h1 : 0 ≤ (β0 + R₁u) / alo := div_nonneg hBν halo.le
    have h2 := Real.log_nonneg (le_max_right ahi 1)
    have h3 := abs_nonneg (L n)
    have h4 := abs_nonneg (Real.log alo)
    simp only [hC4def, C4H_52w, MH_52w]
    have : 0 ≤ 2 * |L n| + |Real.log alo| + Real.log (max ahi 1) + (β0 + R₁u) / alo + 3 := by linarith
    positivity
  obtain ⟨A, hAδ, hAcard, c, hcS, hSp⟩ := affK_farFR1_H_52w a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ n Θfar hne hR0
    hR1 hRβ halo hΘ hTau hρ hρ1 hρs hs hn hnn hC₂ hσlo hσl hρσ hρn hC' hC'σ hexp hnK
  obtain ⟨hcnt, -, hsepL⟩ := HS H u hH Kf sp hKf1 hsp hspK hspd
  have hf0 : ∀ ω : EuclideanSpace ℝ (Fin d), 0 < P.f0 ω := fun ω => Real.exp_pos _
  -- properties of the centres
  have hcprop : ∀ Q, σlo ≤ c Q 2 ∧ bβ ≤ |c Q 1| ∧ |c Q 1| ≤ max R₁ R₁u ∧ alo ≤ c Q 3 ∧ c Q 3 ≤ ahi := fun Q => by
    obtain ⟨θ, hθ, hθc⟩ := hcS Q
    rw [← hθc]
    obtain ⟨e0, e1, e2, e3⟩ := phiH_52w_apply a Δ σ0sq n θ
    rw [e1, e2, e3]
    have h1 := (hΘ θ hθ).2.1
    exact ⟨hσl θ hθ, hbβ θ hθ,
      abs_le.2 ⟨by linarith [le_max_left R₁ R₁u, h1.1], h1.2.trans (le_max_right _ _)⟩,
      (hΘ θ hθ).2.2.2.1, (hΘ θ hθ).2.2.2.2⟩
  have hc3 : ∀ Q, 0 < c Q 3 := fun Q => lt_of_lt_of_le halo (hcprop Q).2.2.2.1
  have hfp : ∀ Q (ω : EuclideanSpace ℝ (Fin d)), 0 < fHPlus_52w τ0 β0 L n (C4 * ρ) (c Q) ω := fun Q ω =>
    fHPlus_pos_52w τ0 β0 L n _ (hc3 Q) ω
  set Kb := bandIdx d sp Kf H
  set D₀ : (Fin d → ℤ) → ℝ := fun k => cN * P.f0 (lcPt d sp k)
  set Dg : (Fin 4 → ℤ) → (Fin d → ℤ) → ℝ := fun Q k => cN * fHPlus_52w τ0 β0 L n (C4 * ρ) (c Q) (lcPt d sp k)
  set Ssig : (Fin 4 → ℤ) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun Q =>
    specCov volume (xd n) (fHPlus_52w τ0 β0 L n (C4 * ρ) (c Q))
  set Sn : (Fin 4 → ℤ) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun Q => (c Q 2 + ρ) • 1
  set xc : (Fin 4 → ℤ) → (Fin d → ℤ) → ℝ := fun Q k =>
    Real.log (fH_52w τ0 β0 L n (c Q) (lcPt d sp k) / P.f0 (lcPt d sp k))
  have hS₀ : ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0).IsHermitian :=
    ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig_pd n 0 η0).isHermitian
  have hSsig : ∀ Q, (Ssig Q).IsHermitian := fun Q => by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Ssig]
    exact specCov_symm _ _
  have hSn : ∀ Q, (Sn Q).PosSemidef := fun Q => by
    have : 0 ≤ c Q 2 + ρ := by linarith [(hcprop Q).1]
    exact Matrix.PosSemidef.one.smul this
  have hsplit : ∀ Q, Ssig Q + Sn Q = A.Sp Q := fun Q => by rw [hSp Q]; rfl
  have hN : ∀ Q, ∀ S ⊆ Kb,
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * @id (Matrix (Fin (K n)) (Fin (K n)) ℝ)
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0) * (rowsOn w S)ᵀ) *
          nrmDiag (nomOn D₀ S) - 1‖ ≤ ε + ε' ∧
      ‖nrmDiag (nomOn (Dg Q) S) * (rowsOn w S * Ssig Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn (Dg Q) S) - 1‖ ≤ ε ∧
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * Sn Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S)‖ ≤ ε' :=
    fun Q S hS => hFR2 (c Q) (hcS Q) S hS
  have hδ' : ∀ Q ∈ A.s, ∀ k ∈ Kb, |Real.log (Dg Q k / D₀ k) - xc Q k| ≤ 3 * C4 * ρ * Real.log n' := by
    intro Q _ k hk
    have hmem := (mem_bandIdx hsp k).1 hk
    have hkn : ‖lcPt d sp k‖ ≤ n' := hmem.1.2.trans hKfn
    have hC4 : 0 ≤ C4 * ρ := mul_nonneg hC40 hρ.le
    exact deltaPrime_fplus hcN hC4 (by rw [hnn]; exact hn) (hf0 _) (fH_pos_52w τ0 β0 L n (hc3 Q) _) hkn
  have hsep : ∀ Q ∈ A.s, c₀ * (2 * Kb.card) / Lb ^ 2 ≤ ∑ k ∈ Kb, min (xc Q k ^ 2) 1 := by
    intro Q _
    obtain ⟨hσQ, hbQ, hRQ, h3l, h3u⟩ := hcprop Q
    set y : (Fin d → ℤ) → ℝ := fun k => (c Q 0 + 2 * L n * c Q 1) - c Q 1 * Real.log (c Q 3 + ‖lcPt d sp k‖ ^ 2)
    set e : (Fin d → ℤ) → ℝ := fun k =>
      β0 * (Real.log (c Q 3 + ‖lcPt d sp k‖ ^ 2) - Real.log (a η0 + ‖lcPt d sp k‖ ^ 2))
    have hx : ∀ k, xc Q k = y k - e k := fun k => by
      simp only [xc, y, e]
      rw [Real.log_div (fH_pos_52w τ0 β0 L n (hc3 Q) _).ne' (hf0 _).ne', log_fH_52w τ0 β0 L n (hc3 Q),
        linkNlBeta_f0, Real.log_mul (Real.exp_pos _).ne' (Part1Lower.maternDens_pos (ha η0) _ _).ne',
        Real.log_exp]
      unfold Part1Lower.maternDens
      rw [Real.log_rpow (by have := ha η0; positivity)]
      ring
    have he : ∀ k ∈ Kb, |e k| ≤ Eb := by
      intro k hk
      have hmem := (mem_bandIdx hsp k).1 hk
      have hK2 : Kf / 2 ≤ ‖lcPt d sp k‖ := hmem.1.1
      have hKf0 : 0 < Kf := by linarith
      have ht : Kf ^ 2 / 4 ≤ ‖lcPt d sp k‖ ^ 2 := by nlinarith
      have ht0 : 0 < ‖lcPt d sp k‖ ^ 2 := lt_of_lt_of_le (by positivity) ht
      have hβ0 : 0 ≤ β0 := by have := Wq.pos; have := Wq.lt; linarith
      have hl := abs_log_add_sub_le_52w (hc3 Q).le (ha η0).le ht0
      have hab : |c Q 3 - a η0| ≤ ahi + a η0 := by
        rw [abs_le]; constructor <;> linarith [ha η0]
      simp only [e]
      rw [abs_mul, abs_of_nonneg hβ0]
      calc β0 * |Real.log (c Q 3 + ‖lcPt d sp k‖ ^ 2) - Real.log (a η0 + ‖lcPt d sp k‖ ^ 2)|
          ≤ β0 * ((ahi + a η0) / (Kf ^ 2 / 4)) := by
            refine mul_le_mul_of_nonneg_left (hl.trans ?_) hβ0
            calc |c Q 3 - a η0| / ‖lcPt d sp k‖ ^ 2 ≤ (ahi + a η0) / ‖lcPt d sp k‖ ^ 2 :=
                  div_le_div_of_nonneg_right hab ht0.le
              _ ≤ (ahi + a η0) / (Kf ^ 2 / 4) :=
                  div_le_div_of_nonneg_left (by linarith [ha η0]) (by positivity) ht
        _ = β0 * (ahi + a η0) * 4 / Kf ^ 2 := by field_simp
        _ ≤ Eb := hEb
    have hEb0 : 0 ≤ Eb := by
      have hβ0 : 0 ≤ β0 := by have := Wq.pos; have := Wq.lt; linarith
      have : 0 ≤ β0 * (ahi + a η0) * 4 / Kf ^ 2 := by
        have := ha η0
        have : 0 ≤ ahi := by linarith
        positivity
      linarith
    have hsum : ∑ k ∈ Kb, min (y k ^ 2) 1 ≤ ∑ k ∈ Kb, min (xc Q k ^ 2) 1 + 3 * Eb * Kb.card := by
      have : ∀ k ∈ Kb, min (y k ^ 2) 1 ≤ min (xc Q k ^ 2) 1 + 3 * Eb := fun k hk => by
        rw [hx k]; exact min_sq_one_le_52w (he k hk) hEb1
      calc ∑ k ∈ Kb, min (y k ^ 2) 1 ≤ ∑ k ∈ Kb, (min (xc Q k ^ 2) 1 + 3 * Eb) := Finset.sum_le_sum this
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hy := hsepL (c Q 0 + 2 * L n * c Q 1) (c Q 1) (c Q 3) (hc3 Q).le (h3u.trans haK)
    have hm0 : 0 ≤ 2 * (Kb.card : ℝ) := by positivity
    have hmin : min ((bβ * Real.log (3 / 2) / 2) ^ 2) 1 ≤ min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 := by
      refine min_le_min_right _ ?_
      have hl : 0 ≤ Real.log (3 / 2) / 2 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2); positivity
      rw [mul_div_assoc, mul_div_assoc, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (c Q 1)]
      exact pow_le_pow_left₀ hbβ0 hbQ 2
    have hrem : Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp) ≤ Cs * (sp / Kf + 8 * max R₁ R₁u / Kf * sp) := by
      refine mul_le_mul_of_nonneg_left ?_ hCs
      have hK0 : 0 < Kf := by linarith
      gcongr
    have hcv : 0 ≤ bandCv d := (bandCv_pos hd0).le
    have hX : c₀ / Lb ^ 2 + 3 * Eb / 2 ≤ c' * (bandCv d * min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 -
        Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp)) := by
      refine hc₀.trans (mul_le_mul_of_nonneg_left ?_ hc'.le)
      have := mul_le_mul_of_nonneg_left hmin hcv
      linarith
    have hy' : c' * (2 * (Kb.card : ℝ)) * (bandCv d * min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 -
        Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp)) ≤ ∑ k ∈ Kb, min (y k ^ 2) 1 := hy
    calc c₀ * (2 * Kb.card) / Lb ^ 2 = 2 * (Kb.card : ℝ) * (c₀ / Lb ^ 2 + 3 * Eb / 2) - 3 * Eb * Kb.card := by
          ring
      _ ≤ 2 * (Kb.card : ℝ) * (c' * (bandCv d * min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 -
          Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp))) - 3 * Eb * Kb.card := by
          have := mul_le_mul_of_nonneg_left hX hm0
          linarith
      _ ≤ ∑ k ∈ Kb, min (y k ^ 2) 1 - 3 * Eb * Kb.card := by nlinarith
      _ ≤ _ := by linarith
  obtain ⟨B, hBs, hBδ, hBδ', hBε, hBε', hBL, hBK⟩ := farBlockData_of_rows (c₀ := c₀) A Ssig Sn hsplit hS₀ hSsig hSn
    w Kb (D₀ := D₀) (Dg := Dg) (fun k => mul_pos hcN (hf0 _)) (fun Q k => mul_pos hcN (hfp _ _)) h0 h0' hε hN xc
    hδ' hsep
  refine ⟨B, hBδ.trans hAδ, hBδ', hBε, hBε', hBL, hBK, ?_, ?_⟩
  · rw [hBs]; exact hAcard
  · rw [hBK]; exact hcnt

end MLEJets.NlBetaW
