import MLEJets.NlBetaAffFR2Parts
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffFarFR13
import MLEJets.NlSparseRowsBand
import MLEJets.NlSparseNoiseRows
import MLEJets.W.MaternNlSparseClass

/-!
# `affModelK`: (FR2) at one `n` from the upper-bracket bound alone ((i) and (ii) of `affFR2_of_parts` discharged)

Paper: `supp/tool_far.tex`, `lem:nlsparse`(a) in the proof of `cor:far`(c), for the affine-link family of
`thm:part2`(c). Paper-specific.

* **`affFR2_of_fplus`**: fix a taper `χ` (support in a cube of side `L_χ`, `|χ| ≤ 1`), the LPR degree `m` and the
  exponents. There are `C, n₀` such that at every `n` with `K_n ≥ n₀`, for LPR weights `u` on an injective sub-design
  `x ∘ e` (scale `h ≤ C_h K_n^{-1/d} 𝓛^{p_h}`, `(W4)` constant `κ`), `R ≥ 𝓛 = nlLsc β₀ K_n`, the rows
  `w = extRows e (\bar a(s·))`, `s = 2πR/L_χ`, `c_N = N₂(χ)/2` and the band scale `K^f = nlK β₀ κ₁ K_n`:
  (i) the signal bound at `f₀` is `ε₀ = C𝓛^{-κ₂}` (`nlsparse_rows_band` + `rowsOn_extRows_specCov`),
  (ii) the noise matrix is `ν = 2L_χ^dκ/(c_f(1+K^f)^{-2β₀}N₂(χ))` (`nlsparse_noise_rows_band` +
  `rowsOn_extRows_gram`), so `AffFR2` follows from the upper-bracket bound (iii) at every `f⁺_p` and
  `ε₀ + σ₀²ν ≤ ε + ε'`, `R_nν ≤ ε'` (`affFR2_of_parts`).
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

set_option maxHeartbeats 1600000 in
/-- **(FR2) at one `n` from the upper-bracket bound**: items (i) (signal at `f₀`) and (ii) (noise) of
`affFR2_of_parts` proved for the rows of `lem:nlsparse`(a) on an LPR sub-design; the input is (iii). -/
theorem affFR2_of_fplus (hd : 1 ≤ d) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) (hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0))) :
    ∃ C n₀ : ℝ, 0 ≤ C ∧ ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
      (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Pset : Set (Fin 3 → ℝ)) (ρ : ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (he : Function.Injective e) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d)))
      (h κ : ℝ), IsLPRWeights (fun i => xd n (e i)) u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → h ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ ph →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β0 (K n) ≤ R → 0 ≤ nlK β0 κ₁ (K n) →
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H v →
      ∀ {ε ε' Rn : ℝ}, (∀ p ∈ Pset, 0 ≤ p 2 + ρ ∧ p 2 + ρ ≤ Rn) →
      (∀ p ∈ Pset, ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 *
            affFplus a ha hdm hmβ Wq τ0 η0 L n ρ p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ Wq τ0 η0 L n ρ p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 *
            affFplus a ha hdm hmβ Wq τ0 η0 L n ρ p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤ ε) →
      C * nlLsc β0 (K n) ^ (-κ₂) + σ0sq * (2 * (Lχ ^ d * 1 ^ 2 * κ /
          (Real.exp τ0 * (max (a η0) 1) ^ (-β0) * (1 + nlK β0 κ₁ (K n)) ^ (-(2 * β0)))) / tN2 χ) ≤ ε + ε' →
      Rn * (2 * (Lχ ^ d * 1 ^ 2 * κ /
          (Real.exp τ0 * (max (a η0) 1) ^ (-β0) * (1 + nlK β0 κ₁ (K n)) ^ (-(2 * β0)))) / tN2 χ) ≤ ε' →
      AffFR2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n Pset ρ (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H
        (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) (tN2 χ / 2) ε ε' := by
  obtain ⟨Cr, hDR, hLG, hev, hlo, hup, hgm, hgi, hg0⟩ := affF0_class a ha hdm hmβ Wq τ0 η0
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hβ : (d : ℝ) < 2 * β0 := by linarith
  have hCr : 0 < Cr := lt_of_lt_of_le one_pos hDR.one_le_Cf
  have hcf : 0 < Real.exp τ0 * (max (a η0) 1) ^ (-β0) := by
    have : 0 < max (a η0) 1 := lt_max_of_lt_right one_pos
    positivity
  obtain ⟨C, n₀, hC, HN⟩ := nlsparse_rows_band hχ hne hd a0 hLχ h1 hsupp hCr (le_refl (2 * β0)) CW m hβ hβm
    (le_refl _) hcf hβ0 le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph)
    (Cf := Real.exp τ0 * (2 / min (a η0) 1) ^ β0)
  refine ⟨C, n₀, hC, ?_⟩
  intro L K xd σ0sq hσ n Pset ρ k e he u K₁ h κ hW hχK hn hh R hR hRL hKf H v hH ε ε' Rn hP h3 hε₀ hε'
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  refine affFR2_of_parts a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n Pset ρ _ _ H _ (tN2 χ / 2)
    (ε₀ := C * nlLsc β0 (K n) ^ (-κ₂)) hP ?_ ?_ ?_ h3 hε₀ hε'
  · have : (0 : ℝ) ≤ Lχ ^ d * 1 ^ 2 * κ / (Real.exp τ0 * (max (a η0) 1) ^ (-β0) *
        (1 + nlK β0 κ₁ (K n)) ^ (-(2 * β0))) := by
      have := hW.kappa_nonneg
      have : 0 < 1 + nlK β0 κ₁ (K n) := by linarith
      positivity
    positivity
  · intro S hS
    rw [rowsOn_extRows_specCov]
    exact HN _ hDR hLG hev hlo hup hgm hgi hg0 (fun i => xd n (e i)) u K₁ h κ hW hχK (K n) hn hh R hR hRL H v hH S hS
  · intro S hS
    rw [rowsOn_extRows_gram he]
    exact nlsparse_noise_rows_band hχ.smooth.continuous hχ.compact (B := 1) h1 a0 hLχ hsupp hW hχK htN _ hg0 hcf
      (by linarith) hKf hlo R hR H v hH S hS

end MLEJets.NlBetaW
