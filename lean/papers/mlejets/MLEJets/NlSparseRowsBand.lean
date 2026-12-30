import MLEJets.FarBlockRowsFreq
import MLEJets.NlSparseRates

/-!
# `lem:nlsparse`(a) for the rows of (FR2) on the band of (FR3)

Paper: `supp/tool_far.tex`, (FR2) in the proof of `cor:far`(c): the statistic `X_m = ∑_j \bar a_j(sm)Y(t_j)` on the
frequencies `sm`, `m ∈ 𝒦 = bandIdx d s K H` of (FR3), with `s = 2πR/L`, `K = N_n/M_n` (`nlK`). `lem_nlsparse_a`
bounds the normalized Gram matrix on `R·S ⊆ ℤ^d` (lattice `2πk/L`); `band_nlsparse_set` checks its frequency conditions
(`K/2 ≤ |k| ≤ K`, `R | k`, `k + l ≠ 0` by the half-space) and `normalized_rows_of_gram` transfers the bound to the
normalized covariance of the rows at nominal values `D(m) = ½N₂(χ)g(sm)`.

* **`nlsparse_rows_band`**: for all `n ≥ n₀`, every `g` of the class of `lem_nlsparse_a`, every design with
  `IsLPRWeights`, every `R ≥ 𝓛`, half-space `H` and `S ⊆ 𝒦`:
  `‖Δ(D) W_S Σ[g] W_Sᵀ Δ(D) - I‖ ≤ C𝓛^{-κ₂}` (`C`, `n₀` chosen before `g`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory Matrix GaussianLean.TaperGrid GaussianLean.WeightedL2 GaussianLean
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 800000 in
/-- **`lem:nlsparse`(a) for the rows of (FR2) on the band `𝒦 = bandIdx d (2πR/L) K H` of (FR3).** -/
theorem nlsparse_rows_band {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg β cf Cf a N : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * β ≤ N) (hcf : 0 < cf)
    {bm κ₂ β₀ κ₁ Ch ph : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ β) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hCh : 0 < Ch) (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      Measurable g → Integrable g → (∀ ω, 0 ≤ g ω) →
      ∀ {Nn : ℕ} (t : Fin Nn → E) (u : Fin Nn → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ Ch * n ^ (-(1 / (d : ℝ))) * nlLsc β₀ n ^ ph →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β₀ n ≤ R →
      ∀ (H : Set E) (v : E), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / L) (nlK β₀ κ₁ n) H,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S * specCov volume t g *
            (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) - 1‖ ≤
        C * nlLsc β₀ n ^ (-κ₂) := by
  obtain ⟨C, n₀, hC, HN⟩ := lem_nlsparse_a hχ hne hd a0 hL h1 hsupp hCr ha CW m hβ hβm hN hcf hbm hbβ hκ hβ₀
    hCh hm (Cg := Cg) (Cf := Cf)
  refine ⟨C, n₀, hC, fun g hDR hLG hev hlo hup hgm hgi hg0 Nn t u K₁ h κ hW hχK n hn hh R hR hRL H v hH S hS =>
    ?_⟩
  obtain ⟨hS1, hS2, hdiv, hhalf, he⟩ := band_nlsparse_set hL hR hH hS
  have htN : 0 ≤ tN2 χ := integral_nonneg fun _ => by positivity
  exact normalized_rows_of_gram (fun k => lcPt d (2 * Real.pi * R / L) k) hgm hg0 hgi hev χ t u L S
    (S.map (smulEmb R hR)) (Finset.equivMap (smulEmb R hR) S) he htN
    (HN g hDR hLG hev hlo hup t u K₁ h κ hW hχK n hn hh R hRL (S.map (smulEmb R hR)) hS1 hS2 hdiv hhalf)

end GaussianLean.Taper
