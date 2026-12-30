import MLEJets.FarBlockRowsFreq
import MLEJets.NlSparseRatesBUnif
import MLEJets.NlSparseRowsBand

/-!
# `lem:nlsparse`(b) for the rows of (FR2) on the band of (FR3), uniformly over the smoothness

Paper: `supp/tool_far.tex`, `lem:nlsparse`(b) (quasi-uniform designs without noise) in the proof of `cor:far`(b):
the statistic `X_m = ∑_j \bar a_j(sm)Y(t_j)` (`nlRows`) on `𝒦 = bandIdx d (2πR/L) K H`, `K = e^𝓛𝓛^{-κ₁}`,
nominal values `½N₂(χ)g(sm)`. As `nlsparse_rows_band` (for (a)), with `lem_nlsparse_b_band_unif`.

* **`nlsparse_b_rows_unif`**: `C, 𝓛₀` chosen before `b ∈ [b₋, b₊]` and `g` in the class of `lem:nlsparse`(b);
  `‖Δ(D)W_SΣ[g]W_SᵀΔ(D) - I‖ ≤ C(ε^b + 𝓛^{-M})` for every LPR design with `h ≤ ε ≤ ½`, `K ≤ ε/h`, `R ≥ 𝓛`.

No `sorry`, no `axiom`.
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
/-- **`lem:nlsparse`(b) for the rows of (FR2), uniformly over `b ∈ [b₋, b₊]`.** -/
theorem nlsparse_b_rows_unif (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg bm bp cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2)
    (hcf : 0 < cf) (hCf : 0 ≤ Cf) (hMs : 2 * bp + d ≤ M₁) (hMd₁ : (d : ℝ) < M₁) (ha : Mr ≤ a) {M : ℝ}
    (hMd : (d : ℝ) < M) (κ₁ : ℝ) :
    ∃ C x₀, 0 ≤ C ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp → ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg →
      (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
      ∀ {Nn : ℕ} (t : Fin Nn → E) (u : Fin Nn → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε Lsc : ℝ} (R : ℕ) (hR : 0 < R), x₀ ≤ Lsc → h ≤ ε → ε ≤ 1 / 2 → Lsc ≤ R →
      (Lsc ^ κ₁)⁻¹ * Real.exp Lsc ≤ ε / h →
      ∀ (H : Set E) (v : E), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / L) ((Lsc ^ κ₁)⁻¹ * Real.exp Lsc) H,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S * specCov volume t g *
            (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) - 1‖ ≤
        C * (ε ^ b + Lsc ^ (-M)) := by
  obtain ⟨C, x₀, hC, HB⟩ := lem_nlsparse_b_band_unif.{0} (Cg := Cg) CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf
    hMs hMd₁ ha hMd κ₁
  refine ⟨C, x₀, hC, fun b hb1 hb2 g hDR hLG hev hlo hup Nn t u K₁ h κ hW hK₁ hχK hh ε Lsc R hR hx hhε hε hLR
    hKε H v hH S hS => ?_⟩
  obtain ⟨hS1, hS2, hdiv, hhalf, he⟩ := band_nlsparse_set hL hR hH hS
  have htN : 0 ≤ tN2 χ := integral_nonneg fun _ => by positivity
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => (hDR.pos ω).le
  have hgi : Integrable g := integrable_of_power_le hDR.meas hg0 (by linarith) hup
  exact normalized_rows_of_gram (fun k => lcPt d (2 * Real.pi * R / L) k) hDR.meas hg0 hgi hev χ t u L S
    (S.map (smulEmb R hR)) (Finset.equivMap (smulEmb R hR) S) he htN
    (HB b hb1 hb2 g hDR hLG hev hlo hup t u K₁ h κ hW hK₁ hχK hh R hx hhε hε hLR (S.map (smulEmb R hR))
      (fun k hk => (hS1 k hk).trans hKε) hS2 hdiv hhalf)

end GaussianLean.Taper
