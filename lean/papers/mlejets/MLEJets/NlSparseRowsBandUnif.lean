import MLEJets.NlSparseRowsBand
import MLEJets.NlSparseRatesUnif

/-!
# `lem:nlsparse`(a) with the paper's choices and on the rows of (FR2), uniform over `β ∈ [b₁, b₂]`

* `lem_nlsparse_a_unif`: `lem_nlsparse_a` with `C, n₀` chosen before `β ∈ [b₁, b₂]` and `g`, and the lower power
  bound needed only on `|ω| ≤ K = nlK`.
* `nlsparse_rows_band_unif`: `nlsparse_rows_band` likewise.
* **`nlsparse_rows_band_tilt`**: the same for `g` with a global lower bound of exponent `2(β + δ)`, `δ ≥ 0`, at every
  `n` where `(1 + K)^{2δ} ≤ D` (`D` fixed): the case of the upper bracket `f⁺_p` (lower exponent `2ν`, upper
  `2ν − C₄ρ`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory Matrix GaussianLean.TaperGrid GaussianLean.WeightedL2 GaussianLean
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

universe u

set_option maxHeartbeats 4000000 in
/-- **`lem_nlsparse_a`, uniform over `β ∈ [b₁, b₂]`, lower bound on `|ω| ≤ K` only.** -/
theorem lem_nlsparse_a_unif {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg cf Cf a N b₁ b₂ : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hb₁ : (d : ℝ) < 2 * b₁) (hb₂ : 2 * b₂ < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * b₂ ≤ N) (hcf : 0 < cf)
    {bm κ₂ β₀ κ₁ Ch ph : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ b₁) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hCh : 0 < Ch) (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ β : ℝ, b₁ ≤ β → β ≤ b₂ →
      ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ Ch * n ^ (-(1 / (d : ℝ))) * nlLsc β₀ n ^ ph →
      (∀ ω : E, ‖ω‖ ≤ nlK β₀ κ₁ n → cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) →
      ∀ (R : ℕ), nlLsc β₀ n ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ k ∈ S, ‖lat L k‖ ≤ nlK β₀ κ₁ n) → (∀ k ∈ S, nlK β₀ κ₁ n / 2 ≤ ‖lat L k‖) →
      (∀ k ∈ S, ∀ i, (R : ℤ) ∣ k i) → (∀ k ∈ S, ∀ l ∈ S, k + l ≠ 0) →
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ C * nlLsc β₀ n ^ (-κ₂) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C, hC, hrate⟩ := nlsparse_a_rate_unif.{u} (Cg := Cg) (cf := cf) (Cf := Cf) hχ hne hd a0 hL h1 hsupp hCr
    ha CW m hb₁ hb₂ hN hcf hbm hbβ hκ (M := κ₂ + d + 1) (by linarith) (by linarith)
  obtain ⟨x₀, hx₀1, hch⟩ := nlsparse_a_choices (d := d) m hd hβ₀ hbm hκ hCh hm
  refine ⟨C, Real.exp (2 * β₀ * x₀), hC, fun β hβ1 hβ2 g hf hg hev hgu {ι} _ t u K₁ h κ hW hχK n hn hh hgl R hR S
    hS1 hS2 hdiv hhalf => ?_⟩
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  set x := nlLsc β₀ n with hxdef
  have hx : x₀ ≤ x := by
    have : 2 * β₀ * x₀ ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hn
    simp only [x, nlLsc]; rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨hK1, hlam, hK0, hK0r, hrest⟩ := hch x hx
  have hNn : n ^ (1 / (2 * β₀)) = Real.exp x := by
    rw [Real.rpow_def_of_pos hn0]; congr 1; simp only [x, nlLsc]; ring
  have hKeq : nlK β₀ κ₁ n = (x ^ κ₁)⁻¹ * Real.exp x := by simp only [nlK, hNn, x]
  have hh' : h ≤ Ch * Real.exp (-(2 * β₀ / d) * x) * x ^ ph := by
    refine hh.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hn0]; congr 3; simp only [x, nlLsc]; field_simp
  obtain ⟨hΩ, hlow⟩ := hrest h hW.h_nonneg hh'
  rw [hKeq] at hS1 hS2 hgl
  exact hrate β hβ1 hβ2 g hf hg hev hgu t u K₁ h κ hW hχK R (by linarith) hK1 hgl hlam hΩ hlow hK0 hK0r hR S hS1
    hS2 hdiv hhalf

set_option maxHeartbeats 800000 in
/-- **`nlsparse_rows_band`, uniform over `β ∈ [b₁, b₂]`, lower bound on `|ω| ≤ K` only.** -/
theorem nlsparse_rows_band_unif {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg cf Cf a N b₁ b₂ : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hb₁ : (d : ℝ) < 2 * b₁) (hb₂ : 2 * b₂ < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * b₂ ≤ N) (hcf : 0 < cf)
    {bm κ₂ β₀ κ₁ Ch ph : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ b₁) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hCh : 0 < Ch) (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ β : ℝ, b₁ ≤ β → β ≤ b₂ →
      ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      Measurable g → Integrable g → (∀ ω, 0 ≤ g ω) →
      ∀ {Nn : ℕ} (t : Fin Nn → E) (u : Fin Nn → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ Ch * n ^ (-(1 / (d : ℝ))) * nlLsc β₀ n ^ ph →
      (∀ ω : E, ‖ω‖ ≤ nlK β₀ κ₁ n → cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β₀ n ≤ R →
      ∀ (H : Set E) (v : E), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / L) (nlK β₀ κ₁ n) H,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S * specCov volume t g *
            (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) - 1‖ ≤
        C * nlLsc β₀ n ^ (-κ₂) := by
  obtain ⟨C, n₀, hC, HN⟩ := lem_nlsparse_a_unif hχ hne hd a0 hL h1 hsupp hCr ha CW m hb₁ hb₂ hN hcf hbm hbβ hκ hβ₀
    hCh hm (Cg := Cg) (Cf := Cf) (κ₁ := κ₁) (ph := ph)
  refine ⟨C, n₀, hC, fun β hβ1 hβ2 g hDR hLG hev hup hgm hgi hg0 Nn t u K₁ h κ hW hχK n hn hh hlo R hR hRL H v hH
    S hS => ?_⟩
  obtain ⟨hS1, hS2, hdiv, hhalf, he⟩ := band_nlsparse_set hL hR hH hS
  have htN : 0 ≤ tN2 χ := integral_nonneg fun _ => by positivity
  exact normalized_rows_of_gram (fun k => lcPt d (2 * Real.pi * R / L) k) hgm hg0 hgi hev χ t u L S
    (S.map (smulEmb R hR)) (Finset.equivMap (smulEmb R hR) S) he htN
    (HN β hβ1 hβ2 g hDR hLG hev hup t u K₁ h κ hW hχK n hn hh hlo R hRL (S.map (smulEmb R hR)) hS1 hS2 hdiv hhalf)

/-- The lower bound with exponent `2(β + δ)` gives the lower bound with exponent `2β` on `|ω| ≤ K`, with constant
`c_f/D`, when `(1 + K)^{2δ} ≤ D`. -/
theorem lower_loc_of_tilt {g : E → ℝ} {cf β δ K D : ℝ} (hcf : 0 ≤ cf) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hD : (1 + K) ^ (2 * δ) ≤ D) (hlo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * (β + δ))) ≤ g ω) :
    ∀ ω : E, ‖ω‖ ≤ K → cf / D * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω := by
  intro ω hω
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have hle : (1 + ‖ω‖) ^ (2 * δ) ≤ D :=
    (Real.rpow_le_rpow h1.le (by linarith) (by linarith)).trans hD
  refine le_trans ?_ (hlo ω)
  rw [show -(2 * (β + δ)) = -(2 * β) + -(2 * δ) by ring, Real.rpow_add h1, Real.rpow_neg h1.le (2 * δ)]
  have hp : 0 < (1 + ‖ω‖) ^ (2 * δ) := by positivity
  have hq : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
  calc cf * (1 + ‖ω‖) ^ (-(2 * β)) = cf * ((1 + ‖ω‖) ^ (-(2 * β)) * ((1 + ‖ω‖) ^ (2 * δ))⁻¹) *
        (1 + ‖ω‖) ^ (2 * δ) := by field_simp
    _ ≤ cf * ((1 + ‖ω‖) ^ (-(2 * β)) * ((1 + ‖ω‖) ^ (2 * δ))⁻¹) * D := by gcongr

set_option maxHeartbeats 800000 in
/-- **`lem:nlsparse`(a) on the rows of (FR2) for the tilted class** (upper bracket `f⁺_p`): `g` with the global
lower bound `c_f(1+|ω|)^{-2(β+δ)}`, `δ ≥ 0`, the upper bound `C_f(1+|ω|)^{-2β}`, `β ∈ [b₁, b₂]`, at every `n` with
`(1 + K)^{2δ} ≤ D`, `K = nlK`: the normalized bound `≤ C𝓛^{-κ₂}`, with `C, n₀` chosen before `β, δ, g`. -/
theorem nlsparse_rows_band_tilt {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg cf Cf a N b₁ b₂ D : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hb₁ : (d : ℝ) < 2 * b₁) (hb₂ : 2 * b₂ < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * b₂ ≤ N) (hcf : 0 < cf)
    (hD : 0 < D)
    {bm κ₂ β₀ κ₁ Ch ph : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ b₁) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hCh : 0 < Ch) (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ β δ : ℝ, b₁ ≤ β → β ≤ b₂ → 0 ≤ δ →
      ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * (β + δ))) ≤ g ω) →
      (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      Measurable g → Integrable g → (∀ ω, 0 ≤ g ω) →
      ∀ {Nn : ℕ} (t : Fin Nn → E) (u : Fin Nn → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ Ch * n ^ (-(1 / (d : ℝ))) * nlLsc β₀ n ^ ph →
      (1 + nlK β₀ κ₁ n) ^ (2 * δ) ≤ D →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β₀ n ≤ R →
      ∀ (H : Set E) (v : E), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / L) (nlK β₀ κ₁ n) H,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S * specCov volume t g *
            (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) - 1‖ ≤
        C * nlLsc β₀ n ^ (-κ₂) := by
  obtain ⟨C, n₀, hC, HN⟩ := nlsparse_rows_band_unif hχ hne hd a0 hL h1 hsupp hCr ha CW m hb₁ hb₂ hN
    (div_pos hcf hD) hbm hbβ hκ hβ₀ hCh hm (Cg := Cg) (Cf := Cf) (κ₁ := κ₁) (ph := ph)
  refine ⟨C, max n₀ 1, hC, fun β δ hβ1 hβ2 hδ g hDR hLG hev hlo hup hgm hgi hg0 Nn t u K₁ h κ hW hχK n hn hh hDn
    R hR hRL H v hH S hS => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hK0 : 0 ≤ nlK β₀ κ₁ n := by
    unfold nlK nlLsc
    have : 0 ≤ Real.log n / (2 * β₀) := div_nonneg (Real.log_nonneg hn1) (by positivity)
    have : 0 ≤ n ^ (1 / (2 * β₀)) := by positivity
    have : 0 ≤ (Real.log n / (2 * β₀)) ^ κ₁ := Real.rpow_nonneg (by assumption) _
    positivity
  exact HN β hβ1 hβ2 g hDR hLG hev hup hgm hgi hg0 t u K₁ h κ hW hχK n (le_of_max_le_left hn) hh
    (lower_loc_of_tilt hcf.le hδ hK0 hDn hlo) R hR hRL H v hH S hS

end GaussianLean.Taper
