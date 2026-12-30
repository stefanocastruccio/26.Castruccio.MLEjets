import MLEJets.NlSparseRowsBandUnif
import MLEJets.Bridge.NlBetaFarHPaper_54b

/-!
# `lem:nlsparse`(a) and (FR2) at a bandwidth `h ≤ n^{-1/d+δ}`

Paper: `ass:nlregular` has radii `r_n ≤ n^{-1/d+o(1)}`; `nlsparse_rows_band(_tilt)` (and 54b's `fr2_oneH_54b`) allow only a
logarithmic factor. With `β₀' = β₀(1 - δd)` and `n' = n^{1-δd}`: `n'^{1/(2β₀')} = n^{1/(2β₀)}`, so the band and `𝓛` are the
same, and `n'^{-1/d} = n^{-1/d+δ}`; the strict condition `(m+1)(1/d - 1/(2β₀)) > d/(2β₀)` persists for small `δ`.

* `nlLsc_scale_55f`, `nlK_scale_55f`, `exists_delta_55f`;
* `nlsparse_rows_band_loose_55f`, `nlsparse_rows_band_tilt_loose_55f`;
* **`NlBetaAss_52m.fr2_oneH_55f`**: (FR2) at one `n` for weights at any `h ≤ n^{-1/d+δ}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory Matrix GaussianLean.TaperGrid GaussianLean.WeightedL2 GaussianLean Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem nlLsc_scale_55f {β₀ s n : ℝ} (hs : 0 < s) (hn : 0 < n) : nlLsc (β₀ * s) (n ^ s) = nlLsc β₀ n := by
  unfold nlLsc
  rw [Real.log_rpow hn]
  field_simp

theorem nlK_scale_55f {β₀ κ₁ s n : ℝ} (hβ₀ : 0 < β₀) (hs : 0 < s) (hn : 0 < n) :
    nlK (β₀ * s) κ₁ (n ^ s) = nlK β₀ κ₁ n := by
  unfold nlK
  rw [nlLsc_scale_55f hs hn, ← Real.rpow_mul hn.le]
  congr 2
  field_simp

/-- The degree condition of `lem:nlsparse`(a) persists for `β₀(1 - δd)`, `δ > 0` small. -/
theorem exists_delta_55f {m : ℕ} {β₀ : ℝ} (hd : 1 ≤ d) (hβ₀ : 0 < β₀)
    (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < 1 - δ * d ∧
      (d : ℝ) / (2 * (β₀ * (1 - δ * d))) < (m + 1) * (1 / d - 1 / (2 * (β₀ * (1 - δ * d)))) := by
  have hg : ContinuousAt (fun δ : ℝ => 2 * (β₀ * (1 - δ * d))) 0 := by fun_prop
  have hg0 : (fun δ : ℝ => 2 * (β₀ * (1 - δ * d))) 0 ≠ 0 := by
    show 2 * (β₀ * (1 - 0 * (d : ℝ))) ≠ 0
    rw [zero_mul, sub_zero, mul_one]; positivity
  have hc1 : ContinuousAt (fun δ : ℝ => (d : ℝ) / (2 * (β₀ * (1 - δ * d)))) 0 := continuousAt_const.div hg hg0
  have hc2 : ContinuousAt (fun δ : ℝ => ((m : ℝ) + 1) * (1 / d - 1 / (2 * (β₀ * (1 - δ * d))))) 0 :=
    continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.div hg hg0))
  have h1 := hc1.eventually_lt hc2 (by simpa using hm)
  have h2 : ∀ᶠ δ : ℝ in 𝓝 0, 0 < 1 - δ * d := by
    have : ContinuousAt (fun δ : ℝ => 1 - δ * d) 0 := by fun_prop
    exact this.eventually (lt_mem_nhds (by simp))
  have h3 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ0⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and h3).exists
  exact ⟨δ, hδ0, hδ.2, hδ.1⟩

/-- `n^{1-δd} ≥ n₀` for `n ≥ max(n₀,1)^{1/(1-δd)}`, and the bandwidth in terms of `n' = n^{1-δd}`. -/
theorem scale_facts_55f {n₀ s n h δ : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hsδ : s = 1 - δ * d)
    (hn : max n₀ 1 ^ (1 / s) ≤ n) (hh : h ≤ n ^ (-(1 / (d : ℝ)) + δ)) (β₀ : ℝ) :
    0 < n ∧ n₀ ≤ n ^ s ∧ h ≤ 1 * (n ^ s) ^ (-(1 / (d : ℝ))) * nlLsc (β₀ * s) (n ^ s) ^ (0 : ℝ) := by
  have h1 : (0 : ℝ) < max n₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn0 : 0 < n := (Real.rpow_pos_of_pos h1 _).trans_le hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨hn0, ?_, ?_⟩
  · have := Real.rpow_le_rpow (by positivity) hn hs.le
    rw [← Real.rpow_mul h1.le, one_div_mul_cancel hs.ne', Real.rpow_one] at this
    exact (le_max_left _ _).trans this
  · refine hh.trans (le_of_eq ?_)
    rw [Real.rpow_zero, mul_one, one_mul, ← Real.rpow_mul hn0.le, hsδ]
    congr 1; field_simp; ring

set_option maxHeartbeats 800000 in
/-- `nlsparse_rows_band` at a bandwidth `h ≤ n^{-1/d+δ}`. -/
theorem nlsparse_rows_band_loose_55f {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg β cf Cf a N : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * β ≤ N) (hcf : 0 < cf)
    {bm κ₂ β₀ κ₁ δ s : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ β) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hs : 0 < s) (hsδ : s = 1 - δ * d)
    (hm : (d : ℝ) / (2 * (β₀ * s)) < (m + 1) * (1 / d - 1 / (2 * (β₀ * s)))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      Measurable g → Integrable g → (∀ ω, 0 ≤ g ω) →
      ∀ {Nn : ℕ} (t : Fin Nn → E) (u : Fin Nn → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ n ^ (-(1 / (d : ℝ)) + δ) →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β₀ n ≤ R →
      ∀ (H : Set E) (v : E), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / L) (nlK β₀ κ₁ n) H,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S * specCov volume t g *
            (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) - 1‖ ≤
        C * nlLsc β₀ n ^ (-κ₂) := by
  obtain ⟨C, n₀, hC, HN⟩ := nlsparse_rows_band hχ hne hd a0 hL h1 hsupp hCr ha CW m hβ hβm hN hcf hbm hbβ hκ
    (mul_pos hβ₀ hs) one_pos hm (κ₁ := κ₁) (ph := 0) (Cg := Cg) (Cf := Cf)
  refine ⟨C, max n₀ 1 ^ (1 / s), hC, fun g hDR hLG hev hlo hup hgm hgi hg0 Nn t u K₁ h κ hW hχK n hn hh R hR hRL H v
    hH S hS => ?_⟩
  obtain ⟨hn0, hn1, hh1⟩ := scale_facts_55f hd hs hsδ hn hh β₀
  have H := HN g hDR hLG hev hlo hup hgm hgi hg0 t u K₁ h κ hW hχK (n ^ s) hn1 hh1 R hR
    (by rwa [nlLsc_scale_55f hs hn0]) H v hH S (by rwa [nlK_scale_55f hβ₀ hs hn0])
  rwa [nlLsc_scale_55f hs hn0] at H

set_option maxHeartbeats 800000 in
/-- `nlsparse_rows_band_tilt` at a bandwidth `h ≤ n^{-1/d+δ'}`. -/
theorem nlsparse_rows_band_tilt_loose_55f {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg cf Cf a N b₁ b₂ D : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hb₁ : (d : ℝ) < 2 * b₁) (hb₂ : 2 * b₂ < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * b₂ ≤ N) (hcf : 0 < cf)
    (hD : 0 < D)
    {bm κ₂ β₀ κ₁ δ' s : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ b₁) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hs : 0 < s) (hsδ : s = 1 - δ' * d)
    (hm : (d : ℝ) / (2 * (β₀ * s)) < (m + 1) * (1 / d - 1 / (2 * (β₀ * s)))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ β δ : ℝ, b₁ ≤ β → β ≤ b₂ → 0 ≤ δ →
      ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * (β + δ))) ≤ g ω) →
      (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      Measurable g → Integrable g → (∀ ω, 0 ≤ g ω) →
      ∀ {Nn : ℕ} (t : Fin Nn → E) (u : Fin Nn → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ n ^ (-(1 / (d : ℝ)) + δ') →
      (1 + nlK β₀ κ₁ n) ^ (2 * δ) ≤ D →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β₀ n ≤ R →
      ∀ (H : Set E) (v : E), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / L) (nlK β₀ κ₁ n) H,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S * specCov volume t g *
            (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) - 1‖ ≤
        C * nlLsc β₀ n ^ (-κ₂) := by
  obtain ⟨C, n₀, hC, HN⟩ := nlsparse_rows_band_tilt hχ hne hd a0 hL h1 hsupp hCr ha CW m hb₁ hb₂ hN hcf hD hbm hbβ hκ
    (mul_pos hβ₀ hs) one_pos hm (κ₁ := κ₁) (ph := 0) (Cg := Cg) (Cf := Cf)
  refine ⟨C, max n₀ 1 ^ (1 / s), hC, fun β δ hβ1 hβ2 hδ g hDR hLG hev hlo hup hgm hgi hg0 Nn t u K₁ h κ hW hχK n hn
    hh hDn R hR hRL H v hH S hS => ?_⟩
  obtain ⟨hn0, hn1, hh1⟩ := scale_facts_55f hd hs hsδ hn hh β₀
  have H := HN β δ hβ1 hβ2 hδ g hDR hLG hev hlo hup hgm hgi hg0 t u K₁ h κ hW hχK (n ^ s) hn1 hh1
    (by rwa [nlK_scale_55f hβ₀ hs hn0]) R hR (by rwa [nlLsc_scale_55f hs hn0]) H v hH S
    (by rwa [nlK_scale_55f hβ₀ hs hn0])
  rwa [nlLsc_scale_55f hs hn0] at H

end GaussianLean.Taper

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

set_option maxHeartbeats 4000000 in
/-- **(FR2) for the general family at one `n`, centres in `Θ × H`** (`GenFR2H_54b`; the copy of `fr2_one_53h`), for the rows of `lem:nlsparse`(a) built from a taper
`χ` and LPR weights on an injective sub-design, lattice step `s = 2πR/L_χ`, band scale `K^f = nlK β₀ κ₁ Kₙ`,
`c_N = N₂(χ)/2`, upper bracket exponent `t = C₄ρ ≤ min(1, β₋ − d/2)` with `(1+K^f)^t ≤ e`: with
`ν = 2L_χ^dκ/(c(1+K^f)^{-2β₀}N₂(χ))`, the bounds are `ε ≥ e^t(1 + C𝓛^{-κ₂}) − 1`, `ε + ε' ≥ C𝓛^{-κ₂} + σ₀²ν`,
`ε' ≥ R_nν`. -/
theorem NlBetaAss_52m.fr2_oneH_55f (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) (hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d) {κ₂ κ₁ δ s : ℝ} (hκ : 0 < κ₂)
    (hs : 0 < s) (hsδ : s = 1 - δ * d)
    (hm : (d : ℝ) / (2 * (P.β0 * s)) < (m + 1) * (1 / d - 1 / (2 * (P.β0 * s)))) :
    ∃ Cn n₀ : ℝ, 0 ≤ Cn ∧ ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
      (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
      (Pset : Set (Fin (q + 1 + r) → ℝ)) (ρ t : ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (he : Function.Injective e) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d)))
      (hh κ : ℝ), IsLPRWeights (fun i => xd n (e i)) u K₁ hh CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → hh ≤ (K n : ℝ) ^ (-(1 / (d : ℝ)) + δ) →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc P.β0 (K n) ≤ R → 0 ≤ nlK P.β0 κ₁ (K n) →
      ∀ (Hs : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike Hs v →
      ∀ {ε ε' Rn : ℝ}, (∀ p ∈ Pset, Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) + ρ ∧
        jH_54b p (Fin.last q) + ρ ≤ Rn) →
      0 ≤ t → t ≤ min 1 (βlo - d / 2) → (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp 1 →
      Cn * nlLsc P.β0 (K n) ^ (-κ₂) ≤ 1 →
      Real.exp t * (1 + Cn * nlLsc P.β0 (K n) ^ (-κ₂)) - 1 ≤ ε →
      Cn * nlLsc P.β0 (K n) ^ (-κ₂) + σ0sq * (2 * (Lχ ^ d * 1 ^ 2 * κ /
          (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ) ≤ ε + ε' →
      Rn * (2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ) ≤ ε' →
      P.GenFR2H_54b L K xd Δ hΔ σ0sq hσ n Pset t ρ (2 * Real.pi * R / Lχ) (nlK P.β0 κ₁ (K n)) Hs
        (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) (tN2 χ / 2) ε ε' := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hc := h.c_pos
  have hC := h.C_nonneg_52m
  have hcC := h.c_le_C_53h
  have hCc : 0 < C / c := div_pos (lt_of_lt_of_le hc hcC) hc
  have hβlo := h.βlo_gt
  have hβ0r := h.βrange _ h.ϑ0_mem_52m
  rw [P.β0_eq] at hβ0r
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  -- `lem:nlsparse`(a) at the truth
  obtain ⟨C1, n1, hC1, HN1⟩ := nlsparse_rows_band_loose_55f hχ hne hd a0 hLχ h1 hsupp hCc (le_refl (2 * βhi)) CW m
    P.dim_lt (by linarith [hβ0r.2]) (le_refl _) hc hβ0 le_rfl hκ hβ0 hs hsδ hm (κ₁ := κ₁) (Cg := C)
    (Cf := C)
  -- `lem:nlsparse`(a) at the smoothed brackets
  set γ₂ : ℝ := (βlo - d / 2) / 2 with hγ₂
  have hγ₂0 : 0 < γ₂ := by rw [hγ₂]; linarith
  have h2Cc : 0 < 2 * (C / c) := by positivity
  obtain ⟨C2, n2, hC2, HN2⟩ := nlsparse_rows_band_tilt_loose_55f (d := d) hχ hne hd a0 hLχ h1 hsupp (Cr := 2 * (C / c))
    (Mr := 2 * βhi + 1) (Cg := C + 2) (cf := c) (Cf := C * Real.exp 2) (a := 2 * βhi + 1) (N := d + 2 * βhi)
    (b₁ := βlo - γ₂) (b₂ := βhi) (D := Real.exp 1) h2Cc le_rfl CW m (by rw [hγ₂]; linarith) hβm le_rfl hc
    (Real.exp_pos 1) (bm := βlo - γ₂) (by rw [hγ₂]; linarith) le_rfl hκ hβ0 hs hsδ hm (κ₁ := κ₁)
  refine ⟨C1 + C2, max (max n1 n2) 1, by positivity, ?_⟩
  intro L K xd Δ hΔ σ0sq hσ n Pset ρ t k e he u K₁ hh κ hW hχK hn hhK R hR hRL hKf Hs v hH ε ε' Rn hP ht0 ht1 hDn
    hε1 hε hε₀ hε'
  have hn1 : n1 ≤ (K n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n2 ≤ (K n : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hL0 : 0 ≤ nlLsc P.β0 (K n) := by
    unfold nlLsc
    exact div_nonneg (Real.log_nonneg (le_of_max_le_right hn)) (by positivity)
  have hLk0 : 0 ≤ nlLsc P.β0 (K n) ^ (-κ₂) := Real.rpow_nonneg hL0 _
  set ν : ℝ := 2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ with hνdef
  have hν0 : 0 ≤ ν := by
    have := hW.kappa_nonneg
    have : 0 < 1 + nlK P.β0 κ₁ (K n) := by linarith
    simp only [hνdef]; positivity
  -- the truth as a member of the class
  obtain ⟨hDR0, hLG0, hev0, hlo0, hup0, hm0, hi0⟩ := h.classGe_54b P.ϑ0 h.ϑ0_mem_52m P.η0 h.η0_mem'_53h
  rw [P.β0_eq] at hlo0 hup0
  set sp : ℝ := 2 * Real.pi * R / Lχ
  set W := rowsOn (extRows e fun k => nlRows χ u (lcPt d sp k))
  have hnoise : ∀ S ⊆ bandIdx d sp (nlK P.β0 κ₁ (K n)) Hs,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) * (W S * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S)‖ ≤ ν := by
    intro S hS
    simp only [W]
    rw [rowsOn_extRows_gram he]
    exact nlsparse_noise_rows_band hχ.smooth.continuous hχ.compact (B := 1) h1 a0 hLχ hsupp hW hχK htN _
      (fun ω => (Real.exp_pos _).le) hc hβ0.le hKf hlo0 R hR Hs v hH S hS
  intro p hp S hS
  obtain ⟨hpΘ, hpη, hpρ0, hpρ⟩ := hP p hp
  refine ⟨?_, ?_, ?_⟩
  · -- the truth
    simp only [id]
    rw [P.noisyCov_Sig_zero_53h L K xd Δ hΔ σ0sq hσ n]
    refine (normalized_add_noise _ _ σ0sq _).trans ?_
    rw [abs_of_pos hσ]
    have hA : ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) *
        (W S * specCov volume (xd n) P.f0G_53h * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) - 1‖ ≤
        C1 * nlLsc P.β0 (K n) ^ (-κ₂) := by
      simp only [W]
      rw [rowsOn_extRows_specCov]
      exact HN1 _ hDR0 hLG0 hev0 hlo0 hup0 hm0 hi0 (fun ω => (Real.exp_pos _).le) (fun i => xd n (e i)) u K₁ hh κ
        hW hχK (K n) hn1 hhK R hR hRL Hs v hH S hS
    have hB := mul_le_mul_of_nonneg_left (hnoise S hS) hσ.le
    have : C1 * nlLsc P.β0 (K n) ^ (-κ₂) ≤ (C1 + C2) * nlLsc P.β0 (K n) ^ (-κ₂) := by nlinarith
    linarith
  · -- the upper bracket
    obtain ⟨hDR, hLG, hev, hlo, hup, hgm, hg0, hle, hle'⟩ := h.classSH_54b p hpΘ hpη ht0 (ht1.trans (min_le_left _ _))
    have hβp := h.βrange _ hpΘ
    set fs := P.fsH_54b t p
    set fp := P.fplusH_54b t p
    have hfs : Integrable fs := by
      have hI : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
          C * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (Fin.init (jH_54b p) P.iβ - t / 2)))) :=
        (integrable_one_add_norm (by
          rw [finrank_euclideanSpace_fin]
          have := ht1.trans (min_le_right _ _)
          linarith [hβp.1])).const_mul _
      refine hI.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hg0 ω)]; exact hup ω
    have hS' : ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * fs (lcPt d sp k)) S) *
        (W S * specCov volume (xd n) fs * (W S)ᵀ) * nrmDiag (nomOn (fun k => tN2 χ / 2 * fs (lcPt d sp k)) S) - 1‖
        ≤ C2 * nlLsc P.β0 (K n) ^ (-κ₂) := by
      simp only [W]
      rw [rowsOn_extRows_specCov]
      have hDn' : (1 + nlK P.β0 κ₁ (K n)) ^ (2 * (t / 2)) ≤ Real.exp 1 := by
        rw [show 2 * (t / 2) = t by ring]; exact hDn
      exact HN2 (Fin.init (jH_54b p) P.iβ - t / 2) (t / 2) (by have := ht1.trans (min_le_right _ _); linarith [hβp.1])
        (by linarith [hβp.2]) (by linarith) fs hDR hLG hev hlo hup hgm hfs hg0 (fun i => xd n (e i)) u K₁ hh κ hW
        hχK (K n) hn2 hhK hDn' R hR hRL Hs v hH S hS
    have hf0 : ∀ ω, 0 < fp ω := fun ω => mul_pos (P.fH_pos_54b p ω) (Real.exp_pos _)
    have hfpm : Measurable fp := by
      simp only [fp, fplusH_54b, fH_54b]
      exact (Real.measurable_exp.comp (P.meas _ _)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add (measurable_norm.const_add 1).log)))
    have hfp : Integrable fp := hfs.mono' hfpm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 ω).le]; exact hle ω)
    have hε0 : 0 ≤ C2 * nlLsc P.β0 (K n) ^ (-κ₂) := mul_nonneg hC2 hLk0
    have hεC : C2 * nlLsc P.β0 (K n) ^ (-κ₂) ≤ 1 := by nlinarith
    have hquad : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (y : S ⊕ S → ℝ),
        y ⬝ᵥ ((W S * specCov volume (xd n) g * (W S)ᵀ) *ᵥ y) =
          ((W S)ᵀ *ᵥ y) ⬝ᵥ (specCov volume (xd n) g *ᵥ ((W S)ᵀ *ᵥ y)) := by
      intro g y
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have key := norm_nrm_sub_one_le_of_bracket (M := W S * specCov volume (xd n) fp * (W S)ᵀ)
      (M' := W S * specCov volume (xd n) fs * (W S)ᵀ)
      (D := nomOn (fun k => tN2 χ / 2 * fp (lcPt d sp k)) S) (D' := nomOn (fun k => tN2 χ / 2 * fs (lcPt d sp k)) S)
      ?_ ?_ ht0 hε0 hεC ?_ ?_ ?_ ?_ hS'
    · refine key.trans ?_
      have : Real.exp t * (1 + C2 * nlLsc P.β0 (K n) ^ (-κ₂)) ≤ Real.exp t * (1 + (C1 + C2) * nlLsc P.β0 (K n) ^ (-κ₂)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
      linarith
    · show (W S * specCov volume (xd n) fp * (W S)ᵀ)ᴴ = W S * specCov volume (xd n) fp * (W S)ᵀ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, specCov_symm, Matrix.mul_assoc]
    · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
        exact mul_pos (by positivity) (hf0 _)
    · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
        exact mul_le_mul_of_nonneg_left (hle _) (by positivity)
    · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
        exact (mul_le_mul_of_nonneg_left (hle' _) (by positivity)).trans_eq (by simp only [fp, fplusH_54b]; ring)
    · intro y
      rw [hquad, hquad]
      have := (specCov_bracket_of_ratio (xd n) hfp hfs (c := 0) (C := 1) (fun ω => by simp [(hf0 ω).le])
        (fun ω => by rw [one_mul]; exact hle ω) ((W S)ᵀ *ᵥ y)).2
      linarith
    · intro y
      rw [hquad, hquad]
      exact (specCov_bracket_of_ratio (xd n) hfs hfp (c := 0) (fun ω => by
        simpa using (hf0 ω).le.trans (hle ω)) hle' ((W S)ᵀ *ᵥ y)).2
  · -- the noise part
    have e : W S * ((jH_54b p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (W S)ᵀ =
        (jH_54b p (Fin.last q) + ρ) • (W S * (W S)ᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    show ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) *
        (W S * ((jH_54b p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S)‖ ≤ ε'
    rw [e, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpρ0]
    calc (jH_54b p (Fin.last q) + ρ) * _ ≤ Rn * ν := mul_le_mul hpρ (hnoise S hS) (norm_nonneg _) (hpρ0.trans hpρ)
      _ ≤ ε' := hε'

end NlBetaFamily

end MLEJets.NlBeta
