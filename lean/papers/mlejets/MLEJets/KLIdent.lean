import MLEJets.KLMain
import MLEJets.PaperLemmas
import GaussianLean.Traces.NoiseDirections
import GaussianLean.Traces.TruncationHS
import GaussianLean.GaussianMeasures.KLComparison

/-!
# `prop:kl-ID` (Identifiability at a scale), class 1, matrix form

The proposition merges the bookkeeping of `lem:kl-main`(b)–(d) and `cor:kl-int` used by every identifiability
argument of the paper (`supp/tool_kl.tex`). Setting as in `MLEJets.KLMain`: the representation space is
`ℝ^α ⊕ ℝ^β` (field block `α`, noise block `β`), `Π` the orthogonal projection onto `V`, `R_p = r_p ⊕ r_n I`
(`r_p` symmetric; a multiplication operator is the diagonal case), `E_p = ΠR_pΠ`, `tr(E_p²) = tr((ΠR_pΠ)²)`,
`n = tr Π`, `N = μ(ℝ^d) = tr(Π(1⊕0)Π)` and `∫ r_p² dμ = tr(Π(r_p²⊕0)Π)` (`lem:gdhs`(a), `gd-lem:bessel`).

* (a) `kl_ID_a_core` (the scalar step of the proof: `tr ≥ c₁'Q - C₁'N'r_n² - C₁'`), `kl_ID_a_noise_core` (with
  `lem:kl-main`(c),(d): `kl_combination`), the asymptotic statements `kl_ID_a_noiseless`, `kl_ID_a` (scalar inputs:
  (ID1), (ID2), the noise inequality of `lem:kl-main`(c)) and `kl_ID_a_matrix` (the noise inequality discharged by
  `kl_main_noise_blocks`, `T`, `n`, `N`, `∫r_p²dμ` the matrix quantities); the divergences: `kl_ID_klDiv`
  (`klDiv_multivariateGaussian_comparable`, `lem:kl-main`(a), at the level of `multivariateGaussian`).
* (b) `kl_ID_b`: truncation, `tr(E_p²) ≥ ½tr((E_p^≤)²) - ∫(r_p - r_p^≤)²dμ` (`trace_compress_add_sq_ge`), so the
  conclusion of (a) for `E^≤` gives it for `E` with halved constants.
* (c) `kl_ID_c`: (ID1) with `κ = ½κ_Uϖ⁻¹`, `N' = ϖ#𝒦`, `C₂ = 4(1+C_W²)²C_W⁴/ϖ`, from `cor_kl_int` with `η = ½`; the
  only inputs beyond `cor:kl-int` are the hypotheses of (c) and `‖G̃‖_op ≥ 1` (`γ̃ ≥ 1`; it holds as soon as one model
  vector is a unit vector, `one_le_gammaT`).

Inherited named hypothesis: (c) uses `cor_kl_int`, hence `TvSumBC` (`lem:tv-sum`(b),(c), Fourier/lattice estimates).
Parts (a), (b) are class 1.
-/

namespace GaussianLean.R1

open Matrix Filter Topology

set_option linter.unusedSectionVars false

/-! ## (a): the scalar steps -/

/-- **Proof of `prop:kl-ID`(a), first step** (class 1). From `B ≥ c₁Q - C₁` and (ID1) with `κ ≥ κ₀ > 0`,
`T ≥ (κ₀c₁/2)Q - C₁'N'r_n² - C₁'` with `C₁' = max{2κ₀C₁, C₂}` (`T = tr(E_p²) ≥ 0`). -/
theorem kl_ID_a_core {T Q B κ κ₀ c₁ C₁ C₂ N' rn : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hC₂ : 0 ≤ C₂)
    (hN' : 0 ≤ N') (hT : 0 ≤ T) (hB : c₁ * Q - C₁ ≤ B)
    (hID1 : κ * (B - c₁ * Q / 2 - C₁) - C₂ * N' * rn ^ 2 ≤ T) :
    (κ₀ * c₁ / 2) * Q - max (2 * κ₀ * C₁) C₂ * N' * rn ^ 2 - max (2 * κ₀ * C₁) C₂ ≤ T := by
  set X := B - c₁ * Q / 2 - C₁
  have hN'r : 0 ≤ N' * rn ^ 2 := mul_nonneg hN' (sq_nonneg rn)
  have h1 : κ₀ * X - C₂ * N' * rn ^ 2 ≤ T := by
    rcases le_or_gt 0 X with hX | hX
    · have : κ₀ * X ≤ κ * X := mul_le_mul_of_nonneg_right hκ hX
      linarith
    · have : κ₀ * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ₀.le hX.le
      have : 0 ≤ C₂ * N' * rn ^ 2 := by rw [mul_assoc]; exact mul_nonneg hC₂ hN'r
      linarith
  have hX : c₁ * Q / 2 - 2 * C₁ ≤ X := by simp only [X]; linarith
  have h2 : κ₀ * (c₁ * Q / 2 - 2 * C₁) ≤ κ₀ * X := mul_le_mul_of_nonneg_left hX hκ₀.le
  have h3 : C₂ * N' * rn ^ 2 ≤ max (2 * κ₀ * C₁) C₂ * N' * rn ^ 2 := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN'r
  have h4 : 2 * κ₀ * C₁ ≤ max (2 * κ₀ * C₁) C₂ := le_max_left _ _
  nlinarith

/-- **`prop:kl-ID`(a) with noise, one parameter value** (class 1): the first step and `lem:kl-main`(d)
(`kl_combination`), with `c₁' = κ₀c₁/2`, `C₁' = max{2κ₀C₁, C₂}`, the noise inequality of `lem:kl-main`(c) (`hc`),
`∫r_p²dμ ≤ C₃(Q+1)`, `N ≤ δn/2` (`δ = min{¼, c₁'/(2C₃)}`) and `C₁'N' ≤ n/32`. -/
theorem kl_ID_a_noise_core {T Q B κ κ₀ c₁ C₁ C₂ C₃ N' rn n N I : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hc₁ : 0 < c₁)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) (hN' : 0 ≤ N') (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hn : 0 ≤ n)
    (hB : c₁ * Q - C₁ ≤ B) (hID1 : κ * (B - c₁ * Q / 2 - C₁) - C₂ * N' * rn ^ 2 ≤ T)
    (hc : ∀ δ, 0 < δ → δ ≤ 1 / 4 → (1 / 4) * rn ^ 2 * (n - N / δ) - δ * I ≤ T)
    (hI : I ≤ C₃ * (Q + 1)) (hI0 : 0 ≤ I)
    (hN : N ≤ min (1 / 4) ((κ₀ * c₁ / 2) / (2 * C₃)) * n / 2)
    (hN'n : max (2 * κ₀ * C₁) C₂ * N' ≤ n / 32) :
    ((κ₀ * c₁ / 2) / 4) * Q + n * rn ^ 2 / 32 - (max (2 * κ₀ * C₁) C₂ / 2 + (κ₀ * c₁ / 2) / 4) ≤ T :=
  kl_combination T Q I n N N' rn (κ₀ * c₁ / 2) (max (2 * κ₀ * C₁) C₂) C₃ (by positivity) hC₃ hQ hn
    (kl_ID_a_core hκ₀ hκ hC₂ hN' hT hB hID1) hc hI hI0 hN hN'n

/-! ## (a): the asymptotic statements -/

section Asymptotic

variable {Par : Type*}

/-- **`prop:kl-ID`(a), without noise** (class 1). For parameter sets `Pₙ`, if for large `n` and `p ∈ Pₙ` (ID1) holds
(`Bₙ(p) ≥ c₁Qₙ(p) - C₁` and `tr(E_p²) ≥ κ{Bₙ(p) - ½c₁Qₙ(p) - C₁}` with `κ = κₙ,ₚ ≥ κ₀`), then
`tr(E_p²) ≥ cQₙ(p) - C` for large `n` and `p ∈ Pₙ`. -/
theorem kl_ID_a_noiseless {P : ℕ → Set Par} {T Q B κ : ℕ → Par → ℝ} {κ₀ c₁ C₁ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁)
    (h : ∀ᶠ k in atTop, ∀ p ∈ P k, 0 ≤ T k p ∧ κ₀ ≤ κ k p ∧ c₁ * Q k p - C₁ ≤ B k p ∧
      κ k p * (B k p - c₁ * Q k p / 2 - C₁) ≤ T k p) :
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ P k, c * Q k p - C ≤ T k p := by
  refine ⟨κ₀ * c₁ / 2, by positivity, max (2 * κ₀ * C₁) 0, h.mono fun k hk p hp => ?_⟩
  obtain ⟨hT, hκ, hB, hID⟩ := hk p hp
  have := kl_ID_a_core (N' := 0) (rn := 0) hκ₀ hκ le_rfl le_rfl hT hB (by simpa using hID)
  simpa using this

/-- **`prop:kl-ID`(a), with noise** (class 1, scalar inputs). Inputs, for large `n` and `p ∈ Pₙ`: (ID1) with
`N'ₙ ≥ 0`, `N'ₙ = o(nₙ)`; (ID2): `Nₙ = μ(ℝ^d) = o(nₙ)` and `∫r_p²dμ ≤ C₃(Qₙ(p)+1)`; and the noise inequality of
`lem:kl-main`(c) (`tr(E_p²) ≥ ¼r_n²(n - N/δ) - δ∫r_p²dμ`, `δ ∈ (0,¼]`; proved in matrix form by
`kl_main_noise_blocks`, see `kl_ID_a_matrix`). Then `tr(E_p²) ≥ cQₙ(p) + c nₙ r_n² - C` for large `n` and `p ∈ Pₙ`. -/
theorem kl_ID_a {P : ℕ → Set Par} {T Q B κ rn I : ℕ → Par → ℝ} {nobs N N' : ℕ → ℝ} {κ₀ c₁ C₁ C₂ C₃ : ℝ}
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃)
    (hn : ∀ k, 0 < nobs k) (hN'0 : ∀ k, 0 ≤ N' k)
    (hNo : Tendsto (fun k => N k / nobs k) atTop (𝓝 0)) (hN'o : Tendsto (fun k => N' k / nobs k) atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ p ∈ P k, 0 ≤ T k p ∧ 0 ≤ Q k p ∧ κ₀ ≤ κ k p ∧ c₁ * Q k p - C₁ ≤ B k p ∧
      κ k p * (B k p - c₁ * Q k p / 2 - C₁) - C₂ * N' k * rn k p ^ 2 ≤ T k p ∧
      0 ≤ I k p ∧ I k p ≤ C₃ * (Q k p + 1) ∧
      ∀ δ, 0 < δ → δ ≤ 1 / 4 → (1 / 4) * rn k p ^ 2 * (nobs k - N k / δ) - δ * I k p ≤ T k p) :
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ P k, c * Q k p + c * nobs k * rn k p ^ 2 - C ≤ T k p := by
  set c₁' := κ₀ * c₁ / 2
  set C₁' := max (2 * κ₀ * C₁) C₂
  set δ := min (1 / 4) (c₁' / (2 * C₃))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hC₁' : 0 ≤ C₁' := le_trans hC₂ (le_max_right _ _)
  -- `N ≤ δ n / 2` and `C₁' N' ≤ n/32` eventually
  have hev1 : ∀ᶠ k in atTop, N k ≤ δ * nobs k / 2 := by
    filter_upwards [hNo.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))] with k hk
    rw [div_lt_iff₀ (hn k)] at hk; linarith
  have hev2 : ∀ᶠ k in atTop, C₁' * N' k ≤ nobs k / 32 := by
    filter_upwards [hN'o.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (32 * (C₁' + 1)) by positivity))] with k hk
    rw [div_lt_iff₀ (hn k)] at hk
    have h1 : C₁' * N' k ≤ (C₁' + 1) * N' k := mul_le_mul_of_nonneg_right (by linarith) (hN'0 k)
    have h2 : (C₁' + 1) * N' k ≤ (C₁' + 1) * (1 / (32 * (C₁' + 1)) * nobs k) :=
      mul_le_mul_of_nonneg_left hk.le (by linarith)
    have h3 : (C₁' + 1) * (1 / (32 * (C₁' + 1)) * nobs k) = nobs k / 32 := by field_simp
    linarith
  refine ⟨min (c₁' / 4) (1 / 32), lt_min (by positivity) (by norm_num), C₁' / 2 + c₁' / 4, ?_⟩
  filter_upwards [h, hev1, hev2] with k hk h1 h2 p hp
  obtain ⟨hT, hQ, hκ, hB, hID, hI0, hI, hc⟩ := hk p hp
  have hmain := kl_ID_a_noise_core (N := N k) hκ₀ hκ hc₁ hC₂ hC₃ (hN'0 k) hT hQ (hn k).le hB hID hc hI hI0
    (by rw [mul_div_assoc] at h1 ⊢; exact h1) h2
  have hmain' : c₁' / 4 * Q k p + nobs k * rn k p ^ 2 / 32 - (C₁' / 2 + c₁' / 4) ≤ T k p := hmain
  have hr : 0 ≤ nobs k * rn k p ^ 2 := mul_nonneg (hn k).le (sq_nonneg _)
  have e1 : min (c₁' / 4) (1 / 32) * Q k p ≤ c₁' / 4 * Q k p := mul_le_mul_of_nonneg_right (min_le_left _ _) hQ
  have e2 : min (c₁' / 4) (1 / 32) * nobs k * rn k p ^ 2 ≤ nobs k * rn k p ^ 2 / 32 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (c₁' / 4) (1 / 32 : ℝ)) hr
    calc min (c₁' / 4) (1 / 32) * nobs k * rn k p ^ 2 = min (c₁' / 4) (1 / 32) * (nobs k * rn k p ^ 2) := by ring
      _ ≤ 1 / 32 * (nobs k * rn k p ^ 2) := this
      _ = nobs k * rn k p ^ 2 / 32 := by ring
  linarith

end Asymptotic

/-! ## (a) in matrix form -/

section Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `tr(Π(r²⊕0)Π) ≥ 0` (it is `‖(r⊕0)Π‖²_HS`). -/
lemma trace_proj_sq_block_nonneg (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hPit : Piᵀ = Pi) (rp : Matrix α α ℝ)
    (hrp : rpᵀ = rp) : 0 ≤ (Pi * fromBlocks (rp * rp) 0 0 0 * Pi).trace := by
  set G : Matrix (α ⊕ β) (α ⊕ β) ℝ := fromBlocks rp 0 0 0
  have hG : Gᵀ = G := by simp [G, fromBlocks_transpose, hrp]
  have hGG : G * G = fromBlocks (rp * rp) 0 0 0 := by simp [G, fromBlocks_multiply]
  have h := trace_transpose_mul_self_nonneg (G * Pi)
  rw [transpose_mul, hG, hPit, ← Matrix.mul_assoc, Matrix.mul_assoc Pi G G, hGG] at h
  exact h

variable {a b : ℕ → ℕ} {Par : Type*}

/-- **`prop:kl-ID`(a), with noise, matrix form** (class 1). For each `n`: `Πₙ` an orthogonal projection on
`ℝ^{a n} ⊕ ℝ^{b n}`, and for `p ∈ Pₙ` a symmetric field part `r_p` and a noise level `r_n(p)`; `tr(E_p²)`,
`n = tr Πₙ`, `μ(ℝ^d) = tr(Πₙ(1⊕0)Πₙ)` and `∫r_p²dμ = tr(Πₙ(r_p²⊕0)Πₙ)` are the matrix quantities, so the noise
inequality of `lem:kl-main`(c) is proved (`kl_main_noise_blocks`). Under (ID1) and (ID2),
`tr(E_p²) ≥ cQₙ(p) + c n r_n² - C` for large `n` and `p ∈ Pₙ`. -/
theorem kl_ID_a_matrix {P : ℕ → Set Par} (Pi : ∀ k, Matrix (Fin (a k) ⊕ Fin (b k)) (Fin (a k) ⊕ Fin (b k)) ℝ)
    (hPi : ∀ k, Pi k * Pi k = Pi k) (hPit : ∀ k, (Pi k)ᵀ = Pi k) (hn : ∀ k, 0 < (Pi k).trace)
    (rp : ∀ k, Par → Matrix (Fin (a k)) (Fin (a k)) ℝ) (hrp : ∀ k p, (rp k p)ᵀ = rp k p) (rn : ℕ → Par → ℝ)
    {Q B κ : ℕ → Par → ℝ} {N' : ℕ → ℝ} {κ₀ c₁ C₁ C₂ C₃ : ℝ}
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) (hN'0 : ∀ k, 0 ≤ N' k)
    (hNo : Tendsto (fun k => (Pi k * fromBlocks 1 0 0 0 * Pi k).trace / (Pi k).trace) atTop (𝓝 0))
    (hN'o : Tendsto (fun k => N' k / (Pi k).trace) atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ p ∈ P k, 0 ≤ Q k p ∧ κ₀ ≤ κ k p ∧ c₁ * Q k p - C₁ ≤ B k p ∧
      κ k p * (B k p - c₁ * Q k p / 2 - C₁) - C₂ * N' k * rn k p ^ 2 ≤
        ((Pi k * fromBlocks (rp k p) 0 0 (rn k p • 1) * Pi k) *
          (Pi k * fromBlocks (rp k p) 0 0 (rn k p • 1) * Pi k)).trace ∧
      (Pi k * fromBlocks (rp k p * rp k p) 0 0 0 * Pi k).trace ≤ C₃ * (Q k p + 1)) :
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ P k, c * Q k p + c * (Pi k).trace * rn k p ^ 2 - C ≤
      ((Pi k * fromBlocks (rp k p) 0 0 (rn k p • 1) * Pi k) *
        (Pi k * fromBlocks (rp k p) 0 0 (rn k p • 1) * Pi k)).trace := by
  refine kl_ID_a (T := fun k p => ((Pi k * fromBlocks (rp k p) 0 0 (rn k p • 1) * Pi k) *
      (Pi k * fromBlocks (rp k p) 0 0 (rn k p • 1) * Pi k)).trace)
    (I := fun k p => (Pi k * fromBlocks (rp k p * rp k p) 0 0 0 * Pi k).trace)
    (N := fun k => (Pi k * fromBlocks 1 0 0 0 * Pi k).trace) (B := B) (κ := κ) (C₁ := C₁) hκ₀ hc₁ hC₂ hC₃ hn hN'0 hNo hN'o ?_
  filter_upwards [h] with k hk p hp
  obtain ⟨hQ, hκ, hB, hID, hI⟩ := hk p hp
  have hRt : (fromBlocks (rp k p) 0 0 (rn k p • (1 : Matrix (Fin (b k)) (Fin (b k)) ℝ)))ᵀ =
      fromBlocks (rp k p) 0 0 (rn k p • 1) := by simp [fromBlocks_transpose, hrp]
  exact ⟨trace_compress_sq_nonneg (Pi k) _ (hPit k) hRt, hQ, hκ, hB, hID,
    trace_proj_sq_block_nonneg (Pi k) (hPit k) (rp k p) (hrp k p), hI,
    fun δ hδ0 hδ => kl_main_noise_blocks (Pi k) (rp k p) (rn k p) δ (hPi k) (hPit k) (hrp k p) hδ0 hδ⟩

end Matrix

/-! ## (a): the divergences -/

/-- **`prop:kl-ID`(a), divergences** (class 1, measure level). If `BΣ₀Bᵀ = I`, `BΣ_pBᵀ = diag λ` with
`λᵢ ∈ [c₀,C₀]` (the spectrum of `I + E_p`), and `tr(E_p²) = ∑(λᵢ-1)² ≥ cY - C`, then both Kullback–Leibler
divergences between `N(0,Σ_p)` and `N(0,Σ₀)` are at least `c'Y - C'`, with `c' = mc`, `C' = mC`,
`m = ½ / max{(√C₀+1)², C₀²(√(1/c₀)+1)²}` (`klDiv_multivariateGaussian_comparable`, `lem:kl-main`(a)). -/
theorem kl_ID_klDiv {k : ℕ} (S₀ S₁ B : Matrix (Fin k) (Fin k) ℝ) (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    (hB : IsUnit B) (lam : Fin k → ℝ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlam : ∀ i, c₀ ≤ lam i ∧ lam i ≤ C₀)
    (hB0 : B * S₀ * Bᵀ = 1) (hB1 : B * S₁ * Bᵀ = diagonal lam) {c C Y : ℝ}
    (hT : c * Y - C ≤ ∑ i, (lam i - 1) ^ 2) :
    let m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
    m * c * Y - m * C ≤ (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 S₁)
        (ProbabilityTheory.multivariateGaussian 0 S₀)).toReal ∧
      m * c * Y - m * C ≤ (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 S₀)
        (ProbabilityTheory.multivariateGaussian 0 S₁)).toReal := by
  intro m
  obtain ⟨h1, -, h3, -⟩ := klDiv_multivariateGaussian_comparable S₀ S₁ B h₀ h₁ hB lam hc₀ hlam hB0 hB1
  set T := ∑ i, (lam i - 1) ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hX1 : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
  set M := max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
  have hM : 0 < M := lt_of_lt_of_le hX1 (le_max_left _ _)
  have hmT : m * T ≤ (1 / 2) * T / (Real.sqrt C₀ + 1) ^ 2 ∧
      m * T ≤ (1 / 2) * T / (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) := by
    constructor
    · rw [show m * T = (1 / 2) * T / M by simp only [m, M]; ring]
      exact div_le_div_of_nonneg_left (by positivity) hX1 (le_max_left _ _)
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [T]
      · have hC₀ : 0 < C₀ := lt_of_lt_of_le hc₀ ((hlam ⟨0, hk⟩).1.trans (hlam ⟨0, hk⟩).2)
        rw [show m * T = (1 / 2) * T / M by simp only [m, M]; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
  have hm : 0 ≤ m := by positivity
  have hmY : m * c * Y - m * C ≤ m * T := by
    have := mul_le_mul_of_nonneg_left hT hm; nlinarith
  exact ⟨hmY.trans (hmT.1.trans h1), hmY.trans (hmT.2.trans h3)⟩

/-! ## (b): truncation -/

section Trunc

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **`prop:kl-ID`(b)** (class 1). With `r_p = r_p^≤ + r_p^>` (symmetric field parts) and
`∫(r_p^>)²dμ = tr(Π((r_p^>)²⊕0)Π) ≤ C'`, a bound `tr((E_p^≤)²) ≥ cY - C` for `E_p^≤ = Π(r_p^≤ ⊕ r_n)Π` (the
conclusion of (a) for `r^≤`, with `Y = Qₙ(p) + n r_n²`) gives `tr(E_p²) ≥ (c/2)Y - (C/2 + C')`. -/
theorem kl_ID_b (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hPi : Pi * Pi = Pi) (hPit : Piᵀ = Pi)
    (rle rgt : Matrix α α ℝ) (hle : rleᵀ = rle) (hgt : rgtᵀ = rgt) (rn : ℝ) {c C C' Y : ℝ}
    (hgtC : (Pi * fromBlocks (rgt * rgt) 0 0 0 * Pi).trace ≤ C')
    (hT : c * Y - C ≤ (Pi * fromBlocks rle 0 0 (rn • 1) * Pi * (Pi * fromBlocks rle 0 0 (rn • 1) * Pi)).trace) :
    (c / 2) * Y - (C / 2 + C') ≤
      (Pi * fromBlocks (rle + rgt) 0 0 (rn • 1) * Pi * (Pi * fromBlocks (rle + rgt) 0 0 (rn • 1) * Pi)).trace := by
  have e : fromBlocks (rle + rgt) 0 0 (rn • (1 : Matrix β β ℝ)) =
      fromBlocks rle 0 0 (rn • 1) + fromBlocks rgt 0 0 0 := by
    rw [fromBlocks_add]; simp
  have hGG : fromBlocks rgt 0 0 0 * fromBlocks rgt 0 0 (0 : Matrix β β ℝ) = fromBlocks (rgt * rgt) 0 0 0 := by
    simp [fromBlocks_multiply]
  have hR : (fromBlocks rle 0 0 (rn • (1 : Matrix β β ℝ)))ᵀ = fromBlocks rle 0 0 (rn • 1) := by
    simp [fromBlocks_transpose, hle]
  have hG : (fromBlocks rgt 0 0 (0 : Matrix β β ℝ))ᵀ = fromBlocks rgt 0 0 0 := by simp [fromBlocks_transpose, hgt]
  have h := trace_compress_add_sq_ge Pi _ _ hPi hPit hR hG
  rw [hGG] at h
  rw [e]
  linarith

end Trunc

/-! ## (c): tapered test vectors -/

section Taper

variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype K]

/-- `‖G̃‖_op ≥ 1` when one model vector is a unit vector (the diagonal of `G̃` is `1`). -/
lemma one_le_gammaT (ut : K → α → ℝ) (γt : ℝ) (k₀ : K) (hk₀ : ut k₀ ⬝ᵥ ut k₀ = 1)
    (hGt : ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2) : 1 ≤ γt := by
  classical
  have h := hGt (Pi.single k₀ 1)
  have e1 : ∑ k, (Pi.single k₀ (1 : ℝ) : K → ℝ) k • ut k = ut k₀ := by
    rw [Fintype.sum_eq_single k₀ (fun l hl => by simp [hl])]; simp
  have e2 : ∑ k, (Pi.single k₀ (1 : ℝ) : K → ℝ) k ^ 2 = 1 := by
    rw [Fintype.sum_eq_single k₀ (fun l hl => by simp [hl])]; simp
  rw [e1, e2, hk₀] at h; linarith

lemma kappaU_le_one {εW εU γt : ℝ} (hεW : 0 ≤ εW) (hεU : 0 ≤ εU) (hγt : 1 ≤ γt) : kappaU εW εU γt ≤ 1 := by
  have h1 : 1 ≤ Real.sqrt γt := by rw [Real.one_le_sqrt]; exact hγt
  have h2 : 1 ≤ (Real.sqrt γt + εU + εW) ^ 2 := by nlinarith
  have h3 : 1 ≤ (1 + εW ^ 2) ^ 2 := by nlinarith [sq_nonneg εW]
  unfold kappaU
  calc ((1 + εW ^ 2) ^ 2)⁻¹ * ((Real.sqrt γt + εU + εW) ^ 2)⁻¹ ≤ 1 * 1 :=
        mul_le_mul (inv_le_one_of_one_le₀ h3) (inv_le_one_of_one_le₀ h2) (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- **`prop:kl-ID`(c)** (class 2: inherits `TvSumBC`, `lem:tv-sum`(b),(c), from `cor_kl_int`). With the test vectors of
`cor:kl-int` (structure of `lem:tv-generic`, model vectors with `‖G̃‖_op ≤ γ̃`, `γ̃ ≥ 1`), `ε_W ≤ C_W` and
`E_lat + 8(1+C_W²)²E_diag ≤ ½c₁Q + C₁`, the inequality of (ID1) holds with `κ = ½κ_Uϖ⁻¹`, `N' = ϖ#𝒦`,
`C₂ = 4(1+C_W²)²C_W⁴/ϖ` and the band integral `B = Iint = ∫_{ρ≤|ω|≤K} r_p²`:
`tr(E_p²) ≥ κ{B - ½c₁Q - C₁} - C₂N'r_n²`. (The proof: `cor_kl_int` with `η = ½`, `(1+ε_W²)² ≤ (1+C_W²)²`,
`κ_U ≤ 1`.) -/
theorem kl_ID_c (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : Pi * Pi = Pi) (hPt : Piᵀ = Pi)
    (gp : Matrix α α ℝ) (hgp : gpᵀ = gp) (cp rn : ℝ)
    (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW εU γt : ℝ)
    (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k ≤ 1) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hV : ∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k))
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (hεW : 0 ≤ εW) (hεU : 0 ≤ εU) (hγt : 1 ≤ γt)
    (hGt : ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2)
    (hUt : ∀ c : K → ℝ, (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2)
    (gval : K → ℝ) (ϖ Iint Elat Ediag : ℝ) (hϖ : 0 < ϖ)
    (hTv : TvSumBC ϖ (fun k => u k ⬝ᵥ (gp *ᵥ u k)) gval (fun k => cp + gval k) Iint Elat Ediag)
    {CW c₁ C₁ Q : ℝ} (hCW : εW ≤ CW) (hE : Elat + 8 * (1 + CW ^ 2) ^ 2 * Ediag ≤ c₁ * Q / 2 + C₁) :
    (1 / 2 * kappaU εW εU γt * ϖ⁻¹) * (Iint - c₁ * Q / 2 - C₁) -
        (4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ) * (ϖ * Fintype.card K) * rn ^ 2 ≤
      (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace := by
  have hcor := cor_kl_int Pi hP hPt gp hgp cp rn r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU
    (by linarith) hGt hUt gval ϖ Iint Elat Ediag hϖ hTv (1 / 2) (by norm_num) (by norm_num)
  refine le_trans ?_ hcor
  set κU := kappaU εW εU γt
  have hκU0 : 0 ≤ κU := by unfold κU kappaU; positivity
  have hκU1 : κU ≤ 1 := kappaU_le_one hεW hεU hγt
  have hEd : 0 ≤ Ediag := le_trans (mul_nonneg hϖ.le (Finset.sum_nonneg fun k _ => sq_nonneg _)) hTv.diag
  have hw1 : (1 + εW ^ 2) ^ 2 ≤ (1 + CW ^ 2) ^ 2 := by
    have : εW ^ 2 ≤ CW ^ 2 := pow_le_pow_left₀ hεW hCW 2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hw4 : εW ^ 4 ≤ CW ^ 4 := pow_le_pow_left₀ hεW hCW 4
  have hA : 0 < (1 + εW ^ 2) ^ 2 := by positivity
  set A := (1 + εW ^ 2) ^ 2
  set A' := (1 + CW ^ 2) ^ 2
  set kc : ℝ := (Fintype.card K : ℝ)
  have hkc : 0 ≤ kc := Nat.cast_nonneg _
  have hr : 0 ≤ rn ^ 2 := sq_nonneg rn
  have hϖi : 0 < ϖ⁻¹ := inv_pos.2 hϖ
  -- expand the right-hand side of `cor_kl_int` at `η = ½`
  have eR : A * κU * ϖ⁻¹ * ((1 - 1 / 2) / A * (Iint - Elat) - 2 / (1 / 2) * Ediag -
      2 / (1 / 2) * εW ^ 4 * ϖ * kc * rn ^ 2) =
      1 / 2 * κU * ϖ⁻¹ * (Iint - Elat) - 4 * A * κU * ϖ⁻¹ * Ediag - 4 * A * κU * εW ^ 4 * kc * rn ^ 2 := by
    field_simp
    ring
  rw [eR]
  have eL : (4 * A' * CW ^ 4 / ϖ) * (ϖ * kc) * rn ^ 2 = 4 * A' * CW ^ 4 * kc * rn ^ 2 := by field_simp
  rw [eL]
  -- the three comparisons
  have c1 : 1 / 2 * κU * ϖ⁻¹ * (Iint - c₁ * Q / 2 - C₁) ≤
      1 / 2 * κU * ϖ⁻¹ * (Iint - Elat) - 4 * A' * κU * ϖ⁻¹ * Ediag := by
    have : 0 ≤ 1 / 2 * κU * ϖ⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hE this]
  have c2 : 4 * A * κU * ϖ⁻¹ * Ediag ≤ 4 * A' * κU * ϖ⁻¹ * Ediag := by
    have : 0 ≤ κU * ϖ⁻¹ * Ediag := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hw1 this]
  have c3 : 4 * A * κU * εW ^ 4 * kc * rn ^ 2 ≤ 4 * A' * CW ^ 4 * kc * rn ^ 2 := by
    have hX : A * κU * εW ^ 4 ≤ A' * 1 * CW ^ 4 :=
      mul_le_mul (mul_le_mul hw1 hκU1 hκU0 (by positivity)) hw4 (by positivity) (by positivity)
    have : 0 ≤ 4 * (kc * rn ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hX this]
  linarith

end Taper

end GaussianLean.R1
