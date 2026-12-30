import MLEJets.Bridge.NlBetaFarUp_53h

/-!
# `cor:far`(c) for a general `NlBetaFamily`: (FR2) at one `n`

Paper: `supp/tool_far.tex`, (FR2) in the proof of `cor:far`(c), for the general family under `ass:nlbeta`, nuisance
at `η₀`: `lem:nlsparse`(a) at the truth `f₀` (`nlsparse_rows_band`), at the smoothed upper bracket `f̃⁺_p`
(`nlsparse_rows_band_tilt`, uniform over the class of `classS_53h`), the bracket `f⁺_p ≤ f̃⁺_p ≤ e^tf⁺_p`
(`norm_nrm_sub_one_le_of_bracket`), and the noise rows (`nlsparse_noise_rows_band`).

* **`NlBetaAss_52m.fr2_one_53h`**.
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

set_option maxHeartbeats 4000000 in
/-- **(FR2) for the general family at one `n`** (`GenFR2_53h`), for the rows of `lem:nlsparse`(a) built from a taper
`χ` and LPR weights on an injective sub-design, lattice step `s = 2πR/L_χ`, band scale `K^f = nlK β₀ κ₁ Kₙ`,
`c_N = N₂(χ)/2`, upper bracket exponent `t = C₄ρ ≤ min(1, β₋ − d/2)` with `(1+K^f)^t ≤ e`: with
`ν = 2L_χ^dκ/(c(1+K^f)^{-2β₀}N₂(χ))`, the bounds are `ε ≥ e^t(1 + C𝓛^{-κ₂}) − 1`, `ε + ε' ≥ C𝓛^{-κ₂} + σ₀²ν`,
`ε' ≥ R_nν`. -/
theorem NlBetaAss_52m.fr2_one_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) (hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hm : (d : ℝ) / (2 * P.β0) < (m + 1) * (1 / d - 1 / (2 * P.β0))) :
    ∃ Cn n₀ : ℝ, 0 ≤ Cn ∧ ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
      (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
      (Pset : Set (Fin (q + 1) → ℝ)) (ρ t : ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (he : Function.Injective e) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d)))
      (hh κ : ℝ), IsLPRWeights (fun i => xd n (e i)) u K₁ hh CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → hh ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc P.β0 (K n) ^ ph →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc P.β0 (K n) ≤ R → 0 ≤ nlK P.β0 κ₁ (K n) →
      ∀ (Hs : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike Hs v →
      ∀ {ε ε' Rn : ℝ}, (∀ p ∈ Pset, Fin.init p ∈ Θ' ∧ 0 ≤ p (Fin.last q) + ρ ∧ p (Fin.last q) + ρ ≤ Rn) →
      0 ≤ t → t ≤ min 1 (βlo - d / 2) → (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp 1 →
      Cn * nlLsc P.β0 (K n) ^ (-κ₂) ≤ 1 →
      Real.exp t * (1 + Cn * nlLsc P.β0 (K n) ^ (-κ₂)) - 1 ≤ ε →
      Cn * nlLsc P.β0 (K n) ^ (-κ₂) + σ0sq * (2 * (Lχ ^ d * 1 ^ 2 * κ /
          (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ) ≤ ε + ε' →
      Rn * (2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ) ≤ ε' →
      P.GenFR2_53h L K xd Δ hΔ σ0sq hσ n Pset t ρ (2 * Real.pi * R / Lχ) (nlK P.β0 κ₁ (K n)) Hs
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
  obtain ⟨C1, n1, hC1, HN1⟩ := nlsparse_rows_band hχ hne hd a0 hLχ h1 hsupp hCc (le_refl (2 * βhi)) CW m
    P.dim_lt (by linarith [hβ0r.2]) (le_refl _) hc hβ0 le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph) (Cg := C)
    (Cf := C)
  -- `lem:nlsparse`(a) at the smoothed brackets
  set γ₂ : ℝ := (βlo - d / 2) / 2 with hγ₂
  have hγ₂0 : 0 < γ₂ := by rw [hγ₂]; linarith
  have h2Cc : 0 < 2 * (C / c) := by positivity
  obtain ⟨C2, n2, hC2, HN2⟩ := nlsparse_rows_band_tilt (d := d) hχ hne hd a0 hLχ h1 hsupp (Cr := 2 * (C / c))
    (Mr := 2 * βhi + 1) (Cg := C + 2) (cf := c) (Cf := C * Real.exp 2) (a := 2 * βhi + 1) (N := d + 2 * βhi)
    (b₁ := βlo - γ₂) (b₂ := βhi) (D := Real.exp 1) h2Cc le_rfl CW m (by rw [hγ₂]; linarith) hβm le_rfl hc
    (Real.exp_pos 1) (bm := βlo - γ₂) (by rw [hγ₂]; linarith) le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph)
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
  obtain ⟨hDR0, hLG0, hev0, hlo0, hup0, hm0, hi0⟩ := h.classG_53h P.ϑ0 h.ϑ0_mem_52m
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
  obtain ⟨hpΘ, hpρ0, hpρ⟩ := hP p hp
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
    obtain ⟨hDR, hLG, hev, hlo, hup, hgm, hg0, hle, hle'⟩ := h.classS_53h p hpΘ ht0 (ht1.trans (min_le_left _ _))
    have hβp := h.βrange _ hpΘ
    set fs := P.fsG_53h t p
    set fp := P.fplusG_53h t p
    have hfs : Integrable fs := by
      have hI : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
          C * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (Fin.init p P.iβ - t / 2)))) :=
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
      exact HN2 (Fin.init p P.iβ - t / 2) (t / 2) (by have := ht1.trans (min_le_right _ _); linarith [hβp.1])
        (by linarith [hβp.2]) (by linarith) fs hDR hLG hev hlo hup hgm hfs hg0 (fun i => xd n (e i)) u K₁ hh κ hW
        hχK (K n) hn2 hhK hDn' R hR hRL Hs v hH S hS
    have hf0 : ∀ ω, 0 < fp ω := fun ω => mul_pos (P.fG_pos_53h p ω) (Real.exp_pos _)
    have hfpm : Measurable fp := by
      simp only [fp, fplusG_53h, fG_53h]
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
        exact (mul_le_mul_of_nonneg_left (hle' _) (by positivity)).trans_eq (by simp only [fp, fplusG_53h]; ring)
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
    have e : W S * ((p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (W S)ᵀ =
        (p (Fin.last q) + ρ) • (W S * (W S)ᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    show ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) *
        (W S * ((p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S)‖ ≤ ε'
    rw [e, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpρ0]
    calc (p (Fin.last q) + ρ) * _ ≤ Rn * ν := mul_le_mul hpρ (hnoise S hS) (norm_nonneg _) (hpρ0.trans hpρ)
      _ ≤ ε' := hε'

end NlBetaFamily

end MLEJets.NlBeta
