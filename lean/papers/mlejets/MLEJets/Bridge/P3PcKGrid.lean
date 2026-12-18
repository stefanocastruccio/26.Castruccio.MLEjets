import MLEJets.Bridge.P3PcKLowerGrid
import GaussianLean.Traces.DesignInfoSet

/-!
# Part 3 (grids): `lem:pc-K` without named inputs

* `hypK_of_lower_bracket`: (K) on `Uₙ` for a covariance model from a lower bound
  `κ{B_n(u) - ε|u|² - C_ε} ≤ tr((Σ₀⁻¹Σ_u - I)²)`, the bracket `cΣ₀ ≤ Σ_u ≤ CΣ₀` and `B_n(u) ≥ c|u|² - C`
  (`prop:kl-ID`(a) without noise, as `hypPcK_of_link`, with `B` any function instead of the atom `idInt`).
* `specCov_bracket_of_ratio`: `cw₂ ≤ w₁ ≤ Cw₂` pointwise gives `cΣ[w₂] ≤ Σ[w₁] ≤ CΣ[w₂]`.
* `P3_lem_pc_K_grid`: **`lem:pc-K`**: for a Gaussian model whose covariances on the grid design `G_h = hℤ^d ∩ D` are
  `Σ_u = Σ[(1+r_u)F_h1_{C_h}]`, `Σ₀ = Σ[F_h1_{C_h}]`, with `F_h` satisfying (i)–(iv) of `sec:taper` and the gradient
  bound, an envelope system `(M^h_a, Δ_{aa})`, and on `Uₙ`: `1 + r_u ∈ [c,C]`, `|r_u| ≤ C₂m̄_u`,
  `|∇r_u| ≤ C₂m̄_um₁` on `{ω ∈ C_h : |ω| ≥ 1}`, `∫_{C_h∩B(0,A)}(r_u² + m̄_u²) ≤ C_A` for every `A`, and
  `∫_{C_h}r_u² ≥ c|u|² - C`: both Kullback–Leibler divergences are `≥ c'|u|² - C'` (the model's `HypK U`).
  The lower bound is `p3PcKLower_grid` (`lem:pc-lower` with `s = r_u`, `η` small).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower

set_option linter.unusedSectionVars false

variable {d q r : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **(K) from the lower bound, the bracket and the identifiability bound** (`prop:kl-ID`(a) without noise). -/
theorem hypK_of_lower_bracket {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig)
    (U : ℕ → Set (P3Vec q)) (Bint : ℕ → P3Vec q → ℝ)
    (hlow : ∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      κ * (Bint n u - ε * ‖u‖ ^ 2 - C) ≤ p3TrE Sig n u)
    (hspec : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ x : Fin (M.N n) → ℝ,
      c * (x ⬝ᵥ (Sig n 0 *ᵥ x)) ≤ x ⬝ᵥ (Sig n u *ᵥ x) ∧ x ⬝ᵥ (Sig n u *ᵥ x) ≤ C * (x ⬝ᵥ (Sig n 0 *ᵥ x)))
    (hD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤ Bint n u) : M.HypK U := by
  obtain ⟨κ, hκ, hlow'⟩ := hlow
  obtain ⟨c₀, C₀, hc₀, hbr⟩ := hspec
  obtain ⟨c, C, hc', hDev⟩ := hD
  obtain ⟨Cε, hε⟩ := hlow' (c / 2) (by positivity)
  obtain ⟨c', hc'', C', hA⟩ := GaussianLean.R1.kl_ID_a_noiseless (P := U) (T := fun n u => p3TrE Sig n u)
    (Q := fun _ u => ‖u‖ ^ 2) (B := fun n u => Bint n u) (κ := fun _ _ => κ) (C₁ := max C Cε) hκ hc' (by
      filter_upwards [hDev, hε] with n h1 h2 u hu
      refine ⟨trace_inv_mul_sub_one_sq_nonneg (hc.Sig_pd n 0) (hc.Sig_pd n u), le_rfl, ?_, ?_⟩
      · have := h1 u hu; have := le_max_left C Cε; linarith
      · have h3 := h2 u hu
        have : κ * (Bint n u - c * ‖u‖ ^ 2 / 2 - max C Cε) ≤ κ * (Bint n u - c / 2 * ‖u‖ ^ 2 - Cε) :=
          mul_le_mul_of_nonneg_left (by have := le_max_right C Cε; linarith) hκ.le
        exact this.trans h3)
  set m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
  have hm : 0 < m := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨m * c', m * C', by positivity, ?_⟩
  filter_upwards [hA, hbr] with n hAn hbrn u hu
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ :=
    exists_whiten_diag_bracket (hc.Sig_pd n 0) (hc.Sig_pd n u) (hbrn u hu)
  have hT : c' * ‖u‖ ^ 2 - C' ≤ ∑ i, (lam i - 1) ^ 2 := by rw [hsum]; exact hAn u hu
  obtain ⟨h1, h2⟩ := GaussianLean.R1.kl_ID_klDiv (Sig n 0) (Sig n u) B (hc.Sig_pd n 0) (hc.Sig_pd n u) hB lam hc₀
    hlam hB0 hB1 hT
  rw [hc.Pn_eq n u, hc.Pn_eq n 0, klDiv_map_ofLp, klDiv_map_ofLp]
  exact ⟨ENNReal.ofReal_le_of_le_toReal h1, ENNReal.ofReal_le_of_le_toReal h2⟩

/-- **Bracket of spectral covariance matrices**: `cw₂ ≤ w₁ ≤ Cw₂` gives `cΣ[w₂] ≤ Σ[w₁] ≤ CΣ[w₂]`. -/
theorem specCov_bracket_of_ratio {k : ℕ} (x : Fin k → E) {w₁ w₂ : E → ℝ} (h₁ : Integrable w₁) (h₂ : Integrable w₂)
    {c C : ℝ} (hlo : ∀ ω, c * w₂ ω ≤ w₁ ω) (hhi : ∀ ω, w₁ ω ≤ C * w₂ ω) (y : Fin k → ℝ) :
    c * (y ⬝ᵥ (specCov volume x w₂ *ᵥ y)) ≤ y ⬝ᵥ (specCov volume x w₁ *ᵥ y) ∧
      y ⬝ᵥ (specCov volume x w₁ *ᵥ y) ≤ C * (y ⬝ᵥ (specCov volume x w₂ *ᵥ y)) := by
  have key : ∀ (a b : E → ℝ) (t : ℝ), Integrable a → Integrable b → (∀ ω, t * b ω ≤ a ω) →
      t * (y ⬝ᵥ (specCov volume x b *ᵥ y)) ≤ y ⬝ᵥ (specCov volume x a *ᵥ y) := by
    intro a b t ha hb hab
    have hP := (specCov_posSemidef (μ := volume) x (f := fun ω => a ω - t * b ω)
      (fun ω => sub_nonneg.2 (hab ω)) (ha.sub (hb.const_mul t))).dotProduct_mulVec_nonneg y
    rw [specCov_sub' x ha (hb.const_mul t), specCov_const_mul, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hP
    simp only [star_trivial] at hP
    linarith
  refine ⟨key w₁ w₂ c h₁ h₂ hlo, ?_⟩
  have := key (fun ω => C * w₂ ω) w₁ 1 (h₂.const_mul C) h₁ (fun ω => by rw [one_mul]; exact hhi ω)
  rw [specCov_const_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_mul] at this
  exact this

/-- **`lem:pc-K`** (identifiability on grids), no named input: (K) on `Uₙ` from the hypotheses of the lemma. -/
theorem P3_lem_pc_K_grid {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig)
    {h : ℕ → ℝ} {s : ℕ → P3Vec q → E → ℝ}
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Δ : ℕ → Fin q → ℝ} {U : ℕ → Set (P3Vec q)}
    (Fh : ℝ → E → ℝ) {β Cf c0 CI Cg : ℝ} (hFG : GridHyp Fh β Cf c0 CI) (hgr : GridGrad Fh Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (m : ∀ n, Fin (M.N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n))
    {D : Set E} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D) (hD0 : volume D ≠ 0)
    (hDf : volume (frontier D) = 0)
    (hcov : ∀ n (k : Fin d → ℤ), h n • zE k ∈ D → ∃ j, m n j = k)
    (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    (hSig0 : ∀ n, Sig n 0 = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))))
    (hSigu : ∀ᶠ n in atTop, ∀ u ∈ U n, Sig n u = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (fun ω => (1 + s n u ω) * Fh (h n) ω)))
    (hΔ : ∀ n a, 0 ≤ Δ n a) (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    {A : ℝ} (hA : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δ n a) A)
    {cr Cr C2 : ℝ} (hcr : 0 < cr) (hC2 : 0 ≤ C2)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, cr ≤ 1 + s n u ω ∧ 1 + s n u ω ≤ Cr)
    (hsm : ∀ᶠ n in atTop, ∀ u ∈ U n, Measurable (s n u))
    (hse : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, s n u (-ω) = s n u ω)
    (hsb : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω,
      |s n u ω| ≤ C2 * envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) ω)
    (s' : ℕ → P3Vec q → E → E →L[ℝ] ℝ)
    (hsd : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (s n u) (s' n u y) {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n u y‖ ≤ C2 * envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) y * mEnv (h n) 1 (WithLp.ofLp y))
    (hball : ∀ A : ℝ, ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A,
        (s n u ω ^ 2 + envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) ω ^ 2) ≤ CA)
    (hD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) : M.HypK U := by
  set cD := (volume (closure D)).toReal / (2 * π) ^ d with hcD
  have hDfin : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hcD0 : 0 < cD := by
    have h1 : volume D ≤ volume (closure D) := measure_mono subset_closure
    have h2 : volume (closure D) ≠ ⊤ := hDb.closure.measure_lt_top.ne
    have h3 : 0 < (volume (closure D)).toReal :=
      ENNReal.toReal_pos ((pos_iff_ne_zero.2 hD0).trans_le h1).ne' h2
    positivity
  have hsinf : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, |s n u ω| ≤ |Cr| + 1 := by
    filter_upwards [hrange] with n hn u hu ω
    obtain ⟨h1, h2⟩ := hn u hu ω
    have := le_abs_self Cr
    rw [abs_le]; constructor <;> linarith
  -- the difference `Σ_u - Σ₀ = Σ[r_uF_h]`
  have hdiff : ∀ᶠ n in atTop, ∀ u ∈ U n, Sig n u - Sig n 0 = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω)) := by
    filter_upwards [hSigu, hsinf, hsm, htend.eventually (ge_mem_nhds one_pos)] with n hn hsn hsmn hn1 u hu
    have hDR := hFG.ratio _ (hh n) hn1
    have hFi : IntegrableOn (Fh (h n)) (Ch (h n)) := integrableOn_F hDR _
    have hsF : IntegrableOn (fun ω => s n u ω * Fh (h n) ω) (Ch (h n)) :=
      hFi.bdd_mul (c := |Cr| + 1) (hsmn u hu).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsn u hu ω)
    have hS := measurableSet_Ch (d := d) (h n)
    have e1 : (Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω) =
        fun ω => (Ch (h n) : Set E).indicator (fun ω => (1 + s n u ω) * Fh (h n) ω) ω -
          (Ch (h n) : Set E).indicator (Fh (h n)) ω := by
      funext ω; by_cases hω : ω ∈ (Ch (h n) : Set E) <;> simp [hω]; ring
    rw [e1, specCov_sub' _ ((integrable_indicator_iff hS).2 ((hFi.add hsF).congr_fun
        (fun ω _ => by simp only [Pi.add_apply]; ring) hS)) ((integrable_indicator_iff hS).2 hFi),
      hn u hu, hSig0 n]
  have hlow := p3PcKLower_grid Fh hFG hgr hFe m hm hDm hDb hD0 hDf hcov hh htend hSig0 hdiff hΔ hMe0 hMec
    hC2 hsm hse hsb hsinf s' hsd hsdb hball hA henv
  refine hypK_of_lower_bracket hc U (fun n u => ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) ⟨cD / 2, by positivity,
    fun ε hε => ?_⟩ ⟨cr, Cr, hcr, ?_⟩ hD
  · obtain ⟨C, hC⟩ := hlow (min (1 / 2) (cD / 2 * ε)) (lt_min (by norm_num) (by positivity))
    refine ⟨C / (cD / 2), ?_⟩
    filter_upwards [hC] with n hn u hu
    have h1 := hn u hu
    have hW0 : 0 ≤ ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hm1 : min (1 / 2) (cD / 2 * ε) ≤ 1 / 2 := min_le_left _ _
    have hm2 : min (1 / 2) (cD / 2 * ε) ≤ cD / 2 * ε := min_le_right _ _
    have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have a1 : cD / 2 * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) ≤
        (1 - min (1 / 2) (cD / 2 * ε)) * cD * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) := by
      have : cD / 2 ≤ (1 - min (1 / 2) (cD / 2 * ε)) * cD := by nlinarith
      exact mul_le_mul_of_nonneg_right this hW0
    have a2 : min (1 / 2) (cD / 2 * ε) * ‖u‖ ^ 2 ≤ cD / 2 * ε * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm2 hu0
    have a3 : cD / 2 * (C / (cD / 2)) = C := by field_simp
    have : cD / 2 * ((∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) - ε * ‖u‖ ^ 2 - C / (cD / 2)) =
        cD / 2 * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) - cD / 2 * ε * ‖u‖ ^ 2 - C := by
      rw [mul_sub, mul_sub, a3]; ring
    rw [this]; linarith
  · filter_upwards [hSigu, hrange, hsm, htend.eventually (ge_mem_nhds one_pos)] with n hn hrn hsmn hn1 u hu y
    have hDR := hFG.ratio _ (hh n) hn1
    have hFi : IntegrableOn (Fh (h n)) (Ch (h n)) := integrableOn_F hDR _
    have hS := measurableSet_Ch (d := d) (h n)
    have hF0 : ∀ ω, 0 ≤ Fh (h n) ω := fun ω => (hDR.pos ω).le
    have hsF : IntegrableOn (fun ω => (1 + s n u ω) * Fh (h n) ω) (Ch (h n)) :=
      hFi.bdd_mul (c := |Cr| + |cr| + 1) ((hsmn u hu).const_add 1).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_le]
          obtain ⟨a1, a2⟩ := hrn u hu ω
          have := le_abs_self Cr; have := neg_abs_le cr; have := abs_nonneg Cr; have := abs_nonneg cr
          constructor <;> linarith)
    rw [hn u hu, hSig0 n]
    refine specCov_bracket_of_ratio _ ((integrable_indicator_iff hS).2 hsF) ((integrable_indicator_iff hS).2 hFi)
      (fun ω => ?_) (fun ω => ?_) y
    · by_cases hω : ω ∈ (Ch (h n) : Set E)
      · simp only [Set.indicator_of_mem hω]; exact mul_le_mul_of_nonneg_right (hrn u hu ω).1 (hF0 ω)
      · simp [Set.indicator_of_notMem hω]
    · by_cases hω : ω ∈ (Ch (h n) : Set E)
      · simp only [Set.indicator_of_mem hω]; exact mul_le_mul_of_nonneg_right (hrn u hu ω).2 (hF0 ω)
      · simp [Set.indicator_of_notMem hω]

end MLEJets.Bridge
