import MLEJets.NuisBiasGrid
import MLEJets.GridTaper.TaperGrad
import MLEJets.GridTaper.PcLowerConstruction
import GaussianLean.Fourier.TaperChristoffel
import MLEJets.GridTaper.FoldGridHyp
import MLEJets.Bridge.Part3ElemInputs

/-!
# `prop:nuisbias`(b): the taper lower bound on `Π*(ω,ω)` and the assembled statement

Source: `supp/part3.tex`, proof of `prop:nuisbias`(b): "testing (eq:christoffel) against the taper
`a_t = h^dχ(t)e^{iω·t}` at the frequency `ω` itself, with `\hat a(ω) = ∫χ + O(h^M)` and `lem:taper`(1) (uniformly over
`k ∈ C_h^δ`, `|k| ≥ ρ`), gives `Π*(ω,ω) ≥ (∫χ)²/{(2π)^d∫χ²} - ε` for `ω ∈ C_h^δ`, `|ω| ≥ ρ(ε)`, and
`(∫χ)²/∫χ² ≥ |D| - ε` for a suitable `χ`."

* `gridChrist_taper_lower`: the first claim, under hypotheses (i)-(iv) of `sec:taper` (`GridHyp`, `GridGrad`) for a
  design containing the grid support of `χ`. `\hat a(ω) = ∫χ + O(h)` is `alias_bound` at `ω = k`, the norm is
  `taper_one_grad`.
* `hlow_of_taper`: the second claim with `|∂D| = 0` (standing assumption, `supp/notation.tex`) and the design
  `T_h = D ∩ hℤ^d`: the input `hlow` of `MLEJets.NuisBiasGrid.P3_nuisbias_grid`.
* `P3_prop_nuisbias_b_grid`: `prop:nuisbias`(b) in integral form with `hlow` discharged.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NuisBiasLower

open MeasureTheory Set Module Complex GaussianLean.Taper GaussianLean.Poisson GaussianLean.TaperGrid
  GaussianLean.Christoffel GaussianLean.ShellEnvelope GaussianLean.TaperChristoffel MLEJets.NuisBiasGrid
open scoped Real ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Elementary bookkeeping: `F|S|²/N ≥ I²/A - η` from `|S| ≥ |I| - u'`, `N ≤ (1+η₁)AF`, `2|I|u' ≤ min(I²/2, ηA/2)`,
`η₁I² ≤ ηA/2`. -/
lemma lower_algebra {I A Fk N x u η η₁ : ℝ} (hA : 0 < A) (hη : 0 ≤ η) (hFk : 0 < Fk) (hN : 0 < N) (hη₁ : 0 ≤ η₁)
    (hx0 : 0 ≤ x) (hu0 : 0 ≤ u) (hx : |I| - u ≤ x) (hNle : N ≤ (1 + η₁) * (A * Fk))
    (hu1 : 2 * |I| * u ≤ I ^ 2 / 2) (hu2 : 2 * |I| * u ≤ η * A / 2) (hη₁I : η₁ * I ^ 2 ≤ η * A / 2) :
    I ^ 2 / A - η ≤ Fk * x ^ 2 / N := by
  have hI2 : I ^ 2 = |I| ^ 2 := (sq_abs I).symm
  have hx2 : I ^ 2 - 2 * |I| * u ≤ x ^ 2 := by
    rcases le_or_gt 0 (|I| - u) with h | h
    · nlinarith [abs_nonneg I]
    · nlinarith [abs_nonneg I]
  set y := I ^ 2 - 2 * |I| * u
  have hy : 0 ≤ y := by nlinarith [sq_nonneg I]
  have hB : 0 < (1 + η₁) * A := by positivity
  calc I ^ 2 / A - η ≤ y / ((1 + η₁) * A) := by
        have key : (I ^ 2 - η * A) * (1 + η₁) ≤ y := by
          nlinarith [mul_nonneg hη₁ (mul_nonneg hη hA.le)]
        rw [le_div_iff₀ hB]
        have : (I ^ 2 / A - η) * ((1 + η₁) * A) = (I ^ 2 - η * A) * (1 + η₁) := by field_simp
        linarith
    _ = Fk * y / ((1 + η₁) * (A * Fk)) := by field_simp
    _ ≤ Fk * x ^ 2 / ((1 + η₁) * (A * Fk)) := by gcongr
    _ ≤ Fk * x ^ 2 / N := by gcongr

lemma latticePt_eq_smul_zE (h : ℝ) (m : Fin d → ℤ) : GaussianLean.latticePt d h m = h • zE m := by
  ext i; simp [zE, zvec]

/-- **Taper lower bound for the grid Christoffel function** (proof of `prop:nuisbias`(b)). Under (i)-(iv) of
`sec:taper`, for a taper `χ` with `∫χ ≠ 0` and designs `T_h ⊂ hℤ^d` containing every grid point where `χ ≠ 0`: for
every `δ ∈ (0,1]` and `η > 0` there are `ρ`, `h₁ > 0` with `(∫χ)²/{(2π)^d∫χ²} - η ≤ F_h(k)k_F(k)` for `h ≤ h₁`,
`k ∈ C_h^δ`, `|k| ≥ ρ`. -/
theorem gridChrist_taper_lower {F : ℝ → E → ℝ} {β Cf c0 CI Cg : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hI : ∫ x, χ x ≠ 0) (T : ℝ → Finset E)
    (hTl : ∀ h, 0 < h → ∀ t ∈ T h, ∃ m : Fin d → ℤ, t = h • zE m)
    (hsupp : ∀ h, 0 < h → ∀ m : Fin d → ℤ, χ (h • zE m) ≠ 0 → h • zE m ∈ T h) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h₁ > 0, ∀ h, 0 < h → h ≤ h₁ → ∀ k ∈ (Chd h δ : Set E), ρ ≤ ‖k‖ →
      ENNReal.ofReal ((∫ x, χ x) ^ 2 / ((2 * π) ^ d * ∫ x, χ x ^ 2) - η) ≤ gridChrist F h (T h) k := by
  intro η hη
  set ψ : E → ℝ := fun x => χ (-x)
  have hψ : IsTaper ψ := GaussianLean.TaperGrid.IsTaper.neg' hχ
  have hne : ∃ x, χ x ≠ 0 := by
    by_contra hc; push Not at hc; exact hI (by simp [hc])
  have hneψ : ∃ x, ψ x ≠ 0 := by obtain ⟨x, hx⟩ := hne; exact ⟨-x, by simpa [ψ] using hx⟩
  set I := ∫ x, χ x
  set J := ∫ x, χ x ^ 2
  have hJ : 0 < J := MLEJets.PcLower.integral_taper_pow_pos hχ hne (p := 2) (by norm_num) (by decide)
  have hIψ : ∫ x, ψ x = I := integral_neg_eq_self χ volume
  have hJψ : ∫ x, ψ x ^ 2 = J := integral_neg_eq_self (fun x => χ x ^ 2) volume
  set A := (2 * π) ^ d * J
  have hA : 0 < A := by positivity
  have hI2 : 0 < I ^ 2 := by positivity
  set η₁ := min (1 / 2) (η * A / 2 / I ^ 2)
  have hη₁ : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₁I : η₁ * I ^ 2 ≤ η * A / 2 := by
    have := min_le_right (1 / 2 : ℝ) (η * A / 2 / I ^ 2)
    calc η₁ * I ^ 2 ≤ η * A / 2 / I ^ 2 * I ^ 2 := by gcongr
      _ = η * A / 2 := by field_simp
  obtain ⟨ρ, h0, hh0, hone⟩ := taper_one_grad hF hg hψ hneψ hδ hδ1 η₁ hη₁
  obtain ⟨C, hC, halias⟩ := alias_bound hψ hδ hδ1 1 zero_le_one
  set m := min (I ^ 2 / 2) (η * A / 2)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  set h₂ := m / (2 * |I| * C + 1)
  have hh₂ : 0 < h₂ := by positivity
  refine ⟨ρ, min h0 (min 1 h₂), lt_min hh0 (lt_min one_pos hh₂), fun h hh hh₁ k hk hρ => ?_⟩
  have hh0' : h ≤ h0 := hh₁.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := (hh₁.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hh2 : h ≤ h₂ := (hh₁.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hDR := hF.ratio h hh hh1
  have hFk : 0 < F h k := hDR.pos k
  -- the taper as a trigonometric polynomial on the design
  have hp : trigPoly (T h) (taperCoef h ψ k) = gridFT h ψ k := by
    funext ω
    refine trigPoly_eq_gridFT hh (T h) (hTl h hh) (fun m hm => ?_) k ω
    have : χ (h • zE (-m)) ≠ 0 := by simpa [ψ, zE_neg] using hm
    simpa [zE_neg] using hsupp h hh (-m) this
  -- its norm
  set N := Nk (F h) h ψ k
  have hNb := hone h hh hh0' k hk hρ
  rw [hJψ] at hNb
  have hN : 0 < N := by
    have : A * F h k / 2 ≤ N := by
      have h12 : η₁ ≤ 1 / 2 := min_le_left _ _
      have := (abs_le.1 hNb).1
      have hAF : 0 < (2 * π) ^ d * J * F h k := by positivity
      nlinarith
    have : 0 < A * F h k / 2 := by positivity
    linarith
  have hNle : N ≤ (1 + η₁) * (A * F h k) := by
    have := (abs_le.1 hNb).2; simp only [A] at this ⊢; nlinarith
  have hnorm : gridNorm F h (trigPoly (T h) (taperCoef h ψ k)) ≤ ENNReal.ofReal N := by
    rw [hp, gridNorm_eq_ofReal_Nk hDR hh hψ k]
  refine le_trans ?_ (le_gridChrist (F := F) (taperCoef h ψ k) hN hnorm hFk.le)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hp]
  -- `\widehat{a^k}(k) = ∫χ + O(h)`
  have hkC : k ∈ (Ch h : Set E) := Chd_subset_Ch hh hδ.le hk
  have hal := halias h hh hh1 k k hkC hk
  rw [sub_self, chiHat_zero, hIψ, Real.rpow_one] at hal
  have hx : |I| - C * h ≤ ‖gridFT h ψ k k‖ := by
    have h1 := norm_sub_norm_le (((I : ℝ) : ℂ)) (gridFT h ψ k k)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hu : 2 * |I| * (C * h) ≤ m := by
    have h3 : 2 * |I| * C * h ≤ 2 * |I| * C * h₂ := by gcongr
    have h4 : 2 * |I| * C * h₂ ≤ m := by
      simp only [h₂]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg I]
    linarith
  exact lower_algebra hA hη.le hFk hN hη₁.le (norm_nonneg _) (by positivity) hx hNle
    (hu.trans (min_le_left _ _)) (hu.trans (min_le_right _ _)) hη₁I

lemma Chd_anti {h δ δ' : ℝ} (hh : 0 < h) (hδ : δ' ≤ δ) : (Chd h δ : Set E) ⊆ Chd h δ' := fun k hk i =>
  (hk i).trans (by gcongr)

/-- **The input `hlow` of `P3_nuisbias_grid`** (taper lower bound, proof of `prop:nuisbias`(b)): if `D` is bounded with
`|∂D| = 0`, `F` satisfies (i)-(iv) of `sec:taper`, the design is `T_h = D ∩ hℤ^d` and `Π*` is bounded for `h ≤ 1`, then
for all `ε, δ > 0` there are `ρ₁`, `h₁ > 0` with `c_D - ε ≤ Π*(ω,ω)` on `C_h^δ ∩ {|ω| ≥ ρ₁}`, `h ≤ h₁`. -/
theorem hlow_of_taper {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    {F : ℝ → E → ℝ} {β Cf c0 CI Cg : ℝ} (hF : GridHyp F β Cf c0 CI) (hg : GridGrad F Cg) (T : ℝ → Finset E)
    (hT : ∀ h, ∀ t ∈ T h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k)
    (hTfull : ∀ h, 0 < h → ∀ k : Fin d → ℤ, GaussianLean.latticePt d h k ∈ D → GaussianLean.latticePt d h k ∈ T h)
    {C₀ : ℝ} (hC₀ : ∀ h, 0 < h → h ≤ 1 → ∀ ω, gridChrist F h (T h) ω ≤ ENNReal.ofReal C₀) :
    ∀ ε > 0, ∀ δ > 0, ∃ ρ₁ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ω ∈ (Chd h δ : Set E),
      ρ₁ ≤ ‖ω‖ → (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E - ε ≤ PiDiag F T h ω := by
  intro ε hε δ hδ
  rw [finrank_euclideanSpace_fin]
  set V := (volume (closure D)).toReal
  have hP : (0 : ℝ) < (2 * π) ^ d := by positivity
  by_cases hc : V / (2 * π) ^ d - ε ≤ 0
  · exact ⟨0, 1, one_pos, fun h _ _ ω _ _ => hc.trans ENNReal.toReal_nonneg⟩
  push Not at hc
  have hVε : ε * (2 * π) ^ d < V := by
    have := (lt_div_iff₀ hP).1 (by linarith : ε < V / (2 * π) ^ d); linarith
  obtain ⟨χ, hχ, hχD, -, hχI, hχJ⟩ := exists_taper_vol hD hfr (ε := ε * (2 * π) ^ d / 2) (by positivity)
  set I := ∫ x, χ x
  have hχI' : V - ε * (2 * π) ^ d / 2 ≤ I := hχI
  have hεP : 0 < ε * (2 * π) ^ d := by positivity
  have hIpos : 0 < I := by linarith
  have hne : ∃ x, χ x ≠ 0 := by
    by_contra hc'; push Not at hc'; exact hIpos.ne' (by simp [I, hc'])
  have hJ : 0 < ∫ x, χ x ^ 2 := MLEJets.PcLower.integral_taper_pow_pos hχ hne (p := 2) (by norm_num) (by decide)
  have hTl : ∀ h, 0 < h → ∀ t ∈ T h, ∃ m : Fin d → ℤ, t = h • zE m := fun h _ t ht => by
    obtain ⟨m, rfl⟩ := (hT h t ht).2; exact ⟨m, latticePt_eq_smul_zE h m⟩
  have hsupp : ∀ h, 0 < h → ∀ m : Fin d → ℤ, χ (h • zE m) ≠ 0 → h • zE m ∈ T h := fun h hh m hm => by
    rw [← latticePt_eq_smul_zE] at hm ⊢; exact hTfull h hh m (hχD _ hm)
  set δ' := min δ 1
  obtain ⟨ρ, h₁, hh₁, hlow⟩ := gridChrist_taper_lower hF hg hχ hIpos.ne' T hTl hsupp (δ := δ')
    (lt_min hδ one_pos) (min_le_right _ _) (ε / 2) (by positivity)
  refine ⟨ρ, min h₁ 1, lt_min hh₁ one_pos, fun h hh hh1 ω hω hρ => ?_⟩
  have hb := hlow h hh (hh1.trans (min_le_left _ _)) (-ω) (Chd_anti hh (min_le_left _ _) (neg_mem_Chd' hω))
    (by rwa [norm_neg])
  have hfin : gridChrist F h (T h) (-ω) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC₀ h hh (hh1.trans (min_le_right _ _)) _)
  rw [ENNReal.ofReal_le_iff_le_toReal hfin] at hb
  refine le_trans ?_ hb
  have h1 : I / (2 * π) ^ d ≤ I ^ 2 / ((2 * π) ^ d * ∫ x, χ x ^ 2) := by
    rw [div_le_div_iff₀ hP (by positivity)]
    have : I * ((2 * π) ^ d * ∫ x, χ x ^ 2) ≤ I * ((2 * π) ^ d * I) := by gcongr
    nlinarith
  have h2 : V / (2 * π) ^ d - ε ≤ I / (2 * π) ^ d - ε / 2 := by
    have e : V / (2 * π) ^ d - ε - (I / (2 * π) ^ d - ε / 2) =
        (V - ε * (2 * π) ^ d / 2 - I) / (2 * π) ^ d := by field_simp; ring
    have : (V - ε * (2 * π) ^ d / 2 - I) / (2 * π) ^ d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hP.le
    linarith
  linarith

/-- **`prop:nuisbias`(b) on grids, integral form, with the taper lower bound derived.** For `D` bounded with
`|D̄| > 0` and `|∂D| = 0`, the design `T_h = D ∩ hℤ^d`, a periodic family `F_h > 0` with the ratio bound, `GridGrad`
and (i)-(iv) of `sec:taper` (`GridHyp`; for the folded densities `gridHyp_foldE`), `Π*(ω,ω) = PiDiag F T h ω`,
`c_D = |D̄|(2π)^{-d}` and `|r_h| ≤ C_r m_{γ'}` on `C_h`: for every `ε > 0` there is `K` with
`|∫_{C_h} r_hΠ*(ω,ω) - c_D∫_{C_h} r_h| ≤ ε∫_{C_h} m_{γ'} + K` for all small `h`. -/
theorem P3_prop_nuisbias_b_grid {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hfr : volume (frontier D) = 0)
    (F : ℝ → E → ℝ) {Cg CF M β Cf c0 CI : ℝ} (hCF : 0 ≤ CF)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω)
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) (hF : GridHyp F β Cf c0 CI) (T : ℝ → Finset E)
    (hT : ∀ h, ∀ t ∈ T h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k)
    (hTfull : ∀ h, 0 < h → ∀ k : Fin d → ℤ, GaussianLean.latticePt d h k ∈ D → GaussianLean.latticePt d h k ∈ T h)
    {γ Cr : ℝ} (hγ : 0 ≤ γ) (hCr : 0 ≤ Cr) (r : ℝ → E → ℝ) (hrm : ∀ h, Measurable (r h))
    (hr : ∀ h, ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Cr * menv γ ω) :
    ∀ ε > 0, ∃ K h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      |(∫ ω in (Ch h : Set E), r h ω * PiDiag F T h ω) -
          (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E * (∫ ω in (Ch h : Set E), r h ω)| ≤
        ε * (∫ ω in (Ch h : Set E), menv γ ω) + K := by
  obtain ⟨⟨C₀, hC₀, hb⟩, -⟩ := christoffel_grid_periodic hD hD0 F hCF hpos hmeas hper hratio hg
  refine P3_nuisbias_grid hD hD0 F hCF hpos hmeas hper hratio hg T hT hγ hCr r hrm hr
    (hlow_of_taper hD hfr hF hg T hT hTfull (C₀ := C₀) fun h hh hh1 ω => ?_)
  exact gridChrist_le (hpos h hh _).le fun a N hN hN' => hb h hh hh1 (T h) (hT h) a N hN hN' _

/-- **`prop:nuisbias`(b) for the folded densities** `F_h = f_h = foldE h f` of a single density with
`c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`, `‖∇f‖ ≤ A w₁ f` (the hypotheses of `lem:pc-facts` via
`p3PcFactsHyp_foldE`, periodicity `foldE_add_dual`, (i)-(iv) of `sec:taper` via `gridHyp_foldE`), the design
`T_h = D ∩ hℤ^d` (`D` bounded, `|D̄| > 0`, `|∂D| = 0`) and `|r_h| ≤ C_r m_{γ'}` on `C_h`. -/
theorem P3_prop_nuisbias_b_fold {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hfr : volume (frontier D) = 0) {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hfm : Measurable f)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A * GaussianLean.wEnv 1 η * f η) (T : ℝ → Finset E)
    (hT : ∀ h, ∀ t ∈ T h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k)
    (hTfull : ∀ h, 0 < h → ∀ k : Fin d → ℤ, GaussianLean.latticePt d h k ∈ D → GaussianLean.latticePt d h k ∈ T h)
    {γ Cr : ℝ} (hγ : 0 ≤ γ) (hCr : 0 ≤ Cr) (r : ℝ → E → ℝ) (hrm : ∀ h, Measurable (r h))
    (hr : ∀ h, ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Cr * menv γ ω) :
    ∀ ε > 0, ∃ K h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      |(∫ ω in (Ch h : Set E), r h ω * PiDiag (fun h => GaussianLean.foldE h f) T h ω) -
          (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E * (∫ ω in (Ch h : Set E), r h ω)| ≤
        ε * (∫ ω in (Ch h : Set E), menv γ ω) + K := by
  obtain ⟨hCF, hpos, hmeas, hratio, hg⟩ := MLEJets.Bridge.p3PcFactsHyp_foldE hc hlo hhi hs hA hfm hf hf'
  exact P3_prop_nuisbias_b_grid hD hD0 hfr _ hCF hpos hmeas (fun h _ q ω => foldE_add_dual h f q ω) hratio hg
    (gridHyp_foldE hc hlo hhi hs hfm) T hT hTfull hγ hCr r hrm hr

end MLEJets.NuisBiasLower
