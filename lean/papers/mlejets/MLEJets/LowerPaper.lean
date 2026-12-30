import MLEJets.MaternConcrete
import MLEJets.DeriveSupInfo
import MLEJets.Bridge.P1L2Hyp

/-!
# `gd-thm:lower` and `gd-cor:universal` in the paper's form

Paper: `supp/part1.tex`, Theorem `gd-thm:lower` and Corollary `gd-cor:universal`.

* `effInfo_nonneg`: `I^eff ≥ 0`.
* `gd_thm_lower_paper`: under `ass:design` and `gd-ass:boundary` (`A ≥ 0`), with no taper inputs,
  `I^eff_n ≥ (1 − ε)κ log n` eventually for every `ε > 0` (i.e. `liminf I^eff_n/log n ≥ κ`),
  `κ = |D̄|A|S^{d-1}|/{2d(2π)^d}` (`Vd d = d|B_1| = |S^{d-1}|`). The tapers are constructed
  (`exists_taper_interior`).
* `gd_cor_universal_paper`: `(I_n)_JJ/log n → κ` and `I^eff_n/log n → κ` for `A ≥ 0` (the case `A = 0`: the
  limit is `0`, from `info_JJ_upper` and `0 ≤ I^eff ≤ (I_n)_JJ`), and the same for the **Fisher information field**
  `Iₙ(0,η₀) = E[sc scᵀ]` (`CovData.infoField`) when `F` is the parametric family with `F(0,η₀) = f₀`, `DrE` its
  derivative symbols (`hC1`) under the domination `hdom`, and `DrE(0,η₀) = s` (`hDs`): then `Σ'` is the derivative
  of `Σ` (`isDeriv_toCovData`) and `Iₙ(0,η₀) = ½tr(Σ⁻¹Σ'Σ⁻¹Σ')` (`infoField_zero`). The integrability `hdri` is
  derived from `hdom`. In the paper's form, also `κ ≤ liminf I^eff_n/log n`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Vd d = |S^{d-1}|` (the surface area of the unit sphere is `d` times the volume of the unit ball). -/
lemma Vd_eq_sphere (d : ℕ) :
    Vd d = d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := rfl

/-- `I^eff ≥ 0`. -/
lemma effInfo_nonneg (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (J : Fin q) (n : ℕ) :
    0 ≤ GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  have : Nonempty {w : Fin q → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  exact le_ciInf fun w => C.quad_info_nonneg hx hpos hdri n w.1

/-- The tapers of `gd_cor_universal_P1_concrete`, packaged: for `D` bounded with `|∂D| = 0` and `|D̄| > 0`, a
sequence `χ_j ∈ C_c^∞(D°)`, `0 ≤ χ_j ≤ 1`, `χ_j ≢ 0`, and `0 ≤ X_j ≤ ∫χ_j²/(2(2π)^d)`, `X_j → |D̄|/(2(2π)^d)`. -/
lemma exists_tapers {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) :
    ∃ (χ : ℕ → E → ℝ) (X : ℕ → ℝ), (∀ j, IsTaper (χ j)) ∧ (∀ j, ∃ x, χ j x ≠ 0) ∧ (∀ j x, |χ j x| ≤ 1) ∧
      (∀ j, tsupport (χ j) ⊆ interior D) ∧ (∀ j, 0 ≤ X j) ∧
      (∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d)) ∧
      Tendsto X atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d))) := by
  set V := (volume (closure D)).toReal with hV
  set c : ℝ := 2 * (2 * Real.pi) ^ d with hc
  have hc0 : 0 < c := by positivity
  set Xinf := V / c with hXinf
  have hXinf0 : 0 < Xinf := by positivity
  have hεj : ∀ j : ℕ, 0 < V / ((j : ℝ) + 2) := fun j => by positivity
  choose χ hχ hts hbd hint using fun j : ℕ => TaperChristoffel.exists_taper_interior hD hfr (hεj j)
  have hlow0 : ∀ j : ℕ, 0 < V - V / ((j : ℝ) + 2) := fun j => by
    have : V / ((j : ℝ) + 2) < V := div_lt_self hvol (by linarith [(by positivity : (0 : ℝ) ≤ j)])
    linarith
  have hne : ∀ j, ∃ x, χ j x ≠ 0 := fun j => by
    by_contra hcon
    push Not at hcon
    have := hint j
    simp [hcon] at this
    linarith [hlow0 j]
  have h1 : ∀ j x, |χ j x| ≤ 1 := fun j x => abs_le.2 ⟨by linarith [(hbd j x).1], (hbd j x).2⟩
  set X : ℕ → ℝ := fun j => min Xinf ((∫ x, χ j x ^ 2) / c) with hXdef
  have hX0 : ∀ j, 0 ≤ X j := fun j =>
    le_min hXinf0.le (div_nonneg (integral_nonneg fun x => sq_nonneg _) hc0.le)
  have hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d) := fun j => min_le_right _ _
  have hX : Tendsto X atTop (𝓝 Xinf) := by
    have hg : Tendsto (fun j : ℕ => (V - V / ((j : ℝ) + 2)) / c) atTop (𝓝 Xinf) := by
      have h2 : Tendsto (fun j : ℕ => V / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [Xinf] using ((tendsto_const_nhds (x := V)).sub h2).div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds (fun j => ?_) (fun j => min_le_left _ _)
    refine le_min ?_ (div_le_div_of_nonneg_right (hint j) hc0.le)
    exact div_le_div_of_nonneg_right (by linarith [hεj j]) hc0.le
  exact ⟨χ, X, hχ, hne, h1, hts, hX0, hXχ, hX⟩

set_option maxHeartbeats 1000000 in
/-- **`gd-thm:lower`, paper form.** Under `ass:design` (`AssDesign D`, eventually nonempty designs) and
`gd-ass:boundary` (`BoundaryScoreAss` with `A ≥ 0`, `BoundaryDensityAss`), `f₀` and the score symbols even (real
field), `DrE(0,η₀) = s`, and `D` bounded with `|∂D| = 0`, `|D̄| > 0`: for every `ε > 0`, eventually
`I^eff_n ≥ (1 − ε)κ log n`, `κ = |D̄|A|S^{d-1}|/{2d(2π)^d}` — that is, `liminf I^eff_n/log n ≥ κ`. No taper
inputs. -/
theorem gd_thm_lower_paper (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 ≤ A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hdes : AssDesign D C.x) (hKn : ∀ᶠ n in atTop, 0 < C.K n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  intro ε hε
  rcases hA.lt_or_eq with hA | hA
  · obtain ⟨χ, X, hχ, hne, h1, hts, hX0, hXχ, hX⟩ := exists_tapers hD hfr hvol
    have hlow := gd_thm_lower_P1_concrete hd J hB hA hseven C hDen heven hx hpos hdrm hdri hDs hdes hKn
      (by positivity) hX hX0 χ hχ hne h1 hts hXχ ε hε
    refine hlow.mono fun n hn => le_trans (le_of_eq ?_) hn.2
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · subst hA
    exact Eventually.of_forall fun n => by
      simpa using effInfo_nonneg C hx hpos hdri J n

set_option maxHeartbeats 1000000 in
/-- **`gd-cor:universal`, paper form, for the Fisher information.** Hypotheses: `gd-ass:boundary` (`A ≥ 0`),
`ass:design`, `D` bounded with `|∂D| = 0` and `|D̄| > 0`, `n` distinct design points in `D`; `f₀`, `s` even;
`F` is the parametric spectral family with `F(0,η₀) = f₀` (`C.F_zero`), `DrE(u,η)` the derivative of
`u ↦ F(u,η)/f₀ − 1` (`hC1`), dominated near `u = 0` (`hdom`), and `DrE(0,η₀) = s` (`hDs`). Conclusion, with
`κ = |D̄|A|S^{d-1}|/{2d(2π)^d}`: `(I_n)_JJ/log n → κ` and `I^eff_n/log n → κ` both for `Iₙ = ½tr(Σ⁻¹Σ'Σ⁻¹Σ')` and
for the Fisher information field `Iₙ(0,η₀) = E[sc scᵀ]` (equal, since `Σ' = ∂Σ`), and `κ ≤ liminf I^eff_n/log n`. -/
theorem gd_cor_universal_paper (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 ≤ A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hC1 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u)
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) :
    let κ := (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d)
    let I := C.toCovData hx hpos DrE
    Tendsto (fun n : ℕ => I.info n C.η0 J J / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) J / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => I.infoField n 0 C.η0 J J / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) J / Real.log n) atTop
        (𝓝 κ) ∧
      κ ≤ liminf (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) J / Real.log n) atTop := by
  intro κ I
  have hdri := Bridge.P1CovData.integrable_dSig_of_dom DrE hdrm hdom
  have hIsD : I.IsDeriv := Bridge.P1CovData.isDeriv_toCovData hx hpos DrE hC1 hdrm hdom
  have hfield : ∀ n, I.infoField n 0 C.η0 = I.info n C.η0 := fun n =>
    MLEJets.DeriveSup.infoField_zero I hIsD n C.η0
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hκ : κ = (volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d := by
    simp only [κ]; field_simp
  have main : Tendsto (fun n : ℕ => I.info n C.η0 J J / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) J / Real.log n) atTop (𝓝 κ) := by
    rcases hA.lt_or_eq with hA' | hA'
    · rw [hκ]
      exact gd_cor_universal_P1_concrete hd J hB hA' hseven C hDen heven hx hpos hdrm hdri hDs hD hfr hvol hKn hxD
        hdes
    · -- `A = 0`: `0 ≤ I^eff ≤ (I_n)_JJ ≤ ε log n` eventually
      subst hA'
      have hκ0 : κ = 0 := by simp [κ]
      rw [hκ0]
      obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
      have hup := info_JJ_upper hd J hB le_rfl C hx hpos hdri (fun n ω => hDs n J ω) hf hDen.slowVar heven hD hvol
        hKn hxD
      have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log n :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
      have hsq : ∀ (g : ℕ → ℝ), (∀ n, 0 ≤ g n) → (∀ n, g n ≤ I.info n C.η0 J J) →
          Tendsto (fun n => g n / Real.log n) atTop (𝓝 0) := by
        intro g hg0 hgI
        refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
        · filter_upwards [hlog] with n hn
          exact lt_of_lt_of_le ha (div_nonneg (hg0 n) hn.le)
        · filter_upwards [hlog, hup (a / 2) (by positivity)] with n hn hu
          rw [div_lt_iff₀ hn]
          have : I.info n C.η0 J J ≤ a / 2 * Real.log n := by simpa using hu
          nlinarith [hgI n]
      have h0 : ∀ n, 0 ≤ GaussianLean.Skeleton.P2effInfo (I.info n C.η0) J := effInfo_nonneg C hx hpos hdri J
      have hle : ∀ n, GaussianLean.Skeleton.P2effInfo (I.info n C.η0) J ≤ I.info n C.η0 J J :=
        p2effInfo_le_diag C hx hpos hdri J
      exact ⟨hsq _ (fun n => (h0 n).trans (hle n)) fun n => le_rfl, hsq _ h0 hle⟩
  simp only [hfield]
  exact ⟨main.1, main.2, main.1, main.2, main.2.liminf_eq.ge⟩

end MLEJets.Part1Lower
