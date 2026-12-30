import MLEJets.Bridge.P1CorVerifyPeriodicGpLower

/-!
# `cor:verify`(b), periodic designs, part 34: `gd-lem:taperc`(1) for score-weighted (signed) densities

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*, numerator (l.474-476): the numerator of the
test involves `∫ g|q_k|²` with the signed score-weighted density `g = s_vf₀`. The library `qnorm_sub_le` treats a
positive density; here `|g| ≤ S_g f` and `|g(k+ζ) - g(k)| ≤ εf(k)` near `k` give
`|∫g|q_k|² - g(k)∫|F|²| ≤ f(k)(ε∫|F|² + S_g(C_f+1)τ_R)` (`qform_sub_le`), and with slow variation of `s = g/f`
(`|s(k+ζ) - s(k)| ≤ ε` near `k`) and of `f` this yields `∫g|q_k|² = (2π)^d‖χ‖²g(k) + o(f(k))`
(`qform_asymp`).

General (namespace `MLEJets.Periodic`):
* **`qform_sub_le`**: the quantitative core;
* **`qform_asymp`**: for every `η > 0` there is `ρ` with `|∫g|q_k|² - (∫|F|²)g(k)| ≤ η·f(k)` for `|k| ≥ ρ`;
* **`slowRel_of_mul`**: `g = s·f` with `s` bounded and slowly varying and `f` with `ass:tr-density`(ii) satisfies the
  relative slow-variation hypothesis of `qform_asymp`.

Pattern-level (`MLEJets.Periodic.PerPattern`):
* **`cell_compl_le`**: two-sided cell-vs-`ℝ^d` error for one alias term,
  `|∫_{C_h}g(ω+v)|F(ω-k)|² - ∫g(ω+v)|F(ω-k)|²| ≤ C(1+c₀/h)^{-M'}f(k+v)` for `|k| ≤ c₀/h`, with integrability.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory GaussianLean GaussianLean.Taper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`gd-lem:taperc`(1) for a signed density, quantitative core**: if `|g| ≤ S_gf` (`S_g ≥ 0`, `g` measurable) and
`|g(ζ+k) - g(k)| ≤ εf(k)` for `|ζ| ≤ R`, then
`|∫g|F(·-k)|² - g(k)∫|F|²| ≤ f(k)(ε∫|F|² + S_g(C_f+1)τ_R)`, `τ_R = ∫_{|ζ|>R}(1+|ζ|)^{M_f}|F|²`. -/
theorem qform_sub_le {f g : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hgm : Measurable g) {Sg : ℝ}
    (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω) {F : V → ℂ} (hF : Taper.RapidDecay F)
    (hc : Continuous F) (k : V) (R ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ ζ : V, ‖ζ‖ ≤ R → |g (ζ + k) - g k| ≤ ε * f k) :
    |qnorm g F k - g k * ∫ ζ, ‖F ζ‖ ^ 2| ≤
      f k * (ε * (∫ ζ, ‖F ζ‖ ^ 2) + Sg * (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  set S := {ζ : V | R < ‖ζ‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  set w : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hw : Integrable w := hF.integrable_weight_sq hc Mf
  have hF2 : Integrable (fun ζ => ‖F ζ‖ ^ 2) := hF.integrable_sq hc
  have hI0 : Integrable (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) := by
    have := (hf.integrable_qnorm hF hc k).comp_add_right k
    simpa using this
  have hI1 : Integrable (fun ζ => g (ζ + k) * ‖F ζ‖ ^ 2) := by
    refine (hI0.const_mul Sg).mono' ?_ (Filter.Eventually.of_forall fun ζ => ?_)
    · exact ((hgm.comp (measurable_id.add_const k)).mul
        ((hc.norm.pow 2).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖F ζ‖), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hgf _) (sq_nonneg _)
  have hq : qnorm g F k = ∫ ζ, g (ζ + k) * ‖F ζ‖ ^ 2 := by
    unfold qnorm
    have := integral_sub_right_eq_self (μ := (volume : Measure V)) (fun ζ => g (ζ + k) * ‖F ζ‖ ^ 2) k
    simp only [sub_add_cancel] at this
    exact this
  set Bd : V → ℝ := fun ζ => ε * f k * ‖F ζ‖ ^ 2 + Sg * (Cf + 1) * f k * S.indicator w ζ
  have hBd : Integrable Bd :=
    (hF2.const_mul (ε * f k)).add ((hw.indicator hS).const_mul (Sg * (Cf + 1) * f k))
  have hpt : ∀ ζ, |(g (ζ + k) - g k) * ‖F ζ‖ ^ 2| ≤ Bd ζ := by
    intro ζ
    have hw0 : 0 ≤ w ζ := by have := Taper.one_add_norm_pos ζ; positivity
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖F ζ‖ ^ 2)]
    by_cases hζ : ‖ζ‖ ≤ R
    · have hind : 0 ≤ S.indicator w ζ := Set.indicator_nonneg (fun _ _ => hw0) ζ
      calc |g (ζ + k) - g k| * ‖F ζ‖ ^ 2 ≤ ε * f k * ‖F ζ‖ ^ 2 := by gcongr; exact hε ζ hζ
        _ ≤ Bd ζ := by
          simp only [Bd]
          have : 0 ≤ Sg * (Cf + 1) * f k * S.indicator w ζ := by positivity
          linarith
    · have hmem : ζ ∈ S := by simp only [S, Set.mem_ofPred_eq]; linarith
      rw [show Bd ζ = ε * f k * ‖F ζ‖ ^ 2 + Sg * (Cf + 1) * f k * w ζ by
        simp [Bd, Set.indicator_of_mem hmem]]
      have hone : 1 ≤ (1 + ‖ζ‖) ^ Mf := Real.one_le_rpow (Taper.one_le_one_add_norm ζ) hf.Mf_nonneg
      have hr := hf.ratio (ζ + k) k
      simp only [add_sub_cancel_right] at hr
      have h1 := hgf (ζ + k)
      have h2 := hgf k
      have habs : |g (ζ + k) - g k| ≤ Sg * (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k := by
        have h3 : |g (ζ + k) - g k| ≤ |g (ζ + k)| + |g k| := abs_sub _ _
        have h4 : Sg * f (ζ + k) ≤ Sg * (Cf * (1 + ‖ζ‖) ^ Mf * f k) := mul_le_mul_of_nonneg_left hr hSg
        have h5 : Sg * f k ≤ Sg * ((1 + ‖ζ‖) ^ Mf * f k) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hfk.le hone) hSg
        nlinarith
      have : 0 ≤ ε * f k * ‖F ζ‖ ^ 2 := by positivity
      calc |g (ζ + k) - g k| * ‖F ζ‖ ^ 2 ≤ Sg * (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k * ‖F ζ‖ ^ 2 := by gcongr
        _ = Sg * (Cf + 1) * f k * w ζ := by simp only [w]; ring
        _ ≤ _ := by linarith
  have hdiff : qnorm g F k - g k * ∫ ζ, ‖F ζ‖ ^ 2 = ∫ ζ, (g (ζ + k) - g k) * ‖F ζ‖ ^ 2 := by
    rw [hq, ← integral_const_mul, ← integral_sub hI1 (hF2.const_mul _)]
    congr 1; ext ζ; ring
  rw [hdiff]
  calc |∫ ζ, (g (ζ + k) - g k) * ‖F ζ‖ ^ 2| ≤ ∫ ζ, |(g (ζ + k) - g k) * ‖F ζ‖ ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ζ, Bd ζ := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hBd
        (Filter.Eventually.of_forall hpt)
    _ = ε * f k * (∫ ζ, ‖F ζ‖ ^ 2) + Sg * (Cf + 1) * f k * ∫ ζ in S, w ζ := by
        simp only [Bd]
        rw [integral_add (hF2.const_mul _) ((hw.indicator hS).const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator hS]
    _ = _ := by ring

/-- **`gd-lem:taperc`(1) for a signed density**: if `|g| ≤ S_gf` and `g` varies slowly relative to `f`
(for every `R, ε > 0` there is `ρ` with `|g(k+ζ) - g(k)| ≤ εf(k)` for `|k| ≥ ρ`, `|ζ| ≤ R`; e.g. `g = s f` with `s`
bounded and slowly varying and `f` with `ass:tr-density`(ii)), then for every `η > 0` there is `ρ` with
`|∫g|q_k|² - (∫|F|²)g(k)| ≤ ηf(k)` for `|k| ≥ ρ` (`F = 𝓕χ`, `∫|F|² = (2π)^d‖χ‖²`). -/
theorem qform_asymp {f g : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hgm : Measurable g) {Sg : ℝ}
    (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : V, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R → |g (ζ + k) - g k| ≤ ε * f k)
    {F : V → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ k : V, ρ ≤ ‖k‖ → |qnorm g F k - g k * ∫ ζ, ‖F ζ‖ ^ 2| ≤ η * f k := by
  intro η hη
  obtain ⟨Ct, hCt0, hCt⟩ := hF.tail_le hc Mf 1 zero_le_one
  set N := ∫ ζ, ‖F ζ‖ ^ 2
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hCf := hf.one_le_Cf
  set A := Sg * (Cf + 1) * Ct
  have hA : 0 ≤ A := by positivity
  -- choose `R` with `A(1+R)^{-1} ≤ η/2`
  set R := 2 * A / η
  have hR : 0 ≤ R := by positivity
  have htail : Sg * (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 ≤ η / 2 := by
    have h1 := hCt R hR
    rw [Real.rpow_neg_one] at h1
    have h2 : Sg * (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 ≤ A * (1 + R)⁻¹ := by
      simp only [A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) hSg
    refine h2.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have : A ≤ η / 2 * R := by simp only [R]; field_simp; linarith
    nlinarith
  set ε := η / (2 * (N + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ⟩ := hslow R ε hε
  refine ⟨ρ, fun k hk => ?_⟩
  have H := qform_sub_le hf hgm hSg hgf hF hc k R ε hε.le fun ζ hζ => hρ k ζ hk hζ
  have hεN : ε * N ≤ η / 2 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hfk := (hf.pos k).le
  calc _ ≤ _ := H
    _ ≤ f k * (η / 2 + η / 2) := mul_le_mul_of_nonneg_left (add_le_add hεN htail) hfk
    _ = η * f k := by ring

/-- **Relative slow variation of `g = s·f`**: if `|s| ≤ S`, `s` varies slowly (`|s(k+ζ) - s(k)| ≤ ε` for `|k| ≥ ρ`,
`|ζ| ≤ R`) and `f > 0` has `ass:tr-density`(ii), then `|g(k+ζ) - g(k)| ≤ εf(k)` eventually: the hypothesis `hslow`
of `qform_asymp` for the score-weighted density `s_vf₀`. -/
theorem slowRel_of_mul {f s : V → ℝ} (hfpos : ∀ ω, 0 < f ω) (hfs : SlowVar f) {S : ℝ} (hS : 0 ≤ S)
    (hsb : ∀ ω, |s ω| ≤ S)
    (hss : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : V, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R → |s (ζ + k) - s k| ≤ ε) :
    ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : V, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |s (ζ + k) * f (ζ + k) - s k * f k| ≤ ε * f k := by
  intro R ε hε
  set η := min 1 (ε / (2 * (S + 2)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηS : η * (S + 2) ≤ ε / 2 := by
    have := min_le_right 1 (ε / (2 * (S + 2)))
    calc η * (S + 2) ≤ ε / (2 * (S + 2)) * (S + 2) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = ε / 2 := by field_simp
  obtain ⟨ρ1, hρ1⟩ := hfs R η hη0
  obtain ⟨ρ2, hρ2⟩ := hss R η hη0
  refine ⟨max (max ρ1 (ρ1 + R)) ρ2, fun k ζ hk hζ => ?_⟩
  have hk1 : ρ1 ≤ ‖k‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : ρ1 + R ≤ ‖k‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk3 : ρ2 ≤ ‖k‖ := (le_max_right _ _).trans hk
  have hfk := hfpos k
  have hfz := hfpos (ζ + k)
  -- `f(k) ≤ (1+η)f(k+ζ)` and `f(k+ζ) ≤ (1+η)f(k)`
  have hA : f k ≤ (1 + η) * f (k + ζ) := hρ1 k ζ hk1 hζ
  have hB : f (ζ + k) ≤ (1 + η) * f (ζ + k + -ζ) := by
    refine hρ1 (ζ + k) (-ζ) ?_ (by rwa [norm_neg])
    have := norm_sub_norm_le k (-ζ)
    rw [sub_neg_eq_add, norm_neg, add_comm k ζ] at this
    linarith
  rw [add_neg_cancel_comm] at hB
  rw [add_comm k ζ] at hA
  have hsd := hρ2 k ζ hk3 hζ
  have hsk := hsb k
  -- `|f(k+ζ) - f(k)| ≤ ηf(k)·(1+η)`… bound crudely by `2η f(k)`
  have hdf : |f (ζ + k) - f k| ≤ 2 * η * f k := by
    rw [abs_le]; constructor
    · -- `f(k+ζ) ≥ f(k)/(1+η) ≥ (1-η)f(k)`
      nlinarith
    · nlinarith
  have e : s (ζ + k) * f (ζ + k) - s k * f k = (s (ζ + k) - s k) * f (ζ + k) + s k * (f (ζ + k) - f k) := by ring
  rw [e]
  calc |(s (ζ + k) - s k) * f (ζ + k) + s k * (f (ζ + k) - f k)|
      ≤ |s (ζ + k) - s k| * f (ζ + k) + |s k| * |f (ζ + k) - f k| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hfz]
    _ ≤ η * ((1 + η) * f k) + S * (2 * η * f k) := by
        gcongr
    _ = (η * (1 + η) + S * (2 * η)) * f k := by ring
    _ ≤ ε * f k := by
        have h1 : η * (1 + η) ≤ 2 * η := by nlinarith
        have h2 : η * (1 + η) + S * (2 * η) ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_right h2 hfk.le

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory GaussianLean GaussianLean.Taper Matrix

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Cell versus `ℝ^d` for one alias term** (two-sided, for the numerator): for `|g| ≤ S_gf` and a rapidly
decaying `F`, there is `C` (independent of `h, k, v`) with
`|∫_{C_h}g(ω+v)|F(ω-k)|² - ∫_{ℝ^d}g(ω+v)|F(ω-k)|²| ≤ C(1 + c₀/h)^{-M'}f(k+v)` for `|k| ≤ c₀/h`,
`c₀ = π/(2√‖Bᵀ‖_F)`: outside the cell `|ω-k| > c₀/h` (`ball_subset_cell`). -/
theorem cell_compl_le {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω) {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F)
    (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → ∀ k v : Fin d → ℝ,
      ‖(WithLp.toLp 2 k : E)‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h →
      Integrable (fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) ∧
      |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
          ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤
        C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') * f (k + v) := by
  obtain ⟨Ct, hCt0, hCt⟩ := hF.tail_le hc Mf M' hM'
  have hCf := hf.one_le_Cf
  refine ⟨Sg * Cf * Ct, by positivity, fun {h} hh k v hk => ?_⟩
  set R := Real.pi / (2 * √(frob P.Bᵀ)) / h
  have hR : 0 ≤ R := by have := Real.sqrt_pos.2 (frob_pos P.Bᵀ); positivity
  set Ψ : E → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hΨ : Integrable Ψ := hF.integrable_weight_sq hc Mf
  set Sx : Set E := {ζ | R < ‖ζ‖}
  have hSx : MeasurableSet Sx := measurableSet_lt measurable_const measurable_norm
  set Ψt : E → ℝ := Sx.indicator Ψ
  have hΨt : Integrable Ψt := hΨ.indicator hSx
  have hpi : ∀ φ : E → ℝ, Integrable φ → Integrable (fun ω : Fin d → ℝ => φ (WithLp.toLp 2 (ω - k))) ∧
      ∫ ω : Fin d → ℝ, φ (WithLp.toLp 2 (ω - k)) = ∫ x, φ x := fun φ hφ => by
    have h1 : Integrable (fun ω : Fin d → ℝ => φ (WithLp.toLp 2 ω)) :=
      ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding).2 hφ
    refine ⟨h1.comp_sub_right k, ?_⟩
    rw [integral_sub_right_eq_self (fun ω : Fin d → ℝ => φ (WithLp.toLp 2 ω)) k]
    exact (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding φ
  set K0 := Sg * Cf * f (k + v)
  have hK0 : 0 ≤ K0 := by
    have : 0 < f (k + v) := by simpa using hf.pos (WithLp.toLp 2 (k + v))
    positivity
  -- pointwise domination
  have hdom : ∀ ω, |g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤ K0 * Ψ (WithLp.toLp 2 (ω - k)) := by
    intro ω
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖F (WithLp.toLp 2 (ω - k))‖)]
    have h1 := hgf (ω + v)
    have h2 := hf.ratio (WithLp.toLp 2 (ω + v)) (WithLp.toLp 2 (k + v))
    have e : WithLp.toLp 2 (ω + v) - WithLp.toLp 2 (k + v) = (WithLp.toLp 2 (ω - k) : E) := by
      rw [← WithLp.toLp_sub]; congr 1; abel
    rw [e] at h2
    calc |g (ω + v)| * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 ≤ Sg * f (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ Sg * (Cf * (1 + ‖(WithLp.toLp 2 (ω - k) : E)‖) ^ Mf * f (k + v)) *
            ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hSg) (sq_nonneg _)
      _ = K0 * Ψ (WithLp.toLp 2 (ω - k)) := by simp only [K0, Ψ]; ring
  have hGm : Measurable fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 :=
    (hgm.comp (measurable_id.add_const v)).mul
      ((hc.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const))).norm.pow 2).measurable
  obtain ⟨hHi, -⟩ := hpi Ψ hΨ
  have hGi : Integrable (fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
    (hHi.const_mul K0).mono' hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hdom ω)
  refine ⟨hGi, ?_⟩
  -- outside the cell, `|ω - k| > R`
  have hout : ∀ ω ∉ P.cell h, R < ‖(WithLp.toLp 2 (ω - k) : E)‖ := by
    intro ω hω
    have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    have h1 : ¬ (ω ⬝ᵥ ω ≤ (Real.pi / h) ^ 2 / frob P.Bᵀ) := fun hb => hω (P.ball_subset_cell hh hb)
    rw [not_le, ← norm_toLp_sq] at h1
    have h2 : Real.pi / h / √(frob P.Bᵀ) < ‖(WithLp.toLp 2 ω : E)‖ := by
      rw [div_lt_iff₀ hF0]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (frob_pos P.Bᵀ).le]
      rw [div_lt_iff₀ (frob_pos P.Bᵀ)] at h1
      linarith
    have h3 : ‖(WithLp.toLp 2 ω : E)‖ - ‖(WithLp.toLp 2 k : E)‖ ≤ ‖(WithLp.toLp 2 (ω - k) : E)‖ := by
      rw [WithLp.toLp_sub]; exact norm_sub_norm_le _ _
    have e : Real.pi / h / √(frob P.Bᵀ) - R = R := by simp only [R]; field_simp; ring
    linarith
  have hsplit := integral_add_compl (P.cell_measurable h) hGi
  obtain ⟨hTi, hTe⟩ := hpi Ψt hΨt
  have hb : |∫ ω in (P.cell h)ᶜ, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤
      Sg * Cf * Ct * (1 + R) ^ (-M') * f (k + v) := by
   calc |∫ ω in (P.cell h)ᶜ, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2|
      ≤ ∫ ω in (P.cell h)ᶜ, |g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ ω in (P.cell h)ᶜ, K0 * Ψt (WithLp.toLp 2 (ω - k)) := by
        refine setIntegral_mono_on hGi.abs.integrableOn (hTi.const_mul K0).integrableOn
          (P.cell_measurable h).compl fun ω hω => ?_
        have hmem : (WithLp.toLp 2 (ω - k) : E) ∈ Sx := hout ω hω
        simp only [Ψt, Set.indicator_of_mem hmem]
        exact hdom ω
    _ ≤ ∫ ω, K0 * Ψt (WithLp.toLp 2 (ω - k)) :=
        setIntegral_le_integral (hTi.const_mul K0) (Filter.Eventually.of_forall fun ω =>
          mul_nonneg hK0 (Set.indicator_nonneg (fun ζ _ => by
            have := Taper.one_add_norm_pos ζ; positivity) _))
    _ = K0 * ∫ x in Sx, Ψ x := by rw [integral_const_mul, hTe, integral_indicator hSx]
    _ ≤ K0 * (Ct * (1 + R) ^ (-M')) := mul_le_mul_of_nonneg_left (hCt R hR) hK0
    _ = Sg * Cf * Ct * (1 + R) ^ (-M') * f (k + v) := by simp only [K0]; ring
  have key : (∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
      ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 =
      -∫ ω in (P.cell h)ᶜ, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 := by
    linarith [hsplit]
  have hfin : |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
      ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤ Sg * Cf * Ct * (1 + R) ^ (-M') * f (k + v) := by
    rw [key, abs_neg]; exact hb
  exact hfin

end MLEJets.Periodic.PerPattern
