import MLEJets.Bridge.P1CorVerifyPeriodicNumSep

/-!
# `cor:verify`(b), periodic designs: the numerator layer with *local* slow variation (uniform in the density)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, lower bound (l.474-476), and `cor:verify`(b) (l.494-497), where
the taper chain is applied to `g_ϑ = r_ϑf₀` *uniformly* in `ϑ ∈ U_n`. The single-function lemmas `qform_asymp`,
`alias_cell_asymp_sep`, `cell_num_asymp_sep`, … hide their constants `C, ρ` behind `∃` after fixing `f, g`.
Here the constants are chosen **before** `f, g`: they depend only on `(C_f, M_f, S_g, F, M')`, and the slow-variation
hypothesis is replaced by a *local* one at the frequencies involved (`|g(ζ+k) − g(k)| ≤ εf(k)` for `|ζ| ≤ R`).
A family `g_τ, f_τ` with uniform constants and uniform slow variation then satisfies all hypotheses at once.

* **`qform_loc`** (uniform `qform_asymp`): `∀ η, ∃ R ε, ∀ f g k`, local slowness at `k` ⇒
  `|∫g|F(·−k)|² − g(k)∫|F|²| ≤ ηf(k)`;
* **`cell_compl_le_loc`** (uniform `cell_compl_le_sep`);
* **`alias_cell_loc`** (uniform `alias_cell_asymp_sep`);
* **`cell_num_loc`** (uniform `cell_num_asymp_sep`);
* **`trace_blockX_main_loc`**, **`trace_blockX_main_whiten_loc`**, **`taperCols_num_main_loc`**
  (uniform `trace_blockX_main_sep`, `trace_blockX_main_whiten_sep`, `taperCols_num_main_sep`);
* **`slow_loc_of_unif`**: a uniform slow-variation hypothesis for a family gives the local one beyond a common `ρ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory GaussianLean GaussianLean.Taper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`qform_asymp`, uniform in the densities**: for every `η > 0` there are `R, ε > 0`, depending only on
`(C_f, M_f, S_g, F)`, such that for every `DensityRatio f (C_f, M_f)`, every measurable `g` with `|g| ≤ S_gf` and
every `k` with `|g(ζ+k) − g(k)| ≤ εf(k)` for `|ζ| ≤ R`: `|∫g|F(·−k)|² − g(k)∫|F|²| ≤ ηf(k)`. -/
theorem qform_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg) {F : V → ℂ} (hF : Taper.RapidDecay F)
    (hc : Continuous F) :
    ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {f g : V → ℝ}, DensityRatio f Cf Mf → Measurable g →
      (∀ ω, |g ω| ≤ Sg * f ω) → ∀ k : V, (∀ ζ : V, ‖ζ‖ ≤ R → |g (ζ + k) - g k| ≤ ε * f k) →
      |qnorm g F k - g k * ∫ ζ, ‖F ζ‖ ^ 2| ≤ η * f k := by
  intro η hη
  obtain ⟨Ct, hCt0, hCt⟩ := hF.tail_le hc Mf 1 zero_le_one
  set N := ∫ ζ, ‖F ζ‖ ^ 2
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  set A := Sg * (|Cf| + 1) * Ct
  have hA : 0 ≤ A := by positivity
  set R := 2 * A / η
  have hR : 0 ≤ R := by positivity
  set ε := η / (2 * (N + 1))
  have hε : 0 < ε := by positivity
  refine ⟨R, ε, hε, fun {f g} hf hgm hgf k hloc => ?_⟩
  have htail : Sg * (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 ≤ η / 2 := by
    have h1 := hCt R hR
    rw [Real.rpow_neg_one] at h1
    have hI0 : 0 ≤ ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_lt measurable_const measurable_norm) fun ζ _ => by
        have := Taper.one_add_norm_pos ζ; positivity
    have hCa : Cf + 1 ≤ |Cf| + 1 := by linarith [le_abs_self Cf]
    have h2 : Sg * (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 ≤ A * (1 + R)⁻¹ := by
      calc Sg * (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
          ≤ Sg * (|Cf| + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCa hSg) hI0
        _ ≤ Sg * (|Cf| + 1) * (Ct * (1 + R)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = A * (1 + R)⁻¹ := by simp only [A]; ring
    refine h2.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have : A ≤ η / 2 * R := by simp only [R]; field_simp; linarith
    nlinarith
  have H := qform_sub_le hf hgm hSg hgf hF hc k R ε hε.le hloc
  have hεN : ε * N ≤ η / 2 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hfk := (hf.pos k).le
  calc _ ≤ _ := H
    _ ≤ f k * (η / 2 + η / 2) := mul_le_mul_of_nonneg_left (add_le_add hεN htail) hfk
    _ = η * f k := by ring

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Cell versus `ℝ^d` for one alias term, uniform in the densities** (`cell_compl_le_sep` with `C` chosen before
`f, g`: `C = S_g|C_f|C_t`). -/
theorem cell_compl_le_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg) {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F)
    (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ {f g : (Fin d → ℝ) → ℝ}, DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf →
      Measurable g → (∀ ω, |g ω| ≤ Sg * f ω) → ∀ {h : ℝ}, 0 < h → ∀ k v : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      Integrable (fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) ∧
      |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
          ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤
        C * (1 + t) ^ (-M') * f (k + v) := by
  obtain ⟨Ct, hCt0, hCt⟩ := hF.tail_le hc Mf M' hM'
  refine ⟨Sg * |Cf| * Ct, by positivity, fun {f g} hf hgm hgf {h} hh k v {t} ht hk => ?_⟩
  have hCf := hf.one_le_Cf
  rw [abs_of_pos (by linarith : (0 : ℝ) < Cf)]
  set R := t
  have hR : 0 ≤ R := ht.le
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
  have hout : ∀ ω ∉ P.cell h, R < ‖(WithLp.toLp 2 (ω - k) : E)‖ := fun ω hω => hk.2 ω hω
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

/-- **One alias, two-sided, uniform in the densities** (`alias_cell_asymp_sep` with the constants chosen before
`f, g`, and local slow variation at the alias `k + v`). -/
theorem alias_cell_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {f g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf → Measurable g → (∀ ω, |g ω| ≤ Sg * f ω) →
      ∀ {h : ℝ}, 0 < h → ∀ k v : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ ζ : E, ‖ζ‖ ≤ R → |g (WithLp.ofLp (ζ + WithLp.toLp 2 (k + v))) - g (k + v)| ≤ ε * f (k + v)) →
      |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - (∫ ζ, ‖F ζ‖ ^ 2) * g (k + v)| ≤
        (C * (1 + t) ^ (-M') + η) * f (k + v) := by
  obtain ⟨C, hC0, hC⟩ := P.cell_compl_le_loc Cf Mf hSg hF hc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R, ε, hε, hq⟩ := qform_loc (V := E) Cf Mf hSg hF hc η hη
  refine ⟨R, ε, hε, fun {f g} hf hgm hgf {h} hh k v {t} ht hk hloc => ?_⟩
  have hgm' : Measurable fun x : E => g (WithLp.ofLp x) := hgm.comp (PiLp.continuous_ofLp 2 _).measurable
  have H1 := (hC hf hgm hgf hh k v ht hk).2
  have H2 := hq (g := fun x : E => g (WithLp.ofLp x)) hf hgm' (fun ω => hgf _) (WithLp.toLp 2 (k + v)) hloc
  rw [← integral_shift_eq_qnorm] at H2
  have e : (∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - (∫ ζ, ‖F ζ‖ ^ 2) * g (k + v) =
      ((∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
        ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) +
      ((∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - g (k + v) * ∫ ζ, ‖F ζ‖ ^ 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add H1 H2
  linarith

/-- **The numerator main term summed over the aliases, uniform in the densities** (`cell_num_asymp_sep` with the
constants chosen before `f, g`, local slow variation at every alias `k_q`). -/
theorem cell_num_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {f g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf → Measurable g → (∀ ω, |g ω| ≤ Sg * f ω) →
      ∀ {h : ℝ}, 0 < h → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ∀ ζ : E, ‖ζ‖ ≤ R → |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h k q))) - g (P.als h k q)| ≤
        ε * f (P.als h k q)) →
      (∀ ω, Summable fun q => f (P.als h ω q)) → ∀ y : Fin p → ℂ,
      |(∫ ω in P.cell h, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re) -
          (∫ ζ, ‖F ζ‖ ^ 2) * (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re| ≤
        (C * (1 + t) ^ (-M') + η) * (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re := by
  obtain ⟨C, hC0, hA0⟩ := P.alias_cell_loc Cf Mf hSg hF hc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, ε, hε, hA⟩ := hA0 η hη
  refine ⟨R0, ε, hε, fun {f g} hf hgm hgf {h} hh k {t} ht hk hloc hsf y => ?_⟩
  have hfm : Measurable f := hf.meas.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hfpos : ∀ ω, 0 < f ω := fun ω => by simpa using hf.pos (WithLp.toLp 2 ω)
  obtain ⟨_Cg, -, hCg⟩ := P.cell_compl_le_loc Cf Mf hSg hF hc M' hM'
  obtain ⟨_Cf, -, hCf⟩ := P.cell_compl_le_loc Cf Mf zero_le_one hF hc M' hM'
  replace hCg := @hCg f g hf hgm hgf
  replace hCf := @hCf f f hf hfm (fun ω => by rw [one_mul, abs_of_pos (hfpos ω)])
  set R := t
  set W := ∫ ζ, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := Taper.one_add_norm_pos ζ; positivity
  set N := ∫ ζ, ‖F ζ‖ ^ 2
  set w : (Fin d → ℤ) → ℝ := fun q => Complex.normSq (P.uq q y)
  have hw : ∀ q, 0 ≤ w q := fun q => Complex.normSq_nonneg _
  set vq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => (2 * Real.pi / h) • P.dual q
  have hals : ∀ ω q, P.als h ω q = ω + vq q := fun _ _ => rfl
  have hsg : ∀ ω, Summable fun q => g (P.als h ω q) := fun ω =>
    Summable.of_norm_bounded ((hsf ω).mul_left Sg) fun q => by rw [Real.norm_eq_abs]; exact hgf _
  set Φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun q ω => w q * (g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2)
  have hpt : ∀ ω, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re = ∑' q, Φ q ω := by
    intro ω
    rw [P.quad_Gp hh.ne' (hsg ω) y, Complex.ofReal_re, ← tsum_mul_left]
    congr 1; funext q; simp only [Φ, w, hals]; ring
  have hint : ∀ q, Integrable (Φ q) (volume.restrict (P.cell h)) := fun q =>
    (((hCg hh k (vq q) ht hk).1).const_mul (w q)).integrableOn
  -- `∫_C ‖Φ_q‖ ≤ w_q S_g C_f W f(k_q)`
  have hnb : ∀ q, ∫ ω in P.cell h, ‖Φ q ω‖ ≤ w q * Sg * (Cf * f (P.als h k q) * W) := by
    intro q
    have hfi := (hCf hh k (vq q) ht hk).1
    calc ∫ ω in P.cell h, ‖Φ q ω‖
        ≤ ∫ ω in P.cell h, w q * Sg * (f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
            (hfi.const_mul _).integrableOn (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Φ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw q),
            abs_of_nonneg (sq_nonneg ‖F (WithLp.toLp 2 (ω - k))‖)]
          have := hgf (ω + vq q)
          have h2 : 0 ≤ ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 := sq_nonneg _
          calc w q * (|g (ω + vq q)| * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2)
              ≤ w q * (Sg * f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h2) (hw q)
            _ = _ := by ring
      _ ≤ ∫ ω, w q * Sg * (f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
          setIntegral_le_integral (hfi.const_mul _) (Filter.Eventually.of_forall fun ω => by
            have := hfpos (ω + vq q); have := hw q; positivity)
      _ = w q * Sg * qnorm (fun x : E => f (WithLp.ofLp x)) F (WithLp.toLp 2 (k + vq q)) := by
          rw [integral_const_mul, integral_shift_eq_qnorm]
      _ ≤ w q * Sg * (Cf * f (P.als h k q) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw q) hSg)
          rw [hals]
          simpa using GaussianLean.TaperGrid.qnorm_le hf hF hc (WithLp.toLp 2 (k + vq q))
  have hsq := P.summable_quad_uq hh.ne' (hsf k) y
  have hsum : Summable fun q => ∫ ω in P.cell h, ‖Φ q ω‖ := by
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun ω => norm_nonneg _) hnb ?_
    refine (hsq.mul_left (Sg * Cf * W)).congr fun q => ?_
    simp only [w]; ring
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hsI : Summable fun q => ∫ ω in P.cell h, Φ q ω :=
    Summable.of_norm_bounded hsum fun q => norm_integral_le_integral_norm _
  have hsM : Summable fun q => w q * (N * g (k + vq q)) := by
    refine ((P.summable_quad_uq hh.ne' (hsg k) y).mul_left N).congr fun q => ?_
    simp only [w, hals]; ring
  have hL : (∫ ω in P.cell h, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re) =
      ∑' q, ∫ ω in P.cell h, Φ q ω := by
    rw [hswap]; exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hM : N * (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re = ∑' q, w q * (N * g (k + vq q)) := by
    rw [P.quad_Gp hh.ne' (hsg k) y, Complex.ofReal_re, ← tsum_mul_left]
    congr 1; funext q; simp only [w, hals]; ring
  have hR : (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re = ∑' q, w q * f (k + vq q) := by
    rw [P.quad_Gp hh.ne' (hsf k) y, Complex.ofReal_re]
    congr 1; funext q; simp only [w, hals]; ring
  rw [hL, hM, hR, ← hsI.tsum_sub hsM, ← tsum_mul_left]
  have hsR : Summable fun q => (C * (1 + R) ^ (-M') + η) * (w q * f (k + vq q)) := by
    refine (hsq.mul_left (C * (1 + R) ^ (-M') + η)).congr fun q => ?_
    simp only [w, hals]; ring
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hsR.hasSum fun q => ?_
  rw [Real.norm_eq_abs]
  have H := hA hf hgm hgf hh k (vq q) ht hk (hloc q)
  have e : (∫ ω in P.cell h, Φ q ω) - w q * (N * g (k + vq q)) =
      w q * ((∫ ω in P.cell h, g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - N * g (k + vq q)) := by
    simp only [Φ]; rw [integral_const_mul]; ring
  rw [e, abs_mul, abs_of_nonneg (hw q)]
  calc w q * |(∫ ω in P.cell h, g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - N * g (k + vq q)|
      ≤ w q * ((C * (1 + R) ^ (-M') + η) * f (k + vq q)) := mul_le_mul_of_nonneg_left H (hw q)
    _ = _ := by ring

/-- **Per-block numerator, main term, uniform in the densities** (`trace_blockX_main_sep`). -/
theorem trace_blockX_main_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {f g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf → Measurable g → (∀ ω, |g ω| ≤ Sg * f ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ∀ ζ : E, ‖ζ‖ ≤ R → |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h k q))) - g (P.als h k q)| ≤
        ε * f (P.als h k q)) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ) {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        ∑ i, |hB.eigenvalues i| * ((h ^ d * |P.B.det|)⁻¹ ^ 2 *
          ((C * (1 + t) ^ (-M') + η) *
            (star (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) ⬝ᵥ
              (P.Gp h f k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))).re)) := by
  have hFn : Taper.RapidDecay fun x => angFT χ (-x) := rapidDecay_comp_neg hFr
  have hFnc : Continuous fun x : E => angFT χ (-x) := hFc.comp continuous_neg
  obtain ⟨C, hC0, hA⟩ := P.cell_num_loc Cf Mf hSg hFn hFnc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, ε, hε, hρ0⟩ := hA η hη
  refine ⟨R0, ε, hε, fun {f g} hf hgm hgf hgi hge {h} hh hh1 k {t} ht hk hkq hsf {n} rr lam hcov hinj S Bk hB => ?_⟩
  have hρ := @hρ0 f g hf hgm hgf
  have hs : ∀ ω, Summable fun q => |g (P.als h ω q)| := fun ω =>
    Summable.of_nonneg_of_le (fun q => abs_nonneg _) (fun q => hgf _) ((hsf ω).mul_left Sg)
  have H1 := P.trace_blockX_approx_sep hh hh1 hr hrN rr lam hgm hgi hge hs hc hN hg hFc hCχ hF hcov hinj ht hk S hB
  set A2 := (h ^ d * |P.B.det|)⁻¹ ^ 2
  have hA2 : 0 ≤ A2 := by positivity
  set u : Fin p → Fin p → ℂ := fun i r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i
  have hDD : ∀ x : Fin p → ℂ, (P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, P.conj_mul_Dph, one_mulVec]
  have hNn : (∫ ζ, ‖angFT χ (-ζ)‖ ^ 2) = ∫ ζ, ‖angFT χ ζ‖ ^ 2 :=
    integral_neg_eq_self (fun ζ => ‖angFT χ ζ‖ ^ 2) volume
  set N0 := ∫ ζ, ‖angFT χ ζ‖ ^ 2
  -- per-eigenvector main term
  have hI : ∀ i, |(∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re| ≤
      A2 * ((C * (1 + t) ^ (-M') + η) *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h f k *ᵥ (S *ᵥ u i))).re) := by
    intro i
    have H := hρ hh k ht hk hkq hsf (S *ᵥ u i)
    rw [hNn] at H
    simp only [hDD]
    have e : (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) - A2 * N0 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re =
        A2 * ((∫ ω in P.cell h, ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) -
          N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by
      have hi : (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) =
          A2 * ∫ ω in P.cell h, ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
            (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [mul_assoc])
      rw [hi]; ring
    rw [e, abs_mul, abs_of_nonneg hA2]
    exact mul_le_mul_of_nonneg_left H hA2
  have hT : (Bk * (Sᴴ * P.Gp h g k * S)).trace.re =
      ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re := by
    rw [trace_herm_mul hB, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, quad_conjTranspose]
  rw [hT]
  set M := ∑ i, hB.eigenvalues i * ∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re
  have H2 : |M - A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re| ≤
      ∑ i, |hB.eigenvalues i| * (A2 * ((C * (1 + t) ^ (-M') + η) *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h f k *ᵥ (S *ᵥ u i))).re)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e : hB.eigenvalues i * (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) =
        hB.eigenvalues i * ((∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left (hI i) (abs_nonneg _)
  have e3 : (Bk * P.blockX h g χ k rr lam S).trace.re -
      A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re =
      ((Bk * P.blockX h g χ k rr lam S).trace.re - M) +
      (M - A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by ring
  rw [e3]
  exact (abs_add_le _ _).trans (add_le_add H1 H2)

/-- **Per-block numerator, whitened, uniform in the densities** (`trace_blockX_main_whiten_sep`). -/
theorem trace_blockX_main_whiten_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {f g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf → Measurable g → (∀ ω, |g ω| ≤ Sg * f ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ∀ ζ : E, ‖ζ‖ ≤ R → |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h k q))) - g (P.als h k q)| ≤
        ε * f (P.als h k q)) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ), Sᴴ * P.Gp h f k * S = 1 →
      ∀ {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
          ∑ i, |hB.eigenvalues i| := by
  obtain ⟨C, hC0, hA⟩ := P.trace_blockX_main_loc Cf Mf hSg hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, ε, hε, hρ0⟩ := hA η hη
  refine ⟨R0, ε, hε, fun {f g} hf hgm hgf hgi hge {h} hh hh1 k {t} ht hk hkq hsf {n} rr lam hcov hinj S hS Bk hB => ?_⟩
  have hρ := @hρ0 f g hf hgm hgf hgi hge
  refine (hρ hh hh1 k ht hk hkq hsf rr lam hcov hinj S hB).trans (le_of_eq ?_)
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re_whiten_eigvec hS hB i]
  ring

/-- **Taper numerator summed over the blocks, uniform in the densities** (`taperCols_num_main_sep`). -/
theorem taperCols_num_main_loc (Cf Mf : ℝ) {Sg : ℝ} (hSg : 0 ≤ Sg)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ R ε : ℝ, 0 < ε ∧ ∀ {f g : (Fin d → ℝ) → ℝ},
      DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf → Measurable g → (∀ ω, |g ω| ≤ Sg * f ω) →
      Integrable g → (∀ v, g (-v) = g v) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (L : ℝ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ}
        (e : Fin M ≃ K × Fin p) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ m ∈ K, ∀ q, ∀ ζ : E, ‖ζ‖ ≤ R →
        |g (WithLp.ofLp (ζ + WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q))) -
          g (P.als h (WithLp.ofLp (lat L m)) q)| ≤ ε * f (P.als h (WithLp.ofLp (lat L m)) q)) →
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      |(blkSym K e Bm * ((P.taperCols h χ L rr lam K S e)ᴴ *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => g (WithLp.ofLp ω))).map (fun x : ℝ => (x : ℂ)) * P.taperCols h χ L rr lam K S e)).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) *
            ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re| ≤
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix _ _ ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) := by
  obtain ⟨C, hC0, hA⟩ :=
    P.trace_blockX_main_whiten_loc Cf Mf hSg hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨R0, ε, hε, hρ0⟩ := hA η hη
  refine ⟨R0, ε, hε, fun {f g} hf hgm hgf hgi hge {h} hh hh1 hsf {n} rr lam hcov hinj L K S {M} e Bm hBm {t} ht hK hKρ hSw => ?_⟩
  have hρ := @hρ0 f g hf hgm hgf hgi hge
  rw [P.trace_blkSym_taperCols, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact hρ hh hh1 _ ht (hK m hm) (hKρ m hm) hsf rr lam hcov hinj (S m) (hSw m hm) (hBm m)

end MLEJets.Periodic.PerPattern
