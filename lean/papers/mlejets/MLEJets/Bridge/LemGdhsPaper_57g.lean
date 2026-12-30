import MLEJets.Bridge.GdLemBesselPaper_57g
import MLEJets.GdhsPaper
import GaussianLean.Traces.NoisyDesignChristoffel

/-!
# `lem:gdhs`, paper form

Paper: `supp/tool_trace.tex`, Lemma `lem:gdhs`. Setting: `TrSetting_57g`, any `n` locations in the bounded set `D`, with or
without noise (`σ_ε = s`; repeated locations allowed with noise); `μ = muT_55e f₀ s t` the spectral measure (`dμ = kf₀dω`, `k` the
Christoffel function), `ΠGΠ = cmp_57g`, `GΠ = GPi_57g`. `RatioBd_57g CF M f`: `ass:tr-density`(i), `f(ω)/f(η) ≤ C_f(1+|ω-η|)^{M_f}`;
`SlowVar_57g f`: `ass:tr-density`(ii), `sup{f(ω)/f(ω+ζ) : |ω| ≥ ρ, |ζ| ≤ R} → 1`.
Main statements: `lem_gdhs_a_paper_57g`, …, `lem_gdhs_d_paper_57g`. The constants in (b), (d) are chosen before `f₀`, `n`, the design,
and `g`; in (c) `C₀`, `ρ` before `n`, the design and `g`. `bathtubSup volume B G V = sup{∫_E G : E ⊂ B, |E| ≤ V}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory Matrix GaussianLean GaussianLean.Christoffel MLEJets.TraceR56g MLEJets.TrSigmaR55e Metric Module
open scoped InnerProductSpace ComplexConjugate ENNReal Real

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ass:tr-density`(i), the ratio bound. -/
def RatioBd_57g (CF M : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ ω η, f ω / f η ≤ CF * (1 + ‖ω - η‖) ^ M

/-- `ass:tr-density`(ii): `δ_R(ρ) = sup{f(ω)/f(ω+ζ) : |ω| ≥ ρ, |ζ| ≤ R} → 1` for every `R > 0` (`δ_R ≥ 1` always). -/
def SlowVar_57g (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ R > 0, ∀ η > 0, ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω / f (ω + ζ) ≤ 1 + η

/-- The density of `μ`. -/
def dmu_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ENNReal.ofReal (qf_57g f₀ s t ω * f₀ ω)

section

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma measurable_dmu_57g (hf : Dens_57g f₀) : Measurable (dmu_57g f₀ s t) :=
  (measurable_qf_57g.mul hf.measurable).ennreal_ofReal

lemma dmu_eq_eps_57g (ω : E) : dmu_57g f₀ s t ω = ENNReal.ofReal (gramDensEps volume t f₀ (s ^ 2) ω) := by
  rw [dmu_57g, gramDensEps, qf_57g, Sig0_57g, mul_comm]

/-- `kf₀ ≤ k_{T'}f₀`, `T'` the set of distinct locations. -/
lemma dmu_le_christ_57g [DecidableEq (EuclideanSpace ℝ (Fin d))] (hf : Dens_57g f₀) (ht : GoodPts_57g s t) (ω : E) :
    dmu_57g f₀ s t ω ≤ christDens f₀ (Finset.univ.image t) ω := by
  rw [dmu_eq_eps_57g]
  by_cases hs : s = 0
  · have hi : Function.Injective t := ht.resolve_left (fun h => h hs)
    have e : gramDensEps volume t f₀ (s ^ 2) ω = gramDens volume t f₀ ω := by
      simp [gramDensEps, gramDens, hs]
    rw [e]; exact gramDens_le_christDens hi hf.integrable hf.pos hf.even ω
  · exact gramDensEps_le_christDens t hf.integrable (fun ω => (hf.pos ω).le) hf.even (by positivity) ω

lemma dmu_mass_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) : ∫⁻ ω, dmu_57g f₀ s t ω ≤ n := by
  have h := (gd_lem_bessel_paper_57g hf ht).2.2.2.1
  rw [muT_eq_57g hf ht, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [show (fun ω => dmu_57g f₀ s t ω) = fun ω => ENNReal.ofReal (qf_57g f₀ s t ω * f₀ ω) from rfl, h,
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg (sq_nonneg s) (inv_trace_nonneg_57g hf ht)
  linarith

lemma ratio_iff_57g (hf : Dens_57g f₀) {CF M : ℝ} (h : RatioBd_57g CF M f₀) (ω ζ : E) :
    f₀ ω ≤ CF * (1 + ‖ζ‖) ^ M * f₀ (ω - ζ) := by
  have := h ω (ω - ζ)
  rwa [sub_sub_cancel, div_le_iff₀ (hf.pos _)] at this

lemma slow_iff_57g (hf : Dens_57g f₀) (h : SlowVar_57g f₀) (R η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R → f₀ ω ≤ (1 + η) * f₀ (ω - ζ) := by
  obtain ⟨ρ, hρ⟩ := h (max R 1) (lt_max_of_lt_right one_pos) η hη
  refine ⟨ρ, fun ω hω ζ hζ => ?_⟩
  have := hρ ω hω (-ζ) (by rw [norm_neg]; exact hζ.trans (le_max_left _ _))
  rwa [← sub_eq_add_neg, div_le_iff₀ (hf.pos _)] at this

/-- `‖Gu‖ ≤ max{‖g‖_∞,|c|}‖u‖`. -/
lemma norm_act_le_57g {g : E → ℝ} {B c : ℝ} (hB : ∀ᵐ ω, |g ω| ≤ B) (u : HE_57g f₀ n) :
    ‖act_57g f₀ g c u‖ ≤ max B |c| * ‖u‖ := by
  have hac : nuF_57g f₀ ≪ volume := withDensity_absolutelyContinuous _ _
  have hm0 : 0 ≤ max B |c| := le_max_of_le_right (abs_nonneg c)
  have h1 : ‖(act_57g f₀ g c u).fst‖ ≤ max B |c| * ‖u.fst‖ := by
    change ‖cls_57g f₀ _‖ ≤ _
    by_cases h : MemLp (fun ω => (g ω : ℂ) * u.fst ω) 2 (nuF_57g f₀)
    · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [cls_coe_57g h, hac.ae_le hB] with ω h1 h2
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (norm_nonneg _)
    · rw [cls_57g, dite_eq_right h, norm_zero]; positivity
  have h2 : ‖(act_57g f₀ g c u).snd‖ ≤ max B |c| * ‖u.snd‖ := by
    change ‖(c : ℂ) • u.snd‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_split_57g, mul_pow, norm_split_57g u, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)

lemma symb_abs_57g {g : E → ℝ} (hg : Symb_57g f₀ g) : Symb_57g f₀ fun ω => |g ω| :=
  ⟨continuous_abs.measurable.comp hg.measurable, fun ω => by simp only [hg.even], by simpa only [sq_abs] using hg.sq⟩

end

/-- **`lem:gdhs`(a).** (`‖g‖_∞ ≤ B`: `|g| ≤ B` a.e.; the operator bound holds for every such `B`.) -/
theorem lem_gdhs_a_paper_57g {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) :
    (∀ B : ℝ, (∀ᵐ ω, |g ω| ≤ B) → ‖cmp_57g f₀ s t g c‖ ≤ max B |c|) ∧
    (∃ T : ℝ, HasHS_56g (cmp_57g f₀ s t g c) T ∧
      HasHS_56g (GPi_57g f₀ s t g c)
        ((∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace) ∧
      T ≤ (∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ∧
      (∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ≤
        (∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * n) ∧
    -- `|G| = |g| ⊕ |c|I`
    HasTr_56g (cmp_57g f₀ s t (fun ω => |g ω|) |c|)
      (((∫ ω, |g ω| ∂(muT_55e f₀ s t)) + |c| * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace : ℝ) : ℂ) ∧
    (s = 0 → HasTr_56g (cmp_57g f₀ s t g c) ((∫ ω, g ω ∂(muT_55e f₀ s t) : ℝ) : ℂ)) ∧
    Integrable (fun ω => g ω ^ 2) (muT_55e f₀ s t) ∧ Integrable g (muT_55e f₀ s t) := by
  obtain ⟨_, hle, _, _, _, hb, _⟩ := gd_lem_bessel_paper_57g hf ht
  obtain ⟨i2, i1, T, _, h2, h3, h4, h5⟩ := hb g c hg
  refine ⟨fun B hB => ?_, ⟨T, h2, h3, h4, ?_⟩, ?_, fun hs => ?_, i2, i1⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right (abs_nonneg c)) fun x => ?_
    rw [cmp_apply_57g hf ht hg]
    refine (Submodule.norm_starProjection_apply_le _ _).trans ((norm_act_le_57g hB _).trans ?_)
    exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) (le_max_of_le_right (abs_nonneg c))
  · have := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
    linarith
  · obtain ⟨_, _, _, _, _, _, _, h⟩ := hb _ |c| (symb_abs_57g hg); exact h
  · simpa [hs] using h5

/-- The density bound `kf₀ ≤ C₀` for all designs in `D`, with or without noise. -/
lemma dmu_le_57g {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (CF M : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f₀ : E → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ → ∀ (n : ℕ) (s : ℝ) (t : Fin n → E),
      GoodPts_57g s t → (∀ j, t j ∈ D) → ∀ ω, dmu_57g f₀ s t ω ≤ ENNReal.ofReal C₀ := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := christDens_le hD (max CF 0) M (le_max_right _ _)
  refine ⟨C₀, hC₀, fun f₀ hf hr n s t ht htD ω => (dmu_le_christ_57g hf ht ω).trans ?_⟩
  refine h f₀ hf.pos hf.measurable (fun ω ζ => (ratio_iff_57g hf hr ω ζ).trans ?_) _ ?_ ω
  · have := (hf.pos (ω - ζ)).le
    gcongr; exact le_max_left _ _
  · intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact htD j

/-- **`lem:gdhs`(b).** -/
theorem lem_gdhs_b_paper_57g {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (CF M : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ →
      ∀ (n : ℕ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)), GoodPts_57g s t → (∀ j, t j ∈ D) →
      (∀ ω, christK_55e f₀ s t ω * ENNReal.ofReal (f₀ ω) ≤ ENNReal.ofReal C₀) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → ∀ A : ℝ, 0 ≤ A →
        ∫⁻ ω in closedBall 0 A, ENNReal.ofReal |g ω| ∂(muT_55e f₀ s t) ≤
          ENNReal.ofReal C₀ * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (A ^ d) *
            ⨆ ω ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) A, ENNReal.ofReal |g ω| ∧
        ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ s t) ≤
          ENNReal.ofReal C₀ * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) := by
  obtain ⟨C₀, hC₀, h⟩ := dmu_le_57g hD CF M
  refine ⟨C₀, hC₀, fun f₀ hf hr n s t ht htD => ⟨fun ω => ?_, fun g hg A hA => ?_⟩⟩
  · rw [christK_eq_57g hf ht, ← ENNReal.ofReal_mul (qf_nonneg_57g hf ht ω)]; exact h f₀ hf hr n s t ht htD ω
  · have hd := h f₀ hf hr n s t ht htD
    rw [show muT_55e f₀ s t = volume.withDensity (dmu_57g f₀ s t) from muT_eq_57g hf ht]
    constructor
    · have := (gdhs_b volume (dmu_57g f₀ s t) (fun ω => ENNReal.ofReal |g ω|) (measurable_dmu_57g hf)
        (continuous_abs.measurable.comp hg).ennreal_ofReal _
        (⨆ ω ∈ closedBall (0 : E) A, ENNReal.ofReal |g ω|) hd hA
        (fun ω hω => le_iSup₂ (f := fun ω (_ : ω ∈ closedBall (0 : E) A) => ENNReal.ofReal |g ω|) ω hω)).1
      rw [finrank_euclideanSpace_fin] at this
      refine this.trans (le_of_eq ?_); ring
    · exact (gdhs_b volume (dmu_57g f₀ s t) (fun ω => ENNReal.ofReal (g ω ^ 2)) (measurable_dmu_57g hf)
        (hg.pow_const 2).ennreal_ofReal _ ∞ hd hA (fun _ _ => le_top)).2

/-- **`lem:gdhs`(c)**, without noise. `|D| = |D̄|` by the standing assumption `|∂D| = 0`. -/
theorem lem_gdhs_c_paper_57g (hd1 : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hD0 : 0 < volume.real D) (hbd : volume (frontier D) = 0) {CF M : ℝ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Dens_57g f₀) (hr : RatioBd_57g CF M f₀) (hsl : SlowVar_57g f₀) :
    ∃ C₀ ρ : ℝ, 0 ≤ C₀ ∧
      -- `ρ` is a radius as in `gd-lem:christ` for `ε = 1`
      (∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective t → (∀ j, t j ∈ D) → ∀ ω, ρ ≤ ‖ω‖ →
        christK_55e f₀ 0 t ω * ENNReal.ofReal (f₀ ω) ≤ ENNReal.ofReal (2 * (volume.real D / (2 * π) ^ d))) ∧
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective t → (∀ j, t j ∈ D) →
        ∀ G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, (∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g ∧
            ((G = fun ω => ENNReal.ofReal |g ω|) ∨ G = fun ω => ENNReal.ofReal (g ω ^ 2))) →
          ∫⁻ ω, G ω ∂(muT_55e f₀ 0 t) ≤ ENNReal.ofReal C₀ * (∫⁻ ω in {ω | ‖ω‖ < ρ}, G ω) +
            ENNReal.ofReal (2 * (volume.real D / (2 * π) ^ d)) *
              bathtubSup volume {ω | ρ ≤ ‖ω‖} G (ENNReal.ofReal ((2 * π) ^ d * n / volume.real D)) := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
    exact inferInstance
  have hcl : (volume (closure D)).toReal = volume.real D := by
    rw [Measure.real]; congr 1
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc volume (closure D) ≤ volume (D ∪ frontier D) := measure_mono (by
          rw [closure_eq_self_union_frontier])
      _ ≤ volume D + volume (frontier D) := measure_union_le _ _
      _ = volume D := by rw [hbd, add_zero]
  obtain ⟨C₀, hC₀, h⟩ := dmu_le_57g hD CF M
  have hratio : ∀ ω ζ : E, f₀ ω ≤ max CF 0 * (1 + ‖ζ‖) ^ M * f₀ (ω - ζ) := fun ω ζ =>
    (ratio_iff_57g hf hr ω ζ).trans (by have := (hf.pos (ω - ζ)).le; gcongr; exact le_max_left _ _)
  obtain ⟨ρ, hρ⟩ := christDens_le_far hD (by rw [hcl]; exact hD0) (max CF 0) M (le_max_right _ _) f₀ hf.pos hf.measurable
    hratio (slow_iff_57g hf hsl) 1 one_pos
  rw [hcl, finrank_euclideanSpace_fin, show (1 : ℝ) + 1 = 2 by norm_num] at hρ
  have hfar : ∀ (n : ℕ) (t : Fin n → E), Function.Injective t → (∀ j, t j ∈ D) → ∀ ω, ρ ≤ ‖ω‖ →
      dmu_57g f₀ 0 t ω ≤ ENNReal.ofReal (2 * (volume.real D / (2 * π) ^ d)) := fun n t hi htD ω hω =>
    (dmu_le_christ_57g hf (Or.inr hi) ω).trans (hρ _ (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact htD j) ω hω)
  have hc : 0 < 2 * (volume.real D / (2 * π) ^ d) := by positivity
  refine ⟨C₀, ρ, hC₀, fun n t hi htD ω hω => ?_, fun n t hi htD G hG => ?_⟩
  · rw [christK_eq_57g hf (Or.inr hi), ← ENNReal.ofReal_mul (qf_nonneg_57g hf (Or.inr hi) ω)]; exact hfar n t hi htD ω hω
  · have hGm : Measurable G := by
      obtain ⟨g, hg, h | h⟩ := hG
      · rw [h]; exact (continuous_abs.measurable.comp hg).ennreal_ofReal
      · rw [h]; exact (hg.pow_const 2).ennreal_ofReal
    rw [show muT_55e f₀ 0 t = volume.withDensity (dmu_57g f₀ 0 t) from muT_eq_57g hf (Or.inr hi)]
    refine gdhs_c volume _ G (measurable_dmu_57g hf) hGm _ _ n _ (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top n) (h f₀ hf hr n 0 t (Or.inr hi) htD) (hfar n t hi htD) (dmu_mass_57g hf (Or.inr hi)) ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp : 0 < (2 * π) ^ d := by positivity
    rw [div_le_div_iff₀ hc hD0]
    have e : (2 * π) ^ d * n * (2 * (volume.real D / (2 * π) ^ d)) = 2 * (n * volume.real D) := by field_simp
    rw [e]; nlinarith [mul_nonneg hn hD0.le]

/-- **`lem:gdhs`(d).** `a(ω) = φ(|ω|)`, `φ` nonincreasing, is a radial nonincreasing function; `N_n = n^{1/(2β)}`. -/
theorem lem_gdhs_d_paper_57g (hd1 : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (CF M : ℝ) :
    -- `∫a dμ_T ≤ C∫_{|ω|≤n^{1/d}}a`, without noise
    (∃ C : ℝ, 0 < C ∧ ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), 1 ≤ n → Function.Injective t → (∀ j, t j ∈ D) →
      ∀ φ : ℝ → ℝ≥0∞, Antitone φ → ∫⁻ ω, φ ‖ω‖ ∂(muT_55e f₀ 0 t) ≤
        ENNReal.ofReal C * ∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) ^ (1 / d : ℝ)), φ ‖ω‖) ∧
    -- with noise
    (∀ (Cf β s : ℝ), s ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ →
      (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, t j ∈ D) →
      ∀ φ : ℝ → ℝ≥0∞, Antitone φ → ∫⁻ ω, φ ‖ω‖ ∂(muT_55e f₀ s t) ≤
        ENNReal.ofReal C * ∫⁻ ω : EuclideanSpace ℝ (Fin d), φ ‖ω‖ * ENNReal.ofReal (min 1 (n * (1 + ‖ω‖) ^ (-(2 * β))))) ∧
    (∀ (Cf β s γ : ℝ), s ≠ 0 → (d : ℝ) < 2 * β → 0 ≤ γ → γ ≤ d / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ →
      (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), 1 ≤ n → (∀ j, t j ∈ D) →
        ∫⁻ ω, ENNReal.ofReal (((1 + ‖ω‖) ^ (-γ)) ^ 2) ∂(muT_55e f₀ s t) ≤
          ENNReal.ofReal C * ∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) ^ (1 / (2 * β))),
            ENNReal.ofReal (((1 + ‖ω‖) ^ (-γ)) ^ 2)) ∧
    -- powers, without noise
    (∀ γ : ℝ, 0 ≤ γ → ∃ C : ℝ, 0 < C ∧ ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), 1 ≤ n → Function.Injective t → (∀ j, t j ∈ D) →
      ∀ (B : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ B → (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
        (γ < d → ∫⁻ ω, ENNReal.ofReal |g ω| ∂(muT_55e f₀ 0 t) ≤ ENNReal.ofReal (C * B * (1 + (n : ℝ) ^ (1 - γ / d)))) ∧
        (γ = d / 2 → ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ 0 t) ≤ ENNReal.ofReal (C * B ^ 2 * (1 + Real.log n))) ∧
        (d / 2 < γ → ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ 0 t) ≤ ENNReal.ofReal (C * B ^ 2))) := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
    exact inferInstance
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨C₀, hC₀, h⟩ := dmu_le_57g hD CF M
  have hvB : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set K := max C₀ (volume.real (ball (0 : E) 1))⁻¹
  have hK : 0 < K := lt_max_of_lt_right (by positivity)
  have hKe : max (ENNReal.ofReal C₀) (volume (ball (0 : E) 1))⁻¹ = ENNReal.ofReal K := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_inv_of_pos hvB, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hmu : ∀ {f₀ : E → ℝ} (_ : Dens_57g f₀) {n : ℕ} {s : ℝ} {t : Fin n → E} (_ : GoodPts_57g s t),
      muT_55e f₀ s t = volume.withDensity (dmu_57g f₀ s t) := fun hf _ _ _ ht => muT_eq_57g hf ht
  have hmass : ∀ {f₀ : E → ℝ} (_ : Dens_57g f₀) {n : ℕ} {s : ℝ} {t : Fin n → E} (_ : GoodPts_57g s t),
      ∫⁻ ω, dmu_57g f₀ s t ω ≤ ENNReal.ofReal (n : ℝ) := fun hf n _ _ ht => by
    rw [ENNReal.ofReal_natCast]; exact dmu_mass_57g hf ht
  -- `eq:tr-noisyk`
  have hnoise : ∀ (Cf β s : ℝ), s ≠ 0 → ∀ f₀ : E → ℝ, Dens_57g f₀ → RatioBd_57g CF M f₀ →
      (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) → ∀ (n : ℕ) (t : Fin n → E), (∀ j, t j ∈ D) → ∀ ω,
      dmu_57g f₀ s t ω ≤ ENNReal.ofReal (max (max C₀ (Cf / s ^ 2)) 1 * min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) := by
    intro Cf β s hs f₀ hf hr hfu n t htD ω
    have hs2 : 0 < s ^ 2 := by positivity
    have h1 := h f₀ hf hr n s t (Or.inl hs) htD ω
    rw [dmu_eq_eps_57g] at h1 ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have h1' := (ENNReal.ofReal_le_ofReal_iff hC₀).1 h1
    have h2 := gramDensEps_le_noise t (fun ω => (hf.pos ω).le) hf.integrable hs2 ω
    have hw : 0 ≤ (n : ℝ) * (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
    rcases le_total 1 ((n : ℝ) * (1 + ‖ω‖) ^ (-(2 * β))) with h' | h'
    · rw [min_eq_left h', mul_one]; exact h1'.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [min_eq_right h']
      calc _ ≤ n * f₀ ω / s ^ 2 := h2
        _ ≤ n * (Cf * (1 + ‖ω‖) ^ (-(2 * β))) / s ^ 2 := by gcongr; exact hfu ω
        _ = Cf / s ^ 2 * (n * (1 + ‖ω‖) ^ (-(2 * β))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hw
  have hsq : ∀ (γ : ℝ) (ω : E), ((1 + ‖ω‖) ^ (-γ)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun γ ω => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  refine ⟨⟨K, hK, ?_⟩, ?_, ?_, ?_⟩
  · intro f₀ hf hr n t hn hi htD φ hφ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hmu hf (Or.inr hi)]
    refine (gdhs_d_ball volume _ (measurable_dmu_57g hf) hφ _ ENNReal.ofReal_ne_top hn0 (h f₀ hf hr n 0 t (Or.inr hi) htD)
      (hmass hf (Or.inr hi))).trans ?_
    rw [hKe, hfr, one_div]
    gcongr
    exact ball_subset_closedBall
  · intro Cf β s hs
    refine ⟨max (max C₀ (Cf / s ^ 2)) 1, lt_max_of_lt_right one_pos, ?_⟩
    intro f₀ hf hr hfu n t htD φ hφ
    have hC : 0 ≤ max (max C₀ (Cf / s ^ 2)) 1 := le_max_of_le_right zero_le_one
    rw [hmu hf (Or.inl hs)]
    refine ((gdhs_d_noise _ (measurable_dmu_57g hf) hC (hnoise Cf β s hs f₀ hf hr hfu n t htD)).1 _
      (hφ.measurable.comp measurable_norm)).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_mul hC]; simp only [Function.comp_apply]; ring
  · intro Cf β s γ hs hβ hγ _
    set C1 := max (max C₀ (Cf / s ^ 2)) 1
    have hC : 0 < C1 := lt_max_of_lt_right one_pos
    set k1 := (finrank ℝ E * volume.real (ball (0 : E) 1) / (2 * β + 2 * γ - finrank ℝ E) : ℝ)
    set k2 := (2 ^ (2 * γ) / volume.real (ball (0 : E) 1) : ℝ)
    have hk1 : 0 ≤ k1 := by
      have : (0 : ℝ) < 2 * β + 2 * γ - finrank ℝ E := by rw [hfr]; linarith
      positivity
    have hk2 : 0 ≤ k2 := by positivity
    refine ⟨C1 * (1 + k1 * k2), by positivity, ?_⟩
    intro f₀ hf hr hfu n t hn htD
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hβ0 : 0 < β := by linarith
    set N := (n : ℝ) ^ (1 / (2 * β))
    have hN1 : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hN0 : 0 < N := by linarith
    have hnN : (n : ℝ) = N ^ (2 * β) := by
      rw [← Real.rpow_mul hn0.le, one_div_mul_cancel (by positivity), Real.rpow_one]
    rw [hmu hf (Or.inl hs)]
    simp only [hsq]
    refine (@(gdhs_d_noise _ (measurable_dmu_57g hf) hC.le (hnoise Cf β s hs f₀ hf hr hfu n t htD)).2 N γ k1 k2 hN0 hnN hk1 hk2 ?_ ?_).trans (le_of_eq ?_)
    · have hs' : (finrank ℝ E : ℝ) < 2 * β + 2 * γ := by rw [hfr]; linarith
      refine (lintegral_tail_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin d))) hs' hN0).trans (le_of_eq ?_)
      congr 1
      rw [show (finrank ℝ E : ℝ) - (2 * β + 2 * γ) = finrank ℝ E - 2 * β - 2 * γ by ring]; ring
    · exact rpow_le_lintegral_ball (volume : Measure (EuclideanSpace ℝ (Fin d))) hγ hN1
    · rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul hk1,
        ENNReal.ofReal_one]
  · intro γ hγ
    set c1 := |Taper.ballRpowConst E (-γ)|
    set c2 := max (volume.real (ball (0 : E) 1)) (finrank ℝ E * volume.real (ball (0 : E) 1))
    set c3 := ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ))
    have hc2 : 0 < c2 := lt_max_of_lt_left hvB
    have hc3 : 0 ≤ c3 := integral_nonneg fun ω => by positivity
    set C := K * (c1 + c2 + c3 + 1)
    refine ⟨C, by positivity, ?_⟩
    intro f₀ hf hr n t hn hi htD B g hB hg
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hdC := h f₀ hf hr n 0 t (Or.inr hi) htD
    rw [hmu hf (Or.inr hi)]
    refine ⟨fun hγd => ?_, fun hγd => ?_, fun hγd => ?_⟩
    · refine (gdhs_d_abs_power _ (measurable_dmu_57g hf) _ ENNReal.ofReal_ne_top hn0 hdC (hmass hf (Or.inr hi)) hγ
        (by rw [hfr]; exact hγd) hB g hg).trans ?_
      rw [hKe, ← ENNReal.ofReal_mul hK.le, hfr]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp : 0 ≤ (n : ℝ) ^ (1 - γ / d) := by positivity
      calc K * (B * ((n : ℝ) ^ (1 - γ / d) * Taper.ballRpowConst E (-γ))) ≤ K * (B * ((n : ℝ) ^ (1 - γ / d) * c1)) := by
            gcongr; exact le_abs_self _
        _ = (K * c1) * B * (n : ℝ) ^ (1 - γ / d) := by ring
        _ ≤ C * B * (1 + (n : ℝ) ^ (1 - γ / d)) := by
            gcongr
            · exact mul_le_mul_of_nonneg_left (by have := hc2.le; have : 0 ≤ c1 := abs_nonneg _; linarith) hK.le
            · linarith
    · refine (gdhs_d_sq_log _ (measurable_dmu_57g hf) _ ENNReal.ofReal_ne_top hn1 hdC (hmass hf (Or.inr hi)) g
        (by rw [hfr, ← hγd]; exact hg) (fun R hR => lintegral_ball_inv_dim_le volume hR)).trans ?_
      rw [hKe, ← ENNReal.ofReal_mul hK.le, hfr]
      refine ENNReal.ofReal_le_ofReal ?_
      have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
      have hl2 : Real.log n / d ≤ Real.log n := div_le_self hl (by exact_mod_cast hd1)
      have hC2 : K * c2 ≤ C := mul_le_mul_of_nonneg_left (by have : 0 ≤ c1 := abs_nonneg _; linarith) hK.le
      have e : max (volume.real (ball (0 : E) 1)) (d * volume.real (ball (0 : E) 1)) = c2 := by simp only [c2, hfr]
      rw [e]
      calc K * (B ^ 2 * (c2 * (1 + Real.log n / d))) = (K * c2) * B ^ 2 * (1 + Real.log n / d) := by ring
        _ ≤ C * B ^ 2 * (1 + Real.log n) := by gcongr
    · refine (gdhs_d_sq_gt _ (measurable_dmu_57g hf) _ hdC (by rw [hfr]; linarith) g hg).trans ?_
      rw [← ENNReal.ofReal_mul hC₀]
      refine ENNReal.ofReal_le_ofReal ?_
      calc C₀ * (B ^ 2 * c3) ≤ K * (B ^ 2 * c3) := by gcongr; exact le_max_left _ _
        _ = (K * c3) * B ^ 2 := by ring
        _ ≤ C * B ^ 2 := by
            gcongr
            exact mul_le_mul_of_nonneg_left (by have := hc2.le; have : 0 ≤ c1 := abs_nonneg _; linarith) hK.le

end MLEJets.TrR57g
