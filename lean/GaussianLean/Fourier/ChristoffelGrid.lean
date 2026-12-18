import GaussianLean.Fourier.Christoffel
import GaussianLean.Tapers.GridSlowVariation

/-!
# Christoffel functions on grids (`lem:christoffel`, general-`F` version)

Paper: `tool_trace.tex`, `lem:christoffel`, case (b) of `gd-lem:christ`. On `E = ℝ^d` (`EuclideanSpace`), a family of
weights `F_h > 0` with the ratio bound `F_h(ω) ≤ C_F(1+|ζ|)^M F_h(ω-ζ)` (uniform in `h ≤ 1`) and the gradient bound
`|∇ log F_h| ≤ C_g m₁` (`GridGrad`, hypothesis (ii) of `sec:taper`; for `f_{θ,h}` these are `lem:fold`(1),(3)).
The squared norm is `‖p‖²_{F,h} = ∫_{C_h}|p|²F_h` (`gridNorm`).

* `distH_le_add`: `dist(·, Λ_h^*)` is 1-Lipschitz;
* `kappa_of_gridGrad`: the step `log κ_R(ω) ≤ 2C_gR/|ω|` of the proof: for `R ≥ 0`, `η > 0` there is `ρ` with
  `F_h(ω) ≤ (1+η)F_h(ω-ζ)` for `ω ∈ C_h`, `|ω| ≥ ρ`, `|ζ| ≤ R`, every `h > 0`;
* `gridGrad_add_const`, `ratio_add_const`: both hypotheses pass to `F_h + c_h`, `c_h ≥ 0` (e.g. the noisy
  `g_h = f_{θ,h} + σ_ε²(h/2π)^d`), when `C_F ≥ 1`, `M ≥ 0`;
* `christoffel_grid`: `lem:christoffel`: `F_h(ω)|p(ω)|² ≤ C₀‖p‖²` for all `ω`, `h ≤ 1`, and
  `≤ (1+ε)|D̄|(2π)^{-d}‖p‖²` for `ω ∈ C_h`, `|ω| ≥ ρ₀`, `h ≤ h₀`; `Π(ω,ω) = k_F(-ω)F(-ω)` and `C_h` is symmetric, so
  this is the paper's bound on `Π(ω,ω)`. The periodic local-mass inputs of case (b) (`B(ω,R)` embeds in the torus for
  `R < π/h`; the lattice sum `∑_q(1+|ω-η-2πq/h|)^{-r} ≤ C_d`, `h ≤ 1`) enter as the hypothesis
  `LocalMass (F h) T (gridNorm F h) R r C_d` (remaining input);
* `christoffel_grid_weight`: the weighted form `μ ≤ Π(ω,ω)λ ⇒ μ ≤ C₀λ` (`lem:pc-facts`(ii), (F5));
* `christoffel_grid_add_const`: the same for `F_h + c_h`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Set Module GaussianLean.TaperGrid
open scoped ENNReal Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `dist(·, Λ_h^*)` is 1-Lipschitz. -/
lemma distH_le_add (h : ℝ) (ω x : E) : GaussianLean.distH h ω ≤ GaussianLean.distH h x + ‖ω - x‖ := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun p => ?_
  have h1 := GaussianLean.distH_le h ω p
  have h2 : ‖ω + GaussianLean.latticePt d (2 * π / h) p‖ ≤
      ‖x + GaussianLean.latticePt d (2 * π / h) p‖ + ‖ω - x‖ := by
    calc _ = ‖(x + GaussianLean.latticePt d (2 * π / h) p) + (ω - x)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  linarith

/-- **Local slow variation on the cell** (the step `log κ_R(±ω) ≤ 2C R/|ω|` of `lem:christoffel`): under
`GridGrad`, for `R ≥ 0`, `η > 0` there is `ρ > 0` (depending only on `C_g`, `R`, `η`, chosen before the family `F`)
with `F_h(ω) ≤ (1+η)F_h(ω-ζ)` for every family `F > 0` with `GridGrad F C_g`, `h > 0`, `ω ∈ C_h`, `|ω| ≥ ρ`,
`|ζ| ≤ R`. -/
theorem kappa_of_gridGrad_unif {Cg : ℝ} (hCg : 0 ≤ Cg) {R : ℝ} (hR : 0 ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ F : ℝ → E → ℝ, GridGrad F Cg → (∀ h, 0 < h → ∀ ω, 0 < F h ω) →
      ∀ h, 0 < h → ∀ ω ∈ Ch h, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R → F h ω ≤ (1 + η) * F h (ω - ζ) := by
  have hl : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set ρ := 2 * R + 2 * Cg * R / Real.log (1 + η) + 1
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun F hg hpos h hh ω hω hωρ ζ hζ => ?_⟩
  have hω0 : 0 < ‖ω‖ := lt_of_lt_of_le hρ hωρ
  have h2R : 2 * R ≤ ‖ω‖ := le_trans (by have : 0 ≤ 2 * Cg * R / Real.log (1 + η) := by positivity
                                         linarith) hωρ
  set s := segment ℝ (ω - ζ) ω
  have hseg : ∀ x ∈ s, ‖ω‖ / 2 ≤ GaussianLean.distH h x := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hx' : ω - (a • (ω - ζ) + b • ω) = a • ζ := by
      have : a • (ω - ζ) + b • ω = (a + b) • ω - a • ζ := by rw [smul_sub, add_smul]; abel
      rw [this, hab, one_smul]; abel
    have hd := distH_le_add h ω (a • (ω - ζ) + b • ω)
    rw [hx', norm_smul, Real.norm_of_nonneg ha] at hd
    have haz : a * ‖ζ‖ ≤ R := by
      have : a ≤ 1 := by linarith
      calc a * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr
        _ ≤ R := by linarith
    have := norm_le_distH_of_mem_Ch hh hω
    linarith
  have hdiff : ∀ x ∈ s, DifferentiableAt ℝ (fun y => Real.log (F h y)) x :=
    fun x _ => ((hg.diff h hh) x).log (hpos h hh x).ne'
  have hbound : ∀ x ∈ s, ‖fderiv ℝ (fun y => Real.log (F h y)) x‖ ≤ 2 * Cg / ‖ω‖ := by
    intro x hx
    have hd := hseg x hx
    refine (hg.grad h hh x).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith [GaussianLean.distH_nonneg h x]) hω0]
    nlinarith
  have hmv := (convex_segment (ω - ζ) ω).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ (ω - ζ) ω) (right_mem_segment ℝ (ω - ζ) ω)
  simp only [sub_sub_cancel, Real.norm_eq_abs] at hmv
  have hΔ : Real.log (F h ω) - Real.log (F h (ω - ζ)) ≤ Real.log (1 + η) := by
    refine (le_abs_self _).trans (hmv.trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hω0]
    have h1 : 2 * Cg * ‖ζ‖ ≤ 2 * Cg * R := by gcongr
    have h2 : 2 * Cg * R ≤ Real.log (1 + η) * ρ := by
      have : Real.log (1 + η) * (2 * Cg * R / Real.log (1 + η)) = 2 * Cg * R := by field_simp
      have h3 : Real.log (1 + η) * (2 * Cg * R / Real.log (1 + η)) ≤ Real.log (1 + η) * ρ := by
        apply mul_le_mul_of_nonneg_left _ hl.le
        have : 0 ≤ 2 * R + 1 := by positivity
        simp only [ρ]; linarith
      linarith
    have h4 : Real.log (1 + η) * ρ ≤ Real.log (1 + η) * ‖ω‖ := mul_le_mul_of_nonneg_left hωρ hl.le
    linarith
  have hF1 := hpos h hh ω
  have hF2 := hpos h hh (ω - ζ)
  have : Real.log (F h ω) ≤ Real.log ((1 + η) * F h (ω - ζ)) := by
    rw [Real.log_mul (by linarith) hF2.ne']; linarith
  exact (Real.log_le_log_iff hF1 (by positivity)).1 this

/-- The same, for one family `F` (`ρ` depends only on `C_g`, `R`, `η`, see `kappa_of_gridGrad_unif`). -/
theorem kappa_of_gridGrad {F : ℝ → E → ℝ} {Cg : ℝ} (hg : GridGrad F Cg) (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω)
    {R : ℝ} (hR : 0 ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ h, 0 < h → ∀ ω ∈ Ch h, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      F h ω ≤ (1 + η) * F h (ω - ζ) := by
  obtain ⟨ρ, hρ, H⟩ := kappa_of_gridGrad_unif hg.Cg_nonneg hR hη
  exact ⟨ρ, hρ, H F hg hpos⟩

/-- Hypothesis (ii) (`GridGrad`) passes to `F_h + c_h`, `c_h ≥ 0`: `|∇log(F+c)| = |∇F|/(F+c) ≤ |∇F|/F`. -/
theorem gridGrad_add_const {F : ℝ → E → ℝ} {Cg : ℝ} (hg : GridGrad F Cg) (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω)
    (c : ℝ → ℝ) (hc : ∀ h, 0 ≤ c h) : GridGrad (fun h x => F h x + c h) Cg := by
  refine ⟨fun h hh => (hg.diff h hh).add_const _, fun h hh ω => ?_⟩
  have hF := hpos h hh ω
  have hd := ((hg.diff h hh) ω).hasFDerivAt
  have e1 : fderiv ℝ (fun x => Real.log (F h x + c h)) ω = (F h ω + c h)⁻¹ • fderiv ℝ (F h) ω :=
    (hd.add_const (c h)).log (by linarith [hc h]) |>.fderiv
  have e2 : fderiv ℝ (fun x => Real.log (F h x)) ω = (F h ω)⁻¹ • fderiv ℝ (F h) ω :=
    (hd.log hF.ne').fderiv
  have hb := hg.grad h hh ω
  rw [e2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hF.le)] at hb
  rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith [hc h]))]
  refine le_trans ?_ hb
  gcongr
  linarith [hc h]

/-- The ratio bound passes to `F + c`, `c ≥ 0`, when `C_F ≥ 1`, `M ≥ 0`: `(F(ω)+c)/(F(ω')+c) ≤ max{1, F(ω)/F(ω')}`. -/
theorem ratio_add_const {F : E → ℝ} {CF M c : ℝ} (hCF : 1 ≤ CF) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) :
    ∀ ω ζ, F ω + c ≤ CF * (1 + ‖ζ‖) ^ M * (F (ω - ζ) + c) := by
  intro ω ζ
  have h1 : 1 ≤ (1 + ‖ζ‖) ^ M := Real.one_le_rpow (by linarith [norm_nonneg ζ]) hM
  have h2 : 1 ≤ CF * (1 + ‖ζ‖) ^ M := by nlinarith
  nlinarith [hratio ω ζ]

/-- The squared norm `‖p‖²_{F,h} = ∫_{C_h}|p|²F_h` of case (b). -/
def gridNorm (F : ℝ → E → ℝ) (h : ℝ) (p : E → ℂ) : ℝ≥0∞ :=
  ∫⁻ ω in Ch h, ‖p ω‖ₑ ^ 2 * ENNReal.ofReal (F h ω)

/-- `‖p‖²_{F·1_{C_h}} = ‖p‖²_{F,h}` (moved from the MLE-jets paper folder, round-26 merge). -/
lemma wnorm_indicator_Ch (F : ℝ → E → ℝ) (h : ℝ) (p : E → ℂ) :
    wnorm ((Ch h : Set E).indicator (F h)) p = gridNorm F h p := by
  unfold wnorm gridNorm
  rw [← lintegral_indicator (measurableSet_Ch h)]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ (Ch h : Set E)
  · simp [Set.indicator_of_mem hω]
  · simp [Set.indicator_of_notMem hω]

/-- **`lem:christoffel` (general `F`).** Let `D` be bounded, `|D̄| > 0`, and `F_h > 0` measurable with the ratio bound
`(C_F, M)` for `0 < h ≤ 1` and `GridGrad F C_g`. Then
(1) there is `C₀` with `F_h(ω)|p(ω)|² ≤ C₀‖p‖²_{F,h}` for all `ω`, `0 < h ≤ 1`, finite `T ⊆ D` and `p` with
frequencies in `T`; (2) for every `ε > 0` there are `ρ₀`, `h₀ > 0` and a radius `R < π/h₀` with
`F_h(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d}‖p‖²_{F,h}` for `0 < h ≤ h₀`, `ω ∈ C_h`, `|ω| ≥ ρ₀`. Both for the designs `T` where the
periodic local-mass inputs `LocalMass (F h) T (gridNorm F h) R r C_d` hold (radius `0` in (1), `R` in (2)); in the
paper these are the torus embedding of `B(ω,R)`, `R < π/h`, and the lattice sum bound for `T ⊆ G_h`, `h ≤ 1`. -/
theorem christoffel_grid {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (F : ℝ → E → ℝ) {Cg CF M r Cd : ℝ} (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) →
      LocalMass (F h) T (gridNorm F h) 0 r Cd →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ ρ₀ h₀ R : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ R ∧ R < π / h₀ ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) →
      LocalMass (F h) T (gridNorm F h) R r Cd →
      ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N →
      F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C₀, hC₀, hb⟩ := christoffel_bound_gen hD CF M r Cd hCF hCd
    exact ⟨C₀, hC₀, fun h hh hh1 T hT hL a N hN0 hN ω =>
      hb (F h) (hpos h hh) (hmeas h) (hratio h hh hh1) T hT _ hL a N hN0 hN ω⟩
  · obtain ⟨R, η, hR, hη, hs⟩ := christoffel_sharp_gen hD hD0 CF M r Cd hCF hCd ε hε
    obtain ⟨ρ, -, hρ⟩ := kappa_of_gridGrad hg hpos hR hη
    set h₀ := min 1 (π / (R + 1))
    have hh₀ : 0 < h₀ := lt_min one_pos (by positivity)
    have hRh : R < π / h₀ := by
      have : π / (π / (R + 1)) ≤ π / h₀ := div_le_div_of_nonneg_left Real.pi_pos.le hh₀ (min_le_right _ _)
      rw [div_div_cancel₀ Real.pi_pos.ne'] at this
      linarith
    refine ⟨ρ, h₀, R, hh₀, min_le_left _ _, hR, hRh, fun h hh hhh₀ T hT hL ω hω hωρ a N hN0 hN => ?_⟩
    exact hs (F h) (hpos h hh) (hmeas h) (hratio h hh (hhh₀.trans (min_le_left _ _))) T hT _ hL ω
      (hρ h hh ω hω hωρ) a N hN0 hN

/-- **Christoffel-function bound for weights** (`lem:pc-facts`(ii), first part, in weighted form). Under the
hypotheses of `christoffel_grid`, there is `C₀ ≥ 0` such that any `μ` dominated by `κ λ` (`λ ≥ 0`) for every bound
`κ` of `F_h(ω)|p(ω)|²` over the unit ball `‖p‖²_{F,h} ≤ 1` (i.e. `μ ≤ Π(ω,ω)λ`, `Π(ω,ω)` the Christoffel function)
satisfies `μ ≤ C₀λ`. -/
theorem christoffel_grid_weight {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (F : ℝ → E → ℝ) {Cg CF M r Cd : ℝ} (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) →
      LocalMass (F h) T (gridNorm F h) 0 r Cd → ∀ (ω : E) (μ lam : ℝ),
      (∀ κ : ℝ, (∀ a : E → ℂ, gridNorm F h (trigPoly T a) ≤ 1 → F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ κ) →
        μ ≤ κ * lam) → μ ≤ C₀ * lam := by
  obtain ⟨C₀, hC₀, hb⟩ := (christoffel_grid hD hD0 F hCF hCd hpos hmeas hratio hg).1
  refine ⟨C₀, hC₀, fun h hh hh1 T hT hL ω μ lam hμ => hμ C₀ fun a ha => ?_⟩
  have := hb h hh hh1 T hT hL a 1 zero_le_one (by rwa [ENNReal.ofReal_one]) ω
  rwa [mul_one] at this

/-- **`lem:christoffel` for `g_h = F_h + c_h`** (e.g. `f_{θ,h} + σ_ε²(h/2π)^d`): if `F` satisfies the hypotheses of
`christoffel_grid` with `C_F ≥ 1`, `M ≥ 0`, so does `F + c` for `c_h ≥ 0`, with the same constants. -/
theorem christoffel_grid_add_const {F : ℝ → E → ℝ} {Cg CF M : ℝ} (hCF : 1 ≤ CF) (hM : 0 ≤ M)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) (c : ℝ → ℝ) (hc : ∀ h, 0 ≤ c h) :
    (∀ h, 0 < h → ∀ ω, 0 < F h ω + c h) ∧ (∀ h, Measurable (fun ω => F h ω + c h)) ∧
    (∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω + c h ≤ CF * (1 + ‖ζ‖) ^ M * (F h (ω - ζ) + c h)) ∧
    GridGrad (fun h x => F h x + c h) Cg :=
  ⟨fun h hh ω => by linarith [hpos h hh ω, hc h], fun h => (hmeas h).add_const _,
    fun h hh hh1 => ratio_add_const hCF hM (hc h) (hratio h hh hh1), gridGrad_add_const hg hpos c hc⟩

end GaussianLean.Christoffel
