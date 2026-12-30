import GaussianLean.Tapers.GridNorms
import GaussianLean.Tapers.DiscreteTaperBounds

/-!
# Slow variation of folded densities from a logarithmic gradient bound

Hypothesis (ii) of `sec:taper` (paper `tool_test.tex`): `|∇ log F_h| ≤ C_g m₁` with the periodic weight
`m₁(ω) = (1 + dist(ω, Λ_h^*))^{-1}`, `Λ_h^* = (2π/h)ℤ^d` (`notation.tex`), i.e. `dist = distH h`.

* `norm_le_distH_of_mem_Ch`: on the cell `C_h = [-π/h, π/h]^d`, `dist(ω, Λ_h^*) = |ω|` (`≥` is what is used), so
  `m₁ = w₁` on `C_h`;
* `GridGrad`: hypothesis (ii) for a family `h ↦ F_h` (uniform constant `C_g`);
* `locSlow_of_gridGrad`: the local slow variation used in the proofs of `lem:taper`(1)–(2) ("by (ii) as in the proof of
  `lem:christoffel`"): for every `R ≥ 0`, `ε > 0` there are `ρ`, `h_R > 0` with `|F_h(k+ζ) - F_h(k)| ≤ ε F_h(k)` for
  `h ≤ h_R`, `k ∈ C_h^δ`, `|k| ≥ ρ`, `|ζ| ≤ R`. The thresholds depend only on `C_g`, `R`, `ε`, `δ`.
  Proof: the segment `[k, k+ζ]` lies in `C_h` (`R ≤ δπ/h`) at distance `≥ |k|/2` from `0`, where `|∇ log F_h| ≤ 2C_g/|k|`;
  mean value theorem and `|e^x - 1| ≤ 2|x|` for `|x| ≤ 1`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Set GaussianLean.Taper
open scoped Real
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On the cell `C_h`, the distance to the dual lattice `(2π/h)ℤ^d` is the norm: `|ω| ≤ dist_h(ω, 0)`. -/
lemma norm_le_distH_of_mem_Ch {h : ℝ} (hh : 0 < h) {ω : E} (hω : ω ∈ Ch h) : ‖ω‖ ≤ distH h ω := by
  refine le_ciInf fun p => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Real.norm_eq_abs, sq_abs]
  have hi : |ω i| ≤ π / h := hω i
  have hpi : 0 < π / h := by positivity
  simp only [PiLp.add_apply, latticePt_apply]
  rcases eq_or_ne (p i) 0 with h0 | h0
  · simp [h0]
  · have hp : (1 : ℝ) ≤ |((p i : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have h2 : 2 * π / h ≤ |2 * π / h * (p i : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / h)]
      nlinarith [show (0 : ℝ) < 2 * π / h by positivity]
    have h3 : π / h ≤ |ω i + 2 * π / h * (p i : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (2 * π / h * (p i : ℝ)) (-(ω i))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      have e : 2 * π / h = 2 * (π / h) := by ring
      linarith
    have habs : |ω i| ≤ |ω i + 2 * π / h * (p i : ℝ)| := hi.trans h3
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using this

/-- **Hypothesis (ii) of `sec:taper`** for a family `h ↦ F_h`: `F_h` is differentiable and
`|∇ log F_h(ω)| ≤ C_g m₁(ω)`, `m₁(ω) = (1 + dist(ω, (2π/h)ℤ^d))^{-1}`. -/
structure GridGrad (F : ℝ → E → ℝ) (Cg : ℝ) : Prop where
  diff : ∀ h, 0 < h → Differentiable ℝ (F h)
  grad : ∀ h, 0 < h → ∀ ω, ‖fderiv ℝ (fun x => Real.log (F h x)) ω‖ ≤ Cg * (1 + distH h ω)⁻¹

lemma GridGrad.Cg_nonneg {F : ℝ → E → ℝ} {Cg : ℝ} (hg : GridGrad F Cg) : 0 ≤ Cg := by
  have h := hg.grad 1 one_pos 0
  have hpos : 0 < (1 + distH 1 (0 : E))⁻¹ := inv_pos.mpr (by linarith [distH_nonneg 1 (0 : E)])
  by_contra hneg
  push Not at hneg
  have : Cg * (1 + distH 1 (0 : E))⁻¹ < 0 := mul_neg_of_neg_of_pos hneg hpos
  linarith [norm_nonneg (fderiv ℝ (fun x => Real.log (F 1 x)) 0)]

/-- **Local slow variation from the gradient bound** (the step "by (ii) as in the proof of `lem:christoffel`" of the
proof of `lem:taper`(1)–(2)): for every `R ≥ 0` and `ε > 0` there are `ρ` and `h_R > 0`, depending only on `C_g`, `R`,
`ε`, `δ`, such that `|F_h(ζ + k) - F_h(k)| ≤ ε F_h(k)` for `h ≤ h_R`, `k ∈ C_h^δ`, `|k| ≥ ρ`, `|ζ| ≤ R`. -/
theorem locSlow_of_gridGrad {F : ℝ → E → ℝ} {Cg : ℝ} (hg : GridGrad F Cg)
    (hpos : ∀ h, 0 < h → h ≤ 1 → ∀ ω, 0 < F h ω) {δ : ℝ} (hδ : 0 < δ) :
    ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∃ hR > 0, ∀ h : ℝ, 0 < h → h ≤ hR → ∀ k ∈ Chd h δ, ρ ≤ ‖k‖ →
      ∀ ζ : E, ‖ζ‖ ≤ R → |F h (ζ + k) - F h k| ≤ ε * F h k := by
  intro R hR ε hε
  have hCg := hg.Cg_nonneg
  set τ := min 1 (ε / 2)
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  set ρ := 2 * R + 2 * Cg * R / τ + 1
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, min 1 (δ * π / (R + 1)), by positivity, fun h hh hhR' k hk hkρ ζ hζ => ?_⟩
  have hh1 : h ≤ 1 := hhR'.trans (min_le_left _ _)
  have hhR : h ≤ δ * π / (R + 1) := hhR'.trans (min_le_right _ _)
  -- `R ≤ δπ/h`
  have hRh : R ≤ δ * π / h := by
    rw [le_div_iff₀ hh]
    rw [le_div_iff₀ (by positivity)] at hhR
    nlinarith [Real.pi_pos]
  -- the segment lies in `C_h`, at distance `≥ |k|/2` from `0`
  set s := segment ℝ k (ζ + k)
  have hseg : ∀ x ∈ s, x ∈ Ch h ∧ ‖k‖ / 2 ≤ ‖x‖ := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hx' : a • k + b • (ζ + k) = k + b • ζ := by
      have e : a • k + b • (ζ + k) = (a + b) • k + b • ζ := by rw [smul_add, add_smul]; abel
      rw [e, hab, one_smul]
    rw [hx']
    have hbz : ‖b • ζ‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg hb]
      have : b ≤ 1 := by linarith
      calc b * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr
        _ ≤ R := by linarith
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hk i
      have h2 : |(b • ζ) i| ≤ ‖b • ζ‖ := abs_apply_le_norm (b • ζ) i
      have : |(k + b • ζ) i| ≤ |k i| + |(b • ζ) i| := by
        simpa using abs_add_le (k i) ((b • ζ) i)
      have e : (1 - δ) * π / h + δ * π / h = π / h := by ring
      linarith
    · have : ‖k‖ - ‖b • ζ‖ ≤ ‖k + b • ζ‖ := by
        have := norm_sub_norm_le k (-(b • ζ)); simpa [sub_neg_eq_add, norm_neg] using this
      have h2R : 2 * R ≤ ρ := by
        have : 0 ≤ 2 * Cg * R / τ := by positivity
        linarith
      linarith
  -- derivative bound on the segment
  have hdiff : ∀ x ∈ s, DifferentiableAt ℝ (fun y => Real.log (F h y)) x :=
    fun x _ => ((hg.diff h hh) x).log (hpos h hh hh1 x).ne'
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le hρ hkρ
  have hbound : ∀ x ∈ s, ‖fderiv ℝ (fun y => Real.log (F h y)) x‖ ≤ 2 * Cg / ‖k‖ := by
    intro x hx
    obtain ⟨hxC, hxk⟩ := hseg x hx
    have hd := norm_le_distH_of_mem_Ch hh hxC
    refine (hg.grad h hh x).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith [distH_nonneg h x]) hk0]
    nlinarith
  have hmv := (convex_segment k (ζ + k)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ k (ζ + k)) (right_mem_segment ℝ k (ζ + k))
  simp only [add_sub_cancel_right, Real.norm_eq_abs] at hmv
  -- `|Δ| ≤ τ`
  set Δ := Real.log (F h (ζ + k)) - Real.log (F h k)
  have hΔ : |Δ| ≤ τ := by
    refine hmv.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
    have h1 : 2 * Cg * ‖ζ‖ ≤ 2 * Cg * R := by gcongr
    have h2 : 2 * Cg * R ≤ τ * ρ := by
      have : τ * (2 * Cg * R / τ) = 2 * Cg * R := by field_simp
      have h3 : τ * (2 * Cg * R / τ) ≤ τ * ρ := by
        apply mul_le_mul_of_nonneg_left _ hτ.le
        have : 0 ≤ 2 * R + 1 := by positivity
        simp only [ρ]; linarith
      linarith
    nlinarith
  have hFk := hpos h hh hh1 k
  have hFz := hpos h hh hh1 (ζ + k)
  have hexp : F h (ζ + k) = F h k * Real.exp Δ := by
    simp only [Δ]
    rw [Real.exp_sub, Real.exp_log hFz, Real.exp_log hFk]; field_simp
  have hΔ1 : |Δ| ≤ 1 := hΔ.trans (min_le_left _ _)
  have he := Real.abs_exp_sub_one_le hΔ1
  rw [hexp, show F h k * Real.exp Δ - F h k = F h k * (Real.exp Δ - 1) by ring, abs_mul, abs_of_pos hFk]
  have : 2 * |Δ| ≤ ε := by
    have := hΔ.trans (min_le_right _ _); linarith
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (he.trans this) hFk.le

end GaussianLean.TaperGrid
