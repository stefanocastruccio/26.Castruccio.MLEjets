import GaussianLean.Fourier.ShellEnvelope
import GaussianLean.Tapers.GridNorms
import GaussianLean.Lattice.HalfLattice

/-!
# Testing the grid Christoffel function against tapers

Ingredients of the lower bound `Π(ω,ω) ≥ (∫χ)²/{(2π)^d∫χ²} - ε` (proof of `prop:nuisbias`(b), `supp/part3.tex`):

* `trigPoly_eq_gridFT`: the tapered exponential `a_t = h^dψ(-t)e^{-i⟨t,k⟩}` on a design `T ⊂ hℤ^d` containing the
  grid support of `ψ(-·)` is a trigonometric polynomial with frequencies in `T`, and its transform is the grid
  transform `gridFT h ψ k` of `sec:taper`;
* `le_gridChrist`: `F_h(ω)|p(ω)|²/N ≤ Π(ω,ω)` whenever `‖p‖²_{F,h} ≤ N`;
* `gridNorm_eq_ofReal_Nk`: `‖\widehat{a^k}‖²_{F,h} = Nk`;
* `exists_taper_vol`: if `D` is bounded with `|∂D| = 0`, then for every `ε > 0` there is a taper `0 ≤ χ ≤ 1`
  supported in `D` with `∫χ ≥ |D̄| - ε` and `∫χ² ≤ ∫χ` (so `(∫χ)²/∫χ² ≥ ∫χ ≥ |D̄| - ε`);
* `exists_gridDesign`: the grid design `T_h = D ∩ hℤ^d` is a finite set for bounded `D`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.TaperChristoffel

open MeasureTheory Set Complex GaussianLean.Taper GaussianLean.Poisson GaussianLean.TaperGrid
  GaussianLean.Christoffel
open scoped Real ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma zE_neg (m : Fin d → ℤ) : zE (-m) = -zE m := by
  ext i; simp [zE, zvec]

lemma smul_zE_injective {h : ℝ} (hh : h ≠ 0) : Function.Injective fun m : Fin d → ℤ => h • zE m := by
  intro m m' hm
  have h1 : zE m = zE m' := smul_right_injective E hh hm
  funext i
  have := congrArg (fun x : E => x i) h1
  simpa [zE, zvec] using this

/-- The tapered exponential with coefficients `a_t = h^dψ(-t)e^{-i⟨t,k⟩}` on `T`. -/
def taperCoef (h : ℝ) (ψ : E → ℝ) (k : E) (t : E) : ℂ :=
  ((h ^ d : ℝ) : ℂ) * ((ψ (-t) : ℝ) : ℂ) * Complex.exp (-((((⟪t, k⟫ : ℝ)) : ℂ) * I))

/-- **The tapered exponential is a trigonometric polynomial on the design.** If `T ⊂ hℤ^d` contains `-hm` whenever
`ψ(hm) ≠ 0`, then `∑_{t∈T} a_t e^{i⟨t,ω⟩} = \widehat{a^k}(ω)` (`gridFT`). -/
theorem trigPoly_eq_gridFT {h : ℝ} (hh : 0 < h) {ψ : E → ℝ} (T : Finset E)
    (hTl : ∀ t ∈ T, ∃ m : Fin d → ℤ, t = h • zE m)
    (hsupp : ∀ m : Fin d → ℤ, ψ (h • zE m) ≠ 0 → -(h • zE m) ∈ T) (k ω : E) :
    trigPoly T (taperCoef h ψ k) ω = gridFT h ψ k ω := by
  set f : (Fin d → ℤ) → E := fun m => -(h • zE m)
  have hfi : Function.Injective f := fun m m' hm => smul_zE_injective hh.ne' (neg_injective hm)
  set g : E → ℂ := fun t => taperCoef h ψ k t * wave t ω
  have hterm : ∀ m, gridVec h ψ k m * Complex.exp (-((((⟪ω, h • zE m⟫ : ℝ)) : ℂ) * I)) = g (f m) := by
    intro m
    simp only [g, f, taperCoef, gridVec, wave, neg_neg, inner_neg_left, real_inner_comm ω]
    push_cast
    rw [inner_neg_right, real_inner_comm k (h • zE m)]
    push_cast
    ring_nf
  unfold gridFT trigPoly
  rw [tsum_eq_sum (s := T.preimage f hfi.injOn)]
  · simp only [hterm]
    refine (Finset.sum_preimage f T hfi.injOn g fun t ht hnr => ?_).symm
    exfalso; apply hnr
    obtain ⟨m, rfl⟩ := hTl t ht
    exact ⟨-m, by simp [f, zE_neg]⟩
  · intro m hm
    rw [Finset.mem_preimage] at hm
    have : ψ (h • zE m) = 0 := by
      by_contra hne; exact hm (hsupp m hne)
    simp [gridVec, this]

/-- **Testing the Christoffel function**: `F_h(ω)|p(ω)|²/N ≤ Π(ω,ω)` for every trigonometric polynomial `p` with
frequencies in `T` and `‖p‖²_{F,h} ≤ N`, `N > 0`. -/
theorem le_gridChrist {F : ℝ → E → ℝ} {h : ℝ} {T : Finset E} (a : E → ℂ) {N : ℝ} (hN : 0 < N)
    (hn : gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N) {ω : E} (hF : 0 ≤ F h ω) :
    ENNReal.ofReal (F h ω * ‖trigPoly T a ω‖ ^ 2 / N) ≤ gridChrist F h T ω := by
  set c : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
  have hc2 : ‖c‖ ^ 2 = N⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hN.le]
  set a' : E → ℂ := fun t => c * a t
  have hp : ∀ ω', trigPoly T a' ω' = c * trigPoly T a ω' := by
    intro ω'; simp only [trigPoly, a', Finset.mul_sum, mul_assoc]
  have hnorm : gridNorm F h (trigPoly T a') ≤ 1 := by
    unfold gridNorm at hn ⊢
    simp only [hp, eNorm_mul, mul_pow, mul_assoc]
    rw [lintegral_const_mul' _ _ (by simp)]
    calc ‖c‖ₑ ^ 2 * ∫⁻ ω in Ch h, ‖trigPoly T a ω‖ₑ ^ 2 * ENNReal.ofReal (F h ω)
        ≤ ENNReal.ofReal N⁻¹ * ENNReal.ofReal N := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hc2]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hN.ne', ENNReal.ofReal_one]
  unfold gridChrist
  calc ENNReal.ofReal (F h ω * ‖trigPoly T a ω‖ ^ 2 / N) = ENNReal.ofReal (F h ω) * ‖trigPoly T a' ω‖ₑ ^ 2 := by
        rw [hp, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hF, norm_mul, mul_pow, hc2]
        congr 1; field_simp
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le (f := fun a (_ : gridNorm F h (trigPoly T a) ≤ 1) => ‖trigPoly T a ω‖ₑ ^ 2) a' hnorm
          le_rfl

/-- `‖\widehat{a^k}‖²_{F,h} = Nk` for a density ratio `F_h`. -/
theorem gridNorm_eq_ofReal_Nk {F : ℝ → E → ℝ} {h Cf Mf : ℝ} (hF : DensityRatio (F h) Cf Mf) (hh : 0 < h)
    {ψ : E → ℝ} (hψ : IsTaper ψ) (k : E) :
    gridNorm F h (gridFT h ψ k) = ENNReal.ofReal (Nk (F h) h ψ k) := by
  have hX : Continuous fun ω => ‖gridFT h ψ k ω‖ ^ 2 := (continuous_gridFT hψ hh k).norm.pow 2
  unfold gridNorm Nk
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_F_mul hF hX h)
    (Filter.Eventually.of_forall fun ω => mul_nonneg (hF.pos ω).le (sq_nonneg _))]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_mul (hF.pos ω).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]

/-- `\hat ψ(0) = ∫ψ`. -/
lemma chiHat_zero (ψ : E → ℝ) : chiHat ψ 0 = ((∫ x, ψ x : ℝ) : ℂ) := by
  unfold chiHat angFT cplx; simp [integral_complex_ofReal]

/-- **Tapers filling a set with null boundary.** If `D` is bounded and `|∂D| = 0`, then for every `ε > 0` there is a
taper `0 ≤ χ ≤ 1` vanishing off `D` with `∫χ ≥ |D̄| - ε` and `∫χ² ≤ ∫χ`. -/
theorem exists_taper_vol {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ χ : E → ℝ, IsTaper χ ∧ (∀ x, χ x ≠ 0 → x ∈ D) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (volume (closure D)).toReal - ε ≤ ∫ x, χ x ∧ ∫ x, χ x ^ 2 ≤ ∫ x, χ x := by
  have hfin : volume (closure D) < ⊤ := hD.closure.measure_lt_top
  by_cases hsmall : (volume (closure D)).toReal ≤ ε
  · refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, fun x hx => (hx rfl).elim,
      fun x => ⟨le_rfl, zero_le_one⟩, by simp; linarith, by simp⟩
  push Not at hsmall
  -- `|int D| = |D̄|`
  have hint : volume (interior D) = volume (closure D) := by
    refine le_antisymm (measure_mono interior_subset_closure) ?_
    calc volume (closure D) ≤ volume (interior D ∪ frontier D) := by
          refine measure_mono fun x hx => ?_
          by_cases hi : x ∈ interior D
          · exact Or.inl hi
          · exact Or.inr ⟨hx, hi⟩
      _ ≤ volume (interior D) + volume (frontier D) := measure_union_le _ _
      _ = volume (interior D) := by rw [hfr, add_zero]
  set r := ENNReal.ofReal ((volume (closure D)).toReal - ε)
  have hr : r < volume (interior D) := by
    rw [hint]
    refine (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfin.ne).2 (by linarith)
  obtain ⟨K, hKU, hK, hrK⟩ := isOpen_interior.exists_lt_isCompact hr
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK isOpen_interior hKU
  obtain ⟨χ, hχs, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  have hbd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => hχr (mem_range_self x)
  have hsupV : Function.support χ ⊆ V := fun x hx => by
    by_contra hxV; exact hx ((hχ0 x).1 hxV)
  have hts : tsupport χ ⊆ closure V := closure_mono hsupV
  have hcs : HasCompactSupport χ := hVc.of_isClosed_subset (isClosed_tsupport _) hts
  have hT : IsTaper χ := ⟨hχs, hcs⟩
  have hcont : Continuous χ := hχs.continuous
  have hI1 : Integrable χ := hcont.integrable_of_hasCompactSupport hcs
  have hI2 : Integrable fun x => χ x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => χ x ^ 2) (hcont.pow 2) (hcs.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
  refine ⟨χ, hT, fun x hx => interior_subset (hVU (subset_closure (hsupV hx))), hbd, ?_, ?_⟩
  · have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
    calc (volume (closure D)).toReal - ε = r.toReal := (ENNReal.toReal_ofReal (by linarith)).symm
      _ ≤ (volume K).toReal := ENNReal.toReal_mono hKfin hrK.le
      _ = ∫ x in K, χ x := by
          rw [setIntegral_congr_fun hK.measurableSet (g := fun _ => (1 : ℝ)) fun x hx => (hχ1 x).1 hx]
          simp [Measure.real]
      _ ≤ ∫ x, χ x := setIntegral_le_integral hI1 (Filter.Eventually.of_forall fun x => (hbd x).1)
  · refine integral_mono hI2 hI1 fun x => ?_
    have := hbd x
    nlinarith

/-- A bounded set contains finitely many points of `hℤ^d`. -/
lemma finite_latticePt_mem {D : Set E} (hD : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) :
    {m : Fin d → ℤ | GaussianLean.latticePt d h m ∈ D}.Finite := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall 0
  have hev := (GaussianLean.tendsto_norm_latticePt_cofinite (d := d) hh).eventually_gt_atTop R
  refine (Filter.eventually_cofinite.1 hev).subset fun m hm => ?_
  have := hR hm
  rw [Metric.mem_closedBall, dist_zero_right] at this
  simp only [mem_ofPred_eq, not_lt]; exact this

/-- **The grid design `T_h = D ∩ hℤ^d`** exists as a family of finite sets for bounded `D`. -/
theorem exists_gridDesign {D : Set E} (hD : Bornology.IsBounded D) :
    ∃ T : ℝ → Finset E, (∀ h, ∀ t ∈ T h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) ∧
      ∀ h, 0 < h → ∀ k : Fin d → ℤ, GaussianLean.latticePt d h k ∈ D → GaussianLean.latticePt d h k ∈ T h := by
  classical
  refine ⟨fun h => if hh : 0 < h then (finite_latticePt_mem hD hh).toFinset.image (GaussianLean.latticePt d h)
    else ∅, fun h t ht => ?_, fun h hh k hk => ?_⟩
  · by_cases hh : 0 < h
    · simp only [hh, dite_eq_left, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      exact ⟨hk, k, rfl⟩
    · simp [hh] at ht
  · simp only [hh, dite_eq_left, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨k, hk, rfl⟩

end GaussianLean.TaperChristoffel
