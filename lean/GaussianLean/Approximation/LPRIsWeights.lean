import GaussianLean.Approximation.LPRWeights
import GaussianLean.Tapers.BandBounds

/-!
# `gd-lem:lpr` gives weights satisfying (W1)–(W4) in the form `IsLPRWeights`

`lpr` (`LPRWeights.lean`) proves `gd-lem:lpr` for polynomials in the monomial span `π_m = polyLe d m` and real `g`.
`IsLPRWeights` (`BandBounds.lean`) states (W3) for homogeneous polynomials `t ↦ A(t-x,…,t-x)`, `A` a continuous
multilinear form, and (W4) for complex `g` with the counting condition over active weights. This file is the bridge:

* `multilinear_diag_mem_polyLe`: `y ↦ A(y,…,y) ∈ π_k` for a continuous `k`-linear form `A` on `ℝᵈ`.
* `isLPRWeights_lpr`: for `h`-separated locations whose `2h`-neighbourhoods cover `B(x, 4C_m h)`, `x ∈ K₁`, the weights
  of `lpr` satisfy `IsLPRWeights t u K₁ h C_W (κ_m h^d) m` with `C_W = lprCW d m`, `κ_m = lprKappa d m` depending only
  on `d`, `m` (the paper's `κ = C h^d`).
-/

open MeasureTheory

namespace GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma prod_coord_mem_polyLe {ι : Type*} (s : Finset ι) (c : ι → Fin d) :
    (fun y : E => ∏ l ∈ s, y (c l)) ∈ polyLe d s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_polyLe (d := d) (m := 0) 1
  | insert j s hj ih =>
    have := polyLe_mul (coord_affine_mem (c j) 0 1) ih
    rw [Finset.card_insert_of_notMem hj, add_comm]
    convert this using 1
    ext y; simp [Finset.prod_insert hj]

/-- A continuous `k`-linear form evaluated on the diagonal is a polynomial of degree at most `k`. -/
theorem multilinear_diag_mem_polyLe {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) :
    (fun y : E => A (fun _ => y)) ∈ polyLe d k := by
  classical
  have hy : ∀ y : E, y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := fun y => by
    ext j; simp [Pi.single_apply]
  have heq : (fun y : E => A (fun _ => y)) =
      ∑ r : Fin k → Fin d, A (fun l => EuclideanSpace.single (r l) (1 : ℝ)) •
        fun y : E => ∏ l, y (r l) := by
    funext y
    conv_lhs => rw [show (fun _ : Fin k => y) = fun _ => ∑ i, y i • EuclideanSpace.single i (1 : ℝ) from
      funext fun _ => hy y]
    rw [A.map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [A.map_smul_univ (fun l => y (r l)) (fun l => EuclideanSpace.single (r l) (1 : ℝ)), smul_eq_mul,
      mul_comm]
  rw [heq]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  simpa using prod_coord_mem_polyLe (Finset.univ : Finset (Fin k)) r

/-- `C'_m = 2(1 + 16 C_m)^d` of `lpr`. -/
noncomputable def lprCm (d m : ℕ) : ℝ := 2 * (1 + 16 * markovConst d m) ^ d

/-- `κ = κ_m h^d` with `κ_m = C'_m² (8C_m)^d |B(0,1)|`. -/
noncomputable def lprKappa (d m : ℕ) : ℝ :=
  lprCm d m * (8 * markovConst d m) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * lprCm d m

/-- The constant `C_W` of (W1)–(W4) for the weights of `lpr`. -/
noncomputable def lprCW (d m : ℕ) : ℝ := max (8 * markovConst d m) (max (lprCm d m) (lprKappa d m * 3 ^ d))

lemma lprKappa_nonneg (d m : ℕ) : 0 ≤ lprKappa d m := by
  have := one_le_markovConst (d := d) (m := m)
  have hV : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measureReal_nonneg
  unfold lprKappa lprCm; positivity

open scoped Classical in
/-- **`gd-lem:lpr` in the form (W1)–(W4)** (`IsLPRWeights`), with `κ = κ_m h^d`. -/
theorem isLPRWeights_lpr {J : Type*} [Fintype J] (m : ℕ) (t : J → E) {h : ℝ} (hh : 0 < h)
    (hsep : ∀ i j, i ≠ j → h ≤ dist (t i) (t j)) (K₁ : Set E) (hK₁ : MeasurableSet K₁)
    (hfill : ∀ x ∈ K₁, ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), ∃ j, dist (t j) y ≤ 2 * h) :
    Taper.IsLPRWeights t (fun j => K₁.indicator fun x => lprWeight d m t (2 * (4 * markovConst d m * h)) x j)
      K₁ h (lprCW d m) (lprKappa d m * h ^ d) m := by
  obtain ⟨hmeas, hsupp, hsum, hrep, hbes⟩ := lpr (m := m) t hh hsep K₁ hK₁ hfill
  set u : J → E → ℝ := fun j => K₁.indicator fun x => lprWeight d m t (2 * (4 * markovConst d m * h)) x j
  have hC := one_le_markovConst (d := d) (m := m)
  have hCm0 : 0 ≤ lprCm d m := by unfold lprCm; positivity
  have hk0 := lprKappa_nonneg d m
  have hCW1 : 8 * markovConst d m ≤ lprCW d m := le_max_left _ _
  have hCW2 : lprCm d m ≤ lprCW d m := (le_max_left _ _).trans (le_max_right _ _)
  have hCW3 : lprKappa d m * 3 ^ d ≤ lprCW d m := (le_max_right _ _).trans (le_max_right _ _)
  refine
    { measurable := hmeas
      support := fun j x _ hjx => hsupp j x ?_
      sum_abs_le := fun x _ => (hsum x).trans hCW2
      reproduces := fun x hx k hk A => ?_
      CW_nonneg := hCm0.trans hCW2
      h_nonneg := hh.le
      kappa_nonneg := by positivity
      bessel := fun g hg _ => ?_
      count := fun ϱ hϱ j _ => ?_ }
  · rw [dist_eq_norm]
    calc 2 * (4 * markovConst d m * h) = 8 * markovConst d m * h := by ring
      _ ≤ lprCW d m * h := by gcongr
      _ < _ := hjx
  · have hf : (fun y : E => A (fun _ => y - x)) ∈ polyLe d m := by
      have := polyLe_comp_affine (polyLe_mono hk (multilinear_diag_mem_polyLe A)) (-x) 1
      convert this using 2 with y
      simp [sub_eq_neg_add]
    have := hrep x hx _ hf
    simpa using this
  · -- complex `g`: split into real and imaginary parts
    have hre : MemLp (fun x => (g x).re) 2 volume := hg.re
    have him : MemLp (fun x => (g x).im) 2 volume := hg.im
    have hj : ∀ j, ‖Taper.lprCoef u g j‖ ^ 2 ≤
        (∫ x, u j x * (g x).re) ^ 2 + (∫ x, u j x * (g x).im) ^ 2 := by
      intro j
      unfold Taper.lprCoef
      by_cases hF : Integrable fun x => (u j x : ℂ) * g x
      · have h1 : (∫ x, (u j x : ℂ) * g x).re = ∫ x, u j x * (g x).re := by
          have := (integral_re hF).symm
          simp only [RCLike.re_to_complex] at this
          rw [this]; simp
        have h2 : (∫ x, (u j x : ℂ) * g x).im = ∫ x, u j x * (g x).im := by
          have := (integral_im hF).symm
          simp only [RCLike.im_to_complex] at this
          rw [this]; simp
        rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]; nlinarith
      · rw [integral_undef hF]; simp; positivity
    have hsq : (∫ x, ‖g x‖ ^ 2) = (∫ x, (g x).re ^ 2) + ∫ x, (g x).im ^ 2 := by
      rw [← integral_add hre.integrable_sq him.integrable_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.sq_norm, Complex.normSq_apply]; ring
    have e1 := hbes _ hre
    have e2 := hbes _ him
    calc ∑ j, ‖Taper.lprCoef u g j‖ ^ 2
        ≤ ∑ j, ((∫ x, u j x * (g x).re) ^ 2 + (∫ x, u j x * (g x).im) ^ 2) := Finset.sum_le_sum fun j _ => hj j
      _ = ∑ j, (∫ x, u j x * (g x).re) ^ 2 + ∑ j, (∫ x, u j x * (g x).im) ^ 2 := Finset.sum_add_distrib
      _ ≤ _ := add_le_add e1 e2
      _ = lprKappa d m * h ^ d * ∫ x, ‖g x‖ ^ 2 := by rw [hsq]; unfold lprKappa lprCm; ring
  · rw [finrank_euclideanSpace_fin]
    have hsub : ((Finset.univ.filter fun j' => Taper.LprActive K₁ u j' ∧ ‖t j' - t j‖ ≤ ϱ).card : ℝ) ≤
        (ballIdx t ϱ (t j)).card := by
      exact_mod_cast Finset.card_le_card fun j' hj' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        exact mem_ballIdx.mpr (by rw [dist_eq_norm]; exact hj'.2)
    have hcnt := lpr_count t hh hsep j hϱ.le
    have hd0 : 0 ≤ h ^ d + ϱ ^ d := by positivity
    calc lprKappa d m * h ^ d * ((Finset.univ.filter fun j' => Taper.LprActive K₁ u j' ∧
          ‖t j' - t j‖ ≤ ϱ).card : ℝ)
        ≤ lprKappa d m * (h ^ d * (ballIdx t ϱ (t j)).card) := by
          rw [mul_assoc]; gcongr
      _ ≤ lprKappa d m * (3 ^ d * (h ^ d + ϱ ^ d)) := by gcongr
      _ = lprKappa d m * 3 ^ d * (h ^ d + ϱ ^ d) := by ring
      _ ≤ lprCW d m * (h ^ d + ϱ ^ d) := by gcongr

end GaussianLean
