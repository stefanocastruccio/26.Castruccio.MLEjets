import GaussianLean.Approximation.LPRIsWeights

/-!
# `lem:nllpr` gives weights satisfying (W1)–(W4)

Paper: `supp/tool_test.tex` (`lem:nllpr`, Construction 4, `sec:tv-small`); `supp/part2.tex` l.204–223
(`ass:nlregular`). `nllpr` (`GaussianLean/Approximation/LPRWeights.lean`) proves `lem:nllpr` for real `g` and
`π_m = polyLe d m`; `nllpr_count` the counting part. Here they are put in the form `IsLPRWeights` used by the test-vector
constructions, as `isLPRWeights_lpr` does for `gd-lem:lpr`:

* **`isLPRWeights_nllpr`**: under `ass:nlregular` (ii) on `K₁` (`N_x ≥ c₁nr^d`, `λ_min(G_x) ≥ c₁`) and (i) around `K₁`
  (`#B(y,ϱ) ≤ C₁nϱ^d` for `ϱ ≥ r`, `y` within `r` of `K₁`), the weights `nllprWeight` (restricted to `K₁`) satisfy
  `IsLPRWeights t u K₁ r C_W (κ'/n) m` with `κ' = D²V/c₁³`, `C_W = max(D/c₁, 1, κ'C₁)` (repeated locations allowed).
-/

open MeasureTheory

namespace GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `κ' = D²V/c₁³` of `lem:nllpr`. -/
noncomputable def nllprKappa (d m : ℕ) (c₁ : ℝ) : ℝ :=
  (Fintype.card (MultiIdx d m) : ℝ) ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / c₁ ^ 3

/-- `C_W = max(D/c₁, 1, κ'C₁)`. -/
noncomputable def nllprCW (d m : ℕ) (c₁ C₁ : ℝ) : ℝ :=
  max ((Fintype.card (MultiIdx d m) : ℝ) / c₁) (max 1 (nllprKappa d m c₁ * C₁))

open scoped Classical in
/-- **`lem:nllpr` in the form `IsLPRWeights`** (Construction 4). -/
theorem isLPRWeights_nllpr {J : Type*} [Fintype J] (m : ℕ) (t : J → E) {n r c₁ C₁ : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hc₁ : 0 < c₁) (K₁ : Set E) (hK₁ : MeasurableSet K₁)
    (hN : ∀ x ∈ K₁, c₁ * n * r ^ d ≤ (ballIdx t r x).card)
    (hlam : ∀ x ∈ K₁, ∀ w : MultiIdx d m → ℝ, c₁ * (w ⬝ᵥ w) ≤
      ((ballIdx t r x).card : ℝ)⁻¹ * (w ⬝ᵥ (Matrix.mulVec (gramMat (scaledFeat d m t r x) (ballIdx t r x)) w)))
    (hi : ∀ y : E, (∃ x ∈ K₁, dist y x ≤ r) → ∀ ϱ, r ≤ ϱ → ((ballIdx t ϱ y).card : ℝ) ≤ C₁ * n * ϱ ^ d) :
    Taper.IsLPRWeights t (fun j => K₁.indicator fun x => nllprWeight d m t r x j) K₁ r (nllprCW d m c₁ C₁)
      (nllprKappa d m c₁ / n) m := by
  obtain ⟨hmeas, hsupp, -, hsum, hrep, hbes⟩ := nllpr (m := m) t hn hr hc₁ K₁ hK₁ hN hlam
  set u : J → E → ℝ := fun j => K₁.indicator fun x => nllprWeight d m t r x j
  have hD0 : (0 : ℝ) ≤ (Fintype.card (MultiIdx d m) : ℝ) := Nat.cast_nonneg _
  have hκ0 : 0 ≤ nllprKappa d m c₁ := by unfold nllprKappa; have := measureReal_nonneg (μ := volume)
                                            (s := Metric.ball (0 : E) 1); positivity
  have hCW1 : 1 ≤ nllprCW d m c₁ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hCW2 : (Fintype.card (MultiIdx d m) : ℝ) / c₁ ≤ nllprCW d m c₁ C₁ := le_max_left _ _
  have hCW3 : nllprKappa d m c₁ * C₁ ≤ nllprCW d m c₁ C₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine
    { measurable := hmeas
      support := fun j x _ hjx => hsupp j x ?_
      sum_abs_le := fun x _ => (hsum x).trans hCW2
      reproduces := fun x hx k hk A => ?_
      CW_nonneg := zero_le_one.trans hCW1
      h_nonneg := hr.le
      kappa_nonneg := div_nonneg hκ0 hn.le
      bessel := fun g hg _ => ?_
      count := fun ϱ hϱ j hj => ?_ }
  · rw [dist_eq_norm]
    calc r = 1 * r := (one_mul r).symm
      _ ≤ nllprCW d m c₁ C₁ * r := mul_le_mul_of_nonneg_right hCW1 hr.le
      _ < _ := hjx
  · have hf : (fun y : E => A (fun _ => y - x)) ∈ polyLe d m := by
      have := polyLe_comp_affine (polyLe_mono hk (multilinear_diag_mem_polyLe A)) (-x) 1
      convert this using 2 with y
      simp [sub_eq_neg_add]
    have := hrep x hx _ hf
    simpa using this
  · have hre : MemLp (fun x => (g x).re) 2 volume := hg.re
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
      _ = nllprKappa d m c₁ / n * ∫ x, ‖g x‖ ^ 2 := by rw [hsq]; unfold nllprKappa; ring
  · rw [finrank_euclideanSpace_fin]
    obtain ⟨x, hx, hux⟩ := hj
    have hjx : dist (t j) x ≤ r := by
      by_contra hc; push Not at hc
      exact hux (hsupp j x hc)
    have hsub : ((Finset.univ.filter fun j' => Taper.LprActive K₁ u j' ∧ ‖t j' - t j‖ ≤ ϱ).card : ℝ) ≤
        (ballIdx t ϱ (t j)).card := by
      exact_mod_cast Finset.card_le_card fun j' hj' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        exact mem_ballIdx.mpr (by rw [dist_eq_norm]; exact hj'.2)
    have hcnt := nllpr_count t hn hr hκ0 j (hi (t j) ⟨x, hx, hjx⟩) hϱ.le
    have hd0 : 0 ≤ r ^ d + ϱ ^ d := by positivity
    calc nllprKappa d m c₁ / n * ((Finset.univ.filter fun j' => Taper.LprActive K₁ u j' ∧
          ‖t j' - t j‖ ≤ ϱ).card : ℝ)
        ≤ nllprKappa d m c₁ / n * (ballIdx t ϱ (t j)).card :=
          mul_le_mul_of_nonneg_left hsub (div_nonneg hκ0 hn.le)
      _ ≤ nllprKappa d m c₁ * C₁ * (ϱ ^ d + r ^ d) := hcnt
      _ = nllprKappa d m c₁ * C₁ * (r ^ d + ϱ ^ d) := by ring
      _ ≤ nllprCW d m c₁ C₁ * (r ^ d + ϱ ^ d) := mul_le_mul_of_nonneg_right hCW3 hd0

end GaussianLean
