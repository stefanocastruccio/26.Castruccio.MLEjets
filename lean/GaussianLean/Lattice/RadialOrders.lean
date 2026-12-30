import GaussianLean.Lattice.AnnulusIntegrals

/-!
# Orders of radial power integrals (`lem:gdhs`(d) of the MLE-jets paper)

For an additive Haar measure on a finite-dimensional space of dimension `d`, with `w_γ(ω) = (1+|ω|)^{-γ}`:

* `lintegral_ball_inv_dim_le`: `∫_{|ω|<R} w_{d/2}² = ∫_{|ω|<R}(1+|ω|)^{-d} ≤ K(1 + log R)` for `R ≥ 1`;
* `lintegral_tail_rpow_le`: `∫_{|ω|>N}(1+|ω|)^{-s} ≤ d|B₁|N^{d-s}/(s-d)` for `s > d`, `N > 0`;
* `rpow_le_lintegral_ball`: `N^{d-2γ} ≤ 2^{2γ}|B₁|⁻¹ ∫_{|ω|≤N} w_γ²` for `N ≥ 1`, `γ ≥ 0`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Metric Set Real
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `|ω|^{-s}` is integrable on the annulus `{ρ ≤ |ω| < R}`, `ρ > 0`. -/
lemma integrableOn_annulus_rpow {s ρ R : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) :
    IntegrableOn (fun x : E => ‖x‖ ^ (-s)) (annulus ρ R) μ := by
  have hfin : μ (annulus ρ R : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x (hx : x ∈ annulus ρ R) => by
      rw [mem_ball, dist_zero_right]; exact hx.2) measure_ball_lt_top
  refine IntegrableOn.of_bound hfin (measurable_norm.pow_const (-s)).aestronglyMeasurable (ρ ^ (-s)) ((ae_restrict_iff' (measurableSet_annulus ρ R)).2
    (Filter.Eventually.of_forall fun x hx => ?_))
  have hx1 : ρ ≤ ‖x‖ := hx.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hρ hx1 (by linarith)

/-- **The critical order**: `∫_{|ω|<R}(1+|ω|)^{-d} ≤ K(1 + log R)` for `R ≥ 1`, `K = max(|B₁|, d|B₁|)`. -/
theorem lintegral_ball_inv_dim_le {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x in ball (0 : E) R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ≤
      ENNReal.ofReal (max (μ.real (ball (0 : E) 1)) (Module.finrank ℝ E * μ.real (ball (0 : E) 1)) *
        (1 + Real.log R)) := by
  set d := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsplit : ball (0 : E) R ⊆ ball (0 : E) 1 ∪ annulus 1 R := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    by_cases h : ‖x‖ < 1
    · exact Or.inl (by rw [mem_ball, dist_zero_right]; exact h)
    · exact Or.inr ⟨not_lt.1 h, hx⟩
  have h1 : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ ≤ ENNReal.ofReal V := by
    calc ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ ≤ ∫⁻ _ in ball (0 : E) 1, 1 ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_le_one]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by simp)
      _ = ENNReal.ofReal V := by
          rw [setLIntegral_const, one_mul, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne]; rfl
  have h2 : ∫⁻ x in annulus 1 R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ ≤
      ENNReal.ofReal (d * V * Real.log R) := by
    have hi := integrableOn_annulus_rpow μ (s := (d : ℝ)) (ρ := 1) (R := R) one_pos (by positivity)
    calc ∫⁻ x in annulus 1 R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ
        ≤ ∫⁻ x in annulus 1 R, ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) ∂μ := by
          refine setLIntegral_mono' (measurableSet_annulus 1 R) fun x hx => ENNReal.ofReal_le_ofReal ?_
          have hx1 : (1 : ℝ) ≤ ‖x‖ := hx.1
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp)
      _ = ENNReal.ofReal (∫ x in annulus 1 R, ‖x‖ ^ (-(d : ℝ)) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)).symm
      _ = ENNReal.ofReal (d * V * Real.log R) := by
          rw [integral_annulus_inv_dim μ one_pos hR, div_one]
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  calc ∫⁻ x in ball (0 : E) R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ
      ≤ ∫⁻ x in ball (0 : E) 1 ∪ annulus 1 R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ :=
        lintegral_mono_set hsplit
    _ ≤ (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ) +
          ∫⁻ x in annulus 1 R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(d : ℝ))) ∂μ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal V + ENNReal.ofReal (d * V * Real.log R) := add_le_add h1 h2
    _ = ENNReal.ofReal (V + d * V * Real.log R) := (ENNReal.ofReal_add hV (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := le_max_left V (d * V)
        have := le_max_right V (d * V)
        nlinarith

/-- **Tail order**: `∫_{|ω|>N}(1+|ω|)^{-s} ≤ d|B₁|N^{d-s}/(s-d)` for `s > d`, `N > 0`. -/
theorem lintegral_tail_rpow_le {s N : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) (hN : 0 < N) :
    ∫⁻ x in {x : E | N < ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ ≤
      ENNReal.ofReal (Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        (N ^ ((Module.finrank ℝ E : ℝ) - s) / (s - Module.finrank ℝ E))) := by
  set d := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  have hsub : {x : E | N < ‖x‖} ⊆ ⋃ m : ℕ, annulus N (N + m) := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ - N)
    exact mem_iUnion.2 ⟨m, (le_of_lt hx : N ≤ ‖x‖), by linarith⟩
  have hmono : Monotone fun m : ℕ => (annulus N (N + m) : Set E) := by
    intro a b hab x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (add_le_add_right (Nat.cast_le.2 hab : (a : ℝ) ≤ b) N)⟩
  have hann : ∀ m : ℕ, ∫⁻ x in annulus N (N + m), ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ ≤
      ENNReal.ofReal (d * V * (N ^ ((d : ℝ) - s) / (s - d))) := by
    intro m
    have hi := integrableOn_annulus_rpow μ (s := s) (ρ := N) (R := N + m) hN hs0
    have hNm : N ≤ N + m := le_add_of_nonneg_right (Nat.cast_nonneg m)
    calc ∫⁻ x in annulus N (N + m), ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ
        ≤ ∫⁻ x in annulus N (N + m), ENNReal.ofReal (‖x‖ ^ (-s)) ∂μ := by
          refine setLIntegral_mono' (measurableSet_annulus _ _) fun x hx => ENNReal.ofReal_le_ofReal ?_
          have hx1 : N ≤ ‖x‖ := hx.1
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      _ = ENNReal.ofReal (∫ x in annulus N (N + m), ‖x‖ ^ (-s) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e := integral_annulus_rpow μ (γ := s / 2) hN hNm (by simp only [d] at hs ⊢; intro h; linarith)
          rw [show -2 * (s / 2) = -s by ring, show (d : ℝ) - 2 * (s / 2) = d - s by ring] at e
          rw [e]
          have hds : (d : ℝ) - s < 0 := by linarith
          have h1 : 0 ≤ (N + m) ^ ((d : ℝ) - s) := by positivity
          have h2 : ((N + m) ^ ((d : ℝ) - s) - N ^ ((d : ℝ) - s)) / ((d : ℝ) - s) ≤
              N ^ ((d : ℝ) - s) / (s - d) := by
            have e : ((N + m) ^ ((d : ℝ) - s) - N ^ ((d : ℝ) - s)) / ((d : ℝ) - s) =
                (N ^ ((d : ℝ) - s) - (N + m) ^ ((d : ℝ) - s)) / (s - d) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [e]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          have hdV : 0 ≤ (d : ℝ) * V := by positivity
          exact mul_le_mul_of_nonneg_left h2 hdV
  calc ∫⁻ x in {x : E | N < ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ
      ≤ ∫⁻ x in ⋃ m : ℕ, annulus N (N + m), ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ := lintegral_mono_set hsub
    _ = ⨆ m : ℕ, ∫⁻ x in annulus N (N + m), ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ :=
        setLIntegral_iUnion_of_directed _ hmono.directed_le
    _ ≤ _ := iSup_le hann

/-- **Lower order**: `N^{d-2γ} ≤ 2^{2γ}|B₁|⁻¹ ∫_{|ω|≤N}(1+|ω|)^{-2γ}` for `N ≥ 1`, `γ ≥ 0`. -/
theorem rpow_le_lintegral_ball {γ N : ℝ} (hγ : 0 ≤ γ) (hN : 1 ≤ N) :
    ENNReal.ofReal (N ^ ((Module.finrank ℝ E : ℝ) - 2 * γ)) ≤
      ENNReal.ofReal (2 ^ (2 * γ) / μ.real (ball (0 : E) 1)) *
        ∫⁻ x in closedBall (0 : E) N, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ))) ∂μ := by
  set d := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  have hV : 0 < V := by
    have := measure_ball_pos μ (0 : E) one_pos
    exact ENNReal.toReal_pos this.ne' measure_ball_lt_top.ne
  have hN0 : 0 < N := by linarith
  have hlow : ENNReal.ofReal ((1 + N) ^ (-(2 * γ))) * μ (closedBall (0 : E) N) ≤
      ∫⁻ x in closedBall (0 : E) N, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ))) ∂μ := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_closedBall fun x hx => ENNReal.ofReal_le_ofReal ?_
    rw [mem_closedBall, dist_zero_right] at hx
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine le_trans ?_ (by gcongr : ENNReal.ofReal (2 ^ (2 * γ) / V) * (ENNReal.ofReal ((1 + N) ^ (-(2 * γ))) *
    μ (closedBall (0 : E) N)) ≤ _)
  rw [Measure.addHaar_closedBall μ _ hN0.le, ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := μ)
    (x := (0 : E)) (r := 1)).ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change N ^ ((d : ℝ) - 2 * γ) ≤ 2 ^ (2 * γ) / V * ((1 + N) ^ (-(2 * γ)) * (N ^ d * V))
  have h1 : (1 + N) ^ (-(2 * γ)) ≥ (2 * N) ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (2 * N) ^ (-(2 * γ)) = 2 ^ (-(2 * γ)) * N ^ (-(2 * γ)) := Real.mul_rpow (by norm_num) hN0.le
  have h3 : N ^ ((d : ℝ) - 2 * γ) = N ^ d * N ^ (-(2 * γ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_natCast]
  have h4 : (2 : ℝ) ^ (2 * γ) * 2 ^ (-(2 * γ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hNd : 0 ≤ N ^ d * V := by positivity
  calc N ^ ((d : ℝ) - 2 * γ) = 2 ^ (2 * γ) / V * ((2 * N) ^ (-(2 * γ)) * (N ^ d * V)) := by
        rw [h3, h2]; field_simp; rw [h4.symm]
    _ ≤ _ := by gcongr

end GaussianLean
