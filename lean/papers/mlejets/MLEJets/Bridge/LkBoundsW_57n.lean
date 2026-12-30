import MLEJets.Bridge.LkBoundsPaper_57e
import MLEJets.Bridge.P3CentNuisRep
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace RvB1
open MeasureTheory Filter Topology Set Matrix MLEJets MLEJets.Bridge GaussianLean GaussianLean.R1 GaussianLean.Poisson
open scoped ENNReal
variable {q d : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma wN_props {γ : ℝ} (hγ : 0 < γ) : Measurable (wN γ) ∧ (∀ t, 0 ≤ wN γ t ∧ wN γ t ≤ 1) ∧ Tendsto (wN γ) atTop (𝓝 0) := by
  have hwc : Continuous (wN γ) := (continuous_const.add continuous_abs).rpow_const fun t =>
    Or.inl (by positivity : (0 : ℝ) < 1 + |t|).ne'
  exact ⟨hwc.measurable, fun t => ⟨wN_nonneg γ t, wN_le_one hγ.le t⟩, (tendsto_rpow_neg_atTop hγ).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop)⟩

/-- `∫ w_γ(|ω|)² dω < ∞` for `2γ > d`, in any norm of `ℝ^d`. -/
lemma lint_wN_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] {γ : ℝ} (hγ : (Module.finrank ℝ F : ℝ) < 2 * γ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∫⁻ x, ENNReal.ofReal (wN γ ‖x‖ ^ 2) ∂ν ≤ ENNReal.ofReal Cw := by
  have hi := integrable_one_add_norm (μ := ν) hγ
  refine ⟨∫ x, (1 + ‖x‖) ^ (-(2 * γ)) ∂ν, integral_nonneg fun x => by positivity, le_of_eq ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  congr 1
  unfold wN
  rw [abs_norm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- `F5B_57e` for `w' = w_{γ'}`, `2γ' > d`: reference measures below `dω`, radii comparable from below to `|ω|`. -/
theorem f5B_wN_gen {R : L2Rep q N m (E ⊕ ℕ)} {μ lam : ℕ → Measure E} {C₀ γ c : ℝ} (hγ : (d : ℝ) < 2 * γ) (hC : 0 ≤ C₀)
    (hc : 0 < c) (hc1 : c ≤ 1) (hlam : ∀ n, lam n ≤ volume) (hρm : ∀ n, Measurable fun x : E => R.ρ n (Sum.inl x))
    (hρ : ∀ n, ∀ᵐ x ∂lam n, c * ‖x‖ ≤ R.ρ n (Sum.inl x))
    (h5 : ∀ n, F5 (μ n) (lam n) (fun x : E => R.ρ n (Sum.inl x)) C₀ d) : F5B_57e R μ lam (wN γ) C₀ d := by
  have h0 : 0 < γ := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  obtain ⟨w1, w2, w3⟩ := wN_props h0
  obtain ⟨Cw, hCw, hb⟩ := lint_wN_sq (volume : Measure E) (γ := γ) (by simpa using hγ)
  refine ⟨hC, h5, hρm, w1, w2, w3, (c ^ (-γ)) ^ 2 * Cw, by positivity, fun n => ?_⟩
  have hpt : ∀ᵐ x ∂lam n, ENNReal.ofReal (wN γ (R.ρ n (Sum.inl x)) ^ 2) ≤
      ENNReal.ofReal ((c ^ (-γ)) ^ 2) * ENNReal.ofReal (wN γ ‖x‖ ^ 2) := (hρ n).mono fun x hx => by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (wN_nonneg _ _) ?_ 2)
    unfold wN
    have h1 : 0 ≤ c * ‖x‖ := by positivity
    rw [abs_norm, abs_of_nonneg (h1.trans hx), ← Real.mul_rpow hc.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have hm : Measurable fun x : E => ENNReal.ofReal (wN γ ‖x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((w1.comp measurable_norm).pow_const 2)
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (wN γ (R.ρ n (Sum.inl x)) ^ 2) ∂lam n := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, ENNReal.ofReal ((c ^ (-γ)) ^ 2) * ENNReal.ofReal (wN γ ‖x‖ ^ 2) ∂lam n := lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((c ^ (-γ)) ^ 2) * ∫⁻ x, ENNReal.ofReal (wN γ ‖x‖ ^ 2) ∂lam n := lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal ((c ^ (-γ)) ^ 2) * ENNReal.ofReal Cw := by
        gcongr
        exact (lintegral_mono' (hlam n) le_rfl).trans hb
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- **General designs**: frequencies `ℝ^d`, `λ = dω`, `|ω|` the norm. -/
theorem f5B_wN {R : L2Rep q N m (E ⊕ ℕ)} {μ : ℕ → Measure E} {C₀ γ : ℝ} (hγ : (d : ℝ) < 2 * γ) (hC : 0 ≤ C₀)
    (hρ : ∀ n x, R.ρ n (Sum.inl x) = ‖x‖) (h5 : ∀ n, F5 (μ n) volume (fun x : E => ‖x‖) C₀ d) :
    F5B_57e R μ (fun _ => volume) (wN γ) C₀ d :=
  f5B_wN_gen hγ hC one_pos le_rfl (fun _ => le_rfl) (fun n => by simpa only [hρ] using measurable_norm)
    (fun n => ae_of_all _ fun x => by rw [hρ, one_mul]) fun n => by simpa only [hρ] using h5 n

/-- **Grids**: the cell `C_h`, `λ = dω` on `C_h`, `|ω|` the distance to the dual lattice; so `w' = m_{γ'}`. -/
theorem f5B_wN_grid {R : L2Rep q N m (E ⊕ ℕ)} {μ : ℕ → Measure E} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {C₀ γ : ℝ}
    (hγ : (d : ℝ) < 2 * γ) (hC : 0 ≤ C₀)
    (hρ : ∀ n x, R.ρ n (Sum.inl x) = Metric.infDist (WithLp.ofLp x) (dualLattice (h n)))
    (h5 : ∀ n, F5 (μ n) (volume.restrict (GaussianLean.TaperGrid.Ch (h n)))
      (fun x : E => Metric.infDist (WithLp.ofLp x) (dualLattice (h n))) C₀ d) :
    F5B_57e R μ (fun n => volume.restrict (GaussianLean.TaperGrid.Ch (h n))) (wN γ) C₀ d := by
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  refine f5B_wN_gen (c := (√d + 1)⁻¹) hγ hC (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    (fun _ => Measure.restrict_le_self) (fun n => ?_) (fun n => ?_) fun n => by simpa only [hρ] using h5 n
  · simp only [hρ]
    exact (Metric.continuous_infDist_pt _).measurable.comp (WithLp.measurable_ofLp _ _)
  · refine (ae_restrict_iff' ?_).2 (ae_of_all _ fun x hx => ?_)
    · exact GaussianLean.TaperGrid.measurableSet_Ch _
    · rw [hρ, infDist_eq_norm_of_mem_Ch (hh n) hx, inv_mul_le_iff₀ (by positivity)]
      have h1 : ‖x‖ ≤ √d * ‖WithLp.ofLp x‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc _ ≤ ∑ _i : Fin d, ‖WithLp.ofLp x‖ ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp x) i) 2
          _ = _ := by simp
      nlinarith [norm_nonneg (WithLp.ofLp x)]

/-- `lem:lk-bounds`(iii), (iv) with the paper's `w' = w_{γ'}`, `2γ' > d` (general designs; for grids use `f5B_wN_grid`). -/
theorem lk_bounds_iii_iv_wN {R : L2Rep q N m (E ⊕ ℕ)} {μ : ℕ → Measure E} {eps : Option (Fin q)} {dn : ℕ → ℝ} {C₀ γ : ℝ}
    (hB : NoiseBlock_57e R eps dn) (h4 : F4B_57e R μ dn) (hγ : (d : ℝ) < 2 * γ) (hC : 0 ≤ C₀)
    (hρ : ∀ n x, R.ρ n (Sum.inl x) = ‖x‖) (h5 : ∀ n, F5 (μ n) volume (fun x : E => ‖x‖) C₀ d) :
    type_of% ((lem_lk_bounds_57e hB h4).2.2 (wN γ) C₀ d (f5B_wN hγ hC hρ h5)) :=
  (lem_lk_bounds_57e hB h4).2.2 (wN γ) C₀ d (f5B_wN hγ hC hρ h5)

theorem lk_bounds_iii_iv_wN_grid {R : L2Rep q N m (E ⊕ ℕ)} {μ : ℕ → Measure E} {eps : Option (Fin q)} {dn h : ℕ → ℝ} {C₀ γ : ℝ}
    (hB : NoiseBlock_57e R eps dn) (h4 : F4B_57e R μ dn) (hh : ∀ n, 0 < h n) (hγ : (d : ℝ) < 2 * γ) (hC : 0 ≤ C₀)
    (hρ : ∀ n x, R.ρ n (Sum.inl x) = Metric.infDist (WithLp.ofLp x) (dualLattice (h n)))
    (h5 : ∀ n, F5 (μ n) (volume.restrict (GaussianLean.TaperGrid.Ch (h n)))
      (fun x : E => Metric.infDist (WithLp.ofLp x) (dualLattice (h n))) C₀ d) :
    type_of% ((lem_lk_bounds_57e hB h4).2.2 (wN γ) C₀ d (f5B_wN_grid hh hγ hC hρ h5)) :=
  (lem_lk_bounds_57e hB h4).2.2 (wN γ) C₀ d (f5B_wN_grid hh hγ hC hρ h5)
end RvB1
