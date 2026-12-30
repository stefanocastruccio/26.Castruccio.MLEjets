import AsymptoticStats.MorreyWithin

/-!
# Vanishing integrals over the compact sets `K_T = [-T,T]^q × Hc` from uniform bounds

* `tendsto_setLIntegral_of_unif`: a uniform bound `fₙ ≤ g(ε)` on a finite-measure set with `g(ε) → 0` (`ε → 0⁺`)
  gives `∫_K fₙ → 0`.
* `chaosBound`, `chaosMom_le_of`, `tendsto_chaosBound`: `chaosMom s M c ≤ b_s(ε)` when `tr(M²) ≤ ε`, `|c| ≤ ε`,
  and `b_s(ε) → 0`.
* `kT`, `isCompact_kT`, `measurableSet_kT`, `measure_kT_lt_top`, `norm_le_of_mem_cube`: the sets
  `K_T = [-T,T]^q × Hc` and their finiteness under `volume ⊗ ν`.

Split from the MLE-jets file `MLEJets.DeriveSupCore` (December 2026).
-/

namespace AsymptoticStats

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Matrix Set
open scoped ENNReal

/-! ### Uniform bounds give vanishing integrals -/

/-- **Uniform smallness on a finite-measure set gives vanishing integrals**: if `μ K < ∞`, `g(ε) → 0` as `ε → 0⁺`,
and for every `ε > 0` eventually `fₙ ≤ g(ε)` on `K`, then `∫_K fₙ dμ → 0`. -/
theorem tendsto_setLIntegral_of_unif {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Set α}
    (hKm : MeasurableSet K) (hK : μ K ≠ ⊤) {f : ℕ → α → ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, f n x ≤ g ε) :
    Tendsto (fun n => ∫⁻ x in K, f n x ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hgm : Tendsto (fun ε => g ε * μ K) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hg (Or.inr hK)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε * μ K < δ ∧ 0 < ε :=
    ((tendsto_order.1 hgm).2 δ hδ).and self_mem_nhdsWithin
  obtain ⟨ε, hεδ, hε⟩ := hev.exists
  filter_upwards [h ε hε] with n hn
  calc ∫⁻ x in K, f n x ∂μ ≤ ∫⁻ _ in K, g ε ∂μ :=
        lintegral_mono_ae ((ae_restrict_iff' hKm).2 (Eventually.of_forall hn))
    _ = g ε * μ K := setLIntegral_const _ _
    _ ≤ δ := hεδ.le

/-- The bound `b_s(ε) = (√(2ε))^s + ε^s` of the chaos proxy (as extended nonnegative reals). -/
noncomputable def chaosBound (s ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (2 * ε)) ^ s + ENNReal.ofReal ε ^ s

/-- `chaosMom s M c ≤ b_s(ε)` when `tr(M²) ≤ ε` and `|c| ≤ ε` (`s ≥ 0`). -/
lemma chaosMom_le_of {k : ℕ} {s ε : ℝ} (hs : 0 ≤ s) {M : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (hM : (M * M).trace ≤ ε) (hc : |c| ≤ ε) : chaosMom s M c ≤ chaosBound s ε := by
  unfold chaosMom chaosBound
  refine add_le_add (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))) hs)
    (ENNReal.rpow_le_rpow ?_ hs)
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hc

/-- `b_s(ε) → 0` as `ε → 0` (`s > 0`). -/
lemma tendsto_chaosBound {s : ℝ} (hs : 0 < s) : Tendsto (chaosBound s) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (chaosBound s) := by
    unfold chaosBound
    refine Continuous.add ?_ ?_
    · exact (ENNReal.continuous_rpow_const).comp
        (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))
    · exact (ENNReal.continuous_rpow_const).comp ENNReal.continuous_ofReal
  have h0 : chaosBound s 0 = 0 := by
    simp [chaosBound, ENNReal.zero_rpow_of_pos hs]
  simpa [h0] using hc.tendsto 0

/-! ### The sets `K_T` -/

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- `K_T = [-T,T]^q × Hc`. -/
def kT (T : ℝ) (Hc : Set N) : Set ((Fin q → ℝ) × N) := (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ Hc

lemma isCompact_cube (T : ℝ) : IsCompact (Set.univ.pi fun _ : Fin q => Icc (-T) T) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma isCompact_kT (T : ℝ) {Hc : Set N} (hHc : IsCompact Hc) : IsCompact (kT (q := q) T Hc) :=
  (isCompact_cube T).prod hHc

/-- Points of the cube `[-T,T]^q` have sup norm at most `T`. -/
lemma norm_le_of_mem_cube {T : ℝ} {u : Fin q → ℝ} (hu : u ∈ Set.univ.pi fun _ : Fin q => Icc (-T) T) (hT : 0 ≤ T) :
    ‖u‖ ≤ T :=
  (pi_norm_le_iff_of_nonneg hT).2 fun i => by
    have := hu i (Set.mem_univ i); rw [Real.norm_eq_abs, abs_le]; exact ⟨this.1, this.2⟩

section Measure

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

lemma measurableSet_kT (T : ℝ) {Hc : Set N} (hHc : IsCompact Hc) : MeasurableSet (kT (q := q) T Hc) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod hHc.measurableSet

lemma measure_kT_lt_top (T : ℝ) {Hc : Set N} (hHc : IsCompact Hc) (ν : Measure N) [ν.IsAddHaarMeasure] :
    (volume.prod ν) (kT (q := q) T Hc) ≠ ⊤ := by
  rw [kT, Measure.prod_prod]
  exact ENNReal.mul_ne_top (isCompact_cube T).measure_lt_top.ne hHc.measure_lt_top.ne

end Measure

end AsymptoticStats
