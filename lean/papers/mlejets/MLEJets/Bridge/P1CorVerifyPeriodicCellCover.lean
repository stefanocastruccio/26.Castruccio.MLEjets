import MLEJets.Bridge.P1CorVerifyPeriodicScoreOsc

/-!
# `cor:verify`(b), periodic designs, part 58: the lattice cells cover the shrunken cell off a ball

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466, "`k` in the frequency lattice … within the
shrunken Voronoi cell `C^δ_{h,Λ}`") and "The excluded frequencies" (l.480-486): the cells `Q_m = latticeCell(2π/L, m)`
of the block frequencies `k_m = (2π/L)m ∈ cC_{h,Λ}`, `|k_m| ≥ ρ₀`, cover `c'C_{h,Λ} ∖ B(0, ρ₀ + ρ_c)` (`c' < c`,
`ρ_c = (2π/L)√d/2` the half-diagonal, `h` small), so `∫_{⋃Q_m}trI ≥ ∫_{C_{h,Λ}}trI − ∫_{C∖C^{δ}}trI − ∫_{B(0,ρ)}trI`.

General (`MLEJets.Periodic.PerPattern`):
* **`mem_smul_cell_of_near`**: `x` within `r` of `c'k'` (`k' ∈ C`), `2r ≤ (c−c')·2π/(h‖Bᵀ‖_F^{1/2})` ⇒ `x ∈ cC`;
* `cellQ`, `measurableSet_cellQ`, `volume_cellQ`, `real_volume_cellQ`, `cellQ_disjoint`, `cellQ_dist_le`: the lattice cells
  as subsets of `Fin d → ℝ`;
* **`exists_mem_cellQ`**: every `ω ∈ c'C`, `|ω| ≥ ρ₀ + ρ_c` lies in the cell `Q_m` of some `m ∈ K`, for any `K` containing
  all `m` with `k_m ∈ cC`, `|k_m| ≥ ρ₀`;
* **`cellQ_subset_cell`**: `Q_m ⊆ C_{h,Λ}` for `k_m ∈ cC` and `ρ_c ≤ (1−c)π/(h‖Bᵀ‖_F^{1/2})`;
* **`finite_blocks`**: the set of such `m` is finite;
* **`integral_ge_sub_excluded`**: `A ⊆ U ⊆ C`, `C∖A ⊆ S₁ ∪ S₂`, `F ≥ 0` integrable on `C`
  ⇒ `∫_C F − ∫_{S₁}F − ∫_{S₂}F ≤ ∫_U F`;
* **`KIn_lat`**, **`le_norm_lat_add_dual`**: the block hypotheses `hK` (`KIn`) and `hKρ` of the taper bound for
  `k_m ∈ cC_{h,Λ}`.

Paper-specific (`P1ScoreFamily`):
* **`excluded_ball`**: `∫_{C∩B(0,ρ)}trI_h(f₀,g_v,g_v) ≤ p·qC_ℓ²Σ_av_a²·|B(0,ρ)|` (the `o_ρ(1)` part of the display);
* **`integral_cells_ge_fam`**: `∫_{⋃Q_m}trI ≥ ∫_C trI − Cδ Σ_av_a²∫_C m_a² − pqC_ℓ²Σ_av_a²|B(0,ρ₀+ρ_c)|`
  (`δ = 1 − c' ≤ 1/2`), the lattice-cell integral in the taper lower bound against `2Q_{Ĩ^per}(v)·(2π)^d/|D|`.
* **`cell_slow_hyps`**: the hypotheses `hGs`, `hMs` of `taperCols_info_ge_integral_diag` on the cells `Q_m`
  (uniform oscillation constant; the envelope-relative version is `cell_slow_hyps_rel`, part 61).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Set Metric Matrix GaussianLean GaussianLean.Taper Pointwise
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma dualE_zero (h : ℝ) : P.dualE h 0 = 0 := by simp [dualE, dual]

/-- **Perturbing a point of the shrunken cell**: `k' ∈ C_{h,Λ}`, `0 < c' ≤ c`, `|x − c'k'| ≤ r` with
`2r ≤ (c−c')·2π/(h‖Bᵀ‖_F^{1/2})` (the minimal dual length) give `x ∈ cC_{h,Λ}`. -/
theorem mem_smul_cell_of_near {h c c' r : ℝ} (hh : 0 < h) (hc' : 0 < c') (hcc : c' ≤ c) {k' x : Fin d → ℝ}
    (hk' : k' ∈ P.cell h) (hr : 2 * r ≤ (c - c') * (2 * π / h / √(frob P.Bᵀ)))
    (hx : ‖(WithLp.toLp 2 (x - c' • k') : E)‖ ≤ r) : x ∈ c • P.cell h := by
  have hc : 0 < c := lt_of_lt_of_le hc' hcc
  have hmem : c⁻¹ • x ∈ P.cell h := by
    rw [P.mem_cell_iff_inner]
    intro q
    set l := P.dualE h q
    have h1 := P.cell_two_inner_ge hk' q
    have hlr : 2 * r * ‖l‖ ≤ (c - c') * ‖l‖ ^ 2 := by
      by_cases hq : q = 0
      · have : l = 0 := by simp only [l, hq]; exact P.dualE_zero h
        rw [this, norm_zero]; simp
      · have hμ := P.norm_dualE_sub_ge hh hq (k' := 0)
        rw [P.dualE_zero, sub_zero] at hμ
        have hl0 := norm_nonneg l
        calc 2 * r * ‖l‖ ≤ (c - c') * (2 * π / h / √(frob P.Bᵀ)) * ‖l‖ :=
              mul_le_mul_of_nonneg_right hr hl0
          _ ≤ (c - c') * ‖l‖ * ‖l‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hl0
              exact mul_le_mul_of_nonneg_left hμ (by linarith)
          _ = (c - c') * ‖l‖ ^ 2 := by ring
    have e : (WithLp.toLp 2 x : E) = c' • (WithLp.toLp 2 k' : E) + WithLp.toLp 2 (x - c' • k') := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]; congr 1; abel
    have hcs := real_inner_le_norm (WithLp.toLp 2 (x - c' • k') : E) l
    have hcs' : -(‖(WithLp.toLp 2 (x - c' • k') : E)‖ * ‖l‖) ≤ ⟪(WithLp.toLp 2 (x - c' • k') : E), l⟫ := by
      have := real_inner_le_norm (-(WithLp.toLp 2 (x - c' • k') : E)) l
      rw [inner_neg_left, norm_neg] at this; linarith
    have hxl : -(c * ‖l‖ ^ 2) ≤ 2 * ⟪(WithLp.toLp 2 x : E), l⟫ := by
      rw [e, inner_add_left, real_inner_smul_left]
      have h3 : ‖(WithLp.toLp 2 (x - c' • k') : E)‖ * ‖l‖ ≤ r * ‖l‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      nlinarith
    rw [WithLp.toLp_smul, real_inner_smul_left]
    have : -‖l‖ ^ 2 = c⁻¹ * (-(c * ‖l‖ ^ 2)) := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hxl (inv_nonneg.2 hc.le)
    linarith
  have e : x = c • (c⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [e]
  exact Set.smul_mem_smul_set hmem

/-- The lattice cell `Q_m = (2π/L)m + (2π/L)[−½,½)^d` as a subset of `Fin d → ℝ`. -/
def cellQ (L : ℝ) (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  (WithLp.toLp 2 : (Fin d → ℝ) → E) ⁻¹' latticeCell d (2 * π / L) m

omit P in
lemma measurableSet_cellQ (L : ℝ) (m : Fin d → ℤ) : MeasurableSet (cellQ (d := d) L m) :=
  (latticeCell_measurableSet _ m).preimage (PiLp.continuous_toLp 2 _).measurable

omit P in
lemma volume_cellQ {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) :
    volume (cellQ (d := d) L m) = ENNReal.ofReal ((2 * π / L) ^ d) := by
  rw [cellQ, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (latticeCell_measurableSet _ m).nullMeasurableSet, latticeCell_volume (by positivity)]

omit P in
lemma real_volume_cellQ {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) :
    volume.real (cellQ (d := d) L m) = (2 * π / L) ^ d := by
  rw [measureReal_def, volume_cellQ hL, ENNReal.toReal_ofReal (by positivity)]

omit P in
lemma volume_cellQ_lt_top {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) : volume (cellQ (d := d) L m) < ⊤ := by
  rw [volume_cellQ hL]; exact ENNReal.ofReal_lt_top

omit P in
lemma cellQ_disjoint {L : ℝ} (hL : 0 < L) (K : Set (Fin d → ℤ)) : K.PairwiseDisjoint (cellQ (d := d) L) := by
  intro m _ m' _ hmm'
  exact (latticeCell_disjoint (d := d) (a := 2 * π / L) (by positivity) hmm').preimage _

omit P in
/-- Points of `Q_m` are within the half-diagonal `ρ_c = (2π/L)√d/2` of `k_m`. -/
lemma cellQ_dist_le {L : ℝ} (hL : 0 < L) {m : Fin d → ℤ} {ω : Fin d → ℝ} (hω : ω ∈ cellQ L m) :
    ‖(WithLp.toLp 2 (ω - WithLp.ofLp (lat L m)) : E)‖ ≤ 2 * π / L * √d / 2 := by
  have := latticeCell_subset_closedBall (d := d) (a := 2 * π / L) (by positivity) m hω
  rw [mem_closedBall, dist_eq_norm] at this
  rw [WithLp.toLp_sub, WithLp.toLp_ofLp, lat_eq_lcPt]; exact this

/-- **The lattice cells cover the shrunken cell off a ball**: if `K` contains every `m` with `k_m ∈ cC_{h,Λ}` and
`|k_m| ≥ ρ₀`, then every `ω ∈ c'C_{h,Λ}` with `|ω| ≥ ρ₀ + ρ_c` lies in `Q_m` for some `m ∈ K`
(`0 < c' ≤ c`, `2ρ_c ≤ (c−c')·2π/(h‖Bᵀ‖_F^{1/2})`). -/
theorem exists_mem_cellQ {h c c' L ρ₀ : ℝ} (hh : 0 < h) (hc' : 0 < c') (hcc : c' ≤ c) (hL : 0 < L)
    (hr : 2 * (2 * π / L * √d / 2) ≤ (c - c') * (2 * π / h / √(frob P.Bᵀ))) (K : Finset (Fin d → ℤ))
    (hK : ∀ m, WithLp.ofLp (lat L m) ∈ c • P.cell h → ρ₀ ≤ ‖lat L m‖ → m ∈ K) {ω : Fin d → ℝ}
    (hω : ω ∈ c' • P.cell h) (hωρ : ρ₀ + 2 * π / L * √d / 2 ≤ ‖(WithLp.toLp 2 ω : E)‖) :
    ∃ m ∈ K, ω ∈ cellQ L m := by
  obtain ⟨k', hk', rfl⟩ := hω
  obtain ⟨m, hm⟩ := latticeCell_cover (d := d) (a := 2 * π / L) (by positivity) (WithLp.toLp 2 (c' • k'))
  have hmQ : c' • k' ∈ cellQ L m := hm
  have hd := cellQ_dist_le hL hmQ
  refine ⟨m, hK m ?_ ?_, hmQ⟩
  · refine P.mem_smul_cell_of_near hh hc' hcc hk' hr ?_
    rw [← norm_neg, ← WithLp.toLp_neg, neg_sub]; exact hd
  · have e : lat L m = WithLp.toLp 2 (c' • k') - WithLp.toLp 2 (c' • k' - WithLp.ofLp (lat L m)) := by
      rw [← WithLp.toLp_sub]; simp
    have := norm_sub_norm_le (WithLp.toLp 2 (c' • k') : E) (WithLp.toLp 2 (c' • k' - WithLp.ofLp (lat L m)))
    rw [← e] at this
    linarith

/-- **The cells of the block frequencies lie in the Voronoi cell**: `k_m ∈ cC_{h,Λ}`, `0 ≤ c < 1` and
`ρ_c ≤ (1−c)π/(h‖Bᵀ‖_F^{1/2})` give `Q_m ⊆ C_{h,Λ}`. -/
theorem cellQ_subset_cell {h c L : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c) (hc1 : c < 1) (hL : 0 < L)
    (hr : 2 * π / L * √d / 2 ≤ (1 - c) * (π / (h * √(frob P.Bᵀ)))) {m : Fin d → ℤ}
    (hm : WithLp.ofLp (lat L m) ∈ c • P.cell h) : cellQ L m ⊆ P.cell h := by
  obtain ⟨k', hk', hk⟩ := hm
  intro ω hω
  refine P.mem_cell_of_smul_add hh hc0 hc1 hk' ?_
  have hk2 : c • k' = WithLp.ofLp (lat L m) := hk
  rw [hk2]
  exact (cellQ_dist_le hL hω).trans hr

/-- **Finitely many block frequencies**: `{m : k_m ∈ C_{h,Λ}}` is finite. -/
theorem finite_blocks {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (S : Set (Fin d → ℝ)) (hS : S ⊆ P.cell h) :
    {m : Fin d → ℤ | WithLp.ofLp (lat L m) ∈ S}.Finite := by
  obtain ⟨R, hR, hcell⟩ := P.exists_cell_radius
  set M : ℤ := ⌈R / h / (2 * π / L)⌉
  refine (Set.finite_Icc (-fun _ => M) (fun _ => M)).subset fun m hm => ?_
  have hm' := hcell h hh _ (hS hm)
  have ha : 0 < 2 * π / L := by positivity
  have hb : ∀ i, |(m i : ℝ)| ≤ R / h / (2 * π / L) := by
    intro i
    have h1 : |(WithLp.ofLp (lat L m)) i| ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]
      exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (lat L m) i)
    have h2 : (WithLp.ofLp (lat L m)) i = 2 * π / L * m i := rfl
    rw [h2, abs_mul, abs_of_pos ha] at h1
    rw [le_div_iff₀ ha, mul_comm]
    exact h1.trans hm'
  constructor
  · intro i
    have := (abs_le.1 (hb i)).1
    have h3 : (R / h / (2 * π / L)) ≤ (M : ℝ) := Int.le_ceil _
    show -M ≤ m i
    exact_mod_cast (show (-(M : ℝ)) ≤ m i by linarith)
  · intro i
    have := (abs_le.1 (hb i)).2
    have h3 : (R / h / (2 * π / L)) ≤ (M : ℝ) := Int.le_ceil _
    show m i ≤ M
    exact_mod_cast (show (m i : ℝ) ≤ M by linarith)

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic

open MeasureTheory Set

/-- **Integral over the covered part**: `A ⊆ U ⊆ C`, `C∖A ⊆ S₁ ∪ S₂ ⊆ C`, `F ≥ 0` and integrable on `C`, all sets
measurable ⇒ `∫_C F − ∫_{S₁}F − ∫_{S₂}F ≤ ∫_U F`. -/
theorem integral_ge_sub_excluded {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : α → ℝ}
    {A U C S₁ S₂ : Set α} (hA : MeasurableSet A) (hU : MeasurableSet U) (hC : MeasurableSet C)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hAU : A ⊆ U) (hUC : U ⊆ C) (hS₁C : S₁ ⊆ C) (hS₂C : S₂ ⊆ C)
    (hcov : C \ A ⊆ S₁ ∪ S₂) (hF : ∀ x ∈ C, 0 ≤ F x) (hFi : IntegrableOn F C μ) :
    (∫ x in C, F x ∂μ) - (∫ x in S₁, F x ∂μ) - (∫ x in S₂, F x ∂μ) ≤ ∫ x in U, F x ∂μ := by
  have hAC : A ⊆ C := hAU.trans hUC
  have hsplit : ∫ x in C, F x ∂μ = (∫ x in A, F x ∂μ) + ∫ x in C \ A, F x ∂μ := by
    conv_lhs => rw [← Set.union_sdiff_cancel hAC]
    exact setIntegral_union disjoint_sdiff_right (hC.diff hA) (hFi.mono_set hAC) (hFi.mono_set sdiff_subset)
  have hnn : ∀ T ⊆ C, MeasurableSet T → 0 ≤ᵐ[μ.restrict T] F := fun T hT hTm =>
    ae_restrict_of_forall_mem hTm fun x hx => hF x (hT hx)
  have h1 : ∫ x in A, F x ∂μ ≤ ∫ x in U, F x ∂μ :=
    setIntegral_mono_set (hFi.mono_set hUC) (hnn U hUC hU) (ae_of_all _ fun x hx => hAU hx)
  have h12 : S₁ ∪ S₂ ⊆ C := union_subset hS₁C hS₂C
  have h2 : ∫ x in C \ A, F x ∂μ ≤ ∫ x in S₁ ∪ S₂, F x ∂μ :=
    setIntegral_mono_set (hFi.mono_set h12) (hnn _ h12 (hS₁.union hS₂)) (ae_of_all _ fun x hx => hcov hx)
  have h3 : ∫ x in S₁ ∪ S₂, F x ∂μ ≤ (∫ x in S₁, F x ∂μ) + ∫ x in S₂, F x ∂μ := by
    have e : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := (union_sdiff_self).symm
    rw [e, setIntegral_union disjoint_sdiff_right (hS₂.diff hS₁) (hFi.mono_set hS₁C)
      (hFi.mono_set (sdiff_subset.trans hS₂C))]
    have : ∫ x in S₂ \ S₁, F x ∂μ ≤ ∫ x in S₂, F x ∂μ :=
      setIntegral_mono_set (hFi.mono_set hS₂C) (hnn _ hS₂C hS₂) (ae_of_all _ fun x hx => (sdiff_subset (s := S₂) (t := S₁)) hx)
    linarith
  linarith

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean GaussianLean.Taper MLEJets.Periodic Pointwise

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The excluded small ball** (l.482, `∫_{B(0,ρ)}m̄_u²` part): `∫_{C∩B(0,ρ)}trI_h(f₀,g_v,g_v) ≤
p·qC_ℓ²Σ_av_a²·|B(0,ρ)|` (`m_a ≤ 1`); with `v = Δ_hu`, `Δ_h → 0`, this is `o_ρ(1)|u|²`. -/
theorem excluded_ball (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) (v : Fin q → ℝ) (ρ : ℝ) :
    ∫ ω in Pat.cell h ∩ {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ}, Pat.trI h P.f0R (P.gv v) (P.gv v) ω ≤
      p * (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) * (volume (Metric.ball (0 : E) ρ)).toReal := by
  set S := Pat.cell h ∩ {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ}
  have hB : MeasurableSet {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} :=
    measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const
  have hSm : MeasurableSet S := (Pat.cell_measurable h).inter hB
  have hSc : S ⊆ Pat.cell h := inter_subset_left
  have h1 := P.excluded_freq Pat hD hh v hSc hSm
  have hpre : {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} =
      (WithLp.toLp 2 : (Fin d → ℝ) → E) ⁻¹' Metric.ball (0 : E) ρ := by
    ext ω; simp
  have hvolB : volume {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} = volume (Metric.ball (0 : E) ρ) := by
    rw [hpre, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage measurableSet_ball.nullMeasurableSet]
  have hSf : volume S < ⊤ :=
    (measure_mono hSc).trans_lt (Pat.volume_cell_lt_top hh)
  set Kc := q * P.Cℓ ^ 2 * ∑ a, v a ^ 2
  have hK0 : 0 ≤ Kc := by positivity
  have h2 : ∫ ω in S, (P.Cℓ * P.mbar v ω) ^ 2 ≤ ∫ _ω in S, Kc := by
    refine setIntegral_mono_on ?_ (integrableOn_const hSf.ne) hSm fun ω _ => ?_
    · exact ((continuous_const.mul (P.continuous_mbar v)).pow 2).continuousOn.integrableOn_compact
        (Pat.isCompact_cell hh) |>.mono_set hSc
    · refine (P.mbar_sq_le v ω).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      have hw0 := wN_nonneg (P.γ a) ‖(WithLp.toLp 2 ω : E)‖
      have hw1 := wN_le_one (P.γ_nonneg a) ‖(WithLp.toLp 2 ω : E)‖
      have : wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (v a)]
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 : volume.real S ≤ (volume (Metric.ball (0 : E) ρ)).toReal := by
    rw [measureReal_def, ← hvolB]
    exact ENNReal.toReal_mono (by rw [hvolB]; exact measure_ball_lt_top.ne) (measure_mono inter_subset_right)
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc ∫ ω in S, Pat.trI h P.f0R (P.gv v) (P.gv v) ω ≤ p * ∫ ω in S, (P.Cℓ * P.mbar v ω) ^ 2 := h1
    _ ≤ p * (volume.real S * Kc) := mul_le_mul_of_nonneg_left h2 hp
    _ ≤ p * ((volume (Metric.ball (0 : E) ρ)).toReal * Kc) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hK0) hp
    _ = _ := by ring

/-- **The lattice-cell integral against the full cell integral** (`supp/part1.tex` l.474-486): with `C` the constant of
`excluded_shell`, for `1/2 ≤ c' ≤ c < 1`, `ρ_c = (2π/L)√d/2` with `2ρ_c ≤ (c−c')·2π/(h‖Bᵀ‖_F^{1/2})` and
`ρ_c ≤ (1−c)π/(h‖Bᵀ‖_F^{1/2})` (small `h`), and `K` the block indices with `k_m ∈ cC_{h,Λ}` (containing all those
with `|k_m| ≥ ρ₀`):
`∫_C trI − C(1−c')Σ_av_a²∫_C m_a² − pqC_ℓ²Σ_av_a²|B(0,ρ₀+ρ_c)| ≤ ∫_{⋃_{m∈K}Q_m}trI`. -/
theorem integral_cells_ge_fam (Pat : PerPattern d p) (hD : Pat.Distinct) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h c c' L ρ₀ : ℝ}, 0 < h → 1 / 2 ≤ c' → c' ≤ c → c < 1 → 0 < L →
      2 * (2 * π / L * √d / 2) ≤ (c - c') * (2 * π / h / √(frob Pat.Bᵀ)) →
      2 * π / L * √d / 2 ≤ (1 - c) * (π / (h * √(frob Pat.Bᵀ))) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ c • Pat.cell h) →
      (∀ m, WithLp.ofLp (lat L m) ∈ c • Pat.cell h → ρ₀ ≤ ‖lat L m‖ → m ∈ K) → ∀ v : Fin q → ℝ,
      (∫ ω in Pat.cell h, Pat.trI h P.f0R (P.gv v) (P.gv v) ω) -
          C * (1 - c') * (∑ a, v a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) -
          p * (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) *
            (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal ≤
        ∫ ω in ⋃ m ∈ K, PerPattern.cellQ L m, Pat.trI h P.f0R (P.gv v) (P.gv v) ω := by
  obtain ⟨C, hC0, hsh⟩ := P.excluded_shell Pat hD
  refine ⟨C, hC0, fun {h c c' L ρ₀} hh hc' hcc hc1 hL hr1 hr2 K hKc hK v => ?_⟩
  set ρ' := ρ₀ + 2 * π / L * √d / 2
  set S₂ := Pat.cell h ∩ {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ'}
  set A := (c' • Pat.cell h) ∩ {ω : Fin d → ℝ | ρ' ≤ ‖(WithLp.toLp 2 ω : E)‖}
  set U := ⋃ m ∈ K, PerPattern.cellQ (d := d) L m
  have hc'0 : 0 < c' := by linarith
  have hAm : MeasurableSet A := (Pat.measurableSet_smul_cell hh c').inter
    (measurableSet_le measurable_const (Continuous.measurable (by fun_prop)))
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion K fun m _ => PerPattern.measurableSet_cellQ L m
  have hCm := Pat.cell_measurable h
  have hS₁m := Pat.measurableSet_shell hh (1 - c')
  have hS₂m : MeasurableSet S₂ := hCm.inter (measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const)
  have hAU : A ⊆ U := by
    rintro ω ⟨hω, hωρ⟩
    obtain ⟨m, hm, hωm⟩ := Pat.exists_mem_cellQ hh hc'0 hcc hL hr1 K hK hω hωρ
    exact mem_biUnion hm hωm
  have hUC : U ⊆ Pat.cell h := iUnion₂_subset fun m hm => Pat.cellQ_subset_cell hh (by linarith) hc1 hL hr2 (hKc m hm)
  have hcov : Pat.cell h \ A ⊆ Pat.shell h (1 - c') ∪ S₂ := by
    rintro ω ⟨hω, hωA⟩
    by_cases h1 : ω ∈ c' • Pat.cell h
    · right
      refine ⟨hω, ?_⟩
      by_contra h2
      simp only [mem_ofPred_eq, not_lt] at h2
      exact hωA ⟨h1, h2⟩
    · left
      refine ⟨hω, ?_⟩
      rwa [sub_sub_cancel]
  have hsf : ∀ ω, Summable fun k => P.f0R (Pat.als h ω k) := fun ω => Pat.summable_als hh P.s_gt P.f0R_le ω
  have hsg : ∀ ω, Summable fun k => P.gv v (Pat.als h ω k) := fun ω => Pat.summable_als hh P.s_gt (P.gv_le v) ω
  have hF : ∀ ω ∈ Pat.cell h, 0 ≤ Pat.trI h P.f0R (P.gv v) (P.gv v) ω := fun ω _ =>
    Pat.trace_G_sq_nonneg (Pat.G_posDef hD hh.ne' (hsf ω) fun _ => P.f0R_pos _)
  have hcpt : IsCompact (Pat.cell h) := Pat.isCompact_cell hh
  have hFi : IntegrableOn (Pat.trI h P.f0R (P.gv v) (P.gv v)) (Pat.cell h) :=
    Pat.integrableOn_trI hD hh.ne' P.measurable_f0R (P.measurable_gv v) (P.measurable_gv v)
      (fun _ => P.f0R_pos _) (fun ω _ => hsf ω) (fun ω _ => hsg ω) (fun ω _ => hsg ω)
      (fun ω hω k => P.gv_abs_le_cell Pat hω v k) (fun ω hω k => P.gv_abs_le_cell Pat hω v k)
      (((continuous_const.mul (P.continuous_mbar v)).pow 2).add
        ((continuous_const.mul (P.continuous_mbar v)).pow 2) |>.continuousOn.integrableOn_compact hcpt)
  have H := integral_ge_sub_excluded volume hAm hUm hCm hS₁m hS₂m hAU hUC (Pat.shell_subset h (1 - c'))
    inter_subset_left hcov hF hFi
  have hshell := hsh h (1 - c') hh (by linarith) (by linarith) v
  have hball : ∫ ω in S₂, Pat.trI h P.f0R (P.gv v) (P.gv v) ω ≤
      p * (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) * (volume (Metric.ball (0 : E) ρ')).toReal := P.excluded_ball Pat hD hh v ρ'
  linarith

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Set Matrix GaussianLean GaussianLean.Taper Pointwise
open scoped Real

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The blocks of the shrunken cell are admissible** (`KIn_of_smul_cell` at `k_m ∈ cC_{h,Λ}`). -/
theorem KIn_lat {h c L : ℝ} (hh : 0 < h) (hc0 : 0 < c) (hc1 : c < 1) {m : Fin d → ℤ}
    (hm : WithLp.ofLp (lat L m) ∈ c • P.cell h) :
    P.KIn h ((1 - c) * π / (h * √(frob P.Bᵀ))) (WithLp.ofLp (lat L m)) := by
  obtain ⟨k', hk', hk⟩ := hm
  have hk2 : c • k' = WithLp.ofLp (lat L m) := hk
  rw [← hk2]
  exact P.KIn_of_smul_cell hh hc0.le hc1 hk'

/-- **The aliases of a block frequency are at least as long** (`norm_als_ge`): `k_m ∈ cC_{h,Λ}`, `c ≤ 1`,
`ρ ≤ |k_m|` ⇒ `ρ ≤ |k_m + 2πq/h|` for every `q ∈ Λ^*` (the hypothesis `hKρ` of the taper bound). -/
theorem le_norm_lat_add_dual {h c L ρ : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {m : Fin d → ℤ}
    (hm : WithLp.ofLp (lat L m) ∈ c • P.cell h) (hρ : ρ ≤ ‖lat L m‖) (q : Fin d → ℤ) :
    ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖ := by
  obtain ⟨k', hk', hk⟩ := hm
  have hk2 : c • k' = WithLp.ofLp (lat L m) := hk
  have hkc : WithLp.ofLp (lat L m) ∈ P.cell h := by rw [← hk2]; exact P.smul_mem_cell hh hc0 hc1 hk'
  have := P.norm_als_ge hkc q
  rw [P.toLp_als, WithLp.toLp_ofLp] at this
  exact hρ.trans this

end MLEJets.Periodic.PerPattern

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean GaussianLean.Taper MLEJets.Periodic Pointwise

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The slow-variation hypotheses on the lattice cells** (`hGs`, `hMs` of `taperCols_info_ge_integral_diag`): under
`hslow` (`ass:f`(ii)) and the score oscillation `hsosc` (`ass:B`(B2), `hsosc_of_fderiv_le`), for `L > 0`, `η', ε' > 0`
there is `ρ₁` such that for `h > 0` and every block `k_m ∈ C_{h,Λ}` with `|k_m| ≥ ρ₁`, on its cell `Q_m`:
`G'_h[f₀](k_m) ≤ (1+η')G'_h[f₀](ω)` and `|Re y^*(G'_h[g_v](ω) − G'_h[g_v](k_m))y| ≤ ε'Re y^*G'_h[f₀](k_m)y`. -/
theorem cell_slow_hyps (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsosc : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε) (v : Fin q → ℝ) {L : ℝ} (hL : 0 < L) {η' ε' : ℝ} (hη' : 0 < η')
    (hε' : 0 < ε') :
    ∃ ρ₁ : ℝ, ∀ h, 0 < h → ∀ m : Fin d → ℤ, WithLp.ofLp (lat L m) ∈ Pat.cell h → ρ₁ ≤ ‖lat L m‖ →
      (∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
        (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
          (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re) ∧
      (∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (Pat.Gp h (P.gv v) ω *ᵥ y)).re -
            (star y ⬝ᵥ (Pat.Gp h (P.gv v) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' * (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re) := by
  set R := 2 * π / L * √d / 2
  obtain ⟨ρG, hρG⟩ := P.quad_Gp_slow_fam Pat hslow R η' hη'
  obtain ⟨ρM, hρM⟩ := P.quad_Gp_gv_osc_fam Pat hslow hsosc v R ε' hε'
  refine ⟨|ρG| + |ρM| + R, fun h hh m hm hρ => ⟨fun ω hω y => ?_, fun ω hω y => ?_⟩⟩
  · have hn : ρG + R ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]; linarith [le_abs_self ρG, abs_nonneg ρM]
    exact (hρG h hh _ ω hm hn (PerPattern.cellQ_dist_le hL hω) y).2
  · have hn : ρM + R ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]; linarith [le_abs_self ρM, abs_nonneg ρG]
    exact hρM h hh _ ω hm hn (PerPattern.cellQ_dist_le hL hω) y

end MLEJets.Bridge.P1ScoreFamily
