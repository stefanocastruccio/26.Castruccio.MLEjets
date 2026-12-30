import MLEJets.Bridge.DensityEqui_56f

/-!
# `prop:density`(d), jittered grids satisfy `ass:nlequi`

Paper: `supp/part2.tex`, `prop:density`(d): "jittered grids (one location in each cell `h(j+[0,1)^d) ⊂ D`, `j ∈ ℤ^d`, anywhere
in the cell, and no others), with `r_n = h log(1/h)`", `ρ ≡ 1/|D|`.

* `IsJittered_56f D h t`; `jitter_card_56f`: the number of locations is the number of cells contained in `D`.
* **`jitter_nlequi_56f`**: `AssNlequi_56f` for `D` bounded with `|D| > 0`, `|∂D| = 0`, along any `h_n → 0+`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set Metric Module GaussianLean
open scoped ENNReal

namespace MLEJets.DensityR56f

open MLEJets.DensCounterR56f MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **A jittered grid**: one location in each cell `h(j+[0,1)^d) ⊂ D`, anywhere in the cell, and no others. -/
def IsJittered_56f (D : Set E) (h : ℝ) {N : ℕ} (t : Fin N → E) : Prop :=
  (∀ i, ∃ j ∈ stratCells_53i D h, t i ∈ cube h j) ∧ ∀ j ∈ stratCells_53i D h, ∃! i, t i ∈ cube h j

lemma cube_unique_56f {h : ℝ} (hh : 0 < h) {j j' : Fin d → ℤ} {y : E} (h1 : y ∈ cube h j) (h2 : y ∈ cube h j') : j = j' := by
  by_contra hne
  exact Set.disjoint_left.1 (cube_disjoint_53i hh hne) h1 h2

/-- `n` is the number of cells contained in `D`. -/
lemma jitter_card_56f {D : Set E} {h : ℝ} (hh : 0 < h) {N : ℕ} {t : Fin N → E} (ht : IsJittered_56f D h t) :
    (stratCells_53i D h).ncard = N := by
  choose f hf1 hf2 using ht.1
  have himg : f '' univ = stratCells_53i D h := by
    ext j
    constructor
    · rintro ⟨i, -, rfl⟩; exact hf1 i
    · intro hj
      obtain ⟨i, hi, -⟩ := ht.2 j hj
      exact ⟨i, mem_univ _, cube_unique_56f hh (hf2 i) hi⟩
  have hinj : Function.Injective f := fun i i' hii => by
    obtain ⟨i₀, -, hu⟩ := ht.2 (f i) (hf1 i)
    rw [hu i (hf2 i), hu i' (hii ▸ hf2 i')]
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The count in a cell contained in `D` is `1`. -/
lemma jitter_cell_one_56f {D : Set E} {h : ℝ} (hh : 0 < h) {N : ℕ} {t : Fin N → E} (ht : IsJittered_56f D h t) {y : E}
    (hy : (fun i => ⌊y i / h⌋) ∈ stratCells_53i D h) : cellCnt_56f t h y = 1 := by
  classical
  obtain ⟨i, hi, hu⟩ := ht.2 _ hy
  unfold cellCnt_56f
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext i'
  rw [Finset.mem_filter, Finset.mem_singleton]
  have hiff : cellPt_56f h (t i') = cellPt_56f h y ↔ t i' ∈ cube h fun i => ⌊y i / h⌋ := cellPt_eq_iff_56f hh _ _
  constructor
  · rintro ⟨-, h1⟩; exact hu i' (hiff.1 h1)
  · rintro rfl; exact ⟨Finset.mem_univ _, hiff.2 hi⟩

/-- Every cell has at most one location. -/
lemma jitter_cell_le_56f {D : Set E} {h : ℝ} (hh : 0 < h) {N : ℕ} {t : Fin N → E} (ht : IsJittered_56f D h t) (y : E) :
    cellCnt_56f t h y ≤ 1 := by
  classical
  by_cases hy : (fun i => ⌊y i / h⌋) ∈ stratCells_53i D h
  · exact (jitter_cell_one_56f hh ht hy).le
  · unfold cellCnt_56f
    refine le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hy ?_)) zero_le_one
    obtain ⟨j, hj, hij⟩ := ht.1 i
    have h1 := (cellPt_eq_iff_56f hh (t i) fun i => ⌊y i / h⌋).1 hi
    rw [← cube_unique_56f hh hij h1]; exact hj

section Radii

/-- `r = h log(1/h)`. -/
def jr_56f (h : ℝ) : ℝ := h * Real.log (1 / h)

lemma log_inv_tendsto_56f {h : ℕ → ℝ} (hh : ∀ᶠ n in atTop, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
  have h1 : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, hh⟩
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)

/-- `h^a log(1/h) → 0` for `a > 0`. -/
lemma pow_log_tendsto_56f {h : ℕ → ℝ} (hh : ∀ᶠ n in atTop, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => h n ^ a * Real.log (1 / h n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h2 : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, hh⟩
  refine (h1.comp (tendsto_inv_nhdsGT_zero.comp h2)).congr' (hh.mono fun n hn => ?_)
  simp only [Function.comp_apply]
  rw [Real.inv_rpow hn.le, one_div, div_inv_eq_mul, mul_comm]

end Radii

/-- **`prop:density`(d), jittered grids**: `D` bounded, `|D| > 0`, `|∂D| = 0`, `d ≥ 1`, cell sides `h_n → 0+`, designs `x n` with one
location in each cell `h_n(j+[0,1)^d) ⊂ D` and no others: `ass:nlequi` holds with `ρ ≡ 1/|D|` and `r_n = h_n log(1/h_n)`, for every
degree `m` admissible in `ass:nlregular`. -/
theorem jitter_nlequi_56f (hd : 1 ≤ d) {s : ℝ} {m : ℕ} (hm1 : max d 1 ≤ m) (hm2 : s < 2 * (m : ℝ) + 2 + d)
    (hm3 : 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / s) {D : Set E} (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0) {h : ℕ → ℝ} (hh : ∀ᶠ n in atTop, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) (hxD : ∀ n j, x n j ∈ D)
    (hx : ∀ᶠ n in atTop, IsJittered_56f D (h n) (x n)) :
    Tendsto Kn atTop atTop ∧ AssNlequi_56f s D (fun _ => 1 / (volume D).toReal) m (fun n => jr_56f (h n)) x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set V := (volume D).toReal with hV
  have hclD : volume (closure D) = volume D := measure_congr (closure_ae_eq_of_null_frontier hfr)
  have hw : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, hh⟩
  -- `K_n h^d → |D|`
  have hcard : Tendsto (fun n => (Kn n : ℝ) * h n ^ d) atTop (𝓝 V) := by
    have h1 := (tendsto_card_mul_53i hD hfr).comp hw
    rw [hclD] at h1
    refine h1.congr' ((hh.and hx).mono fun n hn => ?_)
    simp only [Function.comp_apply]
    rw [jitter_card_56f hn.1 hn.2]
  have hlog := log_inv_tendsto_56f hh hh0
  have hhd : Tendsto (fun n => h n ^ d) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hh.mono fun n hn => by exact pow_pos hn d⟩
    have := hh0.pow d
    rwa [zero_pow (by omega)] at this
  have hKR : Tendsto (fun n => (Kn n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n => (h n ^ d)⁻¹ * ((Kn n : ℝ) * h n ^ d)) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hhd).atTop_mul_pos hvol hcard
    refine h1.congr' (hh.mono fun n hn => ?_)
    have := (pow_pos hn d).ne'
    field_simp
  have hKn : Tendsto Kn atTop atTop := tendsto_natCast_atTop_iff.1 hKR
  have hrpos : ∀ᶠ n in atTop, 0 < jr_56f (h n) := by
    filter_upwards [hh, hlog.eventually_gt_atTop 0] with n h1 h2
    exact mul_pos h1 h2
  have hr0 : Tendsto (fun n => jr_56f (h n)) atTop (𝓝 0) := by
    have := pow_log_tendsto_56f hh hh0 one_pos
    exact this.congr fun n => by rw [Real.rpow_one]; rfl
  have hne : (closure D).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hemp' : D = ∅ := Set.subset_eq_empty subset_closure hemp
    rw [hV, hemp'] at hvol; simp at hvol
  have hsup : sSup ((fun _ : E => 1 / V) '' closure D) = 1 / V := by rw [hne.image_const, csSup_singleton]
  -- the cell counts
  have hcell : CellEqui_56f D (fun _ => 1 / V) (1 / V) (fun n => jr_56f (h n)) x := by
    intro ε hε
    have hKV : ∀ᶠ n in atTop, |1 - (Kn n : ℝ) * (1 / V) * h n ^ d| ≤ ε * ((Kn n : ℝ) * h n ^ d) := by
      have h1 : Tendsto (fun n => |1 - (Kn n : ℝ) * (1 / V) * h n ^ d| - ε * ((Kn n : ℝ) * h n ^ d)) atTop (𝓝 (0 - ε * V)) := by
        have h2 : Tendsto (fun n => |1 - 1 / V * ((Kn n : ℝ) * h n ^ d)|) atTop (𝓝 0) := by
          have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcard.const_mul (1 / V))).abs
          rwa [one_div, inv_mul_cancel₀ hvol.ne', sub_self, abs_zero, ← one_div] at this
        refine (h2.sub (hcard.const_mul ε)).congr fun n => ?_
        rw [show (Kn n : ℝ) * (1 / V) * h n ^ d = 1 / V * ((Kn n : ℝ) * h n ^ d) by ring]
      filter_upwards [h1.eventually_lt_const (by rw [zero_sub]; exact neg_neg_of_pos (mul_pos hε hvol))] with n hn
      linarith
    refine ⟨h, ?_, fun K hK hKD => ?_⟩
    · filter_upwards [hh, hx, hlog.eventually_ge_atTop (1 / ε), hKV] with n h1 h2 h3 h4
      refine ⟨h1, ?_, fun y => ?_⟩
      · unfold jr_56f
        rw [div_le_iff₀ hε] at h3
        nlinarith
      · have h5 : (cellCnt_56f (x n) (h n) y : ℝ) ≤ 1 := by exact_mod_cast jitter_cell_le_56f h1 h2 y
        have h6 := (abs_le.1 h4).2
        calc _ ≤ (1 : ℝ) := h5
          _ ≤ _ := by linarith
    · obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
      have hsmall : ∀ᶠ n in atTop, jr_56f (h n) + Real.sqrt d * h n ≤ δ := by
        have := hr0.add (hh0.const_mul (Real.sqrt d))
        rw [mul_zero, add_zero] at this
        exact this.eventually_le_const hδ
      filter_upwards [hh, hx, hKV, hsmall] with n h1 h2 h3 h4 z hz y hyz
      have hin : (fun i => ⌊y i / h n⌋) ∈ stratCells_53i D (h n) := fun w hw => by
        refine interior_subset (hδK (mem_cthickening_of_dist_le w z _ _ hz ?_))
        have h5 := dist_le_of_mem_cube h1 hw (mem_cube_floor h1 y)
        calc dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
          _ ≤ δ := by linarith
      rw [jitter_cell_one_56f h1 h2 hin, Nat.cast_one]
      exact h3
  have hcon : ∀ y ∈ closure D, 1 / V ≤ (fun _ : E => 1 / V) y := fun y _ => le_rfl
  refine ⟨hKn, ?_⟩
  exact
    { mem := hxD
      deg1 := hm1
      deg2 := hm2
      deg3 := hm3
      rho_cont := continuousOn_const
      rho_pos := ⟨1 / V, by positivity, hcon⟩
      rho_int := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, ← hV, mul_one_div, div_self hvol.ne']
      r_pos := hrpos
      r_lim := hr0
      r_many := by
        have h1 := (tendsto_pow_atTop (α := ℝ) (n := d) (by omega)).comp hlog
        refine (hcard.pos_mul_atTop hvol h1).congr fun n => ?_
        simp only [Function.comp_apply, jr_56f]; rw [mul_pow]; ring
      r_rate := by
        intro δ hδ
        have hK2 : ∀ᶠ n in atTop, (Kn n : ℝ) * h n ^ d ≤ 2 * V := hcard.eventually_le_const (by linarith)
        rcases le_or_gt (1 / (d : ℝ)) δ with hδd | hδd
        · filter_upwards [hr0.eventually_le_const one_pos, hKn.eventually_ge_atTop 1] with n h1 h2
          exact h1.trans (Real.one_le_rpow (by exact_mod_cast h2) (by linarith))
        · have hc : 0 < (2 * V) ^ (-(1 / (d : ℝ)) + δ) := by positivity
          filter_upwards [hK2, hh, hKn.eventually_ge_atTop 1,
            (pow_log_tendsto_56f hh hh0 (by positivity : 0 < d * δ)).eventually_le_const hc] with n h1 h2 h3 h4
          have hN : (0 : ℝ) < Kn n := by exact_mod_cast h3
          have hhd' : 0 < h n ^ d := pow_pos h2 d
          have h5 : (2 * V / h n ^ d) ^ (-(1 / (d : ℝ)) + δ) ≤ (Kn n : ℝ) ^ (-(1 / (d : ℝ)) + δ) :=
            Real.rpow_le_rpow_of_nonpos hN (by rwa [le_div_iff₀ hhd']) (by linarith)
          refine le_trans ?_ h5
          have h6 : (2 * V / h n ^ d) ^ (-(1 / (d : ℝ)) + δ) = (2 * V) ^ (-(1 / (d : ℝ)) + δ) * h n ^ (1 - d * δ) := by
            rw [Real.div_rpow (by positivity) hhd'.le, div_eq_mul_inv, ← Real.rpow_neg hhd'.le, ← Real.rpow_natCast,
              ← Real.rpow_mul h2.le]
            congr 2; field_simp; ring
          rw [h6]
          unfold jr_56f
          calc h n * Real.log (1 / h n) = h n ^ (d * δ) * Real.log (1 / h n) * h n ^ (1 - d * δ) := by
                nth_rw 1 [← Real.rpow_one (h n)]
                rw [show (1 : ℝ) = d * δ + (1 - d * δ) by ring, Real.rpow_add h2]
                rw [show d * δ + (1 - d * δ) = (1 : ℝ) by ring]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      E1a := fun K hK hKD ε hε => equi_E1a_56f hcell hKn hrpos (by positivity : 0 < 1 / V) hcon hK hKD hε
      E1b := fun K hK hKD ε hε => equi_E1b_56f hcell hKn hrpos (by positivity : 0 < 1 / V) hcon m hK hKD hε
      E2 := by rw [hsup]; exact equi_E2_56f hcell hrpos (by positivity) }

end MLEJets.DensityR56f
