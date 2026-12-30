import MLEJets.Bridge.GdCorMinimaxPaper_56b

/-!
# `gd-cor:rates`, the whole corollary

Paper: `supp/part1.tex` l.31-46. `T` ranges over all sets of `n` distinct points of `D` (`Fin n → ℝ^d` injective), `D`
bounded with nonempty interior and `|∂D| = 0`; `designInfo x f_θ s_v = vᵀI_T(θ)v = ½tr(Σ⁻¹∂_vΣΣ⁻¹∂_vΣ)`, which is the
Fisher information of the submodel `θ + tv` (`curve_56b`). Clause map of **`gd_cor_rates_paper_56b`**: `ass:tr-density` at
`θ`, `s_v² ≤ A|ω|^{-2γ}` for `|ω| ≥ ρ₀`, `ρ₀ ≥ 1`, `γ ≥ 0`:
* (0) `∫_{|ω|<ρ₀} s_v² < ∞`;
* (a) `γ > d/2`: `vᵀI_Tv ≤ C` for every `n` and every design;
* (b) `γ < d/2`: `vᵀI_Tv ≤ Cn^{1-2γ/d}`; and if `|ω|^{2γ}s_v² → A'`, `limsup_n sup_T vᵀI_Tv/n^{1-2γ/d} ≤` the constant;
* (c) `γ = d/2`: `limsup_n sup_T vᵀI_Tv/log n ≤ |D|A|S^{d-1}|/{2d(2π)^d}`.
**`gd_cor_rates_a_nolearn_56b`**, second half of (a): if `ass:tr-density` holds at every `θ'` in a neighbourhood `U` of `θ`
and `vᵀI_T(θ')v ≤ C` for `θ' ∈ U` and every design, then for every linear functional `⟨w,θ⟩` with `⟨w,v⟩ = 1`
(`v = w = e_j`: the coordinate `θ_j`) and every radius `r > 0` there is `c > 0` such that, for every `n`, every design and
every estimator `T`, the worst-case mean squared error over `{θ' ∈ U : |θ'-θ| ≤ r}` is at least `c`, and
`P_{θ'}(|T - ⟨w,θ'⟩| ≥ c) ≥ c` for some such `θ'`: no estimator is consistent uniformly on any neighbourhood.
`rates_a_nbhd_56b`: the uniform bound holds if the constants of `ass:tr-density`, `A`, `ρ₀` and the bound on
`∫_{|ω|<ρ₀}s_v²` do not depend on `θ' ∈ U`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Metric ProbabilityTheory GaussianLean MLEJets.Partials19c
open AsymptoticStats AsymptoticStats.GaussSub GaussianLean.Christoffel Module
open scoped ENNReal RealInnerProductSpace

variable {p d : ℕ} {f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ}

/-- `sup_T vᵀI_Tv/r` over all designs of `n` distinct points of `D`. -/
def supInfo_56b (D : Set (Freq d)) (g s : Freq d → ℝ) (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ x : Fin n → Freq d, ⨆ _ : Function.Injective x ∧ ∀ i, x i ∈ D, ENNReal.ofReal (designInfo x g s / r)

lemma limsup_supInfo_56b {D : Set (Freq d)} {g s : Freq d → ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (h : ∀ K, κ < K → ∃ N : ℕ, ∀ {n : ℕ} (x : Fin n → Freq d), N ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x g s ≤ K * r n) :
    limsup (fun n => supInfo_56b D g s (r n) n) atTop ≤ ENNReal.ofReal κ := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  by_cases hbt : b = ∞
  · rw [hbt]; exact le_top
  · have hbK : κ < b.toReal := by rwa [ENNReal.ofReal_lt_iff_lt_toReal hκ hbt] at hb
    obtain ⟨N, hN⟩ := h _ hbK
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hr, eventually_ge_atTop N] with n h1 h2
    refine iSup₂_le fun x hx => ?_
    rw [← ENNReal.ofReal_toReal hbt]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ h1).2 (hN x h2 hx.1 hx.2))

/-- **`gd-cor:rates`**, bounds on the information; clause map in the module docstring. -/
theorem gd_cor_rates_paper_56b (hd : 0 < d) {D : Set (Freq d)} (hDb : Bornology.IsBounded D)
    (hDi : (interior D).Nonempty) (hDf : volume (frontier D) = 0) {Cf Mf : ℝ} {δ : ℝ → ℝ → ℝ}
    (hδ : ∀ R > 0, Tendsto (δ R) atTop (𝓝 1)) {θ : EuclideanSpace ℝ (Fin p)} (H : TrDensityAt_56b f Cf Mf δ θ)
    (v : EuclideanSpace ℝ (Fin p)) {A γ ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) (hγ0 : 0 ≤ γ)
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → scoreDir_56b f v θ ω ^ 2 ≤ A * ‖ω‖ ^ (-(2 * γ))) :
    -- (0)
    (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (scoreDir_56b f v θ ω ^ 2) < ∞) ∧
    -- (a)
    ((d : ℝ) / 2 < γ → ∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x (f θ) (scoreDir_56b f v θ) ≤ C) ∧
    -- (b)
    (γ < (d : ℝ) / 2 →
      (∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → Freq d), 1 ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
        designInfo x (f θ) (scoreDir_56b f v θ) ≤ C * (n : ℝ) ^ (1 - 2 * γ / d)) ∧
      ∀ A' : ℝ, Tendsto (fun ω : Freq d => ‖ω‖ ^ (2 * γ) * scoreDir_56b f v θ ω ^ 2) (Bornology.cobounded (Freq d))
          (𝓝 A') →
        limsup (fun n : ℕ => supInfo_56b D (f θ) (scoreDir_56b f v θ) ((n : ℝ) ^ (1 - 2 * γ / d)) n) atTop ≤
          ENNReal.ofReal ((volume D).toReal * A' * (volume : Measure (Freq d)).toSphere.real univ /
            (2 * (2 * Real.pi) ^ d * (d - 2 * γ)) *
            ((2 * Real.pi) ^ d / ((volume D).toReal * volume.real (ball (0 : Freq d) 1))) ^ (1 - 2 * γ / d))) ∧
    -- (c)
    (γ = (d : ℝ) / 2 →
      limsup (fun n : ℕ => supInfo_56b D (f θ) (scoreDir_56b f v θ) (Real.log n) n) atTop ≤
        ENNReal.ofReal ((volume D).toReal * A * (volume : Measure (Freq d)).toSphere.real univ /
          (2 * d * (2 * Real.pi) ^ d))) := by
  have : Nontrivial (Freq d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfr : finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hcl, hvol⟩ := vol_closure_56b hDb hDi hDf
  have HR := H.ratesPaper hδ hDb hvol v
  have hA : 0 ≤ A := nonneg_of_tail_56b hs
  have hs' : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → scoreDir_56b f v θ ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ) := fun ω hω => by
    rw [show -2 * γ = -(2 * γ) by ring]; exact hs ω hω
  have hSph : (volume : Measure (Freq d)).toSphere.real univ = d * volume.real (ball (0 : Freq d) 1) := by
    rw [Measure.toSphere_real_apply_univ, hfr]
  refine ⟨lt_top_iff_ne_top.2 (HR.low_ball ρ₀), fun hγ => ?_, fun hγ => ⟨?_, fun A' hA' => ?_⟩, fun hγ => ?_⟩
  · exact gd_cor_rates_a_paper HR hA hρ₀ (by rw [hfr]; linarith) hs'
  · have h := gd_cor_rates_b_paper HR hA hρ₀ hγ0 (by rw [hfr]; linarith) hs'
    rw [hfr] at h
    exact h
  · have hp : 0 < 1 - 2 * γ / d := by rw [sub_pos, div_lt_one hd0]; linarith
    have hA0 : 0 ≤ A' := ge_of_tendsto hA' (Eventually.of_forall fun ω => by positivity)
    have hη : ∀ η > 0, ∃ ρ₁ : ℝ, ∀ ω : Freq d, ρ₁ ≤ ‖ω‖ → scoreDir_56b f v θ ω ^ 2 ≤ (A' + η) * ‖ω‖ ^ (-2 * γ) := by
      intro η hη
      have h1 := hA'.eventually (gt_mem_nhds (show A' < A' + η by linarith))
      rw [← comap_norm_atTop, eventually_comap] at h1
      obtain ⟨ρ₁, h2⟩ := eventually_atTop.1 h1
      refine ⟨max ρ₁ 1, fun ω hω => ?_⟩
      have h3 := h2 ‖ω‖ ((le_max_left _ _).trans hω) ω rfl
      have h4 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hω)
      rw [show -2 * γ = -(2 * γ) by ring, Real.rpow_neg h4.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h3.le
    have hden : 0 < (d : ℝ) - 2 * γ := by linarith
    refine limsup_supInfo_56b ?_ ?_ fun K hK => ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · positivity
    · have h := gd_cor_rates_b_sharp_paper HR hA0 hA hρ₀ hγ0 (by rw [hfr]; linarith) hs' hη K
        (by rw [hfr, hcl, ← hSph]; exact hK)
      rw [hfr] at h
      exact h
  · refine limsup_supInfo_56b ?_ (by positivity) fun K hK => ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact Real.log_pos (by exact_mod_cast hn)
    · exact gd_cor_rates_c_paper HR hA hρ₀ (fun ω hω => by
        have := hs' ω hω
        rwa [show -2 * γ = -(finrank ℝ (Freq d) : ℝ) by rw [hfr, hγ]; ring] at this) K
        (by rw [hfr, hcl, ← hSph]; exact hK)

/-- The uniform bound of `gd-cor:rates`(a) on a neighbourhood, from uniform constants. -/
theorem rates_a_nbhd_56b (hd : 0 < d) {D : Set (Freq d)} (hDb : Bornology.IsBounded D)
    (hDi : (interior D).Nonempty) (hDf : volume (frontier D) = 0) {Cf Mf : ℝ} {δ : ℝ → ℝ → ℝ}
    (hδ : ∀ R > 0, Tendsto (δ R) atTop (𝓝 1)) {U : Set (EuclideanSpace ℝ (Fin p))} (hUn : U.Nonempty)
    (H : ∀ θ ∈ U, TrDensityAt_56b f Cf Mf δ θ)
    (v : EuclideanSpace ℝ (Fin p)) {A γ ρ₀ Lb : ℝ} (hρ₀ : 1 ≤ ρ₀) (hγ : (d : ℝ) / 2 < γ)
    (hs : ∀ θ ∈ U, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → scoreDir_56b f v θ ω ^ 2 ≤ A * ‖ω‖ ^ (-(2 * γ)))
    (hLb : ∀ θ ∈ U, ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (scoreDir_56b f v θ ω ^ 2) ≤ ENNReal.ofReal Lb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ U, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x (f θ) (scoreDir_56b f v θ) ≤ C := by
  have : Nontrivial (Freq d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfr : finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  obtain ⟨hcl, hvol⟩ := vol_closure_56b hDb hDi hDf
  obtain ⟨θ1, hθ1⟩ := hUn
  have hCF := ((H θ1 hθ1).ratesPaper hδ hDb hvol v).hCF
  have hA : 0 ≤ A := nonneg_of_tail_56b (hs θ1 hθ1)
  obtain ⟨C, hC0, hC⟩ := gd_cor_rates_a_unif_56b (ι := U) (f := fun i => f i.1) (s := fun i => scoreDir_56b f v i.1)
    (fun i => (H i.1 i.2).ratesPaper hδ hDb hvol v) hDb hvol hCF (slowUnif_56b (fun i : U => H i.1 i.2) hδ) hA hρ₀
    (γ := γ) (by rw [hfr]; linarith) (fun i ω hω => by
      rw [show -2 * γ = -(2 * γ) by ring]; exact hs i.1 i.2 ω hω)
    (Lb := (ENNReal.ofReal Lb).toReal) (fun i => ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLb i.1 i.2))
  exact ⟨C, hC0, fun θ hθ n x hx hxD => hC ⟨θ, hθ⟩ x hx hxD⟩

/-- **`gd-cor:rates`(a), second half**: no design learns such a direction consistently, locally uniformly. -/
theorem gd_cor_rates_a_nolearn_56b {D : Set (Freq d)} {U : Set (EuclideanSpace ℝ (Fin p))}
    {θ0 : EuclideanSpace ℝ (Fin p)} (hU : U ∈ 𝓝 θ0)
    {Cf Mf : EuclideanSpace ℝ (Fin p) → ℝ} {δ : EuclideanSpace ℝ (Fin p) → ℝ → ℝ → ℝ}
    (H : ∀ θ ∈ U, TrDensityAt_56b f (Cf θ) (Mf θ) (δ θ) θ) (v w : EuclideanSpace ℝ (Fin p)) (hvw : ⟪w, v⟫ = 1) {C : ℝ}
    (hC : ∀ θ ∈ U, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x (f θ) (scoreDir_56b f v θ) ≤ C) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      ∀ T : EuclideanSpace ℝ (Fin n) → ℝ, Measurable T →
        ENNReal.ofReal c ≤ localRisk_56b f (fun θ => ⟪w, θ⟫) U θ0 r x T ∧
        ∃ θ ∈ U, ‖θ - θ0‖ ≤ r ∧ ENNReal.ofReal c ≤
          multivariateGaussian 0 (specCov volume x (f θ)) {y | c ≤ |T y - ⟪w, θ⟫|} := by
  obtain ⟨ρ, hρ, hin, hcurve⟩ := curve_56b hU H v
  have hv0 : 0 < ‖v‖ := by
    rw [norm_pos_iff]; rintro rfl; simp at hvw
  set t0 := min ρ (r / ‖v‖)
  have ht0 : 0 < t0 := lt_min hρ (by positivity)
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set c1 := 1 / (2 * (C' + Real.pi ^ 2 / t0 ^ 2)) with hc1
  have hB0 : 0 < C' + Real.pi ^ 2 / t0 ^ 2 := by positivity
  have hc1p : 0 < c1 := by positivity
  have hc1l : c1 < 1 / (C' + Real.pi ^ 2 / t0 ^ 2) := by
    rw [hc1]; exact one_div_lt_one_div_of_lt hB0 (by linarith)
  -- the van Trees bound for every estimator
  have key : ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      ∀ T : EuclideanSpace ℝ (Fin n) → ℝ, Measurable T → ∃ θ ∈ U, ‖θ - θ0‖ ≤ r ∧
        ENNReal.ofReal c1 < ∫⁻ y, ENNReal.ofReal ((T y - ⟪w, θ⟫) ^ 2) ∂(multivariateGaussian 0 (specCov volume x (f θ))) := by
    intro n x hx hxD T hT
    obtain ⟨q, q', hreg, hfac⟩ := hcurve x hx
    have hsub : ∀ t ∈ Icc (-t0) t0, t ∈ Icc (-ρ) ρ := fun t ht =>
      ⟨by linarith [ht.1, min_le_left ρ (r / ‖v‖)], ht.2.trans (min_le_left _ _)⟩
    obtain ⟨t, ht, hlt⟩ := vanTrees_any ht0 (hreg.mono (min_le_left _ _)) hT ⟪w, θ0⟫ (Imax := C') (fun t ht => by
      rw [(hfac t (hsub t ht)).1]
      exact (hC _ (hin t (hsub t ht)).1 x hx hxD).trans (le_max_left _ _)) hc1l
    refine ⟨θ0 + t • v, (hin t (hsub t ht)).1, ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| ≤ r / ‖v‖ := (abs_le.2 ht).trans (min_le_right _ _)
      rwa [le_div_iff₀ hv0] at h1
    · rw [(hfac t (hsub t ht)).2] at hlt
      refine hlt.trans_le (le_of_eq (lintegral_congr fun y => ?_))
      congr 2
      rw [inner_add_right, inner_smul_right, hvw]; ring
  -- constants
  set b := ‖w‖ * r with hb
  have hb0 : 0 ≤ b := by positivity
  set ε := √(c1 / 2) with hε
  have hεp : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = c1 / 2 := Real.sq_sqrt (by positivity)
  set η := c1 / 2 / ((2 * b) ^ 2 + 1) with hη
  have hηp : 0 < η := by positivity
  refine ⟨min c1 (min ε η), lt_min hc1p (lt_min hεp hηp), fun {n} x hx hxD T hT => ⟨?_, ?_⟩⟩
  · obtain ⟨θ, h1, h2, h3⟩ := key x hx hxD T hT
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h3.le.trans
      (le_iSup₂ (f := fun θ (_ : θ ∈ U ∧ ‖θ - θ0‖ ≤ r) =>
        ∫⁻ y, ENNReal.ofReal ((T y - ⟪w, θ⟫) ^ 2) ∂(multivariateGaussian 0 (specCov volume x (f θ)))) θ ⟨h1, h2⟩))
  · -- truncate the estimator to `[⟨w,θ₀⟩ - b, ⟨w,θ₀⟩ + b]`
    set m0 := ⟪w, θ0⟫
    set T' : EuclideanSpace ℝ (Fin n) → ℝ := fun y => max (m0 - b) (min (m0 + b) (T y))
    have hT' : Measurable T' := measurable_const.max (measurable_const.min hT)
    obtain ⟨θ, h1, h2, h3⟩ := key x hx hxD T' hT'
    refine ⟨θ, h1, h2, ?_⟩
    have hψ : |⟪w, θ⟫ - m0| ≤ b := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    obtain ⟨hψ1, hψ2⟩ := abs_le.1 hψ
    set P := multivariateGaussian 0 (specCov volume x (f θ))
    set S := {y | ε ≤ |T y - ⟪w, θ⟫|}
    have hSm : MeasurableSet S := measurableSet_le measurable_const (hT.sub_const _).abs
    have hpt : ∀ y, ENNReal.ofReal ((T' y - ⟪w, θ⟫) ^ 2) ≤
        ENNReal.ofReal (c1 / 2) + S.indicator (fun _ => ENNReal.ofReal ((2 * b) ^ 2)) y := by
      intro y
      have hle : m0 - b ≤ T' y ∧ T' y ≤ m0 + b := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        refine (ENNReal.ofReal_le_ofReal ?_).trans le_add_self
        exact sq_le_sq' (by linarith [hle.1]) (by linarith [hle.2])
      · rw [Set.indicator_of_notMem hy, add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy' : |T y - ⟪w, θ⟫| < ε := not_le.1 hy
        rw [← hε2]
        obtain ⟨h5, h6⟩ := abs_lt.1 hy'
        have h7 : ⟪w, θ⟫ - ε ≤ T' y := le_max_of_le_right (le_min (by linarith) (by linarith))
        have h8 : T' y ≤ ⟪w, θ⟫ + ε := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
        exact sq_le_sq' (by linarith) (by linarith)
    have h4 := h3.trans_le (lintegral_mono hpt)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_const hSm] at h4
    have h5 : ENNReal.ofReal η ≤ P S := by
      by_contra hcon
      have h6 : P S < ENNReal.ofReal η := not_le.1 hcon
      have h7 : ENNReal.ofReal (c1 / 2) + ENNReal.ofReal ((2 * b) ^ 2) * P S ≤ ENNReal.ofReal c1 := by
        refine (add_le_add le_rfl (mul_le_mul_right h6.le _)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (2 * b) ^ 2 * η ≤ c1 / 2 := by
          rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (2 * b)]
        linarith
      exact absurd (h4.trans_le h7) (lt_irrefl _)
    refine (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))).trans (h5.trans (measure_mono ?_))
    intro y hy
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (show ε ≤ _ from hy)

end MLEJets.Bridge
#print axioms MLEJets.Bridge.gd_cor_rates_paper_56b
#print axioms MLEJets.Bridge.rates_a_nbhd_56b
#print axioms MLEJets.Bridge.gd_cor_rates_a_nolearn_56b
