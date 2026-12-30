import MLEJets.Bridge.TrDensity_56b

/-!
# `gd-cor:minimax` (lower bound for every design and every estimator), the whole corollary

Paper: `supp/part1.tex` l.54-63. Clause map of **`gd_cor_minimax_paper_56b`**. Hypotheses: `D` bounded with nonempty
interior and `|∂D| = 0` (`supp/notation.tex`); `ass:tr-density` at every `θ` in a neighbourhood `U` of `θ₀`
(`TrDensityAt_56b`), with `C_f, M_f`, the functions `δ_R → 1`, and the bound `L_b` on `∫_{|ω|<ρ₀}s_{θ,j}²` not depending
on `θ`. `localRisk_56b f ψ U θ₀ r x T` is `sup_{θ∈U, |θ-θ₀|≤r} E_θ(T - ψ(θ))²` (in `[0,∞]`), the data being
`(Y(t))_{t∈T_n} ~ N(0, (∫cos⟨ω,t_i-t_j⟩f_θ))`, `ψ(θ) = θ_j`.
* first sentence: `s_{θ,j}² ≤ A(θ)|ω|^{-d}` for `|ω| ≥ ρ₀`, `A` continuous at `θ₀`; for any designs of `n` distinct
  points of `D` and any (measurable) estimators, the limit as `M → ∞` of
  `liminf_n log n · sup_{|θ-θ₀|≤M(log n)^{-1/2}} E_θ(θ̂_{j,n}-θ_j)²` exists and is `≥ 2d(2π)^d/(|D|A(θ₀)|S^{d-1}|)`;
* second sentence: `s_{θ,j}² ≤ A|ω|^{-2γ}`, `0 ≤ γ < d/2`: for every `M > 0` there is `c(M) > 0`, nondecreasing in `M`
  and not depending on the designs or the estimators, with
  `liminf_n n^{1-2γ/d} · sup_{|θ-θ₀|≤Mn^{-(1/2-γ/d)}} E_θ(θ̂_{j,n}-θ_j)² ≥ c(M)`.

The estimators may depend on `θ₀` and on the other coordinates ("whether or not the other coordinates are known").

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

variable {p d : ℕ}

/-- **The local worst-case risk** `sup_{θ∈U, |θ-θ₀|≤r} E_θ(T - ψ(θ))²` of an estimator `T` of `ψ(θ)` from the data on the
design `x`, `(Y(x_i))_i ~ N(0, Σ_θ)`, `Σ_θ = (∫cos⟨ω,x_i-x_j⟩f_θ(ω)dω)_{ij}`. -/
def localRisk_56b (f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin p))) (θ0 : EuclideanSpace ℝ (Fin p)) (r : ℝ) {n : ℕ} (x : Fin n → Freq d)
    (T : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ θ : EuclideanSpace ℝ (Fin p), ⨆ _ : θ ∈ U ∧ ‖θ - θ0‖ ≤ r,
    ∫⁻ y, ENNReal.ofReal ((T y - ψ θ) ^ 2) ∂(multivariateGaussian 0 (specCov volume x (f θ)))

lemma localRisk_mono_56b (f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin p))) (θ0 : EuclideanSpace ℝ (Fin p)) {r r' : ℝ} (h : r ≤ r') {n : ℕ}
    (x : Fin n → Freq d) (T : EuclideanSpace ℝ (Fin n) → ℝ) :
    localRisk_56b f ψ U θ0 r x T ≤ localRisk_56b f ψ U θ0 r' x T :=
  iSup_mono fun θ => iSup_mono' fun hθ => ⟨⟨hθ.1, hθ.2.trans h⟩, le_rfl⟩

variable {f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ} {Cf Mf : ℝ} {δ : ℝ → ℝ → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin p))} {θ0 : EuclideanSpace ℝ (Fin p)}

/-- **The van Trees step for the paper's model**, fixed `M`: from a bound `e_jᵀI_{T_n}(θ₀+te_j)e_j ≤ K·rate_n` for small
`t` and large `n`, `liminf_n rate_n sup_{|θ-θ₀|≤M rate_n^{-1/2}} E_θ(T_n-θ_j)² ≥ 1/(K+π²/M²)`. -/
theorem minimax_core_56b (hU : U ∈ 𝓝 θ0) (H : ∀ θ ∈ U, TrDensityAt_56b f Cf Mf δ θ) (j : Fin p)
    {x : ∀ n : ℕ, Fin n → Freq d} (hx : ∀ n, Function.Injective (x n))
    {T : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ} (hT : ∀ n, Measurable (T n)) {rate : ℕ → ℝ}
    (hrate : Tendsto rate atTop atTop) {K : ℝ} (hK : 0 < K)
    (hinfo : ∃ V ∈ 𝓝 θ0, ∀ᶠ n in atTop, ∀ θ ∈ V, U ∈ 𝓝 θ →
      designInfo (x n) (f θ) (scoreDir_56b f (EuclideanSpace.single j 1) θ) ≤ K * rate n)
    {M : ℝ} (hM : 0 < M) :
    ENNReal.ofReal (1 / (K + Real.pi ^ 2 / M ^ 2)) ≤
      liminf (fun n => ENNReal.ofReal (rate n) *
        localRisk_56b f (fun θ => θ j) U θ0 (M / √(rate n)) (x n) (T n)) atTop := by
  set v : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨ρ, hρ, hin, hcurve⟩ := curve_56b (Cf := fun _ => Cf) (Mf := fun _ => Mf) (δ := fun _ => δ) hU H v
  choose q q' hreg hfac using fun n => hcurve (x n) (hx n)
  obtain ⟨V, hV, hev⟩ := hinfo
  -- `M/√rate_n` is eventually small
  have hsm : Tendsto (fun n => M / √(rate n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hrate)
  have hcv : Tendsto (fun t : ℝ => θ0 + t • v) (𝓝 0) (𝓝 θ0) := by
    simpa using (by fun_prop : Continuous fun t : ℝ => θ0 + t • v).tendsto 0
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 (hcv.eventually hV)
  have hsmall : ∀ᶠ n in atTop, 0 < rate n ∧ M / √(rate n) ≤ ρ ∧ M / √(rate n) < r :=
    (hrate.eventually_gt_atTop 0).and ((hsm.eventually (Iic_mem_nhds hρ)).and (hsm.eventually (gt_mem_nhds hr)))
  have hbound : ∀ c : ℝ, c < 1 / (K + Real.pi ^ 2 / M ^ 2) → ENNReal.ofReal c ≤
      liminf (fun n => ENNReal.ofReal (rate n) *
        localRisk_56b f (fun θ => θ j) U θ0 (M / √(rate n)) (x n) (T n)) atTop := by
    intro c hc
    have h := minimax_any_fixedM (X := fun n => EuclideanSpace ℝ (Fin n)) (μ := fun _ => volume) (q := q) (q' := q')
      (θhat := T) (θ0 := θ0 j) hρ hK hrate hreg hT hM (fun ε hε => ⟨0, by
        filter_upwards [hev, hsmall] with n hn hs t ht
        have ht' : t ∈ Icc (-ρ) ρ := ⟨by linarith [ht.1, hs.2.1], ht.2.trans hs.2.1⟩
        have ht'' : t ∈ ball (0 : ℝ) r := by
          rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact (abs_le.2 ht).trans_lt hs.2.2
        rw [(hfac n t ht').1]
        have h1 := hn _ (hrV t ht'') (hin t ht').2
        have : 0 ≤ ε * (K * rate n) := mul_nonneg hε.le (mul_nonneg hK.le hs.1.le)
        nlinarith⟩) hc
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h, hsmall] with n ⟨t, ht, hlt⟩ hs
    refine hlt.le.trans (mul_le_mul_right ?_ _)
    have ht' : t ∈ Icc (-ρ) ρ := ⟨by linarith [ht.1, hs.2.1], ht.2.trans hs.2.1⟩
    rw [(hfac n t ht').2]
    refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (θ0 + t • v) ⟨(hin t ht').1, ?_⟩ le_rfl)
    · refine lintegral_congr fun y => ?_
      congr 2
      simp [v]; ring
    · rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ht
  -- let `c ↑ 1/(K+π²/M²)`
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hb |>.imp fun c h => h.2
  exact hc1.trans_le (hbound c ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hc2))

/-- Passing from the threshold `ρ₀ > 0` to `max ρ₀ 1`: the low-frequency integral stays uniformly bounded. -/
lemma low_ext_56b {s : Freq d → ℝ} {A γ ρ₀ Lb : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hρ₀ : 0 < ρ₀) (hLb0 : 0 ≤ Lb)
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ))
    (hLb : ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal Lb) :
    (∫⁻ ω in {ω : Freq d | ‖ω‖ < max ρ₀ 1}, ENNReal.ofReal (s ω ^ 2)).toReal ≤
      Lb + A * ρ₀ ^ (-2 * γ) * volume.real (ball (0 : Freq d) (max ρ₀ 1)) := by
  have hsub : {ω : Freq d | ‖ω‖ < max ρ₀ 1} ⊆ {ω : Freq d | ‖ω‖ < ρ₀} ∪ (ball (0 : Freq d) (max ρ₀ 1) ∩ {ω | ρ₀ ≤ ‖ω‖}) := by
    intro ω hω
    by_cases h : ‖ω‖ < ρ₀
    · exact Or.inl h
    · exact Or.inr ⟨by simpa [mem_ball, dist_zero_right] using hω, le_of_not_gt h⟩
  have hc : 0 ≤ A * ρ₀ ^ (-2 * γ) := by positivity
  have h2 : ∫⁻ ω in (ball (0 : Freq d) (max ρ₀ 1) ∩ {ω | ρ₀ ≤ ‖ω‖}), ENNReal.ofReal (s ω ^ 2) ≤
      ENNReal.ofReal (A * ρ₀ ^ (-2 * γ)) * volume (ball (0 : Freq d) (max ρ₀ 1)) := by
    have hpt : ∀ ω ∈ (ball (0 : Freq d) (max ρ₀ 1) ∩ {ω | ρ₀ ≤ ‖ω‖}),
        ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal (A * ρ₀ ^ (-2 * γ)) := fun ω hω =>
      ENNReal.ofReal_le_ofReal ((hs ω hω.2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ₀ hω.2 (by linarith)) hA))
    refine (setLIntegral_mono measurable_const hpt).trans ?_
    rw [setLIntegral_const]
    gcongr
    exact inter_subset_left
  have h3 := (lintegral_mono_set (f := fun ω => ENNReal.ofReal (s ω ^ 2)) hsub).trans
    ((lintegral_union_le _ _ _).trans (add_le_add hLb h2))
  have hfin : ENNReal.ofReal Lb + ENNReal.ofReal (A * ρ₀ ^ (-2 * γ)) * volume (ball (0 : Freq d) (max ρ₀ 1)) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩
  refine (ENNReal.toReal_mono hfin h3).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hLb0, ENNReal.toReal_ofReal hc]
  rfl

/-- `|D̄| = |D| > 0` for `D` with nonempty interior and `|∂D| = 0`. -/
lemma vol_closure_56b {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hDf : volume (frontier D) = 0) : volume (closure D) = volume D ∧ 0 < (volume (closure D)).toReal := by
  have h1 : volume (closure D) = volume D := measure_closure_of_null_frontier hDf
  refine ⟨h1, ENNReal.toReal_pos (fun h0 => ?_) hDb.closure.measure_lt_top.ne⟩
  exact (isOpen_interior.measure_pos volume hDi).ne' (measure_mono_null (interior_subset.trans subset_closure) h0)

/-- A constant `A` with `s² ≤ A|ω|^{-κ}` far out is nonnegative. -/
lemma nonneg_of_tail_56b [Nontrivial (Freq d)] {s : Freq d → ℝ} {A κ ρ₀ : ℝ}
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ κ) : 0 ≤ A := by
  obtain ⟨ω, hω⟩ := NormedSpace.exists_lt_norm ℝ (Freq d) (max ρ₀ 0)
  have h1 := hs ω ((le_max_left _ _).trans hω.le)
  have h2 : 0 < ‖ω‖ := (le_max_right _ _).trans_lt hω
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h1) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **`gd-cor:minimax`**, both sentences; clause map in the module docstring. -/
theorem gd_cor_minimax_paper_56b (hd : 0 < d) {D : Set (Freq d)} (hDb : Bornology.IsBounded D)
    (hDi : (interior D).Nonempty) (hDf : volume (frontier D) = 0)
    (hU : U ∈ 𝓝 θ0) (hδ : ∀ R > 0, Tendsto (δ R) atTop (𝓝 1)) (H : ∀ θ ∈ U, TrDensityAt_56b f Cf Mf δ θ)
    (j : Fin p) {ρ₀ Lb : ℝ} (hρ₀ : 0 < ρ₀)
    (hLb : ∀ θ ∈ U, ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀},
      ENNReal.ofReal (scoreDir_56b f (EuclideanSpace.single j 1) θ ω ^ 2) ≤ ENNReal.ofReal Lb) :
    -- first sentence
    (∀ A : EuclideanSpace ℝ (Fin p) → ℝ, ContinuousAt A θ0 →
      (∀ θ ∈ U, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ →
        scoreDir_56b f (EuclideanSpace.single j 1) θ ω ^ 2 ≤ A θ * ‖ω‖ ^ (-(d : ℝ))) →
      ∀ x : ∀ n : ℕ, Fin n → Freq d, (∀ n, Function.Injective (x n)) → (∀ n i, x n i ∈ D) →
      ∀ T : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ, (∀ n, Measurable (T n)) →
      ∃ L : ℝ≥0∞, Tendsto (fun M : ℝ => liminf (fun n : ℕ => ENNReal.ofReal (Real.log n) *
          localRisk_56b f (fun θ => θ j) U θ0 (M * Real.log n ^ (-(1 / 2) : ℝ)) (x n) (T n)) atTop) atTop (𝓝 L) ∧
        ENNReal.ofReal (2 * d * (2 * Real.pi) ^ d) /
          (volume D * ENNReal.ofReal (A θ0) * (volume : Measure (Freq d)).toSphere univ) ≤ L) ∧
    -- second sentence
    (∀ γ : ℝ, 0 ≤ γ → 2 * γ < d → ∀ A : ℝ,
      (∀ θ ∈ U, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ →
        scoreDir_56b f (EuclideanSpace.single j 1) θ ω ^ 2 ≤ A * ‖ω‖ ^ (-(2 * γ))) →
      ∃ c : ℝ → ℝ, (∀ M > 0, 0 < c M) ∧ MonotoneOn c (Ioi 0) ∧
        ∀ x : ∀ n : ℕ, Fin n → Freq d, (∀ n, Function.Injective (x n)) → (∀ n i, x n i ∈ D) →
        ∀ T : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ, (∀ n, Measurable (T n)) →
        ∀ M > 0, ENNReal.ofReal (c M) ≤ liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (1 - 2 * γ / d)) *
          localRisk_56b f (fun θ => θ j) U θ0 (M * (n : ℝ) ^ (-(1 / 2 - γ / d))) (x n) (T n)) atTop) := by
  have : Nontrivial (Freq d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfr : finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hcl, hvol⟩ := vol_closure_56b hDb hDi hDf
  set v : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j 1 with hvdef
  have hθ0 := mem_of_mem_nhds hU
  have hCF : 0 ≤ Cf := by
    have h := (H θ0 hθ0).ratio 0 0
    rw [div_self ((H θ0 hθ0).pos 0).ne', sub_self, norm_zero, add_zero, Real.one_rpow, mul_one] at h
    linarith
  have hLb' : ∀ θ ∈ U, ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (scoreDir_56b f v θ ω ^ 2) ≤
      ENNReal.ofReal (max Lb 0) := fun θ hθ => (hLb θ hθ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hRP : ∀ θ, U ∈ 𝓝 θ → RatesPaper D (f θ) (scoreDir_56b f v θ) Cf Mf := fun θ hθ =>
    (H θ (mem_of_mem_nhds hθ)).ratesPaper hδ hDb hvol v
  set ρ₁ := max ρ₀ 1
  refine ⟨fun A hAc hs x hx hxD T hT => ?_, fun γ hγ0 hγ A hs => ?_⟩
  · -- boundary order
    set S := volume.real (ball (0 : Freq d) 1)
    set κ : ℝ := (volume (closure D)).toReal * A θ0 * (d * S) / (2 * d * (2 * Real.pi) ^ d) with hκ
    have hA0 : 0 ≤ A θ0 := nonneg_of_tail_56b (hs θ0 hθ0)
    have hκ0 : 0 ≤ κ := by positivity
    set R : ℝ → ℝ≥0∞ := fun M => liminf (fun n : ℕ => ENNReal.ofReal (Real.log n) *
          localRisk_56b f (fun θ => θ j) U θ0 (M * Real.log n ^ (-(1 / 2) : ℝ)) (x n) (T n)) atTop with hR
    have hmono : Monotone R := fun M M' hMM => liminf_le_liminf (Eventually.of_forall fun n => by
      refine mul_le_mul_right (localRisk_mono_56b f _ U θ0 ?_ _ _) _
      exact mul_le_mul_of_nonneg_right hMM (Real.rpow_nonneg (Real.log_natCast_nonneg n) _))
    refine ⟨⨆ M, R M, tendsto_atTop_iSup hmono, ?_⟩
    have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    -- the bound `1/(K+π²/M²)` for every `K > κ`
    have hKb : ∀ K, κ < K → ∀ M > 0, ENNReal.ofReal (1 / (K + Real.pi ^ 2 / M ^ 2)) ≤ R M := by
      intro K hK M hM
      have hK0 : 0 < K := hκ0.trans_lt hK
      set c : ℝ := (volume (closure D)).toReal * (d * S) / (2 * d * (2 * Real.pi) ^ d)
      have hc0 : 0 ≤ c := by positivity
      set η := (K - κ) / (2 * (c + 1))
      have hη : 0 < η := div_pos (by linarith) (by positivity)
      have hκη : (volume (closure D)).toReal * (A θ0 + η) * (d * S) / (2 * d * (2 * Real.pi) ^ d) < K := by
        have e : (volume (closure D)).toReal * (A θ0 + η) * (d * S) / (2 * d * (2 * Real.pi) ^ d) = κ + c * η := by
          simp only [hκ, c]; ring
        rw [e]
        have h1 : c * η < K - κ := by
          simp only [η]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      have hAη : 0 ≤ A θ0 + η := by linarith
      set V : Set (EuclideanSpace ℝ (Fin p)) := {θ | A θ < A θ0 + η}
      have hV : V ∈ 𝓝 θ0 := hAc.eventually (gt_mem_nhds (by linarith))
      set ι := {θ : EuclideanSpace ℝ (Fin p) // U ∈ 𝓝 θ ∧ θ ∈ V}
      have hUι : ∀ i : ι, i.1 ∈ U := fun i => mem_of_mem_nhds i.2.1
      have hsi : ∀ i : ι, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ →
          scoreDir_56b f v i.1 ω ^ 2 ≤ (A θ0 + η) * ‖ω‖ ^ (-2 * ((d : ℝ) / 2)) := fun i ω hω => by
        rw [show -2 * ((d : ℝ) / 2) = -(d : ℝ) by ring]
        exact (hs i.1 (hUι i) ω hω).trans (mul_le_mul_of_nonneg_right (le_of_lt i.2.2) (by positivity))
      obtain ⟨N, hN⟩ := gd_cor_rates_c_unif (ι := ι) (f := fun i => f i.1) (s := fun i => scoreDir_56b f v i.1)
        (fun i => hRP i.1 i.2.1) hDb hvol hCF (slowUnif_56b (fun i => H i.1 (hUι i)) hδ) hAη (le_max_right ρ₀ 1)
        (fun i ω hω => by
          have := hsi i ω ((le_max_left _ _).trans hω)
          rwa [show -2 * ((d : ℝ) / 2) = -(finrank ℝ (Freq d) : ℝ) by rw [hfr]; ring] at this)
        (fun i => low_ext_56b hAη (by positivity) hρ₀ (le_max_right _ _) (hsi i) (hLb' i.1 (hUι i))) K
        (by rw [hfr]; exact hκη)
      have h := minimax_core_56b hU H j hx hT hlogt hK0 ⟨V, hV, by
        filter_upwards [eventually_ge_atTop N] with n hn θ hθ hθU
        exact hN ⟨θ, hθU, hθ⟩ (x n) hn (hx n) (hxD n)⟩ hM
      refine h.trans (le_of_eq ?_)
      simp only [hR]
      refine congrArg (fun g => liminf g atTop) (funext fun n => ?_)
      rw [Real.rpow_neg (Real.log_natCast_nonneg n), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    -- `M → ∞`, then `K ↓ κ`
    have hK' : ∀ K, κ < K → ENNReal.ofReal (1 / K) ≤ ⨆ M, R M := by
      intro K hK
      have hK0 : 0 < K := hκ0.trans_lt hK
      have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (1 / (K + Real.pi ^ 2 / M ^ 2))) atTop
          (𝓝 (ENNReal.ofReal (1 / K))) := by
        refine ENNReal.tendsto_ofReal ?_
        have h0 : Tendsto (fun M : ℝ => Real.pi ^ 2 / M ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
        have := ((tendsto_const_nhds (x := K)).add h0).inv₀ (by simpa using hK0.ne')
        simpa [one_div] using this
      exact le_of_tendsto_of_tendsto hlim (tendsto_atTop_iSup hmono)
        ((eventually_gt_atTop 0).mono fun M hM => hKb K hK M hM)
    have hinv : (ENNReal.ofReal κ)⁻¹ ≤ ⨆ M, R M := by
      rw [ENNReal.inv_le_iff_inv_le]
      refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      by_cases hbt : b = ∞
      · rw [hbt]; exact le_top
      · have hbK : κ < b.toReal := by
          rwa [ENNReal.ofReal_lt_iff_lt_toReal hκ0 hbt] at hb
        have h1 := hK' _ hbK
        rw [one_div, ENNReal.ofReal_inv_of_pos (hκ0.trans_lt hbK), ENNReal.ofReal_toReal hbt] at h1
        exact ENNReal.inv_le_iff_inv_le.1 h1
    refine le_trans (le_of_eq ?_) hinv
    have hP : 0 < 2 * (d : ℝ) * (2 * Real.pi) ^ d := by positivity
    have hSph : (volume : Measure (Freq d)).toSphere univ = ENNReal.ofReal (d * S) := by
      rw [Measure.toSphere_apply_univ, hfr, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
      simp only [S]; rw [ofReal_measureReal measure_ball_lt_top.ne]
    have hDv : volume D = ENNReal.ofReal (volume (closure D)).toReal := by
      rw [ENNReal.ofReal_toReal hDb.closure.measure_lt_top.ne, hcl]
    rw [hSph, hDv, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity), hκ,
      ENNReal.ofReal_div_of_pos hP, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_pos.2 hP).ne')]
  · -- intermediate orders
    have hs' : ∀ θ ∈ U, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → scoreDir_56b f v θ ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ) := fun θ hθ ω hω => by
      rw [show -2 * γ = -(2 * γ) by ring]; exact hs θ hθ ω hω
    have hA0 : 0 ≤ A := nonneg_of_tail_56b (hs θ0 hθ0)
    set ι := {θ : EuclideanSpace ℝ (Fin p) // U ∈ 𝓝 θ}
    have hUι : ∀ i : ι, i.1 ∈ U := fun i => mem_of_mem_nhds i.2
    obtain ⟨C, hC0, hC⟩ := gd_cor_rates_b_unif_56b (ι := ι) (f := fun i => f i.1)
      (s := fun i => scoreDir_56b f v i.1) (fun i => hRP i.1 i.2) hDb hvol hCF
      (slowUnif_56b (fun i => H i.1 (hUι i)) hδ) hA0 (le_max_right ρ₀ 1) hγ0 (by rw [hfr]; exact hγ)
      (fun i ω hω => hs' i.1 (hUι i) ω ((le_max_left _ _).trans hω))
      (fun i => low_ext_56b hA0 hγ0 hρ₀ (le_max_right _ _) (hs' i.1 (hUι i)) (hLb' i.1 (hUι i)))
    rw [hfr] at hC
    refine ⟨fun M => 1 / ((C + 1) + Real.pi ^ 2 / M ^ 2), fun M hM => by positivity, fun M hM M' hM' hMM => ?_,
      fun x hx hxD T hT M hM => ?_⟩
    · have hM0 : (0 : ℝ) < M := hM
      have hM0' : (0 : ℝ) < M' := hM'
      show 1 / ((C + 1) + Real.pi ^ 2 / M ^ 2) ≤ 1 / ((C + 1) + Real.pi ^ 2 / M' ^ 2)
      gcongr
    · have hp : 0 < 1 - 2 * γ / d := by rw [sub_pos, div_lt_one hd0]; exact hγ
      have hrt : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 2 * γ / d)) atTop atTop :=
        (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
      have h := minimax_core_56b hU H j hx hT hrt (K := C + 1) (by linarith) ⟨univ, univ_mem, by
        filter_upwards [eventually_ge_atTop 1] with n hn θ _ hθU
        refine (hC ⟨θ, hθU⟩ (x n) hn (hx n) (hxD n)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩ hM
      refine h.trans (le_of_eq (congrArg (fun g => liminf g atTop) (funext fun n => ?_)))
      congr 2
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
      congr 2; ring

end MLEJets.Bridge
#print axioms MLEJets.Bridge.gd_cor_minimax_paper_56b
