import MLEJets.Bridge.P1QuidentB

/-!
# `prop:quident` step (b) and `cor:verify`(d) from the paper's assumptions

Paper: `supp_core/part1.tex`, `cor:verify`(d), `prop:quident` and its proof; `supp_core/part2.tex`,
`ass:nlglobal` (lines 84–93).

* `intOn_closedAnnulus_sq` (general): a bounded measurable `g` has `g²` integrable on every closed annulus.
* `rTh_meas`: measurability of `r_ϑ`.
* **`quident_b_concrete`**: step (b) of the proof of `prop:quident` on the concrete noiseless model,
  `tr(Eₙ(u)²) ≥ c₁∑_a(Δ_au_a)²J_{n,a} - C₁` on `Uₙ`. It combines (ID1) for `r_ϑ` (`trG_ge_constr3`, Construction 3 at
  `K = ε/h`), the bookkeeping `nl_err_le` (after `EdiagC_eps_eq`), the band `nl_band_le`, and the integral part of
  `ass:nlglobal` (`hglob`: `∫_{|ω|≤K} r_ϑ² ≥ cQ_K(ϑ) - C` for all `ϑ ∈ Θ` and all large `K`), with `R` and `ε` fixed
  small; then `Q_K ≥ c∑_a(Δ_au_a)²J_{n,a}` (`K ≍ n^{1/d}`).
* **`cor_verify_d`**: `cor:verify`(d) (`ass:info` and `ass:ident`, i.e. `InfoAss ∧ HK`) on the concrete model, from the
  hypotheses of `cor_verify_d_quPb` without `hB`, plus `ass:nlglobal` (gradient bounds in `ω` at every parameter and
  the integral condition).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A bounded measurable `g` has `g²` integrable on every closed annulus. -/
lemma intOn_closedAnnulus_sq {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ ω, |g ω| ≤ M) (a b : ℝ) :
    IntegrableOn (fun ω => g ω ^ 2) (closedAnnulus a b : Set E) :=
  Measure.integrableOn_of_bounded (M := M ^ 2)
    ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus a b : Set E)) =>
      (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) b))).trans_lt measure_closedBall_lt_top).ne
    (hg.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM ω) 2)

lemma rTh_meas (θ : Fin q → ℝ) : Measurable (P.rTh θ) := by
  have h1' : Measurable fun ω : E => Real.exp (P.ℓ θ P.η0 ω) := Real.measurable_exp.comp (P.meas _ _)
  have h2' : Measurable fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω) := Real.measurable_exp.comp (P.meas _ _)
  exact (h1'.div h2').sub_const 1

lemma wP_meas (γ : ℝ) : Measurable (wP (d := d) γ) := by
  unfold wP; exact (measurable_const.add measurable_norm).pow_const _

lemma wP_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : E) : wP γ ω ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

lemma closedBall_eq_closedAnnulus (K : ℝ) : closedBall (0 : E) K = (closedAnnulus 0 K : Set E) := by
  ext ω; simp [closedAnnulus, mem_closedBall_zero_iff]

set_option maxHeartbeats 2000000 in
/-- **Step (b) of the proof of `prop:quident`** on the concrete noiseless model: `tr(Eₙ(u)²) ≥
c₁∑_a(Δ_au_a)²J_{n,a} - C₁` for large `n` and every `u ∈ Uₙ`. Hypotheses: `ass:nlnondeg`'s power bounds (fields of
`P`, `2γ_a ≤ d`), slow variation of `f₀`, `ass:quasi` (first part), and `ass:nlglobal` with the noise absent: the
`ω`-gradients of `log f_ϑ` at every `ϑ ∈ Θ` (`hLd`, `hLdiff`) and `hglob`, worded as in the paper:
"`∫_{|ω|≤K} r_ϑ² dω ≥ cQ_K(ϑ) - C` for all `ϑ ∈ Θ` and all large `K`", `Q_K(ϑ) = ∑_a(ϑ_a-ϑ_{0a})²∫_{|ω|≤K}m_a²`,
`m_a = (1+|ω|)^{-γ_a}` (one threshold for all `ϑ`, the uniformity the proof of `prop:quident` uses). -/
theorem quident_b_concrete (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', P.rTh θ ω ^ 2)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hDi : (interior D).Nonempty)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c₁ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a - C₁ ≤ P.trG K x hx n u := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set β : ℝ := P.s / 2 with hβdef
  have h2β : 2 * β = P.s := by ring
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact P.s_gt
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < P.s := by linarith
  have hγ2 : ∀ a, 0 ≤ P.γ a ∧ 2 * P.γ a ≤ d := fun a => ⟨P.γ_nonneg a, hγd a⟩
  -- the taper
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨εD, hεD, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c (r := εD / 4) (by positivity)
  set K₂ : Set E := closedBall c (εD / 2)
  have hK₂D : K₂ ⊆ D := (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hK₂ : tsupport χ ⊆ interior K₂ :=
    hχs.trans ((ball_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨a0, L, hL, hcube⟩ := GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 L := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c, by rw [hχc]; exact one_ne_zero⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (β + d)
  have hβm : P.s + d < 2 * (m : ℝ) + 2 := by linarith
  -- the design scale `h_n = C'K_n^{-1/d}`
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKmT : Tendsto Km atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hK
  set h : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ)))
  have hh : ∀ n, 0 < h n := fun n => mul_pos hCh' (Real.rpow_pos_of_pos (hKm0 n) _)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [h] using this
  have hinv : Tendsto (fun n => (h n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ h n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y (hK₂D hy)
    refine ⟨i, hi.trans ?_⟩
    simp only [h, Km, max_eq_left hn1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  have hCh_h : ∀ n, Ch' / h n = Km n ^ ((d : ℝ)⁻¹) := fun n => by
    simp only [h]
    rw [Real.rpow_neg (hKm0 n).le, one_div]
    field_simp
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log ((h n)⁻¹))
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => le_trans (by norm_num) (le_max_left _ _)
  have hρT : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hinv)
  -- (ID1) for `r_ϑ`, the error bookkeeping, the envelope of `r_ϑ`, `ass:nlglobal`
  obtain ⟨Aε, Cq, γG, κ, Cb, Cc, ρ₁, C₀, Ce, hA0, hCq, hκ, hCb, hCc, hC₀, hCe, Htr⟩ :=
    P.trG_ge_constr3 hd hγd hslow hΘU hθ0 Lω hLd hLdiff hx hχ hne h1 a0 hL hsupp hK₂ m hβm h hh hh0 hfill' ρ
  obtain ⟨C', hC', herr⟩ := nl_err_le hd0 P.γ hγ2 (C₀ := C₀) hCc hCb
  obtain ⟨Ce1, Cg1, hrb⟩ := P.rTh_bounds hΘU hθ0 Lω hLd hLdiff
  set Ce2 : ℝ := max Ce1 0 with hCe2def
  have hCe2 : 0 ≤ Ce2 := le_max_right _ _
  have hRU : 0 ≤ P.RU := by simpa using P.U_bd P.θ0 P.θ0_mem
  set Mr : ℝ := Ce2 * (q * P.RU) with hMrdef
  obtain ⟨cg, hcg, Cgl, hglob'⟩ := hglob
  -- the constants `δ₀`, `R`, `ε`
  set X0 : ℝ := C' * q * Ce ^ 2 with hX0def
  have hX0 : 0 ≤ X0 := by positivity
  set δ0 : ℝ := cg / (32 * (X0 + 1)) with hδ0def
  have hδ0 : 0 < δ0 := by positivity
  have hδeq : δ0 * (32 * (X0 + 1)) = cg := by simp only [hδ0def]; field_simp
  obtain ⟨R, hR1, hRτ⟩ : ∃ R : ℝ, 1 ≤ R ∧ tauR (angFT (cplx χ)) (P.s + (d : ℝ) / 2) R ^ 2 ≤ δ0 := by
    have ht := (tauR_taper_tendsto hχ (P.s + (d : ℝ) / 2)).pow 2
    rw [zero_pow two_ne_zero] at ht
    exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds hδ0))).exists
  set t0 : ℝ := min (1 / 16) (min ((1 / (2 * (1 + Real.sqrt γG))) ^ 2) (δ0 * C₀ ^ 2 / (Cq ^ 2 + 1))) with ht0def
  have ht0 : 0 < t0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨ε, hε0, hε2, hεt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ Aε * ε ^ P.s ≤ t0 := by
    refine ⟨min (1 / 2) ((t0 / (Aε + 1)) ^ (1 / P.s)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have hεs : (min (1 / 2) ((t0 / (Aε + 1)) ^ (1 / P.s))) ^ P.s ≤ t0 / (Aε + 1) := by
      calc (min (1 / 2) ((t0 / (Aε + 1)) ^ (1 / P.s))) ^ P.s ≤ ((t0 / (Aε + 1)) ^ (1 / P.s)) ^ P.s :=
            Real.rpow_le_rpow (le_of_lt (lt_min (by norm_num) (by positivity))) (min_le_right _ _) hs0.le
        _ = t0 / (Aε + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
    have h3 : Aε * (t0 / (Aε + 1)) ≤ t0 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_left hεs hA0).trans h3
  have htt0 : 0 ≤ Aε * ε ^ P.s := by positivity
  have hAε : Aε * ε ^ P.s ≤ 1 / 16 := hεt.trans (min_le_left _ _)
  have hU1 : 2 * (1 + Real.sqrt γG) * Real.sqrt (Aε * ε ^ P.s) ≤ 1 := by
    have hG : 0 < 2 * (1 + Real.sqrt γG) := by positivity
    have h4 : Real.sqrt (Aε * ε ^ P.s) ≤ 1 / (2 * (1 + Real.sqrt γG)) := by
      calc Real.sqrt (Aε * ε ^ P.s) ≤ Real.sqrt ((1 / (2 * (1 + Real.sqrt γG))) ^ 2) :=
            Real.sqrt_le_sqrt (hεt.trans ((min_le_right _ _).trans (min_le_left _ _)))
        _ = _ := Real.sqrt_sq (by positivity)
    calc 2 * (1 + Real.sqrt γG) * Real.sqrt (Aε * ε ^ P.s) ≤ 2 * (1 + Real.sqrt γG) *
          (1 / (2 * (1 + Real.sqrt γG))) := mul_le_mul_of_nonneg_left h4 hG.le
      _ = 1 := by field_simp
  have hεc : (Cq * Real.sqrt (Aε * ε ^ P.s) / C₀) ^ 2 ≤ δ0 := by
    have h5 : Aε * ε ^ P.s ≤ δ0 * C₀ ^ 2 / (Cq ^ 2 + 1) := hεt.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h5
    rw [div_pow, mul_pow, Real.sq_sqrt htt0, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg Cq]
  set τ2 : ℝ := Real.sqrt (tauR (angFT (cplx χ)) (P.s + (d : ℝ) / 2) R ^ 2 +
    (Cq * Real.sqrt (Aε * ε ^ P.s) / C₀) ^ 2) with hτ2def
  have hτ2 : τ2 ^ 2 ≤ 2 * δ0 := by rw [hτ2def, Real.sq_sqrt (by positivity)]; linarith
  have hcoef : (1 / 2 : ℝ)⁻¹ * (C' * q) * τ2 ^ 2 * Ce ^ 2 ≤ cg / 8 := by
    have e : (1 / 2 : ℝ)⁻¹ * (C' * q) * τ2 ^ 2 * Ce ^ 2 = 2 * X0 * τ2 ^ 2 := by simp only [hX0def]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ 2 * X0)
    nlinarith
  -- the scales
  have hKpT : Tendsto (fun n => ε / h n) atTop atTop :=
    (hinv.const_mul_atTop hε0).congr fun n => (div_eq_mul_inv _ _).symm
  have hρK : ∀ ρ₀ : ℝ, ∀ᶠ n in atTop, ρ₀ < ρ n ∧ ρ n ≤ ε / h n := by
    intro ρ₀
    have hlo := (Real.isLittleO_log_id_atTop.bound hε0)
    filter_upwards [hρT.eventually_gt_atTop ρ₀, hKpT.eventually_ge_atTop 2, hinv.eventually hlo,
      hinv.eventually_gt_atTop 0] with n hn hn2 hn3 hn4
    refine ⟨hn, max_le hn2 ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hn4] at hn3
    rw [div_eq_mul_inv]
    exact (le_abs_self _).trans hn3
  have hbT : ∀ a, Tendsto (fun n => bSqP d (P.γ a) (ε / h n)) atTop atTop :=
    fun a => (bSqP_tendsto_atTop hd0 (P.γ_nonneg a) (hγd a)).comp hKpT
  have hbig : ∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n :=
    hρT.eventually_ge_atTop _
  have hT := Htr ε hε0 hε2 hAε hU1 R (1 / 2) (by linarith) (by norm_num) (by norm_num) hbig
  obtain ⟨o, ho, herrn⟩ := herr (fun n => ε / h n) (fun _ => 0) ρ (√d * (2 * Real.pi / L)) R (1 / 2) τ2 hKpT
    tendsto_const_nhds (by positivity) (hρK _) hρ1 (by norm_num) (by norm_num)
  obtain ⟨oB, hoB, hband⟩ := nl_band_le hd0 P.γ hγ2 (C := 1) (fun a => wP (P.γ a))
    (fun a ω _ => by rw [one_mul, abs_of_nonneg (wP_nonneg _ _)]) hKpT (ρ := ρ) (fun a => by
      have := bSqP_logRho_ratio_scaled hd0 (P.γ_nonneg a) (hγd a) hinv hε0 (by linarith)
      refine this.congr fun n => ?_
      show _ = bSqP d (P.γ a) (ρ n) / bSqP d (P.γ a) (ε / h n)
      rw [div_eq_mul_inv ε])
  have hsmall : ∀ᶠ n in atTop, 1 / 2 * (|oB n| * Ce2 ^ 2) + |o n| * Ce ^ 2 ≤ cg / 8 := by
    have hlim : Tendsto (fun n => 1 / 2 * (|oB n| * Ce2 ^ 2) + |o n| * Ce ^ 2) atTop (𝓝 0) := by
      have := ((hoB.abs.mul_const (Ce2 ^ 2)).const_mul (1 / 2)).add (ho.abs.mul_const (Ce ^ 2))
      simpa using this
    exact hlim.eventually (ge_mem_nhds (by positivity))
  -- the comparison `J_{n,a} ≤ 2l^d b_a(ε/h_n)²`
  set l : ℝ := max 1 (Ch' / ε)
  have hl : 1 ≤ l := le_max_left _ _
  have hld : 0 < l ^ d := pow_pos (by linarith) d
  have hJ : ∀ᶠ n in atTop, ∀ a, P.Jm K n a ≤ 2 * l ^ d * bSqP d (P.γ a) (ε / h n) := by
    filter_upwards [hKpT.eventually_ge_atTop 1, eventually_all.2 fun a => (hbT a).eventually_ge_atTop
      (∫ ω in (closedAnnulus 0 1 : Set E), wP (P.γ a) ω ^ 2)] with n hn1 hnV a
    have hrad : ((K n : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) ≤ l * (ε / h n) := by
      have h1' : ((K n : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) ≤ Km n ^ ((d : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (le_max_left _ _) (by positivity)
      refine h1'.trans ?_
      rw [← hCh_h]
      calc Ch' / h n = (Ch' / ε) * (ε / h n) := by field_simp
        _ ≤ l * (ε / h n) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by have := hh n; positivity)
    have hγa := P.γ_nonneg a
    calc P.Jm K n a = ∫ ω in ball (0 : E) (((K n : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)), wN (P.γ a) ‖ω‖ ^ 2 := rfl
      _ ≤ ∫ ω in ball (0 : E) (l * (ε / h n)), wN (P.γ a) ‖ω‖ ^ 2 :=
          setIntegral_mono_set (integrableOn_wN_sq_ball _ hγa _) (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (ball_subset_ball hrad))
      _ ≤ l ^ d * ((∫ ω in (closedAnnulus 0 1 : Set E), wP (P.γ a) ω ^ 2) + bSqP d (P.γ a) (ε / h n)) :=
          ball_scale_le_bSqP hγa hl hn1
      _ ≤ 2 * l ^ d * bSqP d (P.γ a) (ε / h n) := by nlinarith [hnV a]
  -- the constants of the conclusion
  set Z : ℝ := ∫ _ω in (closedAnnulus 0 1 : Set E), Mr ^ 2 with hZdef
  refine ⟨κ * (cg / 4) * (2 * l ^ d)⁻¹, κ * (Cgl + Z) / 2, by positivity, ?_⟩
  filter_upwards [hT, herrn, hband, hKpT.eventually hglob', hsmall, hJ, hρK 0,
    eventually_all.2 fun a => (hbT a).eventually_gt_atTop 0] with n hTn hEn hBn hGn hSn hJn hρn hbn u hu
  have h1n := hTn u hu
  have h2n := hEn (fun a => Ce * (p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a))
  beta_reduce at h2n
  have hθ : p3Loc P.θ0 (P.Δn K x hx n) u ∈ Θ := hu
  have hδe : ∀ a, p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a = P.Δn K x hx n a * u a := fun a => by
    simp [p3Loc]
  generalize p3Loc P.θ0 (P.Δn K x hx n) u = θ at h1n h2n hθ hδe
  rw [EdiagC_eps_eq] at h1n
  -- bounds on `r_ϑ`
  obtain ⟨hr1, -, -⟩ := hrb θ hθ
  have hδ : ∀ a, |θ a - P.θ0 a| ≤ P.RU := fun a => by
    have := (norm_le_pi_norm (θ - P.θ0) a).trans (P.U_bd θ (hΘU hθ))
    simpa using this
  have hrv : ∀ ω, |P.rTh θ ω| ≤ ∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω := fun ω => by
    have hS : 0 ≤ ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω :=
      Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
    have h3 : Ce1 * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω ≤ Ce2 * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hS
    refine (hr1 ω).trans (h3.trans (le_of_eq ?_))
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have hrM : ∀ ω, |P.rTh θ ω| ≤ Mr := fun ω => by
    refine (hrv ω).trans ?_
    calc ∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω ≤ ∑ _a : Fin q, Ce2 * P.RU :=
          Finset.sum_le_sum fun a _ => by
            have := wP_le_one (P.γ_nonneg a) ω; have := wP_nonneg (P.γ a) ω
            have := mul_le_mul_of_nonneg_left (hδ a) hCe2
            nlinarith [abs_nonneg (θ a - P.θ0 a), mul_nonneg hCe2 (abs_nonneg (θ a - P.θ0 a))]
      _ = Mr := by simp [hMrdef]; ring
  have hrm := P.rTh_meas θ
  have hint := intOn_closedAnnulus_sq hrm hrM
  -- `∫_{|ω|≤K} r² ≤ ∫_{|ω|≤1} r² + ∫_{1≤|ω|≤ρ} r² + ∫_{ρ≤|ω|≤K} r²`
  have hsplit1 := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (P.rTh θ ω))
    (hint 0 (ε / h n)) zero_le_one (le_trans (hρ1 n) hρn.2)
  have hsplit2 := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (P.rTh θ ω))
    (hint 1 (ε / h n)) (hρ1 n) hρn.2
  -- `∫_{|ω|≤1} r² ≤ Z`
  have hZ : ∫ ω in (closedAnnulus 0 1 : Set E), P.rTh θ ω ^ 2 ≤ Z := by
    refine setIntegral_mono_on (hint 0 1)
      (intOn_closedAnnulus_sq (g := fun _ => Mr) measurable_const (fun _ => le_refl |Mr|) 0 1)
      (closedAnnulus_measurableSet _ _) fun ω _ => ?_
    have := hrM ω
    have h0 := abs_nonneg (P.rTh θ ω)
    rw [← sq_abs]; exact pow_le_pow_left₀ h0 this 2
  -- the band
  set B : ℝ := ∑ a, (θ a - P.θ0 a) ^ 2 * bSqP d (P.γ a) (ε / h n) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hbn a).le
  have hband' : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), P.rTh θ ω ^ 2 ≤ oB n * (Ce2 ^ 2 * B) := by
    have hv := hBn (fun a => Ce2 * |θ a - P.θ0 a|)
    have hS : ∀ ω : E, 0 ≤ ∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω := fun ω =>
      Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg hCe2 (abs_nonneg _)) (wP_nonneg _ _)
    have hgm : Measurable fun ω : E => ∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω :=
      Finset.measurable_sum _ fun a _ => (wP_meas _).const_mul _
    have hgM : ∀ ω : E, |∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω| ≤ Mr := fun ω => by
      rw [abs_of_nonneg (hS ω)]
      calc ∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω ≤ ∑ _a : Fin q, Ce2 * P.RU :=
            Finset.sum_le_sum fun a _ => by
              have := wP_le_one (P.γ_nonneg a) ω; have := wP_nonneg (P.γ a) ω
              have := mul_le_mul_of_nonneg_left (hδ a) hCe2
              nlinarith [abs_nonneg (θ a - P.θ0 a), mul_nonneg hCe2 (abs_nonneg (θ a - P.θ0 a))]
        _ = Mr := by simp [hMrdef]; ring
    have hmono : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), P.rTh θ ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 (ρ n) : Set E), (∑ a, (Ce2 * |θ a - P.θ0 a|) * wP (P.γ a) ω) ^ 2 := by
      refine setIntegral_mono_on (hint 1 (ρ n)) (intOn_closedAnnulus_sq hgm hgM 1 (ρ n))
        (closedAnnulus_measurableSet _ _) fun ω _ => ?_
      rw [← sq_abs (P.rTh θ ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hrv ω).trans (le_of_eq rfl)) 2
    refine hmono.trans (hv.trans (le_of_eq ?_))
    simp only [hBdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, sq_abs]; ring
  -- `ass:nlglobal`
  have hG := hGn θ hθ
  rw [closedBall_eq_closedAnnulus] at hG
  have hGB : cg * B - Cgl ≤ ∫ ω in (closedAnnulus 0 (ε / h n) : Set E), P.rTh θ ω ^ 2 := by
    refine le_trans ?_ hG
    have hcmp : B ≤ ∑ a, (θ a - P.θ0 a) ^ 2 * ∫ ω in (closedAnnulus 0 (ε / h n) : Set E), wP (P.γ a) ω ^ 2 := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [bSqP]
      refine setIntegral_mono_set (intOn_closedAnnulus_sq (wP_meas _)
          (fun ω => by rw [abs_of_nonneg (wP_nonneg _ _)]; exact wP_le_one (P.γ_nonneg a) ω) 0 (ε / h n))
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun ω hω => ⟨norm_nonneg ω, hω.2⟩)
    have : cg * B ≤ cg * ∑ a, (θ a - P.θ0 a) ^ 2 *
        ∫ ω in (closedAnnulus 0 (ε / h n) : Set E), wP (P.γ a) ω ^ 2 := mul_le_mul_of_nonneg_left hcmp hcg.le
    linarith
  -- the error terms
  have hvB : ∑ a, (Ce * (θ a - P.θ0 a)) ^ 2 * bSqP d (P.γ a) (ε / h n) = Ce ^ 2 * B := by
    simp only [hBdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hvB] at h2n
  have hoB : oB n * (Ce2 ^ 2 * B) ≤ |oB n| * Ce2 ^ 2 * B := by
    have := mul_le_mul_of_nonneg_right (le_abs_self (oB n)) (by positivity : (0 : ℝ) ≤ Ce2 ^ 2 * B)
    linarith
  have hE2 : ((1 / 2 : ℝ)⁻¹ * (C' * q) * τ2 ^ 2 + o n) * (Ce ^ 2 * B) ≤
      (cg / 8) * B + |o n| * Ce ^ 2 * B := by
    have e : ((1 / 2 : ℝ)⁻¹ * (C' * q) * τ2 ^ 2 + o n) * (Ce ^ 2 * B) =
        ((1 / 2 : ℝ)⁻¹ * (C' * q) * τ2 ^ 2 * Ce ^ 2) * B + o n * Ce ^ 2 * B := by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_right hcoef hB0
    have h4 : o n * Ce ^ 2 * B ≤ |o n| * Ce ^ 2 * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hB0
    linarith
  have hsm : (1 / 2 * (|oB n| * Ce2 ^ 2) + |o n| * Ce ^ 2) * B ≤ cg / 8 * B :=
    mul_le_mul_of_nonneg_right hSn hB0
  -- the lower bound in `B`
  set Xr := ∫ ω in (closedAnnulus (ρ n) (ε / h n) : Set E), P.rTh θ ω ^ 2
  set El := ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (ε / h n) 0
    (powM C₀ (fun a => |Ce * (θ a - P.θ0 a)|) P.γ) (powO C₀ (fun a => |Ce * (θ a - P.θ0 a)|) P.γ)
  set Ed := EdiagC d Cb R τ2 0 (ρ n) (ε / h n)
    (powM C₀ (fun a => |Ce * (θ a - P.θ0 a)|) P.γ) (powO C₀ (fun a => |Ce * (θ a - P.θ0 a)|) P.γ)
  have hkey : cg / 4 * B - (Cgl + Z) / 2 ≤ (1 - 1 / 2) * (Xr - El) - (1 / 2 : ℝ)⁻¹ * Ed := by
    have : (1 - 1 / 2 : ℝ) * El + (1 / 2 : ℝ)⁻¹ * Ed ≤ (cg / 8) * B + |o n| * Ce ^ 2 * B :=
      h2n.trans hE2
    nlinarith
  have hT2 : κ * (cg / 4 * B - (Cgl + Z) / 2) ≤ P.trG K x hx n u :=
    (mul_le_mul_of_nonneg_left hkey hκ.le).trans h1n
  -- `B ≥ (2l^d)⁻¹∑(Δu)²J`
  have hJB : (2 * l ^ d)⁻¹ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a ≤ B := by
    rw [inv_mul_le_iff₀ (by positivity), hBdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← hδe a]
    have := mul_le_mul_of_nonneg_left (hJn a) (sq_nonneg (θ a - P.θ0 a))
    nlinarith
  have hc4 : 0 ≤ κ * (cg / 4) := by positivity
  have := mul_le_mul_of_nonneg_left hJB hc4
  have e : κ * (cg / 4) * (2 * l ^ d)⁻¹ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a =
      κ * (cg / 4) * ((2 * l ^ d)⁻¹ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a) := by ring
  rw [e]
  nlinarith

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower GaussianLean.Skeleton.LK

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}

/-- **`cor:verify`(d), known smoothness, from the paper's assumptions**: on quasi-uniform designs (`K_n → ∞` distinct
points in a bounded `D` with nonempty interior, fill distance `≤ CK_n^{-1/d}`), with `ass:ellip` and
`ass:scorebounds` (fields of `P`), `ass:nlnondeg` (`2γ_a ≤ d`, `|∇s_a| ≤ Cw_{γ_a+1}`, `hbl`, `hgr`), slow variation of
`f₀`, and `ass:nlglobal` (noise absent: `ω`-gradients of `log f_ϑ` at every `ϑ ∈ Θ`, `hLd`/`hLdiff`, and the
integral condition `hglob`), Assumption `ass:info` (`InfoAss`) and Assumption `ass:ident` (`HK`) hold. -/
theorem cor_verify_d (hd : 1 ≤ d) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (hslow : SlowVar fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc b ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ b, v b * P.sc b ω) ^ 2)
    (Lω : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : EuclideanSpace ℝ (Fin d), ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : EuclideanSpace ℝ (Fin d), ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) K', wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) K', P.rTh θ ω ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, x n j ∈ D) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
      HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
        (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  have hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKt
  have hB := P.quident_b_concrete hd hγd hslow hΘU hθ0 Lω hLd hLdiff hglob hx hDi hK hfill
  exact cor_verify_d_quPb P hx hd hKt hγd hΘU hslow hdiff hgrad hbl hgr hDb hDi hxD hfill hB

end MLEJets.Bridge
