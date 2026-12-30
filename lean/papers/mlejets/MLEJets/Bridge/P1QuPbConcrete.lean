import MLEJets.Constr3Concrete
import MLEJets.NlPbConcrete
import MLEJets.Bridge.P1CorVerifyGrid
import MLEJets.Bridge.P1CorVerifyDBessel

/-!
# `cor:verify`(d): the inputs `QuPbInputs` of `prop:quorders` on the concrete noiseless model (Construction 3)

Paper: `supp/part1.tex`, *Construction 3 on quasi-uniform designs* and the proof of `prop:quorders` (*Lower bound*):
`lem:tv-sum`(d) with `lem:quclose`(c) at `K = ε/h`, `η = ½`, the error bookkeeping of `E_lat`, `E_diag` and the band
`1 ≤ |ω| ≤ ρ`.

General:
* `bSqP_le_ball`: `b_γ(K)² ≤ ∫_{|ω|<2K}w_γ²`.
* `ball_scale_le_bSqP`: `∫_{|ω|<lR}w_γ² ≤ l^d(V_γ + b_γ(R)²)` for `l, R ≥ 1` (`setIntegral_ball_scale`).
* `bSqP_logRho_ratio_scaled`: `b_γ(ρ_n)²/b_γ(εy_n)² → 0` for `ρ_n = max(2, log y_n)`, `y_n → ∞`, fixed `ε ∈ (0,1]`
  (`bSqP_logRho_ratio` and the scaling bound).
* `EdiagC_eps_eq`: `E_diag(τ, ε') = E_diag(√(τ²+ε'²), 0)`; this lets `nl_err_le` (stated for `ε'ₙ → 0`) absorb the
  constant closeness `ε'` of Construction 3 into the `τ²` term.

Paper-specific:
* **`P1ScoreFamily.quPbInputs_concrete`**: `QuPbInputs (Iθ) (Jm) Q Sfull Sfull τ ε₀` on the concrete noiseless model,
  from the paper's assumptions (`ass:nlnondeg`-type nondegeneracy `hbl`, `hgr`; power bounds on `f₀` and the scores,
  which are fields of the family; `SlowVar f₀`; `|∇s_a| ≤ Cw_{γ_a+1}`; `γ_a ≤ d/2`; quasi-uniform designs).
  - Parametrisation: the parameter `ϵ` of `QuPbInputs` is the paper's `ϵ` of Construction 3, i.e. the construction
    runs at `K_n = ε/h_n` with `ε = ϵ^{1/β}` (`Aε^{2β} = Aϵ²`), so `ε'² = Cϵ²`.
  - `Q ϵ n v = ∑_a v_a²b_a(K_n)²`, `Sfull ϵ n v = ∫_{1≤|ω|≤K_n}s_v²`, inner radius `ρ_n = max(2, log h_n⁻¹)`
    (independent of `ϵ`, so that the constant `A` of `constr3HypC_concrete` is uniform).
  - `pb` is `constr3_pb_lower` + `nl_err_le` (via `EdiagC_eps_eq`) + `nl_band_le`; `gram` is `hbl`, `hgr`;
    `qN` is `J_{n,a} ≤ 2l^d b_a(K_n)²` (`ball_scale_le_bSqP`).
* **`cor_verify_d_quPb`**: `cor:verify`(d) on the concrete model with `QuPbInputs` derived; the one remaining input is
  step (b) of `prop:quident`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set Metric GaussianLean GaussianLean.R1 MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma wP_sq_eq_wN_sq (γ : ℝ) (ω : E) : wP γ ω ^ 2 = wN γ ‖ω‖ ^ 2 := by
  simp only [wP, wN, abs_norm]

/-- `b_γ(K)² ≤ ∫_{|ω|<2K}w_γ²`. -/
lemma bSqP_le_ball {γ : ℝ} (hγ : 0 ≤ γ) {K : ℝ} (hK : 0 < K) :
    bSqP d γ K ≤ ∫ ω in ball (0 : E) (2 * K), wN γ ‖ω‖ ^ 2 := by
  unfold bSqP
  simp_rw [wP_sq_eq_wN_sq]
  refine setIntegral_mono_set (integrableOn_wN_sq_ball γ hγ _) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun ω (hω : ω ∈ (closedAnnulus 1 K : Set E)) => ?_)
  show ω ∈ ball (0 : E) (2 * K)
  rw [mem_ball_zero_iff]; linarith [hω.2]

/-- `∫_{|ω|<lR}w_γ² ≤ l^d(V_γ + b_γ(R)²)`, `V_γ = ∫_{|ω|≤1}w_γ²`, for `l, R ≥ 1`. -/
lemma ball_scale_le_bSqP {γ : ℝ} (hγ : 0 ≤ γ) {l R : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R) :
    ∫ ω in ball (0 : E) (l * R), wN γ ‖ω‖ ^ 2 ≤
      l ^ d * ((∫ ω in (closedAnnulus 0 1 : Set E), wP γ ω ^ 2) + bSqP d γ R) := by
  refine (setIntegral_ball_scale hγ hl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnn : ∀ ω : E, 0 ≤ wP γ ω ^ 2 := fun ω => sq_nonneg _
  have hint : IntegrableOn (fun ω : E => wP γ ω ^ 2) (closedAnnulus 0 R) := by
    simp_rw [wP_sq]; exact integrableOn_wpow_closedAnnulus _ _ _ _
  have h1 : ∫ ω in ball (0 : E) R, wN γ ‖ω‖ ^ 2 ≤ ∫ ω in (closedAnnulus 0 R : Set E), wP γ ω ^ 2 := by
    simp_rw [← wP_sq_eq_wN_sq]
    refine setIntegral_mono_set hint (Eventually.of_forall hnn) (Eventually.of_forall fun ω hω => ?_)
    have := mem_ball_zero_iff.1 hω
    exact ⟨norm_nonneg _, this.le⟩
  exact h1.trans (setIntegral_closedAnnulus_split_le volume hnn hint zero_le_one hR)

/-- **The band ratio at a scaled outer radius**: for `y_n → ∞`, `ρ_n = max(2, log y_n)` and fixed `ε ∈ (0,1]`,
`b_γ(ρ_n)²/b_γ(εy_n)² → 0` (`0 ≤ γ ≤ d/2`). -/
theorem bSqP_logRho_ratio_scaled (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {y : ℕ → ℝ}
    (hy : Tendsto y atTop atTop) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun n => bSqP d γ (max 2 (Real.log (y n))) / bSqP d γ (ε * y n)) atTop (𝓝 0) := by
  have h0 := bSqP_logRho_ratio hd hγ hγd hy
  set l : ℝ := 2 / ε
  have hl : 1 ≤ l := by rw [le_div_iff₀ hε]; linarith
  set V : ℝ := ∫ ω in (closedAnnulus 0 1 : Set E), wP γ ω ^ 2
  set c : ℝ := 2 * l ^ d
  have hc : 0 < c := by positivity
  have hεy : Tendsto (fun n => ε * y n) atTop atTop := hy.const_mul_atTop hε
  have hbT := (bSqP_tendsto_atTop hd hγ hγd).comp hεy
  have h1 := h0.const_mul c
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
      (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
  · filter_upwards [hεy.eventually_ge_atTop 1, hbT.eventually_ge_atTop (max V 1)] with n hn hbn
    simp only [Function.comp] at hbn
    have hb1 : 1 ≤ bSqP d γ (ε * y n) := (le_max_right _ _).trans hbn
    have hbV : V ≤ bSqP d γ (ε * y n) := (le_max_left _ _).trans hbn
    have hy0 : 0 < y n := by
      by_contra h; push Not at h; nlinarith
    -- `b(y) ≤ ∫_{|ω|<2y} = ∫_{|ω|<l(εy)} ≤ l^d(V + b(εy)) ≤ c b(εy)`
    have hby : bSqP d γ (y n) ≤ c * bSqP d γ (ε * y n) := by
      have e : 2 * y n = l * (ε * y n) := by simp only [l]; field_simp
      have := (bSqP_le_ball (d := d) hγ hy0).trans
        (le_of_eq_of_le (by rw [e]) (ball_scale_le_bSqP (d := d) hγ hl hn))
      simp only [c]; nlinarith [pow_pos (by linarith : (0 : ℝ) < l) d]
    have hnum : 0 ≤ bSqP d γ (max 2 (Real.log (y n))) :=
      setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    have hbyp : 0 < bSqP d γ (y n) := by
      have := ((bSqP_tendsto_atTop hd hγ hγd).comp hy)
      by_contra h; push Not at h
      -- `b(y) ≥ b(εy) ≥ 1` by monotonicity of the annulus
      have hm : bSqP d γ (ε * y n) ≤ bSqP d γ (y n) := by
        rw [bSqP_eq, bSqP_eq]
        refine setIntegral_mono_set (integrableOn_wpow_closedAnnulus _ _ _ _)
          (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall fun ω hω => ?_)
        exact ⟨hω.1, hω.2.trans (by nlinarith)⟩
      linarith
    rw [div_le_iff₀ (by linarith)]
    have hr : 0 ≤ bSqP d γ (max 2 (Real.log (y n))) / bSqP d γ (y n) := div_nonneg hnum hbyp.le
    calc bSqP d γ (max 2 (Real.log (y n))) =
        bSqP d γ (max 2 (Real.log (y n))) / bSqP d γ (y n) * bSqP d γ (y n) := by field_simp
      _ ≤ bSqP d γ (max 2 (Real.log (y n))) / bSqP d γ (y n) * (c * bSqP d γ (ε * y n)) :=
          mul_le_mul_of_nonneg_left hby hr
      _ = _ := by ring

/-- `E_diag(τ, ε') = E_diag(√(τ²+ε'²), 0)`. -/
lemma EdiagC_eps_eq (C R τ ε' ρ K : ℝ) (m o : E → ℝ) :
    EdiagC d C R τ ε' ρ K m o = EdiagC d C R (Real.sqrt (τ ^ 2 + ε' ^ 2)) 0 ρ K m o := by
  unfold EdiagC
  rw [Real.sq_sqrt (by positivity)]
  simp

end MLEJets.Part1Lower

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma DrE_one_zero_gen (n : ℕ) (η : N) (ω : E) (a : Fin q) :
    P.DrE one n 0 η ω (Pi.single a 1) =
      Real.exp (P.ℓ P.θ0 η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) * P.Dℓ P.θ0 η ω (Pi.single a 1) := by
  rw [DrE_single, p3Loc_zero]; simp [one]

lemma DrE_one_integrable_gen (n : ℕ) (η : N) (a : Fin q) :
    Integrable fun ω : E => P.DrE one n 0 η ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  obtain ⟨ε, hε, C, hC⟩ := P.locDom P.θ0 η
  have heq : (fun ω : E => P.DrE one n 0 η ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)) =
      fun ω => P.Dℓ P.θ0 η ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 η ω) := by
    funext ω
    rw [DrE_one_zero_gen]
    field_simp
  rw [heq]
  refine ((P.integrable_exp P.θ0 η).const_mul C).mono'
    ((P.measD _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((hC P.θ0 (mem_ball_self hε) ω).2 a) (Real.exp_pos _).le

lemma DrE_one_meas_gen (n : ℕ) (η : N) (a : Fin q) :
    Measurable fun ω : E => P.DrE one n 0 η ω (Pi.single a 1) := by
  simp_rw [DrE_one_zero_gen]
  exact ((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).mul (P.measD _ _ _)

set_option maxHeartbeats 4000000 in
/-- **`QuPbInputs` on the concrete noiseless model** (Construction 3 at `K_n = ε/h_n`, `ε = ϵ^{1/β}`), from the
paper's assumptions; see the module docstring. -/
theorem quPbInputs_concrete (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.sc b ω) ^ 2)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hDi : (interior D).Nonempty)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ (Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ) (τ : ℝ → ℝ) (ε₀ : ℝ),
      Part1Partials.QuPbInputs (P.Iθ K x hx) (P.Jm K) Q Sfull (fun ε _ => Sfull ε) τ ε₀ := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set β : ℝ := P.s / 2 with hβdef
  have h2β : 2 * β = P.s := by ring
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact P.s_gt
  have hβ0 : 0 < β := by linarith
  set C := P.cov K x one with hCdef
  have hflo : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω := fun ω => by rw [h2β]; exact P.lo ω
  have hfup : ∀ ω : E, C.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by rw [h2β]; exact P.hi ω
  have hC0 : 0 < P.C0 := P.C0_pos
  have hf : DensityRatio C.f0 (P.C0 / P.c0) (2 * β) :=
    densityRatio_of_power P.c0_pos hβ0.le C.f0_meas hflo hfup
  have heven : ∀ ω : E, C.f0 (-ω) = C.f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  have hsenv : ∀ b (ω : E), |P.sc b ω| ≤ P.Cℓ * wP (P.γ b) ω := fun b ω => by
    simpa only [wN, wP, abs_norm] using P.sc_abs_le b ω
  have hsm : ∀ b, Measurable (P.sc b) := P.sc_meas
  have hseven : ∀ b (ω : E), P.sc b (-ω) = P.sc b ω := P.sc_even
  have hDs : ∀ n b (ω : E), P.DrE one n 0 C.η0 ω (Pi.single b 1) = P.sc b ω := fun n b ω =>
    P.DrE_one_truth n b ω
  have hdri : ∀ n η a, Integrable fun ω : E => P.DrE one n 0 η ω (Pi.single a 1) * C.f0 ω :=
    fun n η a => P.DrE_one_integrable_gen n η a
  have hdrm : ∀ n η a, Measurable fun ω : E => P.DrE one n 0 η ω (Pi.single a 1) :=
    fun n η a => P.DrE_one_meas_gen n η a
  obtain ⟨Cg, hCg⟩ := hgrad
  obtain ⟨C₀, Cs, hC₀, henv'⟩ := envSys_pow_of_grad (s := P.sc) hdiff P.Cℓ_nonneg hsenv hCg
    (fun b => ⟨P.γ_nonneg b, by linarith [hγd b]⟩)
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
  -- the LPR degree
  obtain ⟨m, hm⟩ := exists_nat_gt (β + d)
  have hβm : 2 * β + d < 2 * (m : ℝ) + 2 := by linarith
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
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y (hK₂D hy)
    refine ⟨i, hi.trans ?_⟩
    simp only [h, Km, max_eq_left hn1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  -- `Ch'/h_n = Km_n^{1/d}`
  have hCh_h : ∀ n, Ch' / h n = Km n ^ ((d : ℝ)⁻¹) := fun n => by
    simp only [h]
    rw [Real.rpow_neg (hKm0 n).le, one_div]
    field_simp
  -- the inner radius `ρ_n = max(2, log h_n⁻¹)`, independent of `ϵ`
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log ((h n)⁻¹))
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => le_trans (by norm_num) (le_max_left _ _)
  have hρT : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hinv)
  -- Construction 3 and its lower bound
  obtain ⟨A, Cq, γG, hA0, hCq, hγG, H3⟩ := constr3HypC_concrete C hd P.c0_pos hC0 hβ hflo hfup heven hχ hne h1 a0
    hL hsupp hK₂ m hβm P.sc P.γ P.γ_nonneg hγd P.Cℓ_nonneg hsenv hsm hseven hC₀ hx h hh hh0 hfill' (P.DrE one) ρ
    hdri hDs
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hlow⟩ := constr3_pb_lower C hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)
    hdrm hdri P.sc P.γ C₀ hsm hf hslow hχ hne a0 hL hsupp h1 (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs
  obtain ⟨C', hC', herr⟩ := nl_err_le hd0 P.γ (fun a => ⟨P.γ_nonneg a, hγd a⟩) (C₀ := C₀) hCc hCb
  -- constants
  set Cε : ℝ := (Cq * (P.Cℓ / C₀)) ^ 2 * A with hCεdef
  have hCε : 0 ≤ Cε := by positivity
  set Bq : ℝ := 4 * (1 + Real.sqrt γG) * (Real.sqrt A + 1) with hBqdef
  have hBq : 0 < Bq := by positivity
  set ε₀ : ℝ := min ((1 / 2 : ℝ) ^ β) (1 / Bq) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  set τf : ℝ → ℝ := fun R => tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R
  set Q : ℝ → ℕ → (Fin q → ℝ) → ℝ := fun ϵ n v => ∑ a, v a ^ 2 * bSqP d (P.γ a) (ϵ ^ (1 / β) / h n)
  set Sf : ℝ → ℕ → (Fin q → ℝ) → ℝ := fun ϵ n v =>
    ∫ ω in (closedAnnulus 1 (ϵ ^ (1 / β) / h n) : Set E), (∑ b, v b * P.sc b ω) ^ 2
  -- facts at a fixed `ϵ ∈ (0, ε₀]`
  have hεfacts : ∀ ϵ : ℝ, 0 < ϵ → ϵ ≤ ε₀ →
      0 < ϵ ^ (1 / β) ∧ ϵ ^ (1 / β) ≤ 1 / 2 ∧ (ϵ ^ (1 / β)) ^ (2 * β) = ϵ ^ 2 ∧
        Real.sqrt A * ϵ ≤ 1 / 4 ∧ 2 * (1 + Real.sqrt γG) * (Real.sqrt A * ϵ) ≤ 1 := by
    intro ϵ hϵ hϵ0
    have hϵa : ϵ ≤ (1 / 2 : ℝ) ^ β := hϵ0.trans (min_le_left _ _)
    have hϵb : ϵ ≤ 1 / Bq := hϵ0.trans (min_le_right _ _)
    refine ⟨Real.rpow_pos_of_pos hϵ _, ?_, ?_, ?_, ?_⟩
    · calc ϵ ^ (1 / β) ≤ ((1 / 2 : ℝ) ^ β) ^ (1 / β) :=
            Real.rpow_le_rpow hϵ.le hϵa (by positivity)
        _ = 1 / 2 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hβ0.ne', Real.rpow_one]
    · rw [← Real.rpow_mul hϵ.le, show 1 / β * (2 * β) = 2 by field_simp, Real.rpow_two]
    · have hsA := Real.sqrt_nonneg A
      have hsG := Real.sqrt_nonneg γG
      have h4 : Real.sqrt A * ϵ ≤ (Real.sqrt A + 1) * (1 / Bq) :=
        mul_le_mul (by linarith) hϵb hϵ.le (by positivity)
      have : (Real.sqrt A + 1) * (1 / Bq) ≤ 1 / 4 := by
        rw [hBqdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · have hsA := Real.sqrt_nonneg A
      have hsG := Real.sqrt_nonneg γG
      have h4 : Real.sqrt A * ϵ ≤ (Real.sqrt A + 1) * (1 / Bq) :=
        mul_le_mul (by linarith) hϵb hϵ.le (by positivity)
      have e : 2 * (1 + Real.sqrt γG) * ((Real.sqrt A + 1) * (1 / Bq)) = 1 / 2 := by
        rw [hBqdef]; field_simp; ring
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * (1 + Real.sqrt γG))
      linarith
  have hKpT : ∀ ϵ : ℝ, 0 < ϵ → Tendsto (fun n => ϵ ^ (1 / β) / h n) atTop atTop := fun ϵ hϵ =>
    (hinv.const_mul_atTop (Real.rpow_pos_of_pos hϵ _)).congr fun n => (div_eq_mul_inv _ _).symm
  have hρK : ∀ ϵ : ℝ, 0 < ϵ → ∀ ρ₀ : ℝ, ∀ᶠ n in atTop, ρ₀ < ρ n ∧ ρ n ≤ ϵ ^ (1 / β) / h n := by
    intro ϵ hϵ ρ₀
    have hεp := Real.rpow_pos_of_pos hϵ (1 / β)
    have hlo := (Real.isLittleO_log_id_atTop.bound hεp)
    filter_upwards [hρT.eventually_gt_atTop ρ₀, (hKpT ϵ hϵ).eventually_ge_atTop 2, hinv.eventually hlo,
      hinv.eventually_gt_atTop 0] with n hn hn2 hn3 hn4
    refine ⟨hn, max_le hn2 ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hn4] at hn3
    rw [div_eq_mul_inv]
    exact (le_abs_self _).trans hn3
  have hbT : ∀ ϵ : ℝ, 0 < ϵ → ∀ a, Tendsto (fun n => bSqP d (P.γ a) (ϵ ^ (1 / β) / h n)) atTop atTop :=
    fun ϵ hϵ a => (bSqP_tendsto_atTop hd0 (P.γ_nonneg a) (hγd a)).comp (hKpT ϵ hϵ)
  refine ⟨Q, Sf, τf, ε₀, ⟨hε₀, ?_, tauR_taper_tendsto hχ _, ?_, ?_, ?_, ?_⟩⟩
  · -- `pb`
    refine ⟨κ, C' * q * max 1 Cε, hκ, by positivity, fun ϵ hϵ hϵ0 R hR η hη0 hη1 => ?_⟩
    obtain ⟨hεp, hε2, hpow, hsA4, hU1⟩ := hεfacts ϵ hϵ hϵ0
    set ε : ℝ := ϵ ^ (1 / β) with hεdef
    have hsq : Real.sqrt (A * ε ^ (2 * β)) = Real.sqrt A * ϵ := by
      rw [hpow, Real.sqrt_mul hA0, Real.sqrt_sq hϵ.le]
    have hAε : A * ε ^ (2 * β) ≤ 1 / 16 := by
      have h0 : 0 ≤ Real.sqrt A * ϵ := by positivity
      have : Real.sqrt (A * ε ^ (2 * β)) ^ 2 = A * ε ^ (2 * β) := Real.sq_sqrt (by positivity)
      rw [hsq] at this
      nlinarith
    obtain ⟨k, e, he, Wh', hC3⟩ := H3 ε hεp hε2 hAε
    rw [hsq] at hC3
    set ε' : ℝ := Cq * (P.Cℓ / C₀) * (Real.sqrt A * ϵ) with hε'def
    have hε'2 : ε' ^ 2 = Cε * ϵ ^ 2 := by
      rw [hε'def, hCεdef, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA0]; ring
    set τ2 : ℝ := Real.sqrt (τf R ^ 2 + ε' ^ 2)
    have hτ2 : τ2 ^ 2 ≤ max 1 Cε * (τf R ^ 2 + ϵ ^ 2) := by
      rw [Real.sq_sqrt (by positivity), hε'2]
      have h1' : τf R ^ 2 ≤ max 1 Cε * τf R ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
      have h2' : Cε * ϵ ^ 2 ≤ max 1 Cε * ϵ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith
    have hbig : ∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n :=
      hρT.eventually_ge_atTop _
    have hfixn := hlow k e he Wh' (fun n => ε / h n) ρ (fun _ => ε')
      (fun _ => 2 * (1 + Real.sqrt γG) * (Real.sqrt A * ϵ)) hC3 (fun _ => by positivity)
      (Eventually.of_forall fun _ => hU1) (Eventually.of_forall fun n v => henv' _ v) R η (by linarith) hη0 hη1
      hbig
    obtain ⟨o, ho, herrn⟩ := herr (fun n => ε / h n) (fun _ => 0) ρ (√d * (2 * Real.pi / L)) R η τ2
      (hKpT ϵ hϵ) tendsto_const_nhds (by positivity) (hρK ϵ hϵ _) hρ1 hη0 hη1
    obtain ⟨oB, hoB, hband⟩ := nl_band_le hd0 P.γ (fun a => ⟨P.γ_nonneg a, hγd a⟩) P.sc
      (fun a ω _ => hsenv a ω) (hKpT ϵ hϵ) (ρ := ρ) (fun a => by
        have := bSqP_logRho_ratio_scaled hd0 (P.γ_nonneg a) (hγd a) hinv hεp (by linarith)
        refine this.congr fun n => ?_
        show _ = bSqP d (P.γ a) (ρ n) / bSqP d (P.γ a) (ε / h n)
        rw [div_eq_mul_inv ε])
    refine ⟨fun n => o n + oB n, by simpa using ho.add hoB, ?_⟩
    filter_upwards [hfixn, herrn, hband, hρK ϵ hϵ 0, eventually_all.2 fun a => (hbT ϵ hϵ a).eventually_gt_atTop 0]
      with n hf1 hf2 hf3 hρn hbn v
    set g : E → ℝ := fun ω => ∑ b, v b * P.sc b ω
    have hgm : Measurable g := Finset.measurable_sum _ fun b _ => (hsm b).const_mul _
    have hgb : ∀ ω, |g ω| ≤ ∑ b, |v b| * P.Cℓ := fun ω => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((hsenv b ω).trans ?_) (abs_nonneg _)
      have := wP_nonneg (P.γ b) ω
      have : wP (P.γ b) ω ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (by linarith [P.γ_nonneg b])
      nlinarith [P.Cℓ_nonneg]
    have hint : IntegrableOn (fun ω => g ω ^ 2) (closedAnnulus 1 (ε / h n) : Set E) := by
      refine Measure.integrableOn_of_bounded (M := (∑ b, |v b| * P.Cℓ) ^ 2)
        ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 (ε / h n) : Set E)) =>
          (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) (ε / h n)))).trans_lt
            measure_closedBall_lt_top).ne
        (hgm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω) 2
    have hsplit := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (g ω)) hint (hρ1 n) hρn.2
    have hBd0 : 0 ≤ ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2 :=
      setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    have h2 := hf2 v
    have h3 := hf3 v
    have h1' := hf1 v
    rw [EdiagC_eps_eq] at h1'
    simp only [Q, Sf]
    set X := ∫ ω in (closedAnnulus (ρ n) (ε / h n) : Set E), g ω ^ 2
    set Bd := ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2
    set Sfn := ∫ ω in (closedAnnulus 1 (ε / h n) : Set E), g ω ^ 2
    set B := ∑ a, v a ^ 2 * bSqP d (P.γ a) (ε / h n)
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hbn a).le
    set El := ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (ε / h n) 0 (powM C₀ (fun b => |v b|) P.γ)
      (powO C₀ (fun b => |v b|) P.γ)
    set Ed := EdiagC d Cb R τ2 0 (ρ n) (ε / h n) (powM C₀ (fun b => |v b|) P.γ) (powO C₀ (fun b => |v b|) P.γ)
    have hηi : 0 ≤ η⁻¹ := inv_nonneg.2 hη0.le
    have hT : η⁻¹ * (C' * q) * τ2 ^ 2 * B ≤ η⁻¹ * (C' * q * max 1 Cε) * (τf R ^ 2 + ϵ ^ 2) * B := by
      have : η⁻¹ * (C' * q) * τ2 ^ 2 ≤ η⁻¹ * (C' * q * max 1 Cε) * (τf R ^ 2 + ϵ ^ 2) := by
        calc η⁻¹ * (C' * q) * τ2 ^ 2 ≤ η⁻¹ * (C' * q) * (max 1 Cε * (τf R ^ 2 + ϵ ^ 2)) :=
              mul_le_mul_of_nonneg_left hτ2 (by positivity)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right this hB0
    have hη' : 0 ≤ 1 - η := by linarith
    have e1 : (1 - η) * Sfn ≤ (1 - η) * Bd + (1 - η) * X := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hη'
    have e2 : (1 - η) * Bd ≤ Bd := by nlinarith
    have hkey : (1 - η) * Sfn - (η⁻¹ * (C' * q * max 1 Cε) * (τf R ^ 2 + ϵ ^ 2) + (o n + oB n)) * B ≤
        (1 - η) * (X - El) - η⁻¹ * Ed := by
      have e3 : (η⁻¹ * (C' * q * max 1 Cε) * (τf R ^ 2 + ϵ ^ 2) + (o n + oB n)) * B =
          η⁻¹ * (C' * q * max 1 Cε) * (τf R ^ 2 + ϵ ^ 2) * B + o n * B + oB n * B := by ring
      have e4 : (η⁻¹ * (C' * q) * τ2 ^ 2 + o n) * B = η⁻¹ * (C' * q) * τ2 ^ 2 * B + o n * B := by ring
      rw [e3]
      have e5 : (1 - η) * (X - El) - η⁻¹ * Ed = (1 - η) * X - ((1 - η) * El + η⁻¹ * Ed) := by ring
      rw [e5]
      linarith
    have hI : P.Iθ K x hx n = (C.toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).info n C.η0 := rfl
    rw [hI]
    calc κ / 2 * ((1 - η) * Sfn - (η⁻¹ * (C' * q * max 1 Cε) * (τf R ^ 2 + ϵ ^ 2) + (o n + oB n)) * B)
        ≤ κ / 2 * ((1 - η) * (X - El) - η⁻¹ * Ed) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ _ := by linarith
  · -- `band` (absorbed into `pb`)
    exact fun ϵ _ _ R _ => ⟨0, Eventually.of_forall fun n v => by simp⟩
  · -- `gram` (`ass:nlnondeg`)
    obtain ⟨cb, hcb, hbl'⟩ := hbl
    obtain ⟨lam, hlam, hgr'⟩ := hgr
    refine ⟨lam * cb / 2, by positivity, fun ϵ hϵ _ => ?_⟩
    filter_upwards [(hKpT ϵ hϵ).eventually hbl', (hKpT ϵ hϵ).eventually hgr'] with n hb hg v
    refine le_trans ?_ (hg v)
    simp only [Q]
    rw [show 2 * (lam * cb / 2) = lam * cb by ring, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hlam.le
    rw [bSqP_eq]
    have := mul_le_mul_of_nonneg_left (hb j) (sq_nonneg (v j))
    nlinarith
  · -- `qdiv`
    intro ϵ hϵ _ Cd
    filter_upwards [eventually_all.2 fun a => (hbT ϵ hϵ a).eventually_ge_atTop Cd] with n hn v
    simp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_comm Cd]
    exact mul_le_mul_of_nonneg_left (hn a) (sq_nonneg _)
  · -- `qN`: `J_{n,a} ≤ 2l^d b_a(ε/h_n)²`
    intro ϵ hϵ hϵ0
    obtain ⟨hεp, -, -, -, -⟩ := hεfacts ϵ hϵ hϵ0
    set ε : ℝ := ϵ ^ (1 / β)
    set l : ℝ := max 1 (Ch' / ε)
    have hl : 1 ≤ l := le_max_left _ _
    have hld : 0 < l ^ d := pow_pos (by linarith) d
    refine ⟨(2 * l ^ d)⁻¹, by positivity, ?_⟩
    filter_upwards [(hKpT ϵ hϵ).eventually_ge_atTop 1, eventually_all.2 fun a => (hbT ϵ hϵ a).eventually_ge_atTop
      (∫ ω in (closedAnnulus 0 1 : Set E), wP (P.γ a) ω ^ 2), hK.eventually_ge_atTop 1] with n hn1 hnV hK1 v
    have hJ : ∀ a, P.Jm K n a ≤ 2 * l ^ d * bSqP d (P.γ a) (ε / h n) := fun a => by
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
    simp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_left (hJ a) (sq_nonneg (v a))
    rw [inv_mul_le_iff₀ (by positivity)]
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

/-- **`cor:verify`(d) on the concrete model, with `QuPbInputs` derived** (Construction 3, `quPbInputs_concrete`).
Designs: `K_n → ∞` distinct points in a bounded `D` with nonempty interior and fill distance `≤ C K_n^{-1/d}`
(`ass:quasi`, first part). Score symbols: `ass:nlnondeg` (`hbl`, `hgr`, `|∇s_a| ≤ Cw_{γ_a+1}`, `2γ_a ≤ d`), slow
variation of `f₀`. The one remaining input is step (b) of `prop:quident`, `tr(E²) ≥ c₁∑_a(Δ_au_a)²J_{n,a} - C₁`
(Construction 3 applied to `r_ϑ = f_ϑ/f₀ - 1` with `prop:kl-ID` and `ass:nlglobal`). -/
theorem cor_verify_d_quPb (hd : 1 ≤ d) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hΘU : Θ ⊆ P.U)
    (hslow : SlowVar fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc b ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ b, v b * P.sc b ω) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, x n j ∈ D) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c₁ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a - C₁ ≤ P.trG K x hx n u) :
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
      HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
        (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  have hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKt
  obtain ⟨Q, Sf, τ, ε₀, hpb⟩ :=
    P.quPbInputs_concrete hd hγd hslow hdiff hgrad hbl hgr hx hDi hK hfill
  exact cor_verify_d_bessel P hx hd hKt hγd hΘU hDb hxD hpb hB

end MLEJets.Bridge
