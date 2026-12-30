import MLEJets.NlOrdersDesign
import MLEJets.Bridge.K2s.Constr2Noise

/-! Generated (version 51m): the theorems of `NlOrdersDesign.lean` used by the
sharp boundary-order clause of `thm:part2`(a)(iii) (`noisy_jet_sharp_design`, `noisy_effInfo_sharp_design`),
restated WITHOUT distinct locations (names `…_S51`): the injectivity hypothesis is replaced by `(hx : True)`; it was
only used for the whitening of the separated LPR sub-design of `constr2HypCN_concrete`, whose injectivity follows from
the separation. Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge.P1ScoreFamily
open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`NlPbInputs` on `ass:design` designs** (`menv = b₂`, `K'_n = h_n^{-d/(2β)}`; cf. `noisy_nlPbInputs`; `NlPbInputs` with `menv = b₂`, `B(v) = ∑v_a²b_a(K'_n)²`,
`S = ∫_{1≤|ω|≤K'_n}s_v²`), from the paper's assumptions (see the module docstring). -/
theorem noisy_nlPbInputs_design_S51 (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (henv : ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (S : Set E) (vj : Fin q → ℝ),
      EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
        (powM C₀ (fun b => |vj b|) P.γ) (powO C₀ (fun b => |vj b|) P.γ) Cs)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : True)
    (hdes : AssDesign D x) (hKn : ∀ᶠ n in atTop, 0 < K n) :
    ∃ Kp : ℕ → ℝ, Tendsto Kp atTop atTop ∧
      (∃ oh : ℕ → ℝ, Tendsto oh atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, (d : ℝ) / P.s * ((1 / (d : ℝ) - oh n) * Real.log n) ≤ Real.log (Kp n)) ∧
      ∃ (Sf : ℕ → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ),
        NlPbInputs (P.rawInfo K x σ0sq) (Fin.last q) (fun n => Fin.lastCases (0 : ℝ) fun j => bSqP d (P.γ j) (Kp n))
          (fun n => Fin.lastCases (0 : ℝ) fun j => bSqP d (P.γ j) (Kp n)) Sf (fun _ => Sf) τ := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set β : ℝ := P.s / 2 with hβdef
  have h2β : 2 * β = P.s := by ring
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact P.s_gt
  have hβ0 : 0 < β := by linarith
  obtain ⟨C₀, Cs, hC₀, henv'⟩ := henv
  -- the density
  have hflo : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ (P.cov K x fun _ _ => 1).f0 ω := fun ω => by
    rw [h2β]; exact P.lo ω
  have hfup : ∀ ω : E, (P.cov K x fun _ _ => 1).f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [h2β]; exact P.hi ω
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-P.s) := by positivity
    nlinarith [P.c0_pos]
  have hf : DensityRatio (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω)) (P.C0 / P.c0) (2 * β) :=
    densityRatio_of_power P.c0_pos hβ0.le (Real.measurable_exp.comp (P.meas _ _)) hflo hfup
  have heven : ∀ ω : E, (P.cov K x fun _ _ => 1).f0 (-ω) = (P.cov K x fun _ _ => 1).f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  -- the scores
  have hsenv : ∀ b (ω : E), |P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)| ≤ P.Cℓ * wP (P.γ b) ω := fun b ω => by
    have := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem b ω
    simpa only [wN, wP, abs_norm] using this
  have hsm : ∀ b, Measurable fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) := fun b => P.measD _ _ _
  have hseven : ∀ b (ω : E), P.Dℓ P.θ0 P.η0 (-ω) (Pi.single b 1) = P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) :=
    fun b ω => by rw [P.Dℓ_even]
  have hDs : ∀ n b (ω : E), P.DrE (fun _ _ => 1) n 0 (P.cov K x fun _ _ => 1).η0 ω (Pi.single b 1) =
      P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) := fun n b ω => by
    show P.DrE (fun _ _ => 1) n 0 P.η0 ω (Pi.single b 1) = _
    rw [DrE_one_zero, div_self (Real.exp_pos _).ne', one_mul]
  have hdri : ∀ n η a, Integrable fun ω : E =>
      P.DrE (fun _ _ => 1) n 0 η ω (Pi.single a 1) * (P.cov K x fun _ _ => 1).f0 ω :=
    fun n η a => P.DrE_one_integrable n η a
  -- the taper
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c (r := ε / 4) (by positivity)
  set K₂ : Set E := closedBall c (ε / 2)
  have hK₂D : K₂ ⊆ D := (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hK₂ : tsupport χ ⊆ interior K₂ :=
    hχs.trans ((ball_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨a0, L, hL, hcube⟩ := GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 L := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c, by rw [hχc]; exact one_ne_zero⟩
  -- the LPR degree
  obtain ⟨m, hmd, hβm, ham⟩ := exists_lpr_degree hβ
  -- the design scale on `K₂` (`ass:design`): `h_n = max(h_n(K₂), (n+1)^{-2})`, `K'_n = h_n^{-d/(2β)}` (`M = 1`)
  have hK₂c : IsCompact K₂ := isCompact_closedBall _ _
  have hK₂i : K₂ ⊆ interior D := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨oh, hoh, hfb⟩ := hdes K₂ hK₂c hK₂i
  set h : ℕ → ℝ := fun n => max (fillDist K₂ (x n)) (((n : ℝ) + 1) ^ (-(2 : ℝ))) with hh_def
  have hh : ∀ n, 0 < h n := fun n => lt_max_of_lt_right (by positivity)
  have hhb : ∀ᶠ n in atTop, h n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n) := by
    filter_upwards [hfb, hoh.eventually (eventually_ge_nhds (by norm_num : (-1 : ℝ) < 0)),
      eventually_ge_atTop 1] with n hn hon hn1
    refine max_le hn ?_
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have e1 : (-(2 : ℝ)) ≤ -(1 / (d : ℝ)) + oh n := by
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdR]; exact_mod_cast hd
      linarith
    calc ((n : ℝ) + 1) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1' e1
  have hlog := log_inv_ge_of_fill hh hhb
  have hh0 := tendsto_zero_of_log_bound hd0 hh hoh hlog
  set M : ℝ := 1 with hMdef
  have hM : 0 < M := one_pos
  set Kp : ℕ → ℝ := fun n => M⁻¹ * (h n ^ (-(d : ℝ))) ^ (1 / (2 * β))
  have hKpeq : ∀ n, Kp n = h n ^ (-(1 - (1 - (d : ℝ) / (2 * β)))) := fun n => by
    simp only [Kp, hMdef, inv_one, one_mul]
    rw [← Real.rpow_mul (hh n).le]; congr 1; ring
  obtain ⟨hρ1', hρ', hρlog'⟩ := rhoLog_props
  have ha1 : 1 - (d : ℝ) / (2 * β) < 1 := by
    have : 0 < (d : ℝ) / (2 * β) := by positivity
    linarith
  obtain ⟨-, hlogKp, -, hKpT, -, -⟩ := design_inputs (r := 0) hd0 ha1 hh hKpeq hoh hlog hρ1' hρ' hρlog'
  have hKp_le : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m)) := by
    filter_upwards [hh0.eventually (eventually_le_nhds one_pos)] with n hn1
    rw [hKpeq]
    exact Real.rpow_le_rpow_of_exponent_ge (hh n) hn1 (by linarith)
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist ((P.cov K x fun _ _ => 1).x n i) y ≤ h n := by
    filter_upwards [hKn] with n hn y hy
    obtain ⟨i, hi⟩ := exists_dist_le_fillDist hK₂c.isBounded hn (x n) y hy
    exact ⟨i, hi.trans (le_max_left _ _)⟩
  -- the inner radius `ρ_n = max(2, log K'_n)`
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log (Kp n))
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => le_trans (by norm_num) (le_max_left _ _)
  have hρT : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hKpT)
  have hρK : ∀ ρ₀ : ℝ, ∀ᶠ n in atTop, ρ₀ < ρ n ∧ ρ n ≤ Kp n := fun ρ₀ => by
    filter_upwards [hρT.eventually_gt_atTop ρ₀, hKpT.eventually_ge_atTop 2] with n hn hn2
    refine ⟨hn, max_le hn2 ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Kp n); linarith
  -- the noisy Construction 2
  obtain ⟨k, e, he, Wh', ε', εU, CN, hε', hεU0, hεU, hCN, hC2⟩ :=
    constr2HypCN_concrete_S51 (P.cov K x fun _ _ => 1) hd P.c0_pos hC0 hβ hflo hfup heven hχ hne h1 a0 hL hsupp hK₂ m
      hmd hβm (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ P.γ_nonneg hγd P.Cℓ_nonneg hsenv hsm hseven hC₀
      hx h hh hh0 hfill' (P.DrE fun _ _ => 1) ρ hdri hDs Kp hKp_le
      ((hKpT.eventually_ge_atTop 0))
  -- the noise bound (`lem:tv-noise`, `M` fixed)
  set CN' : ℝ := Real.sqrt (CN * 2 ^ (2 * β) * M ^ (-(2 * β)))
  have hεN : ∀ᶠ n in atTop, Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β)) ≤ CN' := by
    filter_upwards [hKpT.eventually_ge_atTop 1] with n hn
    refine Real.sqrt_le_sqrt ?_
    have := tv_noise_power_h hβ0 hM (hh n) hCN (dd := (d : ℝ)) hn
    rwa [Real.rpow_natCast] at this
  -- `eq:pb-lower` at fixed `R`, `η`
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := P.noisy_pb_lower_fixed K x σ0sq hσ P.γ C₀ hf hslow hχ hne a0 hL
    hsupp h1 (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs CN' henv'
  -- the bookkeeping
  obtain ⟨C', hC', herr⟩ := nl_err_le hd0 P.γ (fun a => ⟨P.γ_nonneg a, hγd a⟩) (C₀ := C₀) hCc hCb
  obtain ⟨oB, hoB, hband⟩ := nl_band_le hd0 P.γ (fun a => ⟨P.γ_nonneg a, hγd a⟩)
    (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) (fun a ω _ => hsenv a ω) hKpT
    (ρ := ρ) (fun a => bSqP_logRho_ratio hd0 (P.γ_nonneg a) (hγd a) hKpT)
  -- the objects of `NlPbInputs`
  set b2 : ℕ → Fin (q + 1) → ℝ := fun n => Fin.lastCases (0 : ℝ) fun j => bSqP d (P.γ j) (Kp n)
  set Sf : ℕ → (Fin (q + 1) → ℝ) → ℝ := fun n v =>
    ∫ ω in (closedAnnulus 1 (Kp n) : Set E), (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2
  have hnlB : ∀ n v, nlB (b2 n) v = ∑ j : Fin q, v j.castSucc ^ 2 * bSqP d (P.γ j) (Kp n) := fun n v => by
    simp only [nlB, b2, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  refine ⟨Kp, hKpT, ⟨oh, hoh, ?_⟩, Sf, fun R => tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R,
    ⟨?_, tauR_taper_tendsto hχ _, ?_, ?_, ?_, ?_⟩⟩
  · -- `log K'_n ≥ (d/(2β))(1/d − o)log n`
    filter_upwards [hlog] with n hn
    rw [hlogKp n, show 1 - (1 - (d : ℝ) / (2 * β)) = (d : ℝ) / P.s by rw [h2β]; ring]
    exact mul_le_mul_of_nonneg_left hn (div_nonneg hdR.le (by linarith))
  · -- `pb`
    refine ⟨κ, C' * q, hκ, by positivity, fun R hR η hη0 hη1 => ?_⟩
    obtain ⟨o, ho, herrn⟩ := herr Kp ε' ρ (√d * (2 * Real.pi / L)) R η
      (tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R) hKpT hε' (by positivity) (hρK _) hρ1 hη0 hη1
    have hbig : ∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n :=
      hρT.eventually_ge_atTop _
    have hfixn := hfix k e he Wh' Kp ρ ε' εU (fun n => Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β))) hC2 hεU0
      hεU (fun n => Real.sqrt_nonneg _) hεN R η (by linarith) hη0 hη1 hbig
    refine ⟨fun n => o n + oB n, by simpa using ho.add hoB, ?_⟩
    filter_upwards [hfixn, herrn, hband, hρK 0] with n hf1 hf2 hf3 hρn v hv
    set g : E → ℝ := fun ω => ∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)
    have hgm : Measurable g := Finset.measurable_sum _ fun b _ => (hsm b).const_mul _
    have hgb : ∀ ω, |g ω| ≤ ∑ b : Fin q, |v b.castSucc| * P.Cℓ := fun ω => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((hsenv b ω).trans ?_) (abs_nonneg _)
      have := wP_nonneg (P.γ b) ω
      have : wP (P.γ b) ω ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (by linarith [P.γ_nonneg b])
      nlinarith [P.Cℓ_nonneg]
    have hint : IntegrableOn (fun ω => g ω ^ 2) (closedAnnulus 1 (Kp n) : Set E) := by
      refine Measure.integrableOn_of_bounded (M := (∑ b : Fin q, |v b.castSucc| * P.Cℓ) ^ 2)
        ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 (Kp n) : Set E)) =>
          (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) (Kp n)))).trans_lt measure_closedBall_lt_top).ne
        (hgm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω) 2
    have hsplit := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (g ω)) hint (hρ1 n) hρn.2
    have hBd0 : 0 ≤ ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2 :=
      setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    have h2 := hf2 (fun b => v b.castSucc)
    have h3 := hf3 (fun b => v b.castSucc)
    have h1' := hf1 v hv
    rw [hnlB]
    simp only [Sf]
    set X := ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω ^ 2
    set Bd := ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2
    set Sfn := ∫ ω in (closedAnnulus 1 (Kp n) : Set E), g ω ^ 2
    set B := ∑ j : Fin q, v j.castSucc ^ 2 * bSqP d (P.γ j) (Kp n)
    set El := ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b.castSucc|) P.γ)
      (powO C₀ (fun b => |v b.castSucc|) P.γ)
    set Ed := EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
      (powM C₀ (fun b => |v b.castSucc|) P.γ) (powO C₀ (fun b => |v b.castSucc|) P.γ)
    have hkey : (1 - η) * Sfn - (η⁻¹ * (C' * q) * tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R ^ 2 +
        (o n + oB n)) * B ≤ (1 - η) * (X - El) - η⁻¹ * Ed := by
      have hη' : 0 ≤ 1 - η := by linarith
      have e1 : (1 - η) * Sfn ≤ (1 - η) * Bd + (1 - η) * X := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hη'
      have e2 : (1 - η) * Bd ≤ Bd := by nlinarith
      nlinarith
    calc κ / 2 * ((1 - η) * Sfn - (η⁻¹ * (C' * q) * tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R ^ 2 +
          (o n + oB n)) * B) ≤ κ / 2 * ((1 - η) * (X - El) - η⁻¹ * Ed) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ _ := by linarith
  · -- `band` (the band is absorbed into `pb`)
    exact fun R _ => ⟨0, Eventually.of_forall fun n v _ => by simp⟩
  · -- `gram` (`ass:nlnondeg`)
    obtain ⟨cb, hcb, hbl'⟩ := hbl
    obtain ⟨lam, hlam, hgr'⟩ := hgr
    refine ⟨lam * cb / 2, by positivity, ?_⟩
    filter_upwards [hKpT.eventually hbl', hKpT.eventually hgr'] with n hb hg v _
    rw [hnlB]
    refine le_trans ?_ (hg fun b => v b.castSucc)
    rw [show 2 * (lam * cb / 2) = lam * cb by ring, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hlam.le
    rw [bSqP_eq]
    have := mul_le_mul_of_nonneg_left (hb j) (sq_nonneg (v j.castSucc))
    nlinarith
  · -- `bdiv`
    intro a ha
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    simp only [Fin.lastCases_castSucc]
    exact (bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT
  · -- `bN` (`menv = b2`)
    exact ⟨1, one_pos, Eventually.of_forall fun n a _ => le_of_eq (one_mul _)⟩

end MLEJets.Bridge.P1ScoreFamily
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge.P1ScoreFamily
open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`vᵀIₙv ≥ cB(v)` on `ass:design` designs** (`B(v) = ∑_av_a²b_a(K'_n)²`, `K'_n = h_n^{-d/(2β)}`). -/
theorem noisy_jet_lower_B_design_S51 (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (henv : ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (S : Set E) (vj : Fin q → ℝ),
      EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
        (powM C₀ (fun b => |vj b|) P.γ) (powO C₀ (fun b => |vj b|) P.γ) Cs)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : True)
    (hdes : AssDesign D x) (hKn : ∀ᶠ n in atTop, 0 < K n) :
    ∃ Kp : ℕ → ℝ, Tendsto Kp atTop atTop ∧
      (∃ oh : ℕ → ℝ, Tendsto oh atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, (d : ℝ) / P.s * ((1 / (d : ℝ) - oh n) * Real.log n) ≤ Real.log (Kp n)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
        c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => bSqP d (P.γ j) (Kp n)) a : ℝ) ≤
          v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  obtain ⟨Kp, hKpT, hlogKp, Sf, τ, hIn⟩ :=
    P.noisy_nlPbInputs_design_S51 K x σ0sq hσ hd hγd hslow henv hbl hgr hDi hx hdes hKn
  exact ⟨Kp, hKpT, hlogKp, nlorders_lower hIn⟩

end MLEJets.Bridge.P1ScoreFamily
end
