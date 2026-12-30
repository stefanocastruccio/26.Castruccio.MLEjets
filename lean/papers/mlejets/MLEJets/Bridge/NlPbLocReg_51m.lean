import MLEJets.NlPbConcrete
import MLEJets.Bridge.Constr4Noise_51m

/-!
# `prop:nlregular`: the inputs of `prop:nlorders` on locally regular designs

Paper: `supp/part2.tex` l.204–223 (`ass:nlregular`, `prop:nlregular`: "Repeat the proofs with Construction 4 …").

* **`noisy_nlPbInputs_locreg`**: `noisy_nlPbInputs` with the quasi-uniform design (fill distance `≤ Cn^{-1/d}` on `D`)
  replaced by `ass:nlregular` on a compact `K₁` with nonempty interior (radii `r_n → 0`, `r_n ≤ n^{-1/d+o(1)}`, the
  paper's conditions on `m`), and Construction 2 replaced by Construction 4 (`constr4HypCN_concrete`); as in the paper,
  `K' = N_n = n^{1/(2β)} ≤ r_n^{-(1-a)}` and `ε_N² ≤ C`.
* **`noisy_hinfo_locreg`**: the jet part of `ass:infoeps`, `I_{n,aa} ≥ cJ^ε_{n,a}`, on such designs.

Extra (non-paper) input: the locations are distinct (`hx`; `ass:nlregular` counts them with multiplicity).
-/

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
/-- **`prop:nlorders`, all inputs on the noisy model, locally regular designs** (`prop:nlregular`, Construction 4) (`NlPbInputs` with `menv = J^ε`, `B(v) = ∑v_a²b_a(K'_n)²`,
`S = ∫_{1≤|ω|≤K'_n}s_v²`), from the paper's assumptions (see the module docstring). -/
theorem noisy_nlPbInputs_locreg (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (henv : ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (S : Set E) (vj : Fin q → ℝ),
      EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
        (powM C₀ (fun b => |vj b|) P.γ) (powO C₀ (fun b => |vj b|) P.γ) Cs)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {K₁ : Set E} (hK₁c : IsCompact K₁) (hK₁i : (interior K₁).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (m : ℕ) (hmd : d ≤ m)
    (hsm' : P.s < 2 * (m : ℝ) + 2 + d) (ham' : closeExp d m < 1 - d / P.s)
    (rr : ℕ → ℝ) (hrr : ∀ n, 0 < rr n) (hrr0 : Tendsto rr atTop (𝓝 0))
    (hrate : ∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hreg : ∀ᶠ n in atTop, NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁) :
    ∃ (b2 : ℕ → Fin (q + 1) → ℝ) (Sf : ℕ → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ),
      NlPbInputs (P.rawInfo K x σ0sq) (Fin.last q) (fun n => Fin.lastCases (0 : ℝ) fun j => P.Jε K n j) b2 Sf
        (fun _ => Sf) τ := by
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
  obtain ⟨c, hc⟩ := hK₁i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c (r := ε / 4) (by positivity)
  have hχK : tsupport χ ⊆ K₁ := hχs.trans ((ball_subset_ball (by linarith)).trans (hball.trans interior_subset))
  obtain ⟨a0, L, hL, hcube⟩ := GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 L := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c, by rw [hχc]; exact one_ne_zero⟩
  -- the LPR degree
  have hβm : 2 * β < 2 * (m : ℝ) + 2 + d := by rw [h2β]; exact hsm'
  have ham : closeExp d m < 1 - d / (2 * β) := by rw [h2β]; exact ham'
  -- `K'_n = K_n^{1/(2β)}`
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKmT : Tendsto Km atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hK
  set Kp : ℕ → ℝ := fun n => Km n ^ (1 / (2 * β))
  have hKpeq : ∀ n, Kp n = Km n ^ (1 / (2 * β)) := fun n => rfl
  have hKpT : Tendsto Kp atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * β))).comp hKmT
  have ha1 : 0 < 1 - closeExp d m := by
    have : 0 < d / (2 * β) := by positivity
    linarith
  set δ : ℝ := ((1 - closeExp d m) / d - 1 / (2 * β)) / (1 - closeExp d m)
  have hδ : 0 < δ := by
    refine div_pos ?_ ha1
    have h3 : (d : ℝ) / (2 * β) < 1 - closeExp d m := by linarith
    have h4 : (d : ℝ) < (1 - closeExp d m) * (2 * β) := by rwa [div_lt_iff₀ (by positivity)] at h3
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hdR]
    linarith
  have hKp_le : ∀ᶠ n in atTop, Kp n ≤ rr n ^ (-(1 - closeExp d m)) := by
    filter_upwards [hrate δ hδ, hK.eventually_ge_atTop 1] with n hn hn1
    have hKm : Km n = K n := max_eq_left hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (hrr n) hn (neg_nonpos.2 ha1.le)
    rw [← Real.rpow_mul h0.le] at h2
    have hexp : (-(1 / (d : ℝ)) + δ) * -(1 - closeExp d m) = 1 / (2 * β) := by
      simp only [δ]; field_simp; ring
    rw [hexp] at h2
    simpa only [hKpeq, hKm] using h2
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
    constr4HypCN_concrete (P.cov K x fun _ _ => 1) hd P.c0_pos hC0 hβ hflo hfup heven hχ hne h1 a0 hL hsupp hK₁c
      hχK m hmd hβm (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ P.γ_nonneg hγd P.Cℓ_nonneg hsenv hsm hseven
      hC₀ hx rr hrr hrr0 hc₁ hreg (P.DrE fun _ _ => 1) ρ hdri hDs Kp hKp_le
      ((hKpT.eventually_ge_atTop 0))
  -- the noise bound (`lem:tv-noise`, `M` fixed)
  set CN' : ℝ := Real.sqrt (CN * 2 ^ (2 * β))
  have hεN : ∀ᶠ n in atTop, Real.sqrt (CN / ((K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * β)) ≤ CN' := by
    filter_upwards [hK.eventually_ge_atTop 1] with n hn
    refine Real.sqrt_le_sqrt ?_
    have hKm : Km n = K n := max_eq_left hn
    have hn0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have hKp1 : 1 ≤ Kp n := Real.one_le_rpow (by rw [hKm]; exact hn) (by positivity)
    have hpow : Kp n ^ (2 * β) = ((K n : ℕ) : ℝ) := by
      rw [hKpeq, ← Real.rpow_mul (hKm0 n).le, show 1 / (2 * β) * (2 * β) = 1 by field_simp, Real.rpow_one, hKm]
    have h1' : (1 + Kp n) ^ (2 * β) ≤ (2 * Kp n) ^ (2 * β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    rw [Real.mul_rpow (by norm_num) (by positivity), hpow] at h1'
    calc CN / ((K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * β)
        ≤ CN / ((K n : ℕ) : ℝ) * (2 ^ (2 * β) * ((K n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = CN * 2 ^ (2 * β) := by field_simp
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
  refine ⟨b2, Sf, fun R => tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R, ⟨?_, tauR_taper_tendsto hχ _, ?_, ?_, ?_, ?_⟩⟩
  · -- `pb`
    refine ⟨κ, C' * q, hκ, by positivity, fun R hR η hη0 hη1 => ?_⟩
    obtain ⟨o, ho, herrn⟩ := herr Kp ε' ρ (√d * (2 * Real.pi / L)) R η
      (tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R) hKpT hε' (by positivity) (hρK _) hρ1 hη0 hη1
    have hbig : ∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n :=
      hρT.eventually_ge_atTop _
    have hfixn := hfix k e he Wh' Kp ρ ε' εU (fun n => Real.sqrt (CN / ((K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * β))) hC2 hεU0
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
    simp only [b2, Fin.lastCases_castSucc]
    exact (bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT
  · -- `bN`: `K'_n ≥ N_n`
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hV : ∀ᶠ n in atTop, ∀ j : Fin q,
        (∫ ω in (closedAnnulus 0 1 : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))) ≤ bSqP d (P.γ j) (Kp n) :=
      eventually_all.2 fun j => ((bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT).eventually_ge_atTop _
    have hs' : 0 ≤ P.s⁻¹ := inv_nonneg.2 (by linarith)
    filter_upwards [hV, hK.eventually_ge_atTop 1] with n hVn hn1 a ha
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    simp only [b2, Fin.lastCases_castSucc]
    have hN1 : 1 ≤ ((K n : ℕ) : ℝ) ^ P.s⁻¹ := Real.one_le_rpow hn1 hs'
    have hNK : ((K n : ℕ) : ℝ) ^ P.s⁻¹ ≤ Kp n := by
      rw [hKpeq, show 1 / (2 * β) = P.s⁻¹ by rw [h2β, one_div]]
      exact Real.rpow_le_rpow (by positivity) (le_max_left _ _) hs'
    have := P.Jε_le_bSqP K n j hN1 hNK
    linarith [hVn j]


/-- **`prop:nlorders` on the noisy model, locally regular designs** (`prop:nlregular`, `ass:nlregular`, distinct locations): the jet part of `ass:infoeps`,
`I_{n,aa} ≥ cJ^ε_{n,a} = c∫_{|ω|≤N_n}w_{γ_a}²`, from the paper's assumptions (`nlorders_lower`). -/
theorem noisy_hinfo_locreg (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {K₁ : Set E} (hK₁c : IsCompact K₁) (hK₁i : (interior K₁).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (m : ℕ) (hmd : d ≤ m)
    (hsm' : P.s < 2 * (m : ℝ) + 2 + d) (ham' : closeExp d m < 1 - d / P.s)
    (rr : ℕ → ℝ) (hrr : ∀ n, 0 < rr n) (hrr0 : Tendsto rr atTop (𝓝 0))
    (hrate : ∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hreg : ∀ᶠ n in atTop, NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
  obtain ⟨Cg, hCg⟩ := hgrad
  have henv := envSys_pow_of_grad (s := fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) hdiff P.Cℓ_nonneg
    (fun b ω => P.Dℓ_le_wP b ω) hCg (fun b => ⟨P.γ_nonneg b, by linarith [hγd b]⟩)
  obtain ⟨b2, Sf, τ, hin⟩ := P.noisy_nlPbInputs_locreg K x σ0sq hσ hd hγd hslow henv hbl hgr hK₁c hK₁i hx hK m hmd hsm' ham' rr hrr hrr0
    hrate hc₁ hreg
  obtain ⟨c, hc, hlow⟩ := nlorders_lower hin
  refine ⟨c, hc, hlow.mono fun n hn j => ?_⟩
  have h := hn (Pi.single (Fin.castSucc j) 1) (by simp [Fin.castSucc_ne_last])
  have e1 : ∑ a, (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) a ^ 2 *
      (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) = P.Jε K n j := by
    rw [Finset.sum_eq_single (Fin.castSucc j) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
      (P.rawInfo K x σ0sq n *ᵥ Pi.single (Fin.castSucc j) 1) = P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
    simp
  rw [e1, e2] at h
  exact h

end MLEJets.Bridge.P1ScoreFamily
