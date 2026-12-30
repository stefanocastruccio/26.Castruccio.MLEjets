import MLEJets.Bridge.NlBetaNoisyID1Sat_53c

/-!
# The norming condition of the power coordinates for (ID1)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Upper bounds*: "the other coordinates are as in
Theorem `part2`(a)(i)", i.e. `I_{n,jj} ≤ C∫w_j² min{C, n(1+|ω|)^{-2β₀}} ≤ C∫_{|ω|≤N_n}w_j²` for `|s_j| ≤ Cw_j`
(Assumption F(i)).

* **`info_pow_upper_53c`**: `I_{n,jj} ≤ C∫_{|ω|≤N_n}w_{γ_j}²` for the coordinates `j ≠ τ, β`
  (`info_le_integral_L2`, `gramDensEps ≤ min(C₀, K f₀/σ₀²)` by the Christoffel and noise bounds, and the power
  moments `envF_pow_moments_52u`).
* **`pow_norming_53c`**: `c ≤ Δ_{n,j}²b_{γ_j}(N_n)²` eventually for `j ≠ τ, β` (the norming condition of
  `nlbeta_c_eta0_paper_H_53c`), from `ass:F`(i) at the truth (`Fj` of the package).
* **`nlbeta_c_eta0_paper_I_53c`**: `nlbeta_c_eta0_paper_H_53c` with the norming condition derived: the
  (ID1)-specific inputs left are `QuNearF3w` (`ass:F`(iii) at every point of `Θ'`) and the excision radius `ρₙ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
  MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wQ" => GaussianLean.R1.wP

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`I_{n,jj} ≤ C∫_{|ω|≤N_n}w_{γ_j}²` for the power coordinates** (see the module docstring). -/
theorem info_pow_upper_53c (hd : 1 ≤ d) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K)
    (γ : Fin q → ℝ) (hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFj : ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single j 1)| ≤ CF * wQ (γ j) ω) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ a : Fin q, a ≠ P.iτ → a ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc a) (Fin.castSucc a) ≤
      C₂ * ∫ ω in closedBall (0 : E) (noiseFreq P.β0 (K n)), wQ (γ a) ω ^ 2 := by
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  have hc := P.c0_pos
  have hC := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  obtain ⟨Ce, hCe, Hm⟩ := P.envF_moments_52u L K σ0sq hσ hd γ (fun j => (hγ j).1) hLn hK hC₀
  obtain ⟨Cp, hCp, Hp⟩ := P.envF_pow_moments_52u L K σ0sq hσ hd γ hγ hLn hK hC₀
  refine ⟨CF ^ 2 * Cp / 2, by positivity, ?_⟩
  filter_upwards [Hm, Hp] with n hm hp a haτ haβ
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  set s : E → ℝ := fun ω => P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))
  have hs_eq : ∀ ω, s ω = P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1) := fun ω => by
    have := centred_score_ne (iτ := P.iτ) (iβ := P.iβ) (Dℓ := P.Dℓ P.ϑ0 P.η0 ω) (L n) haβ
    rw [ContinuousLinearMap.comp_apply] at this
    exact this
  have hsm : Measurable s := P.measurable_Dℓ _ _ _
  have hsb : ∀ ω, |s ω| ≤ CF := fun ω => by
    rw [hs_eq]
    refine (hFj a haτ haβ ω).trans ?_
    have : wQ (γ a) ω ≤ 1 := by
      unfold GaussianLean.R1.wP
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [(hγ a).1])
    nlinarith
  have hs2 : Integrable (fun ω => s ω ^ 2 * P.f0 ω) := by
    refine (hfi.const_mul (CF ^ 2)).mono' ((hsm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    have : s ω ^ 2 ≤ CF ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsb ω) 2
    exact mul_le_mul_of_nonneg_right this (hf0 ω).le
  have hI := P2CovData.info_le_integral_L2 (C := P.noisyCov L K xd Δ hΔ σ0sq hσ) A n
    (P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n) hf0 P.f0_meas (Fin.castSucc_ne_last a) hsm
    (fun ω => P.noisy_dF_div L K xd Δ hΔ σ0sq hσ n a ω) hs2
  refine hI.trans ?_
  set k : E → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω
  set envF := fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
    (Fin.castSucc a) ω
  have hkC : ∀ ω, k ω ≤ C₀ := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 h1
  have hkN : ∀ ω, k ω ≤ (K n : ℝ) * P.f0 ω / σ0sq := fun ω =>
    gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω
  have hk0 : ∀ ω, 0 ≤ k ω := fun ω => gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω
  have henvF : ∀ ω, envF ω = wQ (γ a) ω * (1 + ‖ω‖) ^ (2 * max (2 * 2 / L n) 0) := fun ω => by
    simp only [envF, envF_52m, Fin.castSucc_ne_last, dite_false, Fin.castPred_castSucc, menvC, haτ, haβ,
      ite_false]
  have hwF : ∀ ω, wQ (γ a) ω ^ 2 ≤ envF ω ^ 2 := fun ω => by
    rw [henvF]
    have h1 : 1 ≤ (1 + ‖ω‖) ^ (2 * max (2 * 2 / L n) 0) :=
      Real.one_le_rpow (by linarith [norm_nonneg ω]) (by positivity)
    have h0 : 0 ≤ wQ (γ a) ω := by unfold GaussianLean.R1.wP; positivity
    have : wQ (γ a) ω ≤ wQ (γ a) ω * (1 + ‖ω‖) ^ (2 * max (2 * 2 / L n) 0) := le_mul_of_one_le_right h0 h1
    exact pow_le_pow_left₀ h0 this 2
  have hint := (hm a).1
  have hJ := hp a haτ haβ 2 le_rfl (by norm_num) hint
  have hmenv : (∫ ω in closedBall (0 : E) (noiseFreq P.β0 (K n)),
      P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2) =
      ∫ ω in closedBall (0 : E) (noiseFreq P.β0 (K n)), wQ (γ a) ω ^ 2 := by
    refine setIntegral_congr_fun measurableSet_closedBall fun ω _ => ?_
    simp only [menvC, haτ, haβ, ite_false]
  rw [hmenv] at hJ
  have hpt : ∀ ω, s ω ^ 2 * k ω ≤ CF ^ 2 * (envF ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := fun ω => by
    have h1 : s ω ^ 2 ≤ CF ^ 2 * wQ (γ a) ω ^ 2 := by
      rw [hs_eq, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFj a haτ haβ ω) 2
    have h2 : k ω ≤ min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) := le_min (hkC ω) (hkN ω)
    calc s ω ^ 2 * k ω ≤ CF ^ 2 * wQ (γ a) ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
          mul_le_mul h1 h2 (hk0 ω) (by positivity)
      _ ≤ CF ^ 2 * envF ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwF ω) (sq_nonneg CF))
            (le_min hC₀ (by have := hf0 ω; positivity))
      _ = _ := by ring
  have hint' := integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg (s ω)) (hk0 ω))
    (hint.const_mul (CF ^ 2)) (Eventually.of_forall hpt)
  rw [integral_const_mul] at hint'
  show (∫ ω, s ω ^ 2 * k ω) / 2 ≤ _
  calc (∫ ω, s ω ^ 2 * k ω) / 2 ≤ CF ^ 2 * (∫ ω, envF ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) / 2 := by
        gcongr
    _ ≤ CF ^ 2 * (Cp * ∫ ω in closedBall (0 : E) (noiseFreq P.β0 (K n)), wQ (γ a) ω ^ 2) / 2 := by
        gcongr
    _ = _ := by ring

/-- `Δₙₐ² ≥ 1/X` when `Iₙ,ₐₐ ≤ X`, `X ≥ 1`. -/
lemma natΔ_sq_ge'_53c {n : ℕ} {a : Fin (q + 1)} {X : ℝ} (hX : 1 ≤ X)
    (hI : P.rawInfo L K xd σ0sq n a a ≤ X) : 1 / X ≤ P.natΔ L K xd σ0sq n a ^ 2 := by
  have hX0 : 0 < X := by linarith
  unfold natΔ
  split_ifs with h
  · rw [inv_pow, Real.sq_sqrt h.le, one_div]
    exact inv_anti₀ h hI
  · rw [one_pow, div_le_one hX0]; exact hX

/-- `∫_{|ω|≤N}w_γ² ≤ |B₁| + b_γ(N)²` (`γ ≥ 0`, `N ≥ 1`). -/
lemma int_ball_wP_le_53c {γ N : ℝ} (hγ : 0 ≤ γ) (hN : 1 ≤ N) :
    (∫ ω in closedBall (0 : E) N, wQ γ ω ^ 2) ≤ (volume : Measure E).real (ball 0 1) + bSqP d γ N := by
  have hb : ∀ ω : E, wQ γ ω ^ 2 ≤ 1 := fun ω => by
    have h0 : 0 ≤ wQ γ ω := by unfold GaussianLean.R1.wP; positivity
    have h1 : wQ γ ω ≤ 1 := by
      unfold GaussianLean.R1.wP
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
    nlinarith
  have hint : IntegrableOn (fun ω : E => wQ γ ω ^ 2) (closedBall (0 : E) N) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne ?_ ?_
    · exact ((measurable_const.add measurable_norm).pow_const _).pow_const 2 |>.aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb ω
  rw [integral_closedBall_split hN hint]
  have h1 : (∫ ω in ball (0 : E) 1, wQ γ ω ^ 2) ≤ (volume : Measure E).real (ball 0 1) := by
    have := setIntegral_mono_on (hint.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall hN)))
      (integrableOn_const (μ := (volume : Measure E)) (s := ball (0 : E) 1) (C := (1 : ℝ))
        measure_ball_lt_top.ne) measurableSet_ball fun ω _ => hb ω
    rwa [setIntegral_const, smul_eq_mul, mul_one] at this
  unfold bSqP
  linarith

include hσ in
set_option maxHeartbeats 4000000 in
/-- **The norming condition of the power coordinates**: `c ≤ Δ_{n,j}²b_{γ_j}(N_n)²` for `j ≠ τ, β`. -/
theorem pow_norming_53c (hd : 1 ≤ d) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K)
    (γ : Fin q → ℝ) (hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFj : ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single j 1)| ≤ CF * wQ (γ j) ω) :
    ∃ cb : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (noiseFreq P.β0 (K n)) := by
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  obtain ⟨C₂, hC₂, H⟩ := P.info_pow_upper_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hLn
    hK hD hxD A γ hγ hCF hFj
  set C' := max C₂ 1
  have hC' : 1 ≤ C' := le_max_right _ _
  refine ⟨1 / (2 * C'), by positivity, ?_⟩
  set V := (volume : Measure E).real (ball 0 1)
  have hNT : Tendsto (fun n => noiseFreq P.β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * P.β0))).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hbig : ∀ᶠ n in atTop, ∀ a : Fin q, max 1 V ≤ bSqP d (γ a) (noiseFreq P.β0 (K n)) := by
    rw [Filter.eventually_all]
    intro a
    exact (bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hNT |>.eventually_ge_atTop _
  filter_upwards [H, hbig, hNT.eventually_ge_atTop 1] with n hn hbn hN1 a haτ haβ
  set N := noiseFreq P.β0 (K n)
  set b := bSqP d (γ a) N
  have hb1 : 1 ≤ b := (le_max_left _ _).trans (hbn a)
  have hbV : V ≤ b := (le_max_right _ _).trans (hbn a)
  have hI := hn a haτ haβ
  rw [P.noisy_info_eq_raw L K xd _ _ σ0sq hσ A n] at hI
  have hJ := int_ball_wP_le_53c (d := d) (hγ a).1 hN1
  have hX : P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a) ≤ C' * (2 * b) := by
    refine hI.trans ?_
    have hJ0 : 0 ≤ ∫ ω in closedBall (0 : E) N, wQ (γ a) ω ^ 2 :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => sq_nonneg _
    calc C₂ * ∫ ω in closedBall (0 : E) N, wQ (γ a) ω ^ 2 ≤ C' * ∫ ω in closedBall (0 : E) N, wQ (γ a) ω ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0
      _ ≤ C' * (2 * b) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hX1 : 1 ≤ C' * (2 * b) := by nlinarith
  have h1 := P.natΔ_sq_ge'_53c L K xd σ0sq hX1 hX
  have hb0 : 0 < b := by linarith
  calc 1 / (2 * C') = 1 / (C' * (2 * b)) * b := by field_simp
    _ ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * b := mul_le_mul_of_nonneg_right h1 hb0.le

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, quasi-uniform designs, (ID1) derived**:
`nlbeta_c_eta0_paper_H_53c` with the norming condition of the power coordinates derived (`pow_norming_53c`).
Compared with `nlbeta_c_eta0_paper_A_52u`, the input (ID1) is replaced by `QuNearF3w` (`ass:F`(iii) at every
point of `Θ'`), a quasi-uniform design (fill distance `≤ C_hK_n^{-1/d}` on a set with interior, `m` large) and a
slowly growing excision radius `ρₙ`. -/
theorem nlbeta_c_eta0_paper_I_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- a quasi-uniform design: fill distance `≤ C_h max(Kₙ,1)^{-1/d}` on `D₂` (Construction 2 at `K' = N_n`)
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    -- the excision radius (`ρₙ → ∞` slowly)
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ noiseFreq P.β0 (K n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + noiseFreq P.β0 (K n))) ^ 2 ≤ noiseFreq P.β0 (K n) ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_H_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill ρ hρT hρK hρ1 hρ2
    hfar hb hdes
  have hH' : P.η0 ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨cb, hcb, hbnorm⟩ := P.pow_norming_53c L K xd σ0sq hσ hd hLn hK hD hxD A0 γ hγ h.C_nonneg_52m
    (fun j hjτ hjβ ω => h.Fj P.ϑ0 h.ϑ0_mem_52m P.η0 hH' j hjτ hjβ ω)
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hm hCh hfill ρ hρT hρK hρ1 hρ2 hcb hbnorm
    hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
