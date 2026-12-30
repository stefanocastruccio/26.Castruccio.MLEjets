import MLEJets.Bridge.MaternNlBetaInfo_53d
import MLEJets.Bridge.NlBetaPowUpper_53g
import MLEJets.Bridge.MaternNlBetaEnv_53g
import MLEJets.NlBetaMaternDesign
import MLEJets.MaternConcrete
import MLEJets.Bridge.NoisyHypsWitness_52v

/-!
# `prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4`, the remaining inputs discharged

Paper: `supp/part2.tex`, `prop:nlbeta`(a) (with `prop:nlorders` designs), `prop:nlnoise` (last sentence).

The named inputs of 53d's `matern_nlbeta_a_53d` are discharged for any `P : NlBetaFamily 3 r d` with
`MaternOn_52t P Θ'`, `d ≥ 4`:

* `SlowVar f₀` (`matern_slowVar_53g`): `f₀ = e^{τ₀}(a₀ + |ω|²)^{-β₀}` (`maternBoundaryDensity`);
* the mixed envelope systems (`henv`, `hmlow`, `hmA`, `hoA`, `hcg`): `g' = v_βL_{a₀}(K') + v_a s_a`,
  `m = 4C_{a₀}|v_β|Λ_{K'} + C_p|v_a|w_2`, `o = (15 + 2/a₀)|v_β|(1+|ω|)^{-1} + C_p|v_a|w_2(1+|ω|)^{-1}`
  (`maternLa_envSys` + `powScore_envSys_53g`, `EnvSys.add`);
* the weighted decoupling `hcross`: `nlbeta_hcross` for `τ, β` (logarithmic envelopes; the range score is bounded
  so `nlbeta_hcross`'s all-coordinates hypothesis holds) and `hcross_pow_53g` for the range (weight `b_2(N)²`);
* the range upper bound `I_{n,aa} ≤ C b_2(N_n)²` (`info_cross_pow_53g`);
* the design scales (`h_n = C'K_n^{-1/d}`, `K'_n = N_n`, `ρ_n = max(2, log K'_n)`) from `QuasiUnifK2`.

Main results (namespace `MLEJets.Bridge.MaternNlBetaR53g`):
* **`matern_nlbeta_a_scales_53g`**: `matern_nlbeta_a_53d` with only the scale/band inputs left.
* **`matern_nlbeta_a_paper_53g`**: `prop:nlbeta`(a) (`NlBetaInfoConcl` and `I_{n,bb} ≥ c wt_b(N_n)`) on every
  `prop:nlorders` design (`QuasiUnifK2 D K x`, `D` bounded, `K_n → ∞`), unconditional otherwise.
* **`matern_nlbeta_infoEps_paper_53g`**: the same in the form `NlBetaInfoEps_52u` (`ass:infoeps`, `γ ≡ 2`).
* **`maternJet_cube_nlbeta_a_53g`**: the literal instance `maternJetNlBeta_52t` on the cube grid.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNlBetaR53g

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 Matrix
open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53d
open GaussianLean.Skeleton MLEJets.Bridge GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} {P : NlBetaFamily 3 r d} {Θ' : Set (Fin 3 → ℝ)}

/-- `f₀ = e^{τ₀}(a₀ + |ω|²)^{-β₀}`. -/
lemma matern_f0_53g (hM : MaternOn_52t P Θ') (ω : E) :
    P.f0 ω = Real.exp (P.ϑ0 0) * MLEJets.Part1Lower.maternDens (P.ϑ0 1) (P.ϑ0 2) ω := by
  have ha := matern_a0_pos_53d hM
  simp only [NlBetaFamily.f0, MLEJets.Part1Lower.maternDens]
  rw [hM.ell _ hM.mem0, mEll, Real.rpow_def_of_pos (by positivity), sub_eq_add_neg, Real.exp_add]
  congr 1; congr 1; ring

/-- **`SlowVar f₀`** (`ass:tr-density`(ii)) for the Matérn family. -/
lemma matern_slowVar_53g (hM : MaternOn_52t P Θ') : SlowVar P.f0 := by
  have ha := matern_a0_pos_53d hM
  have hν : (d : ℝ) < 2 * P.ϑ0 2 := by rw [← hM.β0_eq_52t]; exact P.dim_lt
  have hs := (MLEJets.Part1Lower.maternBoundaryDensity (d := d) ha hν).slowVar
  intro R η hη
  obtain ⟨ρ, hρ⟩ := hs R η hη
  refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
  rw [matern_f0_53g hM, matern_f0_53g hM]
  have := mul_le_mul_of_nonneg_left (hρ ω ζ hω hζ) (Real.exp_pos (P.ϑ0 0)).le
  linarith

/-- The range is not centred: `uncentreCLM_L e_a = e_a`. -/
lemma uncentre_range_53g (hM : MaternOn_52t P Θ') (Ln : ℝ) :
    uncentreCLM (iτ := P.iτ) (iβ := P.iβ) Ln (Pi.single (1 : Fin 3) (1 : ℝ)) = Pi.single 1 1 := by
  rw [uncentreCLM_apply, hM.iβ, Pi.single_eq_of_ne (by decide), mul_zero, zero_smul, add_zero]

lemma wtwo_53g (ω : E) : (1 + ‖ω‖) ^ (-(2 : ℝ)) = ((1 + ‖ω‖) ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

lemma svL_one_53g (hM : MaternOn_52t P Θ') (vj : Fin 3 → ℝ) : P.svL_53d {1} vj = |vj 2| := by
  unfold svL_53d
  rw [hM.iτ, show (Finset.univ.erase (0 : Fin 3) \ {1}) = {2} by decide, Finset.sum_singleton]

lemma powEnv_one_53g (vj : Fin 3 → ℝ) (ω : E) :
    powEnv_53d {1} (fun _ => (2 : ℝ)) vj ω = |vj 1| * ((1 + ‖ω‖) ^ 2)⁻¹ := by
  unfold powEnv_53d
  rw [Finset.sum_singleton, wtwo_53g]

lemma wtK_ne_53g {b : Fin 3} (hb : b ≠ 1) (N : ℝ) :
    wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) N b = N ^ d := by
  simp [wtK_53d, hb]

lemma wtK_one_53g (N : ℝ) :
    wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) N 1 = powW_53d d 2 N := by
  simp [wtK_53d]

/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family, `d ≥ 4`, from the scale and band inputs only**:
`matern_nlbeta_a_53d` with `SlowVar f₀`, the mixed envelope systems, the weighted decoupling and the range upper
bound discharged. -/
theorem matern_nlbeta_a_scales_53g (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop) (hKp0 : ∀ n, 0 < Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (hρB : Tendsto (fun n => bSqP d 2 (ρ n) / bSqP d 2 (Kp n)) atTop (𝓝 0)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin 3,
      c * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b ≤
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b) := by
  classical
  have hd1 : 1 ≤ d := by omega
  set a0 := P.ϑ0 1 with ha0d
  set b0 := P.ϑ0 2 with hb0d
  have ha0 : 0 < a0 := matern_a0_pos_53d hM
  have hb0 : 0 < b0 := matern_beta0_pos_53d hM
  set c1 : Fin (3 + 1) := Fin.castSucc 1 with hc1d
  set c2 : Fin (3 + 1) := Fin.castSucc 2 with hc2d
  have hc1 : c1 = 1 := rfl
  have hc2 : c2 = 2 := rfl
  set Cp := powCp_53g a0 b0
  have hCp : 0 < Cp := by
    have : 0 < min a0 (1 / 4) := lt_min ha0 (by norm_num)
    simp only [Cp, powCp_53g]; positivity
  have hCa := maternCa_nonneg ha0
  have hCa2 : 2 ≤ maternCa a0 := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ a0 + 1)
    unfold maternCa; have := abs_nonneg (Real.log (a0 / (2 * (a0 + 1)))); linarith
  -- the envelope system
  set g' : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ := fun n v ω =>
    v c2 * maternLa a0 (Kp n) ω + v c1 * (-(b0 / (a0 + ‖ω‖ ^ 2)))
  set mm : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ := fun n v ω =>
    4 * maternCa a0 * |v c2| * lamE (Kp n)⁻¹ ω + Cp * |v c1| * ((1 + ‖ω‖) ^ 2)⁻¹
  set o : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ := fun n v ω =>
    (15 + 2 / a0) * |v c2| * (1 + ‖ω‖)⁻¹ + Cp * |v c1| * ((1 + ‖ω‖) ^ 2)⁻¹ * (1 + ‖ω‖)⁻¹
  have hgm : ∀ n v, Measurable (g' n v) := fun n v =>
    (measurable_const.mul (measurable_maternLa a0 (Kp n))).add (by fun_prop)
  have hmm : ∀ n v, Measurable (mm n v) := fun n v =>
    (measurable_const.mul (measurable_const.add
      ((Real.measurable_log.comp (measurable_const.mul (measurable_const.add measurable_norm))).abs))).add
      (by fun_prop)
  have hom : ∀ n v, Measurable (o n v) := fun n v => by fun_prop
  have henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) 8 := fun n v S' =>
    MLEJets.NlBeta.EnvSys.add
      (MLEJets.NlBeta.EnvSys.mono (maternLa_envSys hd1 ha0 (hKp0 n) (v c2) S') (by norm_num) (by norm_num))
      (powScore_envSys_53g hd ha0 hb0.le (v c1) S')
  have hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω := fun n v ω => by
    rw [P.symb_eq_split, hM.iτ, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      Finset.sum_pair (by decide), matern_sRange_53d hM]
    have hsβ := matern_sBeta_53d hM ω
    rw [hM.iβ] at hsβ
    rw [hsβ]
    simp only [yK, hM.iτ, hM.iβ, if_true, g', maternLa]
    have hK2 : (Kp n) ^ 2 ≠ 0 := pow_ne_zero 2 (hKp0 n).ne'
    rw [Real.log_div (by positivity) hK2, Real.log_pow, hc1, hc2, ← ha0d, ← hb0d]
    push_cast; ring
  set cm := min (4 * maternCa a0) Cp
  have hcm : 0 < cm := lt_min (by linarith) hCp
  set CA := max (max (4 * maternCa a0) (15 + 2 / a0)) Cp
  have hCA1 : 4 * maternCa a0 ≤ CA := (le_max_left _ _).trans (le_max_left _ _)
  have hCA2 : 15 + 2 / a0 ≤ CA := (le_max_right _ _).trans (le_max_left _ _)
  have hCA3 : Cp ≤ CA := le_max_right _ _
  have hCA : 0 ≤ CA := hCp.le.trans hCA3
  have hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d {1} (fun b => v (Fin.castSucc b)) +
        powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) ≤ mm n v ω := fun n v ω _ => by
    rw [svL_one_53g hM, powEnv_one_53g]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have hw : 0 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
    have h1 : cm ≤ 4 * maternCa a0 := min_le_left _ _
    have h2 : cm ≤ Cp := min_le_right _ _
    have e1 : cm * |v c2| ≤ 4 * maternCa a0 * |v c2| * lamE (Kp n)⁻¹ ω := by
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (v c2))
      have : 0 ≤ 4 * maternCa a0 * |v c2| := by positivity
      nlinarith
    have e2 : cm * (|v c1| * ((1 + ‖ω‖) ^ 2)⁻¹) ≤ Cp * |v c1| * ((1 + ‖ω‖) ^ 2)⁻¹ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) hw
    simp only [mm, c1, c2] at e1 e2 ⊢
    linarith
  have hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω := fun n v ω _ => by
    rw [svL_one_53g hM, powEnv_one_53g]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have hw : 0 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
    have e1 : 4 * maternCa a0 * |v c2| * lamE (Kp n)⁻¹ ω ≤ CA * |v c2| * lamE (Kp n)⁻¹ ω :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA1 (abs_nonneg _)) (by linarith)
    have e2 : Cp * |v c1| * ((1 + ‖ω‖) ^ 2)⁻¹ ≤ CA * (|v c1| * ((1 + ‖ω‖) ^ 2)⁻¹) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA3 (abs_nonneg _)) hw
    simp only [mm, c1, c2] at e1 e2 ⊢
    linarith
  have hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹ :=
      fun n v ω _ => by
    rw [svL_one_53g hM, powEnv_one_53g]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have hw : 0 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
    have hi : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    have e1 : (15 + 2 / a0) * |v c2| * (1 + ‖ω‖)⁻¹ ≤ CA * |v c2| * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹ := by
      have h0 : 0 ≤ |v c2| * (1 + ‖ω‖)⁻¹ := mul_nonneg (abs_nonneg _) hi
      calc (15 + 2 / a0) * |v c2| * (1 + ‖ω‖)⁻¹ = (15 + 2 / a0) * (|v c2| * (1 + ‖ω‖)⁻¹) := by ring
        _ ≤ CA * (|v c2| * (1 + ‖ω‖)⁻¹) := mul_le_mul_of_nonneg_right hCA2 h0
        _ ≤ CA * (|v c2| * (1 + ‖ω‖)⁻¹ * lamE (Kp n)⁻¹ ω) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h0 hl) hCA
        _ = _ := by ring
    have e2 : Cp * |v c1| * ((1 + ‖ω‖) ^ 2)⁻¹ * (1 + ‖ω‖)⁻¹ ≤
        CA * (|v c1| * ((1 + ‖ω‖) ^ 2)⁻¹) * (1 + ‖ω‖)⁻¹ := by
      rw [← mul_assoc CA]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCA3 (abs_nonneg _)) hw) hi
    simp only [o, c1, c2] at e1 e2 ⊢
    rw [add_mul]
    linarith
  -- the range score: power bound and logarithmic bound
  have hpow := matern_hpow_53d hM 1 (Finset.mem_singleton_self _)
  set Bp := P.ϑ0 2 * (2 * max 1 (P.ϑ0 1)⁻¹)
  have hBp : 0 ≤ Bp := by
    have : 0 < max 1 (P.ϑ0 1)⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [Bp]; positivity
  have hsymR : ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single (1 : Fin 3) 1))| ≤
        Bp * (1 + ‖ω‖) ^ (-(2 : ℝ)) := fun n _ ω => by
    rw [uncentre_range_53g hM]; exact hpow ω
  have hBall : ∀ a : Fin 3, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (noiseFreq P.β0 (K n))⁻¹ ω := by
    intro a
    by_cases ha1 : a = 1
    · subst ha1
      refine ⟨Bp, hBp, fun n hn ω => (hsymR n hn ω).trans ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ hBp
      have := one_le_lamE (noiseFreq P.β0 (K n))⁻¹ ω
      have : (1 + ‖ω‖) ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by norm_num)
      linarith
    · refine P.hB_tau_beta L K hL a ?_
      rw [hM.iτ, hM.iβ]
      fin_cases a <;> simp_all
  have hcrossLog := P.nlbeta_hcross L K xd Δ hΔ σ0sq hσ hd1 hL hD hxD A hK hBall
  have hcrossPow := P.hcross_pow_53g L K xd Δ hΔ σ0sq hσ hd1 hL hD hxD A hK (γ := 2) (by norm_num) 1 hBp hsymR
  have hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin 3,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last 3) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last 3) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)) := by
    intro δ hδ
    filter_upwards [hcrossLog δ hδ, hcrossPow δ hδ] with n h1 h2 b
    by_cases hb : b = 1
    · subst hb; rw [wtK_one_53g]; exact h2
    · rw [wtK_ne_53g hb]; exact h1 (Fin.castSucc b) (Fin.castSucc_ne_last b)
  -- the range upper bound
  obtain ⟨Cu, hCu0, hCu⟩ := P.info_cross_pow_53g L K xd Δ hΔ σ0sq hσ hd1 hL hD hxD A (γ := 2) (by norm_num)
  have hupJ : ∀ᶠ n in atTop, ∀ b : Fin 3, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ (Bp ^ 2 * Cu) * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b := by
    filter_upwards [hK.eventually_ge_atTop 1] with n hn b hbτ hbβ
    have hb1 : b = 1 := by
      rw [hM.iτ] at hbτ; rw [hM.iβ] at hbβ
      fin_cases b <;> simp_all
    subst hb1
    rw [wtK_one_53g]
    exact (hCu 1 Bp hBp n hn (hsymR n hn)).1
  exact matern_nlbeta_a_53d hM hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD A hK (matern_slowVar_53g hM) m hmd hβm h hh
    hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr hρB 8 g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA
    hcross hupJ

set_option maxHeartbeats 1000000 in
/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4` on `prop:nlorders` designs** (paper
assumptions and design hypotheses only): for any `P : NlBetaFamily 3 r d` that is the Matérn family near the truth
(`MaternOn_52t`), locations in a bounded set `D` forming a `QuasiUnifK2` design (repeats allowed, fill distance
`≤ CK_n^{-1/d}` on a set with nonempty interior), `K_n → ∞`, centring `Lₙ = log N_n`: `NlBetaInfoConcl` and
`I_{n,bb} ≥ c wt_b(N_n)` (`wt = N^d` for `τ^c, β`, `wt_a = b_2(N)²` for the range). -/
theorem matern_nlbeta_a_paper_53g (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin 3,
      c * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b ≤
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b) := by
  obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
  have hd0 : 0 < d := by omega
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd0
                            linarith
  -- the LPR degree
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) hβ
  set m := m0 + Nat.ceil P.β0
  have hmd : d ≤ m := le_trans hmd0 (Nat.le_add_right _ _)
  have hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 := by
    have := Nat.le_ceil P.β0
    have : (Nat.ceil P.β0 : ℝ) ≤ m := by simp only [m]; push_cast; linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)]
    linarith
  have ham : closeExp d m < 1 - d / (2 * P.β0) := by
    refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (m0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right m0 _
    linarith
  -- the design scale and `K'`
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm1 : ∀ n, 1 ≤ Km n := fun n => le_max_right _ _
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (hKm1 n)
  have hKmT : Tendsto Km atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (tendsto_natCast_atTop_atTop.comp hK)
  set h : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ)))
  have hh : ∀ n, 0 < h n := fun n => mul_pos hCh' (Real.rpow_pos_of_pos (hKm0 n) _)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [h] using this
  set Kp : ℕ → ℝ := fun n => Km n ^ (1 / (2 * P.β0))
  have hKp1 : ∀ n, 1 ≤ Kp n := fun n => Real.one_le_rpow (hKm1 n) (by positivity)
  have hKp0 : ∀ n, 0 < Kp n := fun n => lt_of_lt_of_le one_pos (hKp1 n)
  have hKpT : Tendsto Kp atTop atTop := (tendsto_rpow_atTop (by positivity)).comp hKmT
  have hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m)) :=
    hKmT.eventually (MLEJets.Bridge.P1ScoreFamily.kp_scale_le (d := d) hd0 hβ0 hCh' ham)
  have hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ Ch' ^ d * 2 ^ (2 * P.β0) := by
    refine Eventually.of_forall fun n => ?_
    have hhd : h n ^ d = Ch' ^ d * (Km n)⁻¹ := by
      simp only [h]
      rw [mul_pow, ← Real.rpow_natCast (Km n ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul (hKm0 n).le]
      rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    have hKpp : Kp n ^ (2 * P.β0) = Km n := by
      simp only [Kp]; rw [← Real.rpow_mul (hKm0 n).le]
      rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
    have h1 : (1 + Kp n) ^ (2 * P.β0) ≤ (2 * Kp n) ^ (2 * P.β0) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hKp1 n]) (by positivity)
    rw [Real.mul_rpow (by norm_num) (hKp0 n).le, hKpp] at h1
    rw [hhd]
    calc Ch' ^ d * (Km n)⁻¹ * (1 + Kp n) ^ (2 * P.β0) ≤ Ch' ^ d * (Km n)⁻¹ * (2 ^ (2 * P.β0) * Km n) :=
          mul_le_mul_of_nonneg_left h1 (by have := hKm0 n; positivity)
      _ = Ch' ^ d * 2 ^ (2 * P.β0) := by
          have := (hKm0 n).ne'
          field_simp
  have hKpN' : ∀ᶠ n in atTop, 1 * noiseFreq P.β0 (K n) ≤ Kp n := Eventually.of_forall fun n => by
    rw [one_mul]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) (by positivity)
  have hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ 0 := fun n => by
    rw [hL n]
    have : Lsc P.β0 (K n) = Real.log (Kp n) := by
      unfold Lsc noiseFreq
      rcases Nat.eq_zero_or_pos (K n) with h0 | h0
      · simp only [Kp, Km, h0, Nat.cast_zero, max_eq_right (zero_le_one' ℝ), Real.one_rpow, Real.log_one]
        rw [Real.zero_rpow (by positivity), Real.log_zero]
      · have : (1 : ℝ) ≤ K n := by exact_mod_cast h0
        simp only [Kp, Km, max_eq_left this]
    rw [this, sub_self, mul_zero, abs_zero]
  -- the fill distance in terms of `h`
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn1
    simp only [h, Km, max_eq_left this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  -- the band `ρ_n = max(2, log K'_n)`
  obtain ⟨hρT, hρK, hρr, hρB⟩ := rhoLog_53d hd hKpT
  exact matern_nlbeta_a_scales_53g hM hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD A hK m hmd hβm h hh hh0 hfill' Kp hKp
    hKpT hKp0 hKpN one_pos hKpN' hLK _ hρT hρK hρr hρB

/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4` on `prop:nlorders` designs, in the form
`NlBetaInfoEps_52u`** (`ass:infoeps` with the envelopes `m_τ = 1`, `m_β = 1 + |log(1+|ω|) − Lₙ|`, `m_a = w_2`; the
input of 52u's `nlbeta_c_eta0_paper_A_52u` with `γ ≡ 2`). -/
theorem matern_nlbeta_infoEps_paper_53g (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun _ => GaussianLean.R1.wP (2 : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hSτ : P.iτ ∉ ({1} : Finset (Fin 3)) := by rw [hM.iτ]; decide
  have hSβ : P.iβ ∉ ({1} : Finset (Fin 3)) := by rw [hM.iβ]; decide
  obtain ⟨hconcl, hdiag⟩ := matern_nlbeta_a_paper_53g hM hd L K xd Δ hΔ σ0sq hσ hL hD hQ A hK
  refine P.nlbeta_infoEps_of_concl_53d L K xd σ0sq hd1 hL hD hQ.1 A hK Δ hΔ hσ {1} hSτ hSβ (fun _ => (2 : ℝ))
    (fun _ _ => by norm_num) _ (Cw := 1) ?_ hconcl hdiag
  intro a haτ haβ Nf hN
  have ha1 : a = 1 := by
    rw [hM.iτ] at haτ; rw [hM.iβ] at haβ
    fin_cases a <;> simp_all
  subst ha1
  rw [wtK_one_53g, one_mul]
  simp_rw [wP_sq_53d]
  exact le_rfl

end MLEJets.Bridge.MaternNlBetaR53g
