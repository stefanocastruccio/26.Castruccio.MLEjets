import MLEJets.Bridge.P1PropQumle51n
import MLEJets.Bridge.P1TruncL2Local
import MLEJets.Bridge.L2D3L4
import MLEJets.Bridge.L2NuisBaseL4

/-!
# `thm:lk-main`(d3) at `η₀` for the noiseless data with unknown smoothness (quasi-uniform designs)

The uniform quadratic approximation of the log-likelihood ratio on balls at the true nuisance
(`thm:lk-main`(d3) with `H₁ = {η₀}`) is proved for the Gaussian experiment of the noiseless data in centred coordinates
(`p1CovC`), through the `L²` route with unbounded (log) envelopes (`L2Rep.unifQuadApproxOn_base_L4`, as for the noisy
grid model in `NlBetaAffD3K`), with the inputs read from the hypotheses of `sec:lk-hyp` for `repQ`:

* `isDeriv_p1CovC`: `Σ'ₐ` is the derivative of `Σₙ` (domination from `locDom`);
* `continuousOn_D2rN`: the `C²` of (E) at `η₀` on balls, from the `C²` clause of Assumption F
  (`θ ↦ D²ℓ_{θ,η₀}(ω)` continuous on `Θ_c`);
* **`lkD3_repQ_eta0`**: `LkD3` for the experiment and the representation `repQ` with `H = {η₀}`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`Σ'ₐ` is the derivative of `Σₙ`** for the noiseless data in centred coordinates (any `Lₙ`, `Δₙ`): the
domination of `∂_{u_a}r·f₀` near `u = 0` comes from `locDom` at `(ϑ₀, η)`. -/
theorem isDeriv_p1CovC (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) :
    ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).IsDeriv := by
  refine P1CovData.isDeriv_toCovData hx _ _ (fun n u η ω => P.hasFDerivAt_r L Kd x Δ n u η ω)
    (P.DrC_meas L Δ) fun n η a => ?_
  obtain ⟨ε0, hε0, K, s', hs', hK⟩ := P.locDom P.ϑ0 η
  have hK0 : 0 ≤ K := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 η 0)).le.trans (hK P.ϑ0 (mem_ball_self hε0) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  set v := P.cclm (L n) (Δ n) (Pi.single a 1) with hv
  set c : ℝ := if a = P.iβ then 2 * L n else 0 with hc
  refine ⟨ε0 / (‖v‖ + 1), by positivity,
    fun ω => K * |Δ n a| * (K + |c|) * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-s')),
    (integrable_logPow_mul 1 hs').const_mul _, fun ω t ht => ?_⟩
  have hθ : P.cptN L Δ n (t • Pi.single a 1) ∈ ball P.ϑ0 ε0 := by
    rw [mem_ball, dist_eq_norm]
    have e : P.cptN L Δ n (t • Pi.single a 1) - P.ϑ0 = t • v := by
      simp only [cptN, map_smul, hv]; abel
    rw [e, norm_smul]
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
    calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < ε0 / (‖v‖ + 1) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = ε0 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hf, hd⟩ := hK _ hθ ω
  have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  have hl1 : 1 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  rw [P.DrC_single_eta]
  set θ := P.cptN L Δ n (t • Pi.single a 1)
  have hf0 : 0 < P.f0 ω := Real.exp_pos _
  have e2 : |Real.exp (P.ℓ θ η ω) / P.f0 ω * (Δ n a * (P.Dℓ θ η ω (Pi.single a 1) + c))| * P.f0 ω =
      Real.exp (P.ℓ θ η ω) * (|Δ n a| * |P.Dℓ θ η ω (Pi.single a 1) + c|) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hf0]
    field_simp
  show |Real.exp (P.ℓ θ η ω) / P.f0 ω * (Δ n a * (P.Dℓ θ η ω (Pi.single a 1) + c))| * P.f0 ω ≤
    K * |Δ n a| * (K + |c|) * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-s'))
  rw [e2, pow_one]
  have hD : |P.Dℓ θ η ω (Pi.single a 1) + c| ≤ (K + |c|) * (1 + Real.log (1 + ‖ω‖)) := by
    calc |P.Dℓ θ η ω (Pi.single a 1) + c| ≤ |P.Dℓ θ η ω (Pi.single a 1)| + |c| := abs_add_le _ _
      _ ≤ K * (1 + Real.log (1 + ‖ω‖)) + |c| * (1 + Real.log (1 + ‖ω‖)) :=
          add_le_add (hd a) (le_mul_of_one_le_right (abs_nonneg _) hl1)
      _ = _ := by ring
  calc Real.exp (P.ℓ θ η ω) * (|Δ n a| * |P.Dℓ θ η ω (Pi.single a 1) + c|)
      ≤ (K * (1 + ‖ω‖) ^ (-s')) * (|Δ n a| * ((K + |c|) * (1 + Real.log (1 + ‖ω‖)))) :=
        mul_le_mul hf (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring

/-- **The `C²` of (E) at `η₀`**: `u ↦ ∂²r_{u,η₀}(ω)` (`D2rN`) is continuous on every set `S` mapped into `Θ_c` by
`u ↦ ϑ(n,u)`, when `D²ℓ_{·,η₀}(ω)` is the derivative of the score on `Θ_c` and is continuous there (the `C²` clause of
Assumption F). -/
theorem continuousOn_D2rN (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (L : ℕ → ℝ)
    (Δ : ℕ → Fin q → ℝ) (n : ℕ) (a : Fin q) {Θc S : Set (Fin q → ℝ)} (hS : ∀ u ∈ S, P.cptN L Δ n u ∈ Θc)
    (hD2 : ∀ θ ∈ Θc, ∀ ω b, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single b 1)) (D2ℓ θ P.η0 ω b) θ)
    (hD2c : ∀ ω b, ContinuousOn (fun θ => D2ℓ θ P.η0 ω b) Θc) (ω : E) :
    ContinuousOn (fun u => P.D2rN D2ℓ L Δ n a u P.η0 ω) S := by
  rw [continuousOn_clm_apply]
  intro y
  have hc : Continuous (P.cptN L Δ n) := continuous_const.add (P.cclm (L n) (Δ n)).continuous
  have hcS : MapsTo (P.cptN L Δ n) S Θc := hS
  have hℓ : Continuous fun θ => P.ℓ θ P.η0 ω :=
    continuous_iff_continuousAt.2 fun θ => (P.d1 θ P.η0 ω).continuousAt
  have hDb : ∀ w, ContinuousOn (fun θ => P.Dℓ θ P.η0 ω w) Θc := fun w => by
    have e : (fun θ => P.Dℓ θ P.η0 ω w) = fun θ => ∑ b, w b * P.Dℓ θ P.η0 ω (Pi.single b 1) :=
      funext fun θ => clm_apply_eq_sum _ w
    rw [e]
    exact continuousOn_finsetSum _ fun b _ => continuousOn_const.mul
      (fun θ hθ => (hD2 θ hθ ω b).continuousAt.continuousWithinAt)
  have hE : ContinuousOn (fun u => Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / P.f0 ω) S :=
    ((Real.continuous_exp.comp (hℓ.comp hc)).div_const _).continuousOn
  have hD1 : ∀ w, ContinuousOn (fun u => P.Dℓ (P.cptN L Δ n u) P.η0 ω w) S := fun w =>
    (hDb w).comp hc.continuousOn hcS
  have hD2' : ContinuousOn (fun u => D2ℓ (P.cptN L Δ n u) P.η0 ω a (P.cclm (L n) (Δ n) y)) S :=
    ((hD2c ω a).comp hc.continuousOn hcS).clm_apply continuousOn_const
  have e : (fun u => P.D2rN D2ℓ L Δ n a u P.η0 ω y) = fun u =>
      Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / P.f0 ω *
          (Δ n a * D2ℓ (P.cptN L Δ n u) P.η0 ω a (P.cclm (L n) (Δ n) y)) +
        Δ n a * (P.Dℓ (P.cptN L Δ n u) P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)) *
          (Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / P.f0 ω *
            P.Dℓ (P.cptN L Δ n u) P.η0 ω (P.cclm (L n) (Δ n) y)) := by
    funext u
    simp [D2rN, DrC, smul_eq_mul]
  rw [e]
  exact (hE.mul (continuousOn_const.mul hD2')).add
    ((continuousOn_const.mul ((hD1 _).add continuousOn_const)).mul (hE.mul (hD1 _)))

/-- **`thm:lk-main`(d3) for the noiseless data with the nuisance known** (`H = {η₀}`): for every admissible
`(U, 𝒰, H', H₁)` of the representation `repQ` (the hypotheses of `sec:lk-hyp`), the log-likelihood ratio of the
Gaussian experiment is uniformly quadratic on balls (`LkD3`). Inputs besides `AllHyp`: measurable weights, the
`C²` clause of Assumption F at `η₀` on `Θ_c` (`hD2`, `hD2c`), and `ϑ(n,u) ∈ Θ_c` on every ball for large `n`. -/
theorem lkD3_repQ_eta0 (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (w : Fin q → E → ℝ)
    (hw : ∀ j, Measurable (w j)) (b : ℕ → ℝ) (RΘ CF BH : ℝ) (Θc : Set (Fin q → ℝ))
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hD2 : ∀ θ ∈ Θc, ∀ ω b', HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single b' 1)) (D2ℓ θ P.η0 ω b') θ)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, P.cptN L Δ n u ∈ Θc) :
    LkD3 ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ w b RΘ CF BH Θc {P.η0} kl₁ kl₂) := by
  intro U 𝒰 H' H₁ hA
  obtain ⟨hP, -, h2, -, h4, -, hE, -, -, -, hB⟩ := hA
  obtain ⟨-, h𝒰b, -, -, -, -, hη0, -, hH₁, -, hH₁n⟩ := hP
  have hH' : H' ⊆ {P.η0} := fun η hη => hB η hη
  have h₁ : H₁ = {P.η0} := hH₁n.subset_singleton_iff.1 (hH₁.trans hH')
  have hη0' : P.η0 ∈ H' := hη0
  have h2' : HF2 (P.repQ L Kd x Δ Wh D2ℓ w b RΘ CF BH Θc {P.η0} kl₁ kl₂) {P.η0} := fun T ε hε =>
    (h2 T ε hε).mono fun n hn u hu η hη a => hn u hu η (by rw [mem_singleton_iff.1 hη]; exact hη0') a
  have hMm : ∀ n a, Measurable (P.MeC w L Δ b (CsN RΘ CF BH) n a) := fun n a =>
    P.measurable_MeC w hw L Δ b _ n a
  have hLM := P1CovData.l2_localM_of_tr Wh hMm h𝒰b hη0' h2' h4 hE
  have hR := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  have hdv := P.isDeriv_p1CovC L Kd x Δ hx
  have hW := L2Rep.whitensAt_of_whitensCov (P1CovData.l2Rep_whitens (C := P.p1CovC L Kd x Δ) (Wh := Wh)
    (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH)))
  have hη := L2Rep.nuisCondEigen_base_L4 (C := (P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
    (P.DrC L Δ)) hdv hW rfl hLM hR
  have hc1 : ∀ i j, Tendsto (fun n => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
      (P.DrC L Δ)).info n P.η0 i j - ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
      (P.DrC L Δ)).info n P.η0 i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self _).symm
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn
      (fun u => ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
        (P.MeC w L Δ b (CsN RΘ CF BH))).D2r n a u P.η0 y) (closedBall 0 T) := fun T =>
    (hball T).mono fun n hn a y => P.continuousOn_D2rN D2ℓ L Δ n a hn hD2 hD2c y.1
  have := L2Rep.unifQuadApproxOn_base_L4 (CovData.isCovExper_toExper _) hdv hW rfl hLM hR hC2 hη hc1
  rw [h₁]
  exact this

end NlBetaFamily

end MLEJets.NlBeta
