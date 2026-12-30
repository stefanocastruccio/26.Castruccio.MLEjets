import MLEJets.Bridge.MaternNoisyFamily_52v
import MLEJets.Bridge.P1CorVerifyDWitness

/-!
# non-vacuity of the noisy hypotheses `InfoEpsJet` and `hkl` (Matérn, known smoothness, `d ≤ 3`)

For the Matérn model with known smoothness and measurement error `σ₀² > 0` (`maternNoisy_52v`, `d ≤ 3`), on every
prop:nlorders design (`QuasiUnifK2`: locations in a bounded set, repeats allowed, fill distance `≤ CKₙ^{-1/d}` on a
set with nonempty interior, `Kₙ → ∞`), in particular on the cube grid `cubePt d` of `[0,1]^d`:

* `ass:infoeps` (`InfoEpsJet`) at the truth and at every nuisance value (`rebase`);
* `ass:identeps` in the paper's direction `KL(P_ϑ ‖ P₀)` on `Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))` (the `hkl` of
  `noisy_bvm_lin_paper_52h`, `semipar_noisy_{ii,iii}_klfwd_52l` and the 52q working-family theorems) and in the
  `klM` form on `noisyLocSetS Θ S` (the `hkl` of the ML clauses of `thm_part2_ab_paper_52f`), at the truth and at
  every nuisance value;
* the same for the extension `Pe` used by `noisy_bvm_lin_paper_52h` and for the `h*`-model `augN` of `thm:semipar`
  (every `h*`), with `ass:nlnondeg`, `JointC2`, `ScoreC2`;
* full instantiations: `maternNoisy_bvm_52v` (`noisy_bvm_lin_paper_52h`, all hypotheses discharged),
  `maternNoisy_mle_fixed_52v` (`noisy_mle_fixed_Sc_paper_52f`), and the bundle **`noisy_hyps_witness_matern_52v`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.NoisyScaleR52v

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton ProbabilityTheory
open MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

variable {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "PM" => maternNoisy_52v s hs hd4

/-! ### The cube grid is a prop:nlorders design -/

/-- **The cube grid of `[0,1]^d` is a prop:nlorders design** (`QuasiUnifK2`, `Kₙ = n`, `C = √d`). -/
theorem cube_quasiUnifK2_52v (hd : 0 < d) :
    QuasiUnifK2 (MLEJets.Part1Lower.unitCube d) (fun n => n) (MLEJets.Part1Lower.cubePt d) := by
  refine ⟨fun n j => MLEJets.Part1Lower.cubePt_mem j, MLEJets.Part1Lower.unitCube d,
    unitCube_interior_nonempty, √d, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn y hy
  obtain ⟨j, hj⟩ := MLEJets.Part1Lower.exists_cubePt_near hd hn hy
  refine ⟨j, ?_⟩
  rw [dist_comm]
  refine hj.trans ?_
  have h2 := MLEJets.Part1Lower.rpow_inv_le_two_cubeM (d := d) hd hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (0 : ℝ) < MLEJets.Part1Lower.cubeM d n := by exact_mod_cast MLEJets.Part1Lower.cubeM_pos (d := d) hn
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  rw [Real.rpow_neg hn0.le, ← one_div, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left hsd (by positivity) h2

lemma cube_tendsto_52v : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

/-! ### The working family -/

/-- `ass:nlnondeg` of the Matérn family at every nuisance value `η`. -/
theorem maternNoisy_nlNondeg_any_52v (η : P2Vec 1) : (PM).NlNondegAt η := by
  have hν : (d : ℝ) < 2 * (s / 2) := by linarith
  have hsl := (Part1Lower.maternBoundaryDensity (d := d) (Real.exp_pos (η 0)) hν).slowVar
  have hf : (fun ω : E => Real.exp ((PM).ℓ (PM).θ0 η ω)) = Part1Lower.maternDens (Real.exp (η 0)) (s / 2) := by
    funext ω
    rw [maternNoisy_exp_52v]; simp [maternNoisy_52v]
  have hD : ∀ b, (fun ω : E => (PM).Dℓ (PM).θ0 η ω (Pi.single b 1)) = fun _ => 1 := fun b => by
    funext ω; exact maternNoisy_score_52v s hs hd4 _ _ ω b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]; exact hsl
  · intro b; rw [hD]; exact differentiable_const _
  · refine ⟨0, fun b ω => ?_⟩
    rw [hD]
    have : fderiv ℝ (fun _ : E => (1 : ℝ)) ω = 0 := fderiv_const_apply 1
    rw [this, norm_zero, zero_mul]
  · refine ⟨1, one_pos, Eventually.of_forall fun K' b => ?_⟩
    simp only [maternNoisy_score_52v]
    show 1 * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * (0 : ℝ))) ≤ _
    simp
  · refine ⟨1, one_pos, Eventually.of_forall fun K' vj => ?_⟩
    simp only [maternNoisy_score_52v, Fin.sum_univ_one, one_pow, mul_one, one_mul]
    rw [integral_const, integral_const]
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (vj 0)]

lemma maternNoisy_γd_52v : ∀ j, 2 * (PM).γ j ≤ d := fun j => by
  show 2 * (0 : ℝ) ≤ d; simp

variable {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {σ0sq : ℝ}

/-- **`ass:infoeps` for the Matérn family on prop:nlorders designs**. -/
theorem maternNoisy_infoEpsJet_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    (PM).InfoEpsJet K x σ0sq :=
  infoEpsJet_of_nlNondeg_52v (PM) K x hσ hd (maternNoisy_γd_52v s hs hd4)
    (maternNoisy_nlNondegAt_52v s hs hd4) hD hQ hK

/-- **`ass:infoeps` at every nuisance value** (the re-based families). -/
theorem maternNoisy_infoEpsJet_rebase_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {η : P2Vec 1}
    (hη : η ∈ (PM).H') : ((PM).rebase hη).InfoEpsJet K x σ0sq :=
  infoEpsJet_of_nlNondeg_52v ((PM).rebase hη) K x hσ hd (maternNoisy_γd_52v s hs hd4)
    (maternNoisy_nlNondeg_any_52v s hs hd4 η) hD hQ hK

/-- **`ass:identeps` for the Matérn family, paper's direction and coordinates** (any bounded `Θ`, compact
`S ⊂ (0,∞)`). -/
theorem maternNoisy_hkl_lin_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Θ : Set (Fin 1 → ℝ)}
    (hΘb : Bornology.IsBounded Θ) {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PM).noisyLinSet ((PM).natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 (((PM).noisyCov K x ((PM).natΔ K x σ0sq) ((PM).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig
          n (noisyLinG ((PM).natΔ K x σ0sq) σ0sq n v) (PM).η0))
        (multivariateGaussian 0 (((PM).noisyCov K x ((PM).natΔ K x σ0sq) ((PM).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.Sig n 0 (PM).η0))).toReal :=
  scale_hkl_lin_52v (PM) K x σ0sq hσ (fun ω => maternNoisy_score_52v s hs hd4 _ _ ω 0)
    (maternNoisy_infoEpsJet_52v s hs hd4 hσ hd hD hQ hK)
    (fun θ _ ω => maternNoisy_scale_52v s hs hd4 θ _ ω) hΘb hSc hSpos

/-- **`ass:identeps` for the Matérn family, `klM` form on `noisyLocSetS Θ S`** (the ML clauses of
`thm_part2_ab_paper_52f`). -/
theorem maternNoisy_hkl_log_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Θ : Set (Fin 1 → ℝ)}
    (hΘb : Bornology.IsBounded Θ) {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (PM).noisyLocSetS ((PM).natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖u‖ ^ 2 - C₀ ≤
        ((PM).noisyCov K x ((PM).natΔ K x σ0sq) ((PM).natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u (PM).η0 :=
  scale_hkl_log_52v (PM) K x σ0sq hσ (fun ω => maternNoisy_score_52v s hs hd4 _ _ ω 0)
    (maternNoisy_infoEpsJet_52v s hs hd4 hσ hd hD hQ hK)
    (fun θ _ ω => maternNoisy_scale_52v s hs hd4 θ _ ω) hΘb hSc hSpos

/-- **`ass:identeps` at every nuisance value `η ∈ H'`** (data from `P_{ϑ₀,η}`, the "whatever the value of the
nuisance" clauses of `thm_part2_ab_paper_52f`), `klM` form, for the re-based family. -/
theorem maternNoisy_hkl_log_rebase_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {η : P2Vec 1}
    (hη : η ∈ (PM).H') {Θ : Set (Fin 1 → ℝ)}
    (hΘb : Bornology.IsBounded Θ) {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ ((PM).rebase hη).noisyLocSetS (((PM).rebase hη).natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖u‖ ^ 2 - C₀ ≤ (((PM).rebase hη).noisyCov K x (((PM).rebase hη).natΔ K x σ0sq)
        (((PM).rebase hη).natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u ((PM).rebase hη).η0 :=
  scale_hkl_log_52v ((PM).rebase hη) K x σ0sq hσ (fun ω => maternNoisy_score_52v s hs hd4 0 η ω 0)
    (maternNoisy_infoEpsJet_rebase_52v s hs hd4 hσ hd hD hQ hK hη)
    (fun θ _ ω => maternNoisy_scale_52v s hs hd4 θ _ ω) hΘb hSc hSpos

/-! ### The extension `Pe` of `noisy_bvm_lin_paper_52h` -/

section Ext

variable {R : ℝ} (hR : 0 < R) {Θ : Set (Fin 1 → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ (maternNoisyLocal_52v s hs hd4).U)
  (hΘ : Θ ∈ 𝓝 (maternNoisyLocal_52v s hs hd4).θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (maternNoisyLocal_52v s hs hd4)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

lemma maternNoisy_Pe_ell0_52v (ω : E) : (Pe).ℓ (Pe).θ0 (Pe).η0 ω = (PM).ℓ (PM).θ0 (PM).η0 ω :=
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (maternNoisyLocal_52v s hs hd4)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).ℓe_eq R hR
    (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (maternNoisyLocal_52v s hs hd4)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).θ0_mem (Pe).η0_mem ω

lemma maternNoisy_Pe_score0_52v (ω : E) (b : Fin 1) : (Pe).Dℓ (Pe).θ0 (Pe).η0 ω (Pi.single b 1) = 1 := by
  have h := (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (maternNoisyLocal_52v s hs hd4)) hΘc hΘcv hΘU
    (mem_of_mem_nhds hΘ)).Dℓe_eq R hR (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (maternNoisyLocal_52v s hs hd4))
      hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).θ0_mem (Pe).η0_mem ω
  have h2 := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (Pi.single b 1)) h
  exact h2.trans (maternNoisy_score_52v s hs hd4 0 0 ω b)

lemma maternNoisy_Pe_nlNondegAt_52v : (Pe).NlNondegAt (Pe).η0 :=
  nlNondegAt_congr_52v (Q := PM) rfl (maternNoisy_Pe_ell0_52v s hs hd4 hR hΘc hΘcv hΘU hΘ)
    (fun ω b => (maternNoisy_Pe_score0_52v s hs hd4 hR hΘc hΘcv hΘU hΘ ω b).trans
      (maternNoisy_score_52v s hs hd4 _ _ ω b).symm) (maternNoisy_nlNondegAt_52v s hs hd4)

/-- **`ass:infoeps` for the extension `Pe`** (the form in which `noisy_bvm_lin_paper_52h` states it). -/
theorem maternNoisy_Pe_infoEpsJet_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    (Pe).InfoEpsJet K x σ0sq :=
  infoEpsJet_of_nlNondeg_52v (Pe) K x hσ hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp)
    (maternNoisy_Pe_nlNondegAt_52v s hs hd4 hR hΘc hΘcv hΘU hΘ) hD hQ hK

/-- **`ass:identeps` for the extension `Pe`, paper's direction** (the `hkl` of `noisy_bvm_lin_paper_52h`). -/
theorem maternNoisy_Pe_hkl_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (Pe).noisyLinSet ((Pe).natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 (((Pe).noisyCov K x ((Pe).natΔ K x σ0sq) ((Pe).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig
          n (noisyLinG ((Pe).natΔ K x σ0sq) σ0sq n v) (maternNoisyLocal_52v s hs hd4).η0))
        (multivariateGaussian 0 (((Pe).noisyCov K x ((Pe).natΔ K x σ0sq) ((Pe).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.Sig n 0 (maternNoisyLocal_52v s hs hd4).η0))).toReal := by
  have h0 : (maternNoisyLocal_52v s hs hd4).θ0 ∈ Θ := mem_of_mem_nhds hΘ
  have hη0 : (maternNoisyLocal_52v s hs hd4).η0 ∈ (maternNoisyLocal_52v s hs hd4).H' := (maternNoisyLocal_52v s hs hd4).η0_mem
  have hη0R : (maternNoisyLocal_52v s hs hd4).η0 ∈ Metric.ball (maternNoisyLocal_52v s hs hd4).η0 R := Metric.mem_ball_self hR
  have hscale : ∀ θ ∈ Θ, ∀ ω, (Pe).ℓ θ (Pe).η0 ω = (Pe).ℓ (Pe).θ0 (Pe).η0 ω + (θ 0 - (Pe).θ0 0) := by
    intro θ hθ ω
    have e1 := extend_ell_eq_52h (maternNoisyLocal_52v s hs hd4) hR hΘc hΘcv hΘU hΘ hθ hη0 hη0R ω
    have e2 := extend_ell_eq_52h (maternNoisyLocal_52v s hs hd4) hR hΘc hΘcv hΘU hΘ h0 hη0 hη0R ω
    have e3 := maternNoisy_scale_52v s hs hd4 θ (maternNoisy_52v s hs hd4).η0 ω
    exact e1.trans (e3.trans (congrArg (fun t => t + (θ 0 - (maternNoisy_52v s hs hd4).θ0 0)) e2.symm))
  exact scale_hkl_lin_52v (Pe) K x σ0sq hσ (fun ω => maternNoisy_Pe_score0_52v s hs hd4 hR hΘc hΘcv hΘU hΘ ω 0)
    (maternNoisy_Pe_infoEpsJet_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK) hscale hΘc.isBounded hSc hSpos

/-- **`thm:bvm` with measurement error for the Matérn model, every hypothesis discharged** (`noisy_bvm_lin_paper_52h`
with `ScoreC2`, `ass:infoeps` and `ass:identeps` proved): on every prop:nlorders design, the posterior of the
paper's local parameter `Δₙ⁻¹(ϑ^ε - ϑ^ε₀)` is `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` in total variation, with mean `Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem maternNoisy_bvm_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq) :
    type_of% (noisy_bvm_lin_paper_52h (maternNoisyLocal_52v s hs hd4) hR hΘc hΘcv hΘU hΘ K x σ0sq hσ (maternNoisyLocal_scoreC2_52v s hs hd4)
      hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp) hK
      (maternNoisy_Pe_infoEpsJet_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK) hD hQ.1 hSc hSpos hS0
      (maternNoisy_Pe_hkl_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK hSc hSpos)) :=
  noisy_bvm_lin_paper_52h (maternNoisyLocal_52v s hs hd4) hR hΘc hΘcv hΘU hΘ K x σ0sq hσ (maternNoisyLocal_scoreC2_52v s hs hd4)
      hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp) hK
      (maternNoisy_Pe_infoEpsJet_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK) hD hQ.1 hSc hSpos hS0
      (maternNoisy_Pe_hkl_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK hSc hSpos)

end Ext

/-! ### The `h*`-model of `thm:semipar` -/

section Aug

variable {r' : ℕ} (A : AugCoord (P2Vec 1) (P2Vec r')) (hs' : HStar d (maternNoisy_52v s hs hd4).γ')

/-- **`ass:infoeps` for the `h*`-model** `ϑ ↦ f_{ϑ,η₀}(1+h*)` (every admissible `h*`). -/
theorem maternNoisy_aug_infoEpsJet_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    ((PM).augN A hs').InfoEpsJet K x σ0sq :=
  infoEpsJet_of_nlNondeg_52v ((PM).augN A hs') K x hσ hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp)
    ((PM).augN_nlNondegAt A hs' (maternNoisy_nlNondegAt_52v s hs hd4)) hD hQ hK

/-- **`ass:identeps` for the `h*`-model, paper's direction** (the `hkl` of `semipar_noisy_{ii,iii}_klfwd_52l` and of
the 52q working-family theorems), every admissible `h*`, any bounded `Θ`, compact `S ⊂ (0,∞)`. -/
theorem maternNoisy_aug_hkl_52v (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Θ : Set (Fin 1 → ℝ)}
    (hΘb : Bornology.IsBounded Θ) {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ v ∈ ((PM).augN A hs').noisyLinSet (((PM).augN A hs').natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((((PM).augN A hs').noisyCov K x (((PM).augN A hs').natΔ K x σ0sq)
          (((PM).augN A hs').natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig
          n (noisyLinG (((PM).augN A hs').natΔ K x σ0sq) σ0sq n v) ((PM).augN A hs').η0))
        (multivariateGaussian 0 ((((PM).augN A hs').noisyCov K x (((PM).augN A hs').natΔ K x σ0sq)
          (((PM).augN A hs').natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n 0 ((PM).augN A hs').η0))).toReal := by
  have hscale : ∀ θ ∈ Θ, ∀ ω, ((PM).augN A hs').ℓ θ ((PM).augN A hs').η0 ω =
      ((PM).augN A hs').ℓ ((PM).augN A hs').θ0 ((PM).augN A hs').η0 ω + (θ 0 - ((PM).augN A hs').θ0 0) := by
    intro θ _ ω
    show (PM).ℓ θ (A.π₁ (A.ι ((PM).η0, 1))) ω + Real.log (1 + A.π₂ (A.ι ((PM).η0, 1)) * hs'.h ω) =
      ((PM).ℓ (PM).θ0 (A.π₁ (A.ι ((PM).η0, 1))) ω + Real.log (1 + A.π₂ (A.ι ((PM).η0, 1)) * hs'.h ω)) +
        (θ 0 - (PM).θ0 0)
    rw [maternNoisy_scale_52v s hs hd4 θ]
    ring
  have hD1 : ∀ ω, ((PM).augN A hs').Dℓ ((PM).augN A hs').θ0 ((PM).augN A hs').η0 ω (Pi.single 0 1) = 1 :=
    fun ω => maternNoisy_score_52v s hs hd4 0 (A.π₁ (A.ι ((maternNoisy_52v s hs hd4).η0, 1))) ω 0
  exact scale_hkl_lin_52v ((PM).augN A hs') K x σ0sq hσ hD1
    (maternNoisy_aug_infoEpsJet_52v s hs hd4 A hs' hσ hd hD hQ hK) hscale hΘb hSc hSpos

end Aug

/-! ### The concrete design and the bundle -/

/-- **Everything on the cube grid of `[0,1]^d`** (`d ∈ {1,2,3}`, `Kₙ = n`): `ass:infoeps` and `ass:identeps` (paper's
direction, every bounded `Θ`, every compact `S ⊂ (0,∞)`) for the Matérn model with noise, and `thm:bvm` with
measurement error with every hypothesis discharged (every compact convex `Θ ⊆ B(0,1)` with `τ₀ = 0` interior, every
`R > 0`, every compact `S ⊂ (0,∞)` with `σ₀²` interior). -/
theorem maternNoisy_cube_52v (hd : 1 ≤ d) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    (maternNoisy_52v s hs hd4).InfoEpsJet (fun n => n) (MLEJets.Part1Lower.cubePt d) σ0sq ∧
    type_of% (fun (Θ : Set (Fin 1 → ℝ)) (hΘb : Bornology.IsBounded Θ) (Sσ : Set ℝ) (hSc : IsCompact Sσ)
      (hSpos : Sσ ⊆ Ioi 0) => maternNoisy_hkl_lin_52v s hs hd4 (K := fun n => n)
        (x := MLEJets.Part1Lower.cubePt d) hσ hd MLEJets.Part1Lower.unitCube_bounded (cube_quasiUnifK2_52v hd)
        cube_tendsto_52v hΘb hSc hSpos) ∧
    type_of% (fun {R : ℝ} (hR : 0 < R) {Θ : Set (Fin 1 → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
      (hΘU : Θ ⊆ (maternNoisyLocal_52v s hs hd4).U) (hΘ : Θ ∈ 𝓝 (maternNoisyLocal_52v s hs hd4).θ0)
      {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq) =>
        maternNoisy_bvm_52v s hs hd4 (K := fun n => n) (x := MLEJets.Part1Lower.cubePt d) hR hΘc hΘcv hΘU hΘ hσ hd
          MLEJets.Part1Lower.unitCube_bounded (cube_quasiUnifK2_52v hd) cube_tendsto_52v hSc hSpos hS0) :=
  ⟨maternNoisy_infoEpsJet_52v s hs hd4 hσ hd MLEJets.Part1Lower.unitCube_bounded (cube_quasiUnifK2_52v hd)
      cube_tendsto_52v,
    fun Θ hΘb Sσ hSc hSpos => maternNoisy_hkl_lin_52v s hs hd4 hσ hd MLEJets.Part1Lower.unitCube_bounded
      (cube_quasiUnifK2_52v hd) cube_tendsto_52v hΘb hSc hSpos,
    fun {R} hR {Θ} hΘc hΘcv hΘU hΘ {Sσ} hSc hSpos hS0 => maternNoisy_bvm_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd
      MLEJets.Part1Lower.unitCube_bounded (cube_quasiUnifK2_52v hd) cube_tendsto_52v hSc hSpos hS0⟩

end MLEJets.Bridge.NoisyScaleR52v

namespace MLEJets.Bridge

open MLEJets.Bridge.NoisyScaleR52v

/-- ** bundle: the noisy hypotheses are satisfiable** (Matérn model with known smoothness, noise
`σ₀² > 0`, `d ≤ 3`, prop:nlorders designs, in particular the cube grid). Components:
* generic: `infoEpsJet_of_nlNondeg_52v` (`ass:nlnondeg` + prop:nlorders design ⇒ `ass:infoeps`),
  `scale_hkl_lin_52v`, `scale_hkl_log_52v` (scale family + `ass:infoeps` ⇒ `ass:identeps`, both KL directions);
* the design: `cube_quasiUnifK2_52v`;
* the family: `maternNoisy_nlNondegAt_52v`, `maternNoisy_nlNondeg_any_52v`, `maternNoisy_jointC2_52v`,
  `maternNoisyLocal_scoreC2_52v`;
* `thm_part2_ab_paper_52f` hypotheses: `maternNoisy_infoEpsJet_52v`, `maternNoisy_infoEpsJet_rebase_52v`,
  `maternNoisy_hkl_log_52v`, `maternNoisy_hkl_log_rebase_52v` (and `maternNoisy_hkl_lin_52v`);
* `noisy_bvm_lin_paper_52h` hypotheses and conclusion: `maternNoisy_Pe_infoEpsJet_52v`, `maternNoisy_Pe_hkl_52v`,
  `maternNoisy_bvm_52v`;
* `semipar_noisy_{ii,iii}_*_52l/52q` hypotheses (`h*`-model, every `h*`): `maternNoisy_aug_infoEpsJet_52v`,
  `maternNoisy_aug_hkl_52v` (with `maternNoisy_infoEpsJet_52v` for (ii), `maternNoisy_nlNondegAt_52v` +
  `QuasiUnifK2` for (iii), `maternNoisy_jointC2_52v`);
* the cube grid: `maternNoisy_cube_52v`. -/
theorem noisy_hyps_witness_matern_52v :
    (type_of% @infoEpsJet_of_nlNondeg_52v) ∧ (type_of% @scale_hkl_lin_52v) ∧ (type_of% @scale_hkl_log_52v) ∧
    (type_of% @cube_quasiUnifK2_52v) ∧ (type_of% @maternNoisy_nlNondegAt_52v) ∧
    (type_of% @maternNoisy_nlNondeg_any_52v) ∧ (type_of% @maternNoisy_jointC2_52v) ∧
    (type_of% @maternNoisyLocal_scoreC2_52v) ∧ (type_of% @maternNoisy_infoEpsJet_52v) ∧
    (type_of% @maternNoisy_infoEpsJet_rebase_52v) ∧ (type_of% @maternNoisy_hkl_lin_52v) ∧
    (type_of% @maternNoisy_hkl_log_52v) ∧ (type_of% @maternNoisy_hkl_log_rebase_52v) ∧
    (type_of% @maternNoisy_Pe_infoEpsJet_52v) ∧ (type_of% @maternNoisy_Pe_hkl_52v) ∧
    (type_of% @maternNoisy_bvm_52v) ∧ (type_of% @maternNoisy_aug_infoEpsJet_52v) ∧
    (type_of% @maternNoisy_aug_hkl_52v) ∧ (type_of% @maternNoisy_cube_52v) :=
  ⟨@infoEpsJet_of_nlNondeg_52v, @scale_hkl_lin_52v, @scale_hkl_log_52v, @cube_quasiUnifK2_52v,
    @maternNoisy_nlNondegAt_52v, @maternNoisy_nlNondeg_any_52v, @maternNoisy_jointC2_52v,
    @maternNoisyLocal_scoreC2_52v, @maternNoisy_infoEpsJet_52v, @maternNoisy_infoEpsJet_rebase_52v,
    @maternNoisy_hkl_lin_52v, @maternNoisy_hkl_log_52v, @maternNoisy_hkl_log_rebase_52v,
    @maternNoisy_Pe_infoEpsJet_52v, @maternNoisy_Pe_hkl_52v, @maternNoisy_bvm_52v,
    @maternNoisy_aug_infoEpsJet_52v, @maternNoisy_aug_hkl_52v, @maternNoisy_cube_52v⟩

end MLEJets.Bridge
