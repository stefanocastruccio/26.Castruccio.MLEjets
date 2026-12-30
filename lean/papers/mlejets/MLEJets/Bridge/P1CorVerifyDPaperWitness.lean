import MLEJets.Bridge.P1CorVerifyDPaper
import MLEJets.Bridge.P1CorVerifyDWitness
import MLEJets.Bridge.P1CorVerifyCPaperWitness

/-!
# `cor:verify`(d) at paper level: non-vacuity

`P1ScoreLocal'.cor_verify_d_paper` is not vacuous: every hypothesis holds for the smooth witness `smLocal`
(`log f_{τ,η} = τ + ηw_{γ'} − (s/2)log(1+|ω|²)`, `q = 1`, any `d ≥ 1`, `s > d`, `2γ' > d`), `Θ = H = [-1/2,1/2]`,
`R = 1`, `η* = 0`, and the cube design (`K_n = n+1` distinct points of `[0,1]^d`, fill distance `≤ √d K_n^{-1/d}`,
`D = K₂ = [0,1]^d`). `ass:nlglobal`: `r_ϑ ≡ e^τ − 1`, `∫_{|ω|≤K}r_ϑ² ≥ e^{-1}τ²|B_K|`; the `ω`-gradient of
`log f_ϑ` is `−s ω/(1+|ω|²)`, of norm `≤ 2s(1+|ω|)⁻¹`; the score `s_τ ≡ 1` has zero gradient. Only one jet
coordinate (as for the other (d) witness).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.Taper MLEJets.Part1Lower

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section WitnessD

variable (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ')

lemma smLωE_norm {s : ℝ} (hs0 : 0 ≤ s) (ω : E) : ‖smLωE (d := d) s ω‖ ≤ 2 * s * GaussianLean.R1.wP 1 ω := by
  unfold smLωE
  rw [norm_smul, norm_smul, two_smul, ← two_smul ℝ (innerSL ℝ ω), norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ s / 2),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖ω‖ ^ 2)⁻¹), wP_one_eq]
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have key : (1 + r ^ 2)⁻¹ * (|(2 : ℝ)| * r) ≤ 4 * (1 + r)⁻¹ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [inv_mul_le_iff₀ (by positivity)]
    rw [show (1 + r ^ 2) * (4 * (1 + r)⁻¹) = 4 * (1 + r ^ 2) / (1 + r) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc s / 2 * ((1 + r ^ 2)⁻¹ * (|(2 : ℝ)| * r)) ≤ s / 2 * (4 * (1 + r)⁻¹) := by gcongr
    _ = 2 * s * (1 / (1 + r)) := by ring

lemma sm_Dℓ_const (θ : Fin 1 → ℝ) (a : Fin 1) :
    (fun ω' : E => (smLocal (d := d) s γ' hs hγ').Dℓ θ (smLocal (d := d) s γ' hs hγ').η0 ω' (Pi.single a 1)) =
      fun _ => 1 := funext fun ω => sm_Dℓ_one s γ' hs hγ' θ a ω

lemma sm_glob_d : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ wΘ,
    c * ∑ a, (θ a - (smLocal (d := d) s γ' hs hγ').θ0 a) ^ 2 *
      (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP ((smLocal (d := d) s γ' hs hγ').γ a) ω ^ 2) - C ≤
    ∫ ω in closedBall (0 : E) K', (Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 ω) /
      Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ (smLocal (d := d) s γ' hs hγ').θ0
        (smLocal (d := d) s γ' hs hγ').η0 ω) - 1) ^ 2 := by
  refine ⟨Real.exp (-1), Real.exp_pos _, 0, Eventually.of_forall fun K' θ hθ => ?_⟩
  have hθ' : |θ 0| ≤ 1 / 2 := by
    have := (norm_le_pi_norm θ 0).trans (by simpa [wΘ, dist_eq_norm] using hθ)
    rw [Real.norm_eq_abs] at this; linarith
  have key := exp_sub_one_sq_ge hθ'
  have hr : ∀ ω : E, Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 ω) /
      Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ (smLocal (d := d) s γ' hs hγ').θ0
        (smLocal (d := d) s γ' hs hγ').η0 ω) - 1 = Real.exp (θ 0) - 1 :=
    fun ω => sm_rTh s γ' hs hγ' θ ω
  have hw : ∀ ω : E, GaussianLean.R1.wP ((smLocal (d := d) s γ' hs hγ').γ 0) ω = 1 := fun ω => by
    simp [GaussianLean.R1.wP, smLocal, P1ScoreFamily.toLocal', smFamily]
  simp only [hr, hw, Fin.sum_univ_one, setIntegral_const, smul_eq_mul, one_pow, mul_one]
  have hθ00 : (smLocal (d := d) s γ' hs hγ').θ0 0 = 0 := rfl
  rw [hθ00, sub_zero, sub_zero]
  have hv : 0 ≤ volume.real (closedBall (0 : E) K') := measureReal_nonneg
  have h := mul_le_mul_of_nonneg_right key hv
  have e2 : Real.exp (-1) = Real.exp (-2 * (1 / 2)) := by norm_num
  rw [e2]
  nlinarith [h, hv]

lemma cubePt_fill_succ (hd : 0 < d) : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i,
    dist (cubePt d (n + 1) i) y ≤ √(d : ℝ) * (((n + 1 : ℕ) : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) :=
  Eventually.of_forall fun n => cubePt_fill hd (Nat.le_add_left 1 n)

/-- **`cor_verify_d_paper` is not vacuous**: all its hypotheses hold for `smLocal` on the cube design
(`Θ = H = [-1/2,1/2]`, `R = 1`, `η* = 0`); the statement is its conclusion there (`ass:info`, `ass:ident`, and both
clauses of `thm:main1`(b)). -/
theorem cor_verify_d_paper_witness [Nontrivial (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d) :
    type_of% ((smLocal (d := d) s γ' hs hγ').cor_verify_d_paper (hR := one_pos) (hΘc := wΘ_compact)
      (hΘcv := wΘ_convex) (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') hd
      (smLocal_scoreC2 s γ' hs hγ') (K := fun n => n + 1) (x := fun n => cubePt d (n + 1))
      (fun n => cubePt_injective (by omega) (n + 1)) (fun n => Nat.le_add_left 1 n)
      (tendsto_add_atTop_nat 1) unitCube_bounded (fun n j => cubePt_mem j) unitCube_interior_nonempty
      (cubePt_fill_succ (by omega))
      (fun a => by simp [smLocal, P1ScoreFamily.toLocal', smFamily])
      (fun b => by rw [sm_Dℓ_const]; exact differentiable_const _)
      ⟨0, fun b ω => by rw [sm_Dℓ_const]; simp⟩
      ⟨1, one_pos, Eventually.of_forall fun K' b => by
        simp only [sm_Dℓ_one]; simp [smLocal, P1ScoreFamily.toLocal', smFamily]⟩
      ⟨1, one_pos, Eventually.of_forall fun K' v => by simp only [sm_Dℓ_one]; simp [mul_comm]⟩
      (fun _ ω => smLωE (d := d) s ω) (AL := 2 * s) (by have := (Nat.cast_nonneg d).trans hs.le; positivity)
      (fun θ _ ω _ => sm_hLdE s γ' hs hγ' θ ω)
      (fun θ _ ω _ => smLωE_norm ((Nat.cast_nonneg d).trans hs.le) ω)
      (fun _ _ _ => 0) (fun θ _ a ω _ => by rw [sm_Dℓ_const]; exact hasFDerivAt_const _ _)
      (fun θ _ a ω _ => by
        rw [norm_zero]
        have := (Nat.cast_nonneg d).trans hs.le
        have h1 := wP_nonneg' (d := d) ((smLocal (d := d) s γ' hs hγ').γ a) ω
        have h2 := wP_nonneg' (d := d) 1 ω
        positivity)
      (sm_glob_d s γ' hs hγ')
      (H := wH) (fun η hη => (smH_HR s γ' hs hγ' hη).1) (fun η hη => (smH_HR s γ' hs hγ' hη).2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int (ηs := 0) wH_zero) :=
  (smLocal (d := d) s γ' hs hγ').cor_verify_d_paper (hR := one_pos) (hΘc := wΘ_compact)
      (hΘcv := wΘ_convex) (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') hd
      (smLocal_scoreC2 s γ' hs hγ') (K := fun n => n + 1) (x := fun n => cubePt d (n + 1))
      (fun n => cubePt_injective (by omega) (n + 1)) (fun n => Nat.le_add_left 1 n)
      (tendsto_add_atTop_nat 1) unitCube_bounded (fun n j => cubePt_mem j) unitCube_interior_nonempty
      (cubePt_fill_succ (by omega))
      (fun a => by simp [smLocal, P1ScoreFamily.toLocal', smFamily])
      (fun b => by rw [sm_Dℓ_const]; exact differentiable_const _)
      ⟨0, fun b ω => by rw [sm_Dℓ_const]; simp⟩
      ⟨1, one_pos, Eventually.of_forall fun K' b => by
        simp only [sm_Dℓ_one]; simp [smLocal, P1ScoreFamily.toLocal', smFamily]⟩
      ⟨1, one_pos, Eventually.of_forall fun K' v => by simp only [sm_Dℓ_one]; simp [mul_comm]⟩
      (fun _ ω => smLωE (d := d) s ω) (AL := 2 * s) (by have := (Nat.cast_nonneg d).trans hs.le; positivity)
      (fun θ _ ω _ => sm_hLdE s γ' hs hγ' θ ω)
      (fun θ _ ω _ => smLωE_norm ((Nat.cast_nonneg d).trans hs.le) ω)
      (fun _ _ _ => 0) (fun θ _ a ω _ => by rw [sm_Dℓ_const]; exact hasFDerivAt_const _ _)
      (fun θ _ a ω _ => by
        rw [norm_zero]
        have := (Nat.cast_nonneg d).trans hs.le
        have h1 := wP_nonneg' (d := d) ((smLocal (d := d) s γ' hs hγ').γ a) ω
        have h2 := wP_nonneg' (d := d) 1 ω
        positivity)
      (sm_glob_d s γ' hs hγ')
      (H := wH) (fun η hη => (smH_HR s γ' hs hγ' hη).1) (fun η hη => (smH_HR s γ' hs hγ' hη).2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int (ηs := 0) wH_zero

end WitnessD

end MLEJets.Bridge
