import MLEJets.Bridge.P1CorVerifyCPaperB2
import MLEJets.Bridge.P1CorVerifyGridWitnessFull

/-!
# `cor:verify`(c) at paper level: non-vacuity

`P1ScoreLocal'.cor_verify_c_paper_B2` (hence `cor_verify_c_paper`) is not vacuous: every hypothesis holds for the
smooth witness `smLocal` of `cor_verify_c_witness_full` (`f_{τ,η} = e^τ e^{ηw_{γ'}}(1+|ω|²)^{-s/2}`, `q = 1`, any
`d ≥ 1`, `s > d`, `2γ' > d`), `Θ = H = [-1/2,1/2]`, `R = 1`, the full grid `hℤ^d ∩ [0,1]^d`, `h = 1/(n+1)`.
`ass:global` holds in the paper's form, `∫_{C_h}(f_{ϑ,h}/f_{ϑ₀,h}-1)² = |C_h|(e^τ-1)² ≥ e^{-1}|C_h|τ² =
(2/c_D)e^{-1}Ĩ_h τ²` (`sm_globalP`), and the gradient bounds at every `ϑ` (`sm_hGd`, `sm_hGb`). Only one jet coordinate
(a two-coordinate grid witness needs an explicit nondegenerate Whittle limit and was not attempted).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Witness

variable (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ')

lemma sm_Dℓ_one (θ : Fin 1 → ℝ) (a : Fin 1) (ω : E) :
    (smLocal (d := d) s γ' hs hγ').Dℓ θ (smLocal (d := d) s γ' hs hγ').η0 ω (Pi.single a 1) = 1 := by
  rw [Subsingleton.elim a 0]
  simp [smLocal, P1ScoreFamily.toLocal', smFamily]

/-- `∇_ω ∂_τf_ϑ = f_ϑ∇_ω log f_ϑ` (here `∂_τf = f`). -/
noncomputable def smGω (θ : Fin 1 → ℝ) (_a : Fin 1) (w : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 (WithLp.toLp 2 w)) • smLω s w

lemma sm_hGd (θ : Fin 1 → ℝ) (a : Fin 1) (w : Fin d → ℝ) :
    HasFDerivAt (fun w' : Fin d → ℝ => (smLocal (d := d) s γ' hs hγ').Dℓ θ (smLocal (d := d) s γ' hs hγ').η0
      (WithLp.toLp 2 w') (Pi.single a 1) *
        Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 (WithLp.toLp 2 w')))
      (smGω s γ' hs hγ' θ a w) w := by
  have e : (fun w' : Fin d → ℝ => (smLocal (d := d) s γ' hs hγ').Dℓ θ (smLocal (d := d) s γ' hs hγ').η0
      (WithLp.toLp 2 w') (Pi.single a 1) *
        Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 (WithLp.toLp 2 w'))) =
      fun w' => Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 (WithLp.toLp 2 w')) := by
    funext w'; rw [sm_Dℓ_one, one_mul]
  rw [e]
  exact (sm_hLd s γ' hs hγ' θ w).exp

lemma sm_hGb (θ : Fin 1 → ℝ) (a : Fin 1) (w : Fin d → ℝ) :
    ‖smGω s γ' hs hγ' θ a w‖ ≤ 2 * s * max 1 √d * wN ((smLocal (d := d) s γ' hs hγ').γ a) ‖(WithLp.toLp 2 w : E)‖ *
      (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ *
      Real.exp ((smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0 (WithLp.toLp 2 w)) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hγ0 : (smLocal (d := d) s γ' hs hγ').γ a = 0 := rfl
  rw [hγ0, show wN 0 ‖(WithLp.toLp 2 w : E)‖ = 1 by simp [wN], mul_one]
  unfold smGω
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (sm_Lω_norm hs0 w) (Real.exp_pos _).le

lemma sm_volCube (n : ℕ) : ∫ _ in gridCube (d := d) (gh n) 0, (1 : ℝ) = (2 * π / gh n) ^ d := by
  have hr : 0 ≤ (1 - 0) * π / gh n := by have := gh_pos n; positivity
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_gridCube hr]
  congr 1; ring

/-- **`ass:global` in the paper's form for the witness**: `∫_{C_h}(f_{ϑ,h}/f_{ϑ₀,h}-1)² ≥ c Ĩ_h τ²`. -/
lemma sm_globalP [Nontrivial (EuclideanSpace ℝ (Fin d))] {cD : ℝ} (hcD0 : 0 < cD) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ wΘ,
      c * ∑ a, (smLocal (d := d) s γ' hs hγ').whJL cD gh n a a * (θ a - (smLocal (d := d) s γ' hs hγ').θ0 a) ^ 2
        - C ≤ ∫ ω in (Ch (gh n) : Set E), (foldE (gh n) ((smLocal (d := d) s γ' hs hγ').fθL θ) ω /
          foldE (gh n) (smLocal (d := d) s γ' hs hγ').f0L ω - 1) ^ 2 := by
  set P := smLocal (d := d) s γ' hs hγ'
  set Pe := (P1ScoreLocal.retΘ P.toLocal wΘ_compact wΘ_convex (smΘ_U s γ' hs hγ')
      (mem_of_mem_nhds (smΘ_nhds s γ' hs hγ'))).extend 1 one_pos
  have hf : Pe.f0R = P.f0L := P.ret_f0R _ one_pos
  refine ⟨2 * Real.exp (-1) / cD, 0, by positivity, Eventually.of_forall fun n θ hθ => ?_⟩
  set t := θ 0 with htdef
  have hθ0 : P.θ0 0 = 0 := rfl
  have htT : |t| ≤ 1 / 2 := by have := smΘ_T s γ' hs hγ' θ hθ; rwa [hθ0, sub_zero] at this
  have hfθ : P.fθL θ = fun v => Real.exp t * P.f0L v := by
    funext v
    show Real.exp (smℓ s γ' θ 0 _) = Real.exp t * Real.exp (smℓ s γ' 0 0 _)
    rw [smℓ_split, ← Real.exp_add]; simp [htdef]
  have hratio : ∀ ω, foldE (gh n) (P.fθL θ) ω / foldE (gh n) P.f0L ω = Real.exp t := by
    intro ω
    rw [hfθ, P1ScoreLocal'.foldE_const_mul, mul_div_assoc, div_self, mul_one]
    rw [← hf]
    exact (foldE_pos_of_foldDens (Pe.foldDens_f0R (gh_pos n) (gh_le_one n)) (fun _ => Real.exp_pos _) ω).ne'
  have hint : ∫ ω in (Ch (gh n) : Set E), (foldE (gh n) (P.fθL θ) ω / foldE (gh n) P.f0L ω - 1) ^ 2 =
      (2 * π / gh n) ^ d * (Real.exp t - 1) ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_Ch (gh n)) (fun ω _ => by rw [hratio ω])]
    rw [setIntegral_const, smul_eq_mul, volume_real_Ch (gh_pos n)]
  rw [hint, Fin.sum_univ_one, sm_whJL, sm_volCube, hθ0, sub_zero, sub_zero]
  have h1 := exp_sub_one_sq_ge htT
  have hV : 0 ≤ (2 * π / gh n) ^ d := by have := gh_pos n; positivity
  have e : 2 * Real.exp (-1) / cD * (cD / 2 * (2 * π / gh n) ^ d * t ^ 2) =
      (2 * π / gh n) ^ d * (Real.exp (-2 * (1 / 2)) * t ^ 2) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hV

end Witness

section Witness2

variable (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ')

lemma sm_hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (gh n) 0,
    mEnv (gh n) ((smLocal (d := d) s γ' hs hγ').γ a) ω ^ 2 ≤
      C * (smLocal (d := d) s γ' hs hγ').whJL ((volume (closure (cubeD d))).toReal / (2 * π) ^ d) gh n a a := by
  set cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d with hcD
  have hcD0 : 0 < cD := div_pos cubeD_vol_pos (by positivity)
  have hγ0 : ∀ a, (smLocal (d := d) s γ' hs hγ').γ a = 0 := fun a => rfl
  refine ⟨2 / cD, fun n a => le_of_eq ?_⟩
  rw [sm_whJL]
  have e : (fun ω : Fin d → ℝ => mEnv (gh n) ((smLocal (d := d) s γ' hs hγ').γ a) ω ^ 2) = fun _ => (1 : ℝ) := by
    funext ω; rw [hγ0, mEnv, neg_zero, Real.rpow_zero, one_pow]
  rw [e]; field_simp

lemma sm_hW : ∀ a b, Tendsto (fun n =>
    (smLocal (d := d) s γ' hs hγ').whJL ((volume (closure (cubeD d))).toReal / (2 * π) ^ d) gh n a a ^ (-(1 : ℝ) / 2) *
      (smLocal (d := d) s γ' hs hγ').whJL ((volume (closure (cubeD d))).toReal / (2 * π) ^ d) gh n a b *
      (smLocal (d := d) s γ' hs hγ').whJL ((volume (closure (cubeD d))).toReal / (2 * π) ^ d) gh n b b ^
        (-(1 : ℝ) / 2)) atTop (𝓝 ((1 : Matrix (Fin 1) (Fin 1) ℝ) a b)) := by
  have hcD0 : 0 < (volume (closure (cubeD d))).toReal / (2 * π) ^ d := div_pos cubeD_vol_pos (by positivity)
  intro a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.one_apply_eq]
  refine tendsto_const_nhds.congr fun n => ?_
  rw [P1ScoreFamily.rpow_half_mul_self_mul]
  rw [sm_whJL]; exact mul_pos (by positivity) (gridCube_int_pos n)

/-- **`cor_verify_c_paper_B2` is not vacuous**: all its hypotheses hold for the smooth witness `smLocal` on the full
grid of `[0,1]^d` (`Θ = H = [-1/2,1/2]`, `Γ = 1`); the statement is its conclusion there. -/
theorem cor_verify_c_paper_witness [Nontrivial (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d) :
    type_of% ((smLocal (d := d) s γ' hs hγ').cor_verify_c_paper_B2 (hR := one_pos) (hΘc := wΘ_compact) (hΘcv := wΘ_convex)
      (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') hd cubeD_isClosed.measurableSet cubeD_bounded
      cubeD_vol_pos cubeD_frontier (gN d) gh (gridM d) gh_pos gh_le_one gridM_injective
      (fun n k => gridParams_hgrid n k) (x := gx d) gx_inj (fun n => rfl) (fun n => Nat.le_add_left 1 _)
      (smLocal_scoreC2 s γ' hs hγ') (f' := smF' s γ') (Aω := 2 * s * max 1 √d)
      (by have := (Nat.cast_nonneg d).trans hs.le; positivity)
      (sm_hfω s γ' hs hγ') (sm_hfω' s γ' hs hγ') (gridParams_h0 (d := d)) (fun a => by simp [smLocal,
        P1ScoreFamily.toLocal', smFamily]) (cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d) rfl
      (sm_hC1 s γ' hs hγ') Matrix.PosDef.one (sm_hW s γ' hs hγ')
      (H := wH) (fun η hη => (smH_HR s γ' hs hγ' hη).1) (fun η hη => (smH_HR s γ' hs hγ' hη).2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int (ηs := 0) wH_zero
      (fun _ w => smLω s w) (AL := 2 * s * max 1 √d) (by have := (Nat.cast_nonneg d).trans hs.le; positivity)
      (fun θ _ w _ => sm_hLd s γ' hs hγ' θ w)
      (fun θ _ w _ => sm_Lω_norm ((Nat.cast_nonneg d).trans hs.le) w)
      (smGω s γ' hs hγ') (fun θ _ a w _ => sm_hGd s γ' hs hγ' θ a w) (fun θ _ a w _ => sm_hGb s γ' hs hγ' θ a w)
      (sm_globalP s γ' hs hγ' (div_pos cubeD_vol_pos (by positivity)))) :=
  (smLocal (d := d) s γ' hs hγ').cor_verify_c_paper_B2 (hR := one_pos) (hΘc := wΘ_compact) (hΘcv := wΘ_convex)
      (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') hd cubeD_isClosed.measurableSet cubeD_bounded
      cubeD_vol_pos cubeD_frontier (gN d) gh (gridM d) gh_pos gh_le_one gridM_injective
      (fun n k => gridParams_hgrid n k) (x := gx d) gx_inj (fun n => rfl) (fun n => Nat.le_add_left 1 _)
      (smLocal_scoreC2 s γ' hs hγ') (f' := smF' s γ') (Aω := 2 * s * max 1 √d)
      (by have := (Nat.cast_nonneg d).trans hs.le; positivity)
      (sm_hfω s γ' hs hγ') (sm_hfω' s γ' hs hγ') (gridParams_h0 (d := d)) (fun a => by simp [smLocal,
        P1ScoreFamily.toLocal', smFamily]) (cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d) rfl
      (sm_hC1 s γ' hs hγ') Matrix.PosDef.one (sm_hW s γ' hs hγ')
      (H := wH) (fun η hη => (smH_HR s γ' hs hγ' hη).1) (fun η hη => (smH_HR s γ' hs hγ' hη).2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int (ηs := 0) wH_zero
      (fun _ w => smLω s w) (AL := 2 * s * max 1 √d) (by have := (Nat.cast_nonneg d).trans hs.le; positivity)
      (fun θ _ w _ => sm_hLd s γ' hs hγ' θ w)
      (fun θ _ w _ => sm_Lω_norm ((Nat.cast_nonneg d).trans hs.le) w)
      (smGω s γ' hs hγ') (fun θ _ a w _ => sm_hGd s γ' hs hγ' θ a w) (fun θ _ a w _ => sm_hGb s γ' hs hγ' θ a w)
      (sm_globalP s γ' hs hγ' (div_pos cubeD_vol_pos (by positivity)))

end Witness2

end MLEJets.Bridge
