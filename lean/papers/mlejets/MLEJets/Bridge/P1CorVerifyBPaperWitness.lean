import MLEJets.Bridge.P1CorVerifyBPaper
import MLEJets.Bridge.P1CorVerifyPeriodicEx2
import MLEJets.Bridge.P1CorVerifyDPaperWitness

/-!
# `cor:verify`(b) at paper level: non-vacuity

`P1ScoreLocal'.cor_verify_b_paper_B2` (hence `cor_verify_b_paper`) is not vacuous: every hypothesis holds for the
smooth witness `smLocal` in `d = 1` (`log f_{τ,η} = τ + ηw_{γ'} − (s/2)log(1+ω²)`, `s > 1`, `2γ' > 1`, `q = 1`),
`Θ = H = [-1/2,1/2]`, `R = 1`, `η* = 0`, on the `p = 2` periodic pattern `ex2` (`Λ = 2ℤ`, offsets `0, 1`),
`D = (0,1)`, `h_n = 1/(n+2)`, design `{h, 2h, …, (n+1)h}` (`ex2_design_facts` at `n+1`).

Computations: the score is `s_τ ≡ 1`, so `G_h[∂_τf] = G_h[f]` and `Ĩ^per_h = |D|/(2(2π))·2|C_{h,Λ}|`, `Γ^per = 1`;
`f_ϑ = e^τf₀`, so `G_{h,ϑ} = e^τG_{h,ϑ₀}` and `B_n(ϑ) = 2(e^τ−1)²|C_{h,Λ}| ≥ c|Δ_h⁻¹τ|²` on `|τ| ≤ 1/2`.
Only one jet coordinate.

* `PerPattern.G_const_mul`: `G_h[cf] = cG_h[f]`.
* `sm1_Iper`, `sm1_BnPerL`: the two closed forms; **`cor_verify_b_paper_witness`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open Matrix

variable {d p : ℕ} (Pat : PerPattern d p)

/-- `G_h[cf] = c·G_h[f]`. -/
lemma G_const_mul (h c : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    Pat.G h (fun v => c * f v) ω = (c : ℂ) • Pat.G h f ω := by
  ext r s
  simp only [PerPattern.G, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  push_cast; ring

end MLEJets.Periodic.PerPattern

namespace MLEJets.Bridge

open Real Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic MLEJets.Part1Lower
open scoped ComplexOrder

local notation "E1" => EuclideanSpace ℝ (Fin 1)

section WitnessB

variable (s γ' : ℝ) (hs : ((1 : ℕ) : ℝ) < s) (hγ' : ((1 : ℕ) : ℝ) < 2 * γ')

local notation "SP" => smLocal (d := 1) s γ' hs hγ'

lemma sm1_γ (a : Fin 1) : (SP).γ a = 0 := by simp [smLocal, P1ScoreFamily.toLocal', smFamily]

lemma sm1_g0L : (SP).g0L = fun _ => (SP).f0L := by
  funext a v
  unfold P1ScoreLocal'.g0L
  rw [sm_Dℓ_one, one_mul]

lemma sm1_fθL (θ : Fin 1 → ℝ) : (SP).fθL θ = fun v => Real.exp (θ 0) * (SP).f0L v := by
  funext v
  unfold P1ScoreLocal'.fθL P1ScoreLocal'.f0L
  show Real.exp (smℓ s γ' θ 0 _) = Real.exp (θ 0) * Real.exp (smℓ s γ' 0 0 _)
  rw [smℓ_split s γ' θ 0, ← Real.exp_add]
  congr 1; ring

lemma sm1_f0L_pos (v : Fin 1 → ℝ) : 0 < (SP).f0L v := Real.exp_pos _

lemma sm1_summable {h : ℝ} (hh : 0 < h) (ω : Fin 1 → ℝ) : Summable fun k => (SP).f0L (ex2.als h ω k) :=
  ex2.summable_als hh (smFamily (d := 1) s γ' hs hγ').s_gt (smFamily (d := 1) s γ' hs hγ').f0R_le ω

lemma sm1_posDef {h : ℝ} (hh : 0 < h) (ω : Fin 1 → ℝ) : (ex2.G h (SP).f0L ω).PosDef :=
  ex2.G_posDef ex2_distinct hh.ne' (sm1_summable s γ' hs hγ' hh ω) fun _ => sm1_f0L_pos s γ' hs hγ' _

lemma sm1_inv_mul {h : ℝ} (hh : 0 < h) (ω : Fin 1 → ℝ) :
    (ex2.G h (SP).f0L ω)⁻¹ * ex2.G h (SP).f0L ω = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (sm1_posDef s γ' hs hγ' hh ω).isUnit)

/-- **`Ĩ^per_h` for the witness**: `|D|/(2(2π))·2|C_{h,Λ}|` (`s_τ ≡ 1`, `p = 2`). -/
lemma sm1_Iper (vD : ℝ) {h : ℝ} (hh : 0 < h) (a b : Fin 1) :
    ex2.Iper vD h (SP).f0L (SP).g0L a b = vD / (2 * (2 * π) ^ 1) * (volume.real (ex2.cell h) * 2) := by
  unfold PerPattern.Iper
  rw [sm1_g0L]
  congr 1
  have key : ∀ ω, ((ex2.G h (SP).f0L ω)⁻¹ * ex2.G h (SP).f0L ω * (ex2.G h (SP).f0L ω)⁻¹ *
      ex2.G h (SP).f0L ω).trace.re = 2 := fun ω => by
    rw [sm1_inv_mul s γ' hs hγ' hh ω, Matrix.mul_assoc, sm1_inv_mul s γ' hs hγ' hh ω]
    simp
  simp only [key]
  rw [setIntegral_const, smul_eq_mul]

/-- **`B_n(ϑ)` for the witness**: `2(e^τ − 1)²|C_{h,Λ}|` (`G_{h,ϑ} = e^τG_{h,ϑ₀}`). -/
lemma sm1_BnPerL {h : ℝ} (hh : 0 < h) (θ : Fin 1 → ℝ) :
    (SP).BnPerL ex2 h θ = volume.real (ex2.cell h) * (2 * (Real.exp (θ 0) - 1) ^ 2) := by
  unfold P1ScoreLocal'.BnPerL
  rw [sm1_fθL]
  have key : ∀ ω, (((ex2.G h (SP).f0L ω)⁻¹ * ex2.G h (fun v => Real.exp (θ 0) * (SP).f0L v) ω - 1) *
      ((ex2.G h (SP).f0L ω)⁻¹ * ex2.G h (fun v => Real.exp (θ 0) * (SP).f0L v) ω - 1)).trace.re =
      2 * (Real.exp (θ 0) - 1) ^ 2 := fun ω => by
    rw [ex2.G_const_mul, Matrix.mul_smul, sm1_inv_mul s γ' hs hγ' hh ω]
    have e : ((Real.exp (θ 0) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) =
        ((Real.exp (θ 0) - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      push_cast; rw [sub_smul, one_smul]
    rw [e, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    generalize Real.exp (θ 0) - 1 = t
    simp [Complex.mul_re]
    ring
  simp only [key]
  rw [setIntegral_const, smul_eq_mul]

lemma sm1_cell_pos {h : ℝ} (hh : 0 < h) : 0 < volume.real (ex2.cell h) := by
  have := ex2.integral_cell_pos hh (le_refl (0 : ℝ))
  simpa [wN] using this

/-- The shifted `p = 2` design: `K_n = n+1` points `h(j+1)`, `h = 1/(n+2)`. -/
lemma ex2s_facts :
    Bornology.IsBounded exD ∧ volume (frontier exD) = 0 ∧ (interior exD).Nonempty ∧
    (∀ n, Function.Injective (exx (n + 1))) ∧
    (∀ n j, exx (n + 1) j = WithLp.toLp 2 (ex2.tpt (exh (n + 1)) (exr (n + 1) j) (exlam (n + 1) j))) ∧
    (∀ n j, exx (n + 1) j ∈ exD) ∧
    (∀ n r₀ l, (WithLp.toLp 2 (ex2.tpt (exh (n + 1)) r₀ l) : E1) ∈ interior exD →
      ∃ j, exr (n + 1) j = r₀ ∧ exlam (n + 1) j = l) := by
  obtain ⟨hDb, hfr, -, hx, hxe, hxD, hfull⟩ := ex2_design_facts
  refine ⟨hDb, hfr, ?_, fun n => hx (n + 1), fun n => hxe (n + 1), fun n => hxD (n + 1),
    fun n => hfull (n + 1)⟩
  rw [exD, isOpen_ball.interior_eq]
  exact ⟨_, mem_ball_self (by norm_num)⟩

lemma sm1_vD_pos : 0 < (volume (closure exD)).toReal := ex2_design_facts.2.2.1

/-- Assumption C for `Ĩ^per_h` (`thm:gdperiodic` l.444): equality with `c_A = |D|/(2(2π))·2`. -/
lemma sm1_hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in ex2.cell (exh (n + 1)),
    wN ((SP).γ a) ‖(WithLp.toLp 2 ω : E1)‖ ^ 2 ≤
      ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a a := by
  refine ⟨(volume (closure exD)).toReal / (2 * (2 * π) ^ 1) * 2, by
    have := sm1_vD_pos; positivity, Eventually.of_forall fun n a => ?_⟩
  rw [sm1_Iper s γ' hs hγ' _ (exh_pos _), sm1_γ]
  simp only [wN, neg_zero, Real.rpow_zero, one_pow]
  rw [setIntegral_const, smul_eq_mul]
  apply le_of_eq; ring

lemma sm1_Ipos (n : ℕ) (a : Fin 1) :
    0 < ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a a := by
  rw [sm1_Iper s γ' hs hγ' _ (exh_pos _)]
  have := sm1_vD_pos; have := sm1_cell_pos (exh_pos (n + 1)); positivity

lemma sm1_hW : ∀ a b, Tendsto (fun n =>
    ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a a ^ (-(1 : ℝ) / 2) *
      ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a b *
      ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L b b ^ (-(1 : ℝ) / 2)) atTop
    (𝓝 ((1 : Matrix (Fin 1) (Fin 1) ℝ) a b)) := by
  intro a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.one_apply_eq]
  refine tendsto_const_nhds.congr fun n => ?_
  exact (P1ScoreFamily.rpow_half_mul_self_mul (sm1_Ipos s γ' hs hγ' n 0)).symm

/-- The paper's identifiability condition for `Ĩ^per` (`thm:gdperiodic` l.446) for the witness. -/
lemma sm1_hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ wΘ,
    c * ‖fun a => (θ a - (SP).θ0 a) /
        ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
      (SP).BnPerL ex2 (exh (n + 1)) θ := by
  set κ : ℝ := (volume (closure exD)).toReal / (2 * (2 * π) ^ 1) * 2 with hκ
  have hκ0 : 0 < κ := by have := sm1_vD_pos; positivity
  refine ⟨2 * Real.exp (-1) / κ, 0, by positivity, Eventually.of_forall fun n θ hθ => ?_⟩
  set V := volume.real (ex2.cell (exh (n + 1))) with hV
  have hV0 : 0 < V := sm1_cell_pos (exh_pos (n + 1))
  set I := ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L 0 0 with hI
  have hIe : I = κ * V := by rw [hI, sm1_Iper s γ' hs hγ' _ (exh_pos _), hκ]; ring
  have hIpos : 0 < I := sm1_Ipos s γ' hs hγ' n 0
  rw [sm1_BnPerL s γ' hs hγ' (exh_pos _), sub_zero]
  have hθ0 : (SP).θ0 0 = 0 := rfl
  have hnorm : ‖fun a : Fin 1 => (θ a - (SP).θ0 a) /
      ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a a ^ (-(1 : ℝ) / 2)‖ ≤
      |θ 0 / I ^ (-(1 : ℝ) / 2)| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun a => ?_
    rw [Subsingleton.elim a 0, Real.norm_eq_abs, hθ0, sub_zero]
  have hsq : |θ 0 / I ^ (-(1 : ℝ) / 2)| ^ 2 = θ 0 ^ 2 * I := by
    rw [sq_abs, div_pow, P1ScoreFamily.rpow_half_sq' hIpos, div_inv_eq_mul]
  have hθ' : |θ 0| ≤ 1 / 2 := by
    have := (norm_le_pi_norm θ 0).trans (by simpa [wΘ, dist_eq_norm] using hθ)
    rw [Real.norm_eq_abs] at this; linarith
  have key := exp_sub_one_sq_ge hθ'
  have h1 : ‖fun a : Fin 1 => (θ a - (SP).θ0 a) /
      ex2.Iper (volume (closure exD)).toReal (exh (n + 1)) (SP).f0L (SP).g0L a a ^ (-(1 : ℝ) / 2)‖ ^ 2 ≤
      θ 0 ^ 2 * I := by
    rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h2 : 2 * Real.exp (-1) / κ * (θ 0 ^ 2 * I) = 2 * V * (Real.exp (-2 * (1 / 2)) * θ 0 ^ 2) := by
    rw [hIe]; field_simp
  calc 2 * Real.exp (-1) / κ * ‖_‖ ^ 2 ≤ 2 * Real.exp (-1) / κ * (θ 0 ^ 2 * I) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * V * (Real.exp (-2 * (1 / 2)) * θ 0 ^ 2) := h2
    _ ≤ 2 * V * (Real.exp (θ 0) - 1) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
    _ = V * (2 * (Real.exp (θ 0) - 1) ^ 2) := by ring

lemma sm1_s_nonneg (hs1 : ((1 : ℕ) : ℝ) < s) : 0 ≤ s := by
  have : (1 : ℝ) < s := by exact_mod_cast hs1
  linarith

lemma sm1_hLb (hs0 : 0 ≤ s) (ω : E1) : ‖smLωE (d := 1) s ω‖ ≤ 2 * s * (1 + ‖ω‖)⁻¹ := by
  have := smLωE_norm hs0 ω
  rwa [wP_one_eq, mul_one_div, div_eq_mul_inv] at this

lemma sm1_hGd (θ : Fin 1 → ℝ) (a : Fin 1) (ω : E1) :
    HasFDerivAt (fun ω' : E1 => (SP).Dℓ θ (SP).η0 ω' (Pi.single a 1) * Real.exp ((SP).ℓ θ (SP).η0 ω'))
      (Real.exp ((SP).ℓ θ (SP).η0 ω) • smLωE (d := 1) s ω) ω := by
  simp only [sm_Dℓ_one, one_mul]
  exact (sm_hLdE (d := 1) s γ' hs hγ' θ ω).exp

lemma sm1_hGb (hs0 : 0 ≤ s) (θ : Fin 1 → ℝ) (a : Fin 1) (ω : E1) :
    ‖Real.exp ((SP).ℓ θ (SP).η0 ω) • smLωE (d := 1) s ω‖ ≤
      2 * s * wN ((SP).γ a) ‖ω‖ * (1 + ‖ω‖)⁻¹ * Real.exp ((SP).ℓ θ (SP).η0 ω) := by
  rw [sm1_γ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [wN, neg_zero, Real.rpow_zero, mul_one]
  have := mul_le_mul_of_nonneg_left (sm1_hLb s hs0 ω) (Real.exp_pos ((SP).ℓ θ (SP).η0 ω)).le
  linarith

/-- **`cor_verify_b_paper_B2` (hence `cor_verify_b_paper`) is not vacuous**: all its hypotheses hold for `smLocal`
in `d = 1` on the shifted `p = 2` periodic design (`Θ = H = [-1/2,1/2]`, `R = 1`, `η* = 0`, `Γ^per = 1`); the
statement is its conclusion there. -/
theorem cor_verify_b_paper_witness :
    type_of% ((SP).cor_verify_b_paper_B2 (hR := one_pos) (hΘc := wΘ_compact) (hΘcv := wΘ_convex)
      (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') one_pos ex2 ex2_distinct ex2s_facts.1
      ex2s_facts.2.1 ex2s_facts.2.2.1 (smLocal_scoreC2 s γ' hs hγ')
      (fun a => by rw [sm1_γ]; norm_num) (K := fun n => n + 1) (x := fun n => exx (n + 1))
      ex2s_facts.2.2.2.1 (fun n => Nat.le_add_left 1 n) (fun n => exh (n + 1)) (fun n => exh_pos _)
      (fun n => exh_le_one _) (exh_tendsto.comp (tendsto_add_atTop_nat 1)) (fun n => exr (n + 1))
      (fun n => exlam (n + 1)) ex2s_facts.2.2.2.2.1 ex2s_facts.2.2.2.2.2.1 ex2s_facts.2.2.2.2.2.2
      (sm1_hC s γ' hs hγ') Matrix.PosDef.one (sm1_hW s γ' hs hγ') (sm1_hIDp s γ' hs hγ')
      (fun _ ω => smLωE (d := 1) s ω) (AL := 2 * s) (by have := sm1_s_nonneg s hs; positivity)
      (fun θ _ ω => sm_hLdE (d := 1) s γ' hs hγ' θ ω)
      (fun θ _ ω => sm1_hLb s (by have := sm1_s_nonneg s hs; positivity) ω)
      (fun θ _ ω => Real.exp ((SP).ℓ θ (SP).η0 ω) • smLωE (d := 1) s ω)
      (fun θ _ a ω => sm1_hGd s γ' hs hγ' θ a ω)
      (fun θ _ a ω => sm1_hGb s γ' hs hγ' (by have := sm1_s_nonneg s hs; positivity) θ a ω)
      (H := wH) (fun η hη => (smH_HR s γ' hs hγ' hη).1) (fun η hη => (smH_HR s γ' hs hγ' hη).2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int (ηs := 0) wH_zero) :=
  (SP).cor_verify_b_paper_B2 (hR := one_pos) (hΘc := wΘ_compact) (hΘcv := wΘ_convex)
      (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') one_pos ex2 ex2_distinct ex2s_facts.1
      ex2s_facts.2.1 ex2s_facts.2.2.1 (smLocal_scoreC2 s γ' hs hγ')
      (fun a => by rw [sm1_γ]; norm_num) (K := fun n => n + 1) (x := fun n => exx (n + 1))
      ex2s_facts.2.2.2.1 (fun n => Nat.le_add_left 1 n) (fun n => exh (n + 1)) (fun n => exh_pos _)
      (fun n => exh_le_one _) (exh_tendsto.comp (tendsto_add_atTop_nat 1)) (fun n => exr (n + 1))
      (fun n => exlam (n + 1)) ex2s_facts.2.2.2.2.1 ex2s_facts.2.2.2.2.2.1 ex2s_facts.2.2.2.2.2.2
      (sm1_hC s γ' hs hγ') Matrix.PosDef.one (sm1_hW s γ' hs hγ') (sm1_hIDp s γ' hs hγ')
      (fun _ ω => smLωE (d := 1) s ω) (AL := 2 * s) (by have := sm1_s_nonneg s hs; positivity)
      (fun θ _ ω => sm_hLdE (d := 1) s γ' hs hγ' θ ω)
      (fun θ _ ω => sm1_hLb s (by have := sm1_s_nonneg s hs; positivity) ω)
      (fun θ _ ω => Real.exp ((SP).ℓ θ (SP).η0 ω) • smLωE (d := 1) s ω)
      (fun θ _ a ω => sm1_hGd s γ' hs hγ' θ a ω)
      (fun θ _ a ω => sm1_hGb s γ' hs hγ' (by have := sm1_s_nonneg s hs; positivity) θ a ω)
      (H := wH) (fun η hη => (smH_HR s γ' hs hγ' hη).1) (fun η hη => (smH_HR s γ' hs hγ' hη).2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int (ηs := 0) wH_zero

end WitnessB

end MLEJets.Bridge
