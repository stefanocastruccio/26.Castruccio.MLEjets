import MLEJets.Bridge.PcNuisWitness_58a
import MLEJets.Bridge.GridMaternNuisBox

/-!
# Non-vacuity of `lem:pc-nuis`, smoothness unknown (58a)

The Matérn family with unknown smoothness, `log f_{(τ,β),η}(ω) = τ - βlog(η + |ω|²)`, `1 ≤ d ≤ 3`, the (squared) inverse range `η` the
nuisance (`nL`, P3MaternNuisD3): `p = 0`, `γ' = 2 > d/2`, `H = K = [2,4]`, `H' = (1,5)`, `η₀ = 3`, truth `(τ₀, β₀)`, `β₀ > d/2`.
`pc_nuis_unknown_witness_58a`: all the hypotheses of `lem_pc_nuis_unknown_58a`, with those of clause (iii) and `𝒰_h = {|u| ≤ T_h}`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Poisson
open MLEJets.Partials19b (nsq gradNorm nsq_nonneg eNorm_sq nsq_neg gradNorm_radial contDiff_nsq Jet AssE AssF)
open MLEJets.Bridge.MaternNuisD3
open scoped Real

variable {d : ℕ}

/-- The centre `3` of `H`, `H'`; also `η₀`. -/
def witC_w58a : P3Vec 1 := EuclideanSpace.single 0 3

lemma witC_zero_w58a : witC_w58a.ofLp 0 = 3 := by simp [witC_w58a]

lemma one_lt_of_mem_w58a {e : P3Vec 1} (he : e ∈ Metric.ball witC_w58a 2) : 1 < e.ofLp 0 := by
  have h1 := MaternGrid.abs_coord_sub_le e witC_w58a
  rw [Metric.mem_ball, dist_eq_norm] at he
  have := (abs_lt.1 (h1.trans_lt he)).1
  rw [witC_zero_w58a] at this; linarith

/-- The constant of Assumption H. -/
def witCN_w58a (β₀ : ℝ) : ℝ := (|β₀| + 1) * (2 * (1 + 1 / (witC_w58a.ofLp 0 - 2)))

/-- `|∂²_ηlog f| ≤ C w_2` on `U × H'`. -/
lemma nL_fderiv2_w58a {β₀ : ℝ} {x : Jet 0} (hx : x ∈ nU β₀) {e : P3Vec 1} (he : e ∈ Metric.ball witC_w58a 2) (ω : Fin d → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun e => nL e x ω)) e‖ ≤ witCN_w58a β₀ * Partials19b.wEnv 2 ω := by
  have hpos : ∀ e ∈ Metric.ball witC_w58a 2, 0 < e.ofLp 0 + nsq ω := fun e he => by linarith [one_lt_of_mem_w58a he, nsq_nonneg ω]
  have h1 : fderiv ℝ (fun e => nL e x ω) =ᶠ[𝓝 e] fun e => (-(x.2.2 * (e.ofLp 0 + nsq ω)⁻¹)) • proj0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds he] with e' he'
    refine ((hasFDerivAt_aux x.1 x.2.2 ω (zero_lt_one.trans (one_lt_of_mem_w58a he'))).fderiv).trans ?_
    congr 1; ring
  have hp0 : HasFDerivAt (fun e : P3Vec 1 => e.ofLp 0 + nsq ω) proj0 e := proj0.hasFDerivAt.add_const _
  have h2 := ((((hasDerivAt_inv (hpos e he).ne').comp_hasFDerivAt e hp0).const_mul x.2.2).neg).smul_const proj0
  have h3 : fderiv ℝ (fun e : P3Vec 1 => (-(x.2.2 * (e.ofLp 0 + nsq ω)⁻¹)) • proj0) e = _ := HasFDerivAt.fderiv h2
  rw [h1.fderiv_eq, h3]
  set v := (e.ofLp 0 + nsq ω)⁻¹
  have hv : 0 < v := inv_pos.2 (hpos e he)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (by linarith [one_lt_of_mem_w58a he, nsq_nonneg ω])
  have hw : v ≤ 2 * (1 + 1 / 1) * Partials19b.wEnv 2 ω :=
    (inv_anti₀ (by linarith [nsq_nonneg ω]) (by linarith [one_lt_of_mem_w58a he])).trans (Partials19b.inv_le_wEnv_two one_pos ω)
  have hn : ‖proj0‖ ≤ 1 := MaternGrid.MaternParams.norm_proj_le
  have hv2 : ((e.ofLp 0 + nsq ω) ^ 2)⁻¹ = v * v := by simp only [v]; rw [sq, mul_inv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by unfold witCN_w58a; rw [witC_zero_w58a]; positivity)
    (Partials19b.wEnv_nonneg 2 ω)) fun y => ?_
  have hy : |proj0 y| ≤ ‖y‖ := (proj0.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have e1 : ((-(x.2.2 • (-((e.ofLp 0 + nsq ω) ^ 2)⁻¹ • proj0)) : P3Vec 1 →L[ℝ] ℝ).smulRight proj0) y = (x.2.2 * (v * v) * proj0 y) • proj0 := by
    rw [ContinuousLinearMap.smulRight_apply]
    congr 1
    show -(x.2.2 * (-((e.ofLp 0 + nsq ω) ^ 2)⁻¹ * proj0 y)) = _
    rw [hv2]; ring
  refine (le_of_eq (congrArg norm e1)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (mul_pos hv hv)]
  have hvv : v * v ≤ 2 * (1 + 1 / 1) * Partials19b.wEnv 2 ω := (mul_le_of_le_one_left hv.le hv1).trans hw
  have hxb := nU_b hx
  have hw0 := Partials19b.wEnv_nonneg 2 ω
  calc |x.2.2| * (v * v) * |proj0 y| * ‖proj0‖ ≤ (|β₀| + 1) * (2 * (1 + 1 / 1) * Partials19b.wEnv 2 ω) * ‖y‖ * 1 := by gcongr
    _ = witCN_w58a β₀ * Partials19b.wEnv 2 ω * ‖y‖ := by unfold witCN_w58a; rw [witC_zero_w58a, show (3 : ℝ) - 2 = 1 by norm_num]; ring

/-- **All the hypotheses of `lem_pc_nuis_unknown_58a` hold together**, with those of clause (iii) and `𝒰_h = {|u| ≤ T_h}`. -/
theorem pc_nuis_unknown_witness_58a (hd : 1 ≤ d) (hd3 : d ≤ 3) (τ₀ : ℝ) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) :
    ∃ (N : ℕ → ℕ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)),
      let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
      let H : Set (P3Vec 1) := Metric.closedBall witC_w58a 1
      let H' : Set (P3Vec 1) := Metric.ball witC_w58a 2
      let L₀ : Jet 0 → (Fin d → ℝ) → ℝ := nL witC_w58a
      let x₀ := nX0 τ₀ β₀
      AssHSU (nL (d := d)) x₀ (nU β₀) γ0 H H' witC_w58a 2 (witCN_w58a β₀) dηL dηpd ∧
      IsOpen (nU β₀) ∧ Convex ℝ (nU β₀) ∧ x₀ ∈ nU β₀ ∧ (∀ e ∈ H', ∀ x (ω : Fin d → ℝ), nL e x ω = x.1 + nL e (0, x.2) ω) ∧
      (∀ x ∈ nU β₀, ∀ e ∈ H', Measurable (fun ω : Fin d → ℝ => Real.exp (nL e x ω)) ∧
        ∀ ω : Fin d → ℝ, Real.exp (nL e x (-ω)) = Real.exp (nL e x ω)) ∧
      (∀ n, 0 < h n) ∧ (∀ n, h n ≤ 1) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, Function.Injective (m n)) ∧
      Bornology.IsBounded D ∧ 0 < (volume (closure D)).toReal ∧
      (∀ n k, (∃ j, m n j = k) ↔ h n • (zE k : EuclideanSpace ℝ (Fin d)) ∈ D) ∧
      (∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ0 (h n) a ω ^ 2 ≤
        C * ((volume (closure D)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym L₀ x₀ (h n) a ω * centSym L₀ x₀ (h n) a ω)) ∧
      CentSets_58a L₀ x₀ (nU β₀) h (centDelta D L₀ x₀ h)
        (fun n => {u | ‖(WithLp.toLp 2 u : P3Vec (0 + 2))‖ ≤ ThG (centDelta D L₀ x₀ h) h n}) ∧
      IsCompact H ∧ Convex ℝ H ∧ H ⊆ H' ∧
      (∀ x ∈ nU β₀, ∀ e ∈ H', ∀ ω : Fin d → ℝ, ‖fderiv ℝ (fderiv ℝ (fun e => nL e x ω)) e‖ ≤ witCN_w58a β₀ * Partials19b.wEnv 2 ω) := by
  have hh : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hh1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N m hm hmem using fun n => witGrid_w58a d (hh n)
  have hD0 : 0 < (volume (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))).toReal := by
    refine ENNReal.toReal_pos ?_ (Metric.isBounded_ball.closure.measure_lt_top).ne
    exact ((Metric.measure_ball_pos volume _ one_pos).trans_le (measure_mono subset_closure)).ne'
  have hc0 : 0 < witC_w58a.ofLp 0 := by rw [witC_zero_w58a]; norm_num
  have hG := nhG_seq hd hc0 (τ₀ := τ₀) hβ hD0 hh hh1 h0
  have hE := nassE (d := d) hc0 (τ₀ := τ₀) hβ
  have hF := nassF (d := d) hc0 τ₀ β₀
  refine ⟨N, m, nassHSU (τ₀ := τ₀) hd3 hβ (by norm_num) (by rw [witC_zero_w58a]; norm_num) (Metric.mem_closedBall_self zero_le_one),
    nU_isOpen _, nU_convex _, nX0_mem _ _, fun e _ x ω => nL_logScale e x ω, fun x hx e he => ?_, hh, hh1, h0, hm, Metric.isBounded_ball, hD0,
    hmem, hG, centSets_local_58a hE hF (nU_isOpen _) (nU_convex _) (nX0_mem _ _) (nL_logScale _) hd hh hh1 h0 hD0 hG,
    isCompact_closedBall _ _, convex_closedBall _ _, Metric.closedBall_subset_ball (by norm_num), fun x hx e he ω => nL_fderiv2_w58a hx he ω⟩
  have hE' := nassE (d := d) (zero_lt_one.trans (one_lt_of_mem_w58a he)) (τ₀ := τ₀) hβ
  exact ⟨(hE'.cont x hx).measurable, hE'.even x hx⟩

/-- **`lem:pc-nuis`, smoothness unknown, applied to the witness**: clauses (i), (ii) and (iii) hold for it, `K = H`. -/
theorem lem_pc_nuis_unknown_applied_58a (hd : 1 ≤ d) (hd3 : d ≤ 3) (τ₀ : ℝ) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) :
    ∃ (N : ℕ → ℕ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)),
      let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      let x₀ := nX0 τ₀ β₀
      let Δ := centDelta (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (nL witC_w58a) x₀ h
      let 𝒰 : ℕ → Set (Fin (0 + 2) → ℝ) := fun n => {u | ‖(WithLp.toLp 2 u : P3Vec (0 + 2))‖ ≤ ThG Δ h n}
      (∀ n k, (∃ j, m n j = k) ↔ h n • (zE k : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ∃ (A c' C' : ℝ) (T : NuisSeq_58a N h m (fun n u e ω => nL e (ptU_58a x₀ (h n) (Δ n) u) ω)
        (fun n => {u | ptU_58a x₀ (h n) (Δ n) u ∈ nU β₀}) (Metric.closedBall witC_w58a 1) (Metric.ball witC_w58a 2) witC_w58a (cgam γ0) ck 2
        Δ A (fun e ω => Real.exp (nL e x₀ ω)) c' C' (2 * x₀.2.2)) (Cb C₁₀ : ℝ),
        ∀ C₁, C₁₀ ≤ C₁ → Whitens_58a T 𝒰 C₁ ∧ ClauseI_58a T 𝒰 (Metric.closedBall witC_w58a 1) Cb C₁ ∧ (∃ C₂, BaseB_58a T C₁ C₂) ∧
          ClauseIII_58a T 𝒰 (Metric.closedBall witC_w58a 1) Cb C₁ := by
  obtain ⟨N, m, hH, hUo, hUc, hx₀, hLS, hdens, hh, hh1, h0, hm, hD, hD0, hgrid, hG, hU, hKc, hKv, hKH', h2⟩ :=
    pc_nuis_unknown_witness_58a hd hd3 τ₀ hβ
  obtain ⟨A, c', C', T, Cb, C₁₀, hT⟩ := lem_pc_nuis_unknown_58a hH hUo hUc hx₀ hLS hdens hd hh hh1 h0 hm hD hD0
    (fun n j => (hgrid n _).1 ⟨j, rfl⟩) hG hU hKc hKv hKH'
  refine ⟨N, m, hgrid, A, c', C', T, Cb, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hT C₁ hC₁
  exact ⟨a1, a2, a3, a4 subset_rfl h2⟩

end MLEJets.Bridge
