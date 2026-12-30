import MLEJets.Bridge.DensityEqui_56f
import MLEJets.Bridge.Constr4Weights_51m
import MLEJets.DensityWeights

/-!
# `lem:pd-weights`, the local-polynomial weights and the local density

Paper: `supp/part2.tex`, Lemma `lem:pd-weights`. `uw_56f m K₁ t r j` are the weights `u_t(x)` of `lem:nllpr` on `K₁`.

* `weights_lpr_56f`: under `ass:nlequi` they satisfy (W1)–(W4) (`IsLPRWeights`) with `κ = κ'/n`, for large `n`;
* `weights_mass_56f`: `nρ(t)∫u_t → 1` uniformly in the locations `t` within `r_n` of a compact `K₀ ⊂ K₁°`;
* **`pd_weights_eps_56f`**: `sup_{x∈K₀}|nρ(x)∑_tu_t(x)∫u_t - 1| → 0`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set Metric Module GaussianLean
open scoped ENNReal

namespace MLEJets.DensityR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The weights `u_t(x)` of `lem:nllpr` on `K₁`. -/
def uw_56f (m : ℕ) (K₁ : Set E) {N : ℕ} (t : Fin N → E) (r : ℝ) (j : Fin N) : E → ℝ :=
  K₁.indicator fun x => nllprWeight d m t r x j

/-! ### The moment matrix `G_o` -/

/-- The multi-index `0`. -/
def zIdx_56f (d m : ℕ) : MultiIdx d m := ⟨fun _ => 0, by simp⟩

lemma mono_zIdx_56f (m : ℕ) (u : E) : mono (zIdx_56f d m) u = 1 := by simp [mono, monoN, zIdx_56f]

lemma monoVec_zero_56f (m : ℕ) : monoVec d m 0 = Pi.single (zIdx_56f d m) 1 := by
  funext α
  by_cases h : α = zIdx_56f d m
  · subst h; rw [Pi.single_eq_same]; exact mono_zIdx_56f m 0
  · rw [Pi.single_eq_of_ne h]
    have : ∃ i, (α.1 i : ℕ) ≠ 0 := by
      by_contra hc
      push Not at hc
      refine h (Subtype.ext (funext fun i => Fin.ext ?_))
      rw [hc i]; rfl
    obtain ⟨i, hi⟩ := this
    show ∏ i, (0 : E) i ^ (α.1 i : ℕ) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma abs_mono_le_56f {m : ℕ} (α : MultiIdx d m) {u : E} (hu : ‖u‖ ≤ 1) : |mono α u| ≤ 1 := by
  show |∏ i, u i ^ (α.1 i : ℕ)| ≤ 1
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  have : |u i| ≤ 1 := by have := PiLp.norm_apply_le u i; rw [Real.norm_eq_abs] at this; exact this.trans hu
  exact pow_le_one₀ (abs_nonneg _) this

lemma Go_symm_56f (m : ℕ) : (Go_56f d m)ᵀ = Go_56f d m := by
  ext α β; simp only [transpose_apply, Go_56f]; congr 2; ext u; ring

/-- `(G_oe₀)_α = |B₁|⁻¹∫_{B₁}P_α`. -/
lemma Go_mulVec_zero_56f (m : ℕ) (α : MultiIdx d m) : (Go_56f d m *ᵥ monoVec d m 0) α =
    (volume.real (closedBall (0 : E) 1))⁻¹ * ∫ u in closedBall (0 : E) 1, mono α u := by
  rw [monoVec_zero_56f, mulVec_single_one]
  simp only [Go_56f, col_apply, mono_zIdx_56f, mul_one]

/-- `wᵀG_ow = |B₁|⁻¹∫_{B₁}(P·w)²`. -/
lemma Go_quad_56f (m : ℕ) (w : MultiIdx d m → ℝ) : w ⬝ᵥ (Go_56f d m *ᵥ w) =
    (volume.real (closedBall (0 : E) 1))⁻¹ * ∫ u in closedBall (0 : E) 1, polyOf w u ^ 2 := by
  have hi : ∀ α β : MultiIdx d m, IntegrableOn (fun u : E => w α * w β * (mono α u * mono β u)) (closedBall 0 1) := fun α β =>
    ((continuous_const.mul ((continuous_mono α).mul (continuous_mono β))).continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have e : ∀ u : E, polyOf w u ^ 2 = ∑ α, ∑ β, w α * w β * (mono α u * mono β u) := fun u => by
    rw [sq, polyOf, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hi α β, Finset.mul_sum]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => hi α β, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul]; simp only [Go_56f]; ring

/-- `λ_min(G_o) > 0`. -/
theorem Go_lower_56f (d m : ℕ) : ∃ lam : ℝ, 0 < lam ∧ ∀ w : MultiIdx d m → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Go_56f d m *ᵥ w) := by
  classical
  have hV := V1_pos_56f d
  have hpos : ∀ w : MultiIdx d m → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Go_56f d m *ᵥ w) := by
    intro w hw
    rw [Go_quad_56f]
    refine mul_pos (inv_pos.2 hV) ?_
    have hc : Continuous fun u : EuclideanSpace ℝ (Fin d) => polyOf w u ^ 2 := (continuous_polyOf w).pow 2
    have hint := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    by_contra hcon
    have h0 : ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, polyOf w u ^ 2 = 0 :=
      le_antisymm (not_lt.1 hcon) (integral_nonneg fun u => sq_nonneg _)
    have h0' : ∫ u in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyOf w u ^ 2 = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun u => sq_nonneg _)
      rw [← h0]
      exact setIntegral_mono_set hint (Eventually.of_forall fun u => sq_nonneg _) (Eventually.of_forall ball_subset_closedBall)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun u => sq_nonneg _)
      (hint.mono_set ball_subset_closedBall)] at h0'
    have hz : Set.EqOn (fun u : EuclideanSpace ℝ (Fin d) => polyOf w u ^ 2) (fun _ => 0) (ball 0 1) :=
      Measure.eqOn_open_of_ae_eq h0' isOpen_ball hc.continuousOn continuousOn_const
    have hz2 : Set.EqOn (fun u : EuclideanSpace ℝ (Fin d) => polyOf w u ^ 2) (fun _ => 0) (closedBall 0 1) := by
      rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]; exact hz.closure hc continuous_const
    exact hw (polyOf_eq_zero_of_ball fun y hy => pow_eq_zero_iff (two_ne_zero) |>.1 (hz2 hy))
  rcases isEmpty_or_nonempty (MultiIdx d m) with hemp | hne
  · exact ⟨1, one_pos, fun w => by simp [dotProduct]⟩
  have hqc : Continuous fun w : MultiIdx d m → ℝ => w ⬝ᵥ (Go_56f d m *ᵥ w) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hS : IsCompact (sphere (0 : MultiIdx d m → ℝ) 1) := isCompact_sphere _ _
  have hSn : (sphere (0 : MultiIdx d m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨w₀, hw₀, hmin⟩ := hS.exists_isMinOn hSn hqc.continuousOn
  have hw₀0 : w₀ ≠ 0 := by intro h; rw [h] at hw₀; simp at hw₀
  set μ := w₀ ⬝ᵥ (Go_56f d m *ᵥ w₀)
  have hμ : 0 < μ := hpos w₀ hw₀0
  set c : ℝ := (Fintype.card (MultiIdx d m) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  refine ⟨μ / c, by positivity, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw; simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : μ ≤ (‖w‖⁻¹ • w) ⬝ᵥ (Go_56f d m *ᵥ (‖w‖⁻¹ • w)) := hmin (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  have h2 : w ⬝ᵥ w ≤ c * ‖w‖ ^ 2 := by
    simp only [dotProduct]
    calc ∑ i, w i * w i ≤ ∑ _i : MultiIdx d m, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm w i; rw [Real.norm_eq_abs] at this
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = c * ‖w‖ ^ 2 := by simp [hc]
  calc μ / c * (w ⬝ᵥ w) ≤ μ / c * (c * ‖w‖ ^ 2) := by gcongr
    _ = μ * ‖w‖ ^ 2 := by field_simp
    _ ≤ ‖w‖⁻¹ * (‖w‖⁻¹ * (w ⬝ᵥ (Go_56f d m *ᵥ w))) * ‖w‖ ^ 2 := by gcongr
    _ = _ := by field_simp

lemma Go_unit_56f (d m : ℕ) : IsUnit (Go_56f d m).det := by
  obtain ⟨lam, hlam, h⟩ := Go_lower_56f d m
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro w₁ w₂ hw
  have h0 : Go_56f d m *ᵥ (w₁ - w₂) = 0 := by rw [mulVec_sub, hw, sub_self]
  have h1 := h (w₁ - w₂)
  rw [h0, dotProduct_zero] at h1
  have h2 : 0 ≤ (w₁ - w₂) ⬝ᵥ (w₁ - w₂) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : (w₁ - w₂) ⬝ᵥ (w₁ - w₂) = 0 := le_antisymm (by nlinarith) h2
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)

/-- `g_o = G_o⁻¹e₀`. -/
def go_56f (d m : ℕ) : MultiIdx d m → ℝ := (Go_56f d m)⁻¹ *ᵥ monoVec d m 0

/-- `|B₁|⁻¹∫_{B₁}P·g_o = 1`. -/
lemma go_mass_56f (m : ℕ) :
    ∑ α, (∫ u in closedBall (0 : E) 1, mono α u) * go_56f d m α = volume.real (closedBall (0 : E) 1) := by
  have hV := V1_pos_56f d
  have h1 : (Go_56f d m *ᵥ monoVec d m 0) ⬝ᵥ go_56f d m = 1 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, Go_symm_56f, go_56f, mulVec_mulVec,
      mul_nonsing_inv _ (Go_unit_56f d m), one_mulVec, monoVec_zero_56f]
    simp
  simp only [dotProduct, Go_mulVec_zero_56f] at h1
  have h2 : ∑ α, (∫ u in closedBall (0 : E) 1, mono α u) * go_56f d m α = volume.real (closedBall (0 : E) 1) *
      ∑ α, (volume.real (closedBall (0 : E) 1))⁻¹ * (∫ u in closedBall (0 : E) 1, mono α u) * go_56f d m α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    field_simp
  rw [h2, h1, mul_one]

/-- `G ↦ G⁻¹e₀` is continuous at `G_o` (entrywise form). -/
lemma inv_close_56f (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ G : Matrix (MultiIdx d m) (MultiIdx d m) ℝ,
    (∀ α β, |G α β - Go_56f d m α β| ≤ δ) → ∀ α, |(G⁻¹ *ᵥ monoVec d m 0) α - go_56f d m α| ≤ ε := by
  have hc : ContinuousAt (fun G : MultiIdx d m → MultiIdx d m → ℝ => ((Matrix.of G)⁻¹ *ᵥ monoVec d m 0 : MultiIdx d m → ℝ))
      (show MultiIdx d m → MultiIdx d m → ℝ from Go_56f d m) := by
    have h1 : ContinuousAt (fun G : Matrix (MultiIdx d m) (MultiIdx d m) ℝ => G⁻¹) (Go_56f d m) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (continuous_id.matrix_det.continuousAt.inv₀ (Go_unit_56f d m).ne_zero).smul continuous_id.matrix_adjugate.continuousAt
    have h2 : Continuous fun A : Matrix (MultiIdx d m) (MultiIdx d m) ℝ => A *ᵥ monoVec d m 0 :=
      continuous_id.matrix_mulVec continuous_const
    exact h2.continuousAt.comp h1
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ / 2, by positivity, fun G hG α => ?_⟩
  have h1 := h (x := G) (by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun α => (dist_pi_le_iff (by positivity)).2 fun β => ?_)
      (half_lt_self hδ)
    rw [Real.dist_eq]; exact hG α β)
  have h2 := (dist_le_pi_dist _ _ α).trans h1.le
  rwa [Real.dist_eq] at h2

/-! ### The weights under `ass:nlequi` -/

/-- The weight as `N_x⁻¹P((t-x)/r)·G_x⁻¹e₀`. -/
lemma nllpr_formula_56f (m : ℕ) {N : ℕ} (t : Fin N → E) {r : ℝ} (y : E) (j : Fin N) (hj : dist (t j) y ≤ r)
    (hN : 0 < (ballIdx t r y).card) : nllprWeight d m t r y j =
      ((ballIdx t r y).card : ℝ)⁻¹ * ∑ α, mono α (r⁻¹ • (t j - y)) * ((Gx_56f m t r y)⁻¹ *ᵥ monoVec d m 0) α := by
  classical
  have hN0 : ((ballIdx t r y).card : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : (Gx_56f m t r y)⁻¹ = ((ballIdx t r y).card : ℝ) • (gramMat (scaledFeat d m t r y) (ballIdx t r y))⁻¹ := by
    unfold Gx_56f
    by_cases hu : IsUnit (gramMat (scaledFeat d m t r y) (ballIdx t r y)).det
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hN0, one_smul, nonsing_inv_mul _ hu]
    · rw [nonsing_inv_apply_not_isUnit _ hu, smul_zero, nonsing_inv_apply_not_isUnit]
      rw [det_smul]
      intro h; exact hu (isUnit_of_mul_isUnit_right h)
  unfold nllprWeight gramWeight
  rw [ite_eq_left (mem_ballIdx.2 hj), e, smul_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show scaledFeat d m t r y j α = mono α (r⁻¹ • (t j - y)) from rfl]
  field_simp

/-- **(W1)–(W4) for the weights of `lem:nllpr` under `ass:nlequi`**, with the pointwise bounds. -/
theorem weights_lpr_56f {s : ℝ} {D : Set E} {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) {K₁ : Set E} (hK₁ : IsCompact K₁) (hKD : K₁ ⊆ interior D) :
    ∃ CW κ' Cu : ℝ, 0 ≤ κ' ∧ 0 ≤ Cu ∧ 1 ≤ CW ∧ ∀ᶠ n in atTop,
      Taper.IsLPRWeights (x n) (uw_56f m K₁ (x n) (rr n)) K₁ (rr n) CW (κ' / Kn n) m ∧
      (∀ j y, |uw_56f m K₁ (x n) (rr n) j y| ≤ Cu / (Kn n * rr n ^ d)) ∧
      (∀ y, ∑ j, |uw_56f m K₁ (x n) (rr n) j y| ≤ CW) ∧
      (∀ j y, rr n < dist (x n j) y → uw_56f m K₁ (x n) (rr n) j y = 0) ∧
      (∀ y ∈ K₁, ∑ j, uw_56f m K₁ (x n) (rr n) j y = 1) ∧ ∀ j, Measurable (uw_56f m K₁ (x n) (rr n) j) := by
  classical
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  have hV := V1_pos_56f d
  set V := volume.real (closedBall (0 : E) 1) with hVd
  obtain ⟨lam, hlam, hGo⟩ := Go_lower_56f d m
  set ρp := sSup (ρ '' closure D)
  set cM : ℝ := (Fintype.card (MultiIdx d m) : ℝ) with hcM
  have hcM0 : 0 ≤ cM := Nat.cast_nonneg _
  set c₁ := min (cρ * V / 2) (lam / 2) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  set C₁ := (|ρp| + 1) * V * 2 ^ d with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hD0 : 0 ≤ cM := hcM0
  refine ⟨nllprCW d m c₁ C₁, nllprKappa d m c₁, cM / c₁ ^ 2, ?_, by positivity, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  · unfold nllprKappa; have := measureReal_nonneg (μ := volume) (s := ball (0 : E) 1); positivity
  filter_upwards [h.E1a K₁ hK₁ hKD (1 / 2) (by norm_num), h.E1b K₁ hK₁ hKD (lam / (2 * (cM + 1))) (by positivity), h.E2 1 one_pos,
    h.r_pos, hKn.eventually_ge_atTop 1] with n h1 h2 h3 hr hK1
  have hn : (0 : ℝ) < Kn n := by exact_mod_cast hK1
  have hBr : volume.real (closedBall (0 : E) (rr n)) = rr n ^ d * V := ballVol_56f hr.le
  -- (ii), counts
  have hN : ∀ y ∈ K₁, c₁ * Kn n * rr n ^ d ≤ (ballIdx (x n) (rr n) y).card := by
    intro y hy
    have hρy := hρ y (subset_closure (interior_subset (hKD hy)))
    have hρ0 : 0 < ρ y := hcρ.trans_le hρy
    have h4 := (abs_le.1 (h1 y hy)).1
    have h5 : 1 / 2 ≤ ((ballIdx (x n) (rr n) y).card : ℝ) / (Kn n * ρ y * volume.real (closedBall (0 : E) (rr n))) := by linarith
    rw [hBr, le_div_iff₀ (by positivity)] at h5
    refine le_trans ?_ h5
    calc c₁ * Kn n * rr n ^ d ≤ (cρ * V / 2) * Kn n * rr n ^ d := by gcongr; exact min_le_left _ _
      _ = 1 / 2 * (Kn n * cρ * (rr n ^ d * V)) := by ring
      _ ≤ 1 / 2 * (Kn n * ρ y * (rr n ^ d * V)) := by gcongr
  -- (ii), eigenvalues
  have hl : ∀ y ∈ K₁, ∀ w : MultiIdx d m → ℝ, c₁ * (w ⬝ᵥ w) ≤
      ((ballIdx (x n) (rr n) y).card : ℝ)⁻¹ * (w ⬝ᵥ (gramMat (scaledFeat d m (x n) (rr n) y) (ballIdx (x n) (rr n) y) *ᵥ w)) := by
    intro y hy w
    have e : ((ballIdx (x n) (rr n) y).card : ℝ)⁻¹ * (w ⬝ᵥ (gramMat (scaledFeat d m (x n) (rr n) y) (ballIdx (x n) (rr n) y) *ᵥ w)) =
        w ⬝ᵥ (Gx_56f m (x n) (rr n) y *ᵥ w) := by
      unfold Gx_56f; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [e]
    set A := Gx_56f m (x n) (rr n) y
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hdiff : |w ⬝ᵥ (A *ᵥ w) - w ⬝ᵥ (Go_56f d m *ᵥ w)| ≤ lam / (2 * (cM + 1)) * (cM * (w ⬝ᵥ w)) := by
      have e2 : w ⬝ᵥ (A *ᵥ w) - w ⬝ᵥ (Go_56f d m *ᵥ w) = ∑ α, ∑ β, w α * (A α β - Go_56f d m α β) * w β := by
        simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [e2]
      calc _ ≤ ∑ α, ∑ β, lam / (2 * (cM + 1)) * ((w α * w α + w β * w β) / 2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun β _ => ?_))
            have h6 := h2 y hy α β
            have h7 : |w α| * |w β| ≤ (w α * w α + w β * w β) / 2 := by
              nlinarith [sq_nonneg (|w α| - |w β|), abs_mul_abs_self (w α), abs_mul_abs_self (w β)]
            calc |w α * (A α β - Go_56f d m α β) * w β| = |A α β - Go_56f d m α β| * (|w α| * |w β|) := by
                  rw [abs_mul, abs_mul]; ring
              _ ≤ _ := mul_le_mul h6 h7 (by positivity) (by positivity)
        _ = lam / (2 * (cM + 1)) * (cM * (w ⬝ᵥ w)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.mul_sum]; simp only [dotProduct, hcM]; ring
    have h8 := (abs_le.1 hdiff).1
    have h9 : lam / (2 * (cM + 1)) * (cM * (w ⬝ᵥ w)) ≤ lam / 2 * (w ⬝ᵥ w) := by
      calc _ = lam / 2 * (cM / (cM + 1)) * (w ⬝ᵥ w) := by field_simp
        _ ≤ lam / 2 * 1 * (w ⬝ᵥ w) := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
        _ = _ := by ring
    have h10 := hGo w
    have h11 : c₁ * (w ⬝ᵥ w) ≤ lam / 2 * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_right (min_le_right _ _) hww
    linarith
  -- (i)
  have hi : ∀ y : E, (∃ z ∈ K₁, dist y z ≤ rr n) → ∀ ϱ, rr n ≤ ϱ → ((ballIdx (x n) ϱ y).card : ℝ) ≤ C₁ * Kn n * ϱ ^ d := by
    intro y _ ϱ hϱ
    have hϱ0 : 0 < ϱ := hr.trans_le hϱ
    set S := (|ρp| + 1) * (Kn n * (rr n ^ d * V)) with hS
    have hS0 : 0 ≤ S := by positivity
    have hcnt : ∀ z : E, (((Finset.univ.filter fun k => dist (x n k) z ≤ rr n).card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal S := fun z => by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h12 := h3 z
      rw [hBr] at h12
      refine le_trans (le_of_eq ?_) (h12.trans ?_)
      · congr!
      · rw [hS]; gcongr; exact le_abs_self _
    have h13 := count_ball_mul_le (volume : Measure E) Finset.univ (x n) (rr n) (ENNReal.ofReal S) hcnt y hϱ0.le
    have h14 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) h13
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hS0] at h14
    have h15 : (volume (closedBall (0 : E) (rr n))).toReal = rr n ^ d * V := hBr
    have h16 : (volume (closedBall y (ϱ + rr n))).toReal = (ϱ + rr n) ^ d * V := by
      rw [Measure.addHaar_closedBall' _ _ (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        finrank_euclideanSpace_fin]; rfl
    rw [h15, h16] at h14
    have h17 : ((ballIdx (x n) ϱ y).card : ℝ) = ((Finset.univ.filter fun k => dist (x n k) y ≤ ϱ).card : ℝ) := by
      congr 2
    rw [h17]
    have hrV : 0 < rr n ^ d * V := by positivity
    refine le_of_mul_le_mul_right (le_trans (le_of_eq (by congr!)) (h14.trans ?_)) hrV
    calc S * ((ϱ + rr n) ^ d * V) ≤ S * ((2 * ϱ) ^ d * V) := by gcongr; linarith
      _ = C₁ * Kn n * ϱ ^ d * (rr n ^ d * V) := by rw [hS, hC₁, mul_pow]; ring
  have hW := isLPRWeights_nllpr m (x n) hn hr hc₁0 K₁ hK₁.isClosed.measurableSet hN hl hi
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := nllpr (m := m) (x n) hn hr hc₁0 K₁ hK₁.isClosed.measurableSet hN hl
  refine ⟨hW, fun j y => (a3 j y).trans (le_of_eq ?_), fun y => (a4 y).trans (le_max_left _ _), a2, fun y hy => ?_, a1⟩
  · rw [hcM, div_div]; congr 1; ring
  · have := a5 y hy (fun _ => 1) (const_mem_polyLe 1)
    simp only [mul_one] at this
    exact this

/-- **`nρ(t)∫u_t → 1`**, uniformly in the locations within `r_n` of `K₀`. -/
theorem weights_mass_56f {s : ℝ} {D : Set E} (hDb : Bornology.IsBounded D) {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ}
    {x : ∀ n : ℕ, Fin (Kn n) → E} (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) {K₀ K₁ : Set E}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hK01 : K₀ ⊆ interior K₁) (hKD : K₁ ⊆ interior D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, (∃ z ∈ K₀, dist (x n j) z ≤ rr n) →
      |Kn n * ρ (x n j) * (∫ y, uw_56f m K₁ (x n) (rr n) j y) - 1| ≤ ε := by
  classical
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  have hV := V1_pos_56f d
  set V := volume.real (closedBall (0 : E) 1) with hVd
  set cM : ℝ := (Fintype.card (MultiIdx d m) : ℝ) with hcM
  have hcM0 : 0 ≤ cM := Nat.cast_nonneg _
  set Mg := ∑ α, |go_56f d m α| with hMg
  have hMg0 : 0 ≤ Mg := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε₁ := min 1 (ε / (4 * (cM + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  set ε₂ := min (1 / 2) (ε / (2 * (Mg + cM + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (by norm_num) (by positivity)
  obtain ⟨δG, hδG, hinv⟩ := inv_close_56f (d := d) m hε₁0
  have huc := hDb.isCompact_closure.uniformContinuousOn_of_continuous h.rho_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δρ, hδρ, hρu⟩ := huc (ε₂ * cρ / 4) (by positivity)
  obtain ⟨δK, hδK, hδKs⟩ := hK₀.exists_cthickening_subset_open isOpen_interior hK01
  obtain ⟨CW, κ', Cu, -, -, -, hwt⟩ := weights_lpr_56f h hKn hK₁ hKD
  filter_upwards [hwt, h.E1a K₁ hK₁ hKD (ε₂ / 4) (by positivity), h.E1b K₁ hK₁ hKD δG hδG, h.r_pos, hKn.eventually_ge_atTop 1,
    h.r_lim.eventually_lt_const (by positivity : 0 < min δρ (δK / 2))] with n ⟨_, hbdd, _, hsupp, _, hmeas⟩ h1 h2 hr hK1 hrs j ⟨z, hz, hzj⟩
  have hn : (0 : ℝ) < Kn n := by exact_mod_cast hK1
  set r := rr n
  set t := x n j
  have hBr : volume.real (closedBall (0 : E) r) = r ^ d * V := ballVol_56f hr.le
  set W := r ^ d * V with hW
  have hW0 : 0 < W := by positivity
  have hBK : ∀ y ∈ closedBall t r, y ∈ K₁ := fun y hy => by
    refine interior_subset (hδKs (mem_cthickening_of_dist_le y z _ _ hz ?_))
    have h3 := hrs.trans_le (min_le_right _ _)
    calc dist y z ≤ dist y t + dist t z := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (mem_closedBall.1 hy) hzj
      _ ≤ δK := by linarith
  have htD : t ∈ closure D := subset_closure (interior_subset (hKD (hBK t (mem_closedBall_self hr.le))))
  -- the model
  set b : E → ℝ := fun y => (closedBall t r).indicator (fun y => W⁻¹ * ∑ α, mono α (r⁻¹ • (t - y)) * go_56f d m α) y with hb
  have hmc : ∀ α : MultiIdx d m, Continuous fun y : E => mono α (r⁻¹ • (t - y)) := fun α =>
    (continuous_mono α).comp (by fun_prop)
  have hbi : Integrable b := by
    refine (integrable_indicator_iff measurableSet_closedBall).2 (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_)
    exact (continuous_const.mul (continuous_finsetSum _ fun α _ => (hmc α).mul continuous_const)).continuousOn
  have hmi : ∀ α : MultiIdx d m, IntegrableOn (fun u : E => mono α u * go_56f d m α) (closedBall 0 1) := fun α =>
    (((continuous_mono α).mul continuous_const : Continuous fun u : E => mono α u * go_56f d m α).continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)
  have hbint : ∫ y, b y = 1 := by
    have e1 : ∀ y, b y = (fun u : E => (closedBall (0 : E) 1).indicator (fun u => W⁻¹ * ∑ α, mono α u * go_56f d m α) u) (r⁻¹ • (t - y)) := by
      intro y
      simp only [b]
      have hiff : r⁻¹ • (t - y) ∈ closedBall (0 : E) 1 ↔ y ∈ closedBall t r := by
        rw [mem_scaled_56f hr y t, mem_closedBall, dist_comm]
      by_cases hy : y ∈ closedBall t r
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.2 hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy (hiff.1 h)]
    simp_rw [e1]
    rw [integral_sub_left_eq_self (fun y : E => (closedBall (0 : E) 1).indicator (fun u => W⁻¹ * ∑ α, mono α u * go_56f d m α) (r⁻¹ • y))
      volume t, Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le, finrank_euclideanSpace_fin, smul_eq_mul,
      integral_indicator measurableSet_closedBall, integral_const_mul,
      integral_finsetSum _ fun α _ => hmi α]
    simp_rw [integral_mul_const]
    rw [go_mass_56f, hW, ← hVd]
    have := (pow_pos hr d).ne'
    field_simp
  -- the comparison
  set a : E → ℝ := fun y => Kn n * ρ t * uw_56f m K₁ (x n) r j y with ha
  have hab : ∀ y, |a y - b y| ≤ (closedBall t r).indicator (fun _ => ε * W⁻¹) y := by
    intro y
    simp only [a, b]
    by_cases hy : y ∈ closedBall t r
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hyK := hBK y hy
      have hyD : y ∈ closure D := subset_closure (interior_subset (hKD hyK))
      have hρy := hρ y hyD
      have hρ0 : 0 < ρ y := hcρ.trans_le hρy
      have hty : dist t y ≤ r := by rw [dist_comm]; exact hy
      set N := ((ballIdx (x n) r y).card : ℝ) with hN
      have h3 := h1 y hyK
      rw [hBr] at h3
      set q := N / (Kn n * ρ y * W) with hq
      have hq1 := abs_le.1 h3
      have hε₂h : ε₂ ≤ 1 / 2 := min_le_left _ _
      have hq0 : 1 / 2 ≤ q := by linarith [hq1.1]
      have hNe : N = q * (Kn n * ρ y * W) := by rw [hq]; field_simp
      have hN0 : 0 < N := by rw [hNe]; positivity
      have hNc : 0 < (ballIdx (x n) r y).card := Nat.cast_pos.1 hN0
      set θ := Kn n * ρ t * N⁻¹ * W with hθ
      have hρd : |ρ t - ρ y| ≤ ε₂ * cρ / 4 := by
        have := hρu t htD y hyD (hty.trans_lt (hrs.trans_le (min_le_left _ _)))
        rw [Real.dist_eq] at this; exact this.le
      have hθ1 : |θ - 1| ≤ ε₂ := by
        have e2 : θ - 1 = (ρ t - ρ y * q) / (ρ y * q) := by
          rw [hθ, hNe]; field_simp
        rw [e2, abs_div, abs_of_pos (by positivity : 0 < ρ y * q), div_le_iff₀ (by positivity)]
        have e3 : ρ t - ρ y * q = (ρ t - ρ y) - ρ y * (q - 1) := by ring
        rw [e3]
        calc |(ρ t - ρ y) - ρ y * (q - 1)| ≤ |ρ t - ρ y| + |ρ y * (q - 1)| := abs_sub _ _
          _ ≤ ε₂ * cρ / 4 + ρ y * (ε₂ / 4) := by
              rw [abs_mul, abs_of_pos hρ0]; exact add_le_add hρd (mul_le_mul_of_nonneg_left h3 hρ0.le)
          _ ≤ ε₂ * ρ y / 4 + ρ y * (ε₂ / 4) := by gcongr
          _ = ε₂ * (ρ y * (1 / 2)) := by ring
          _ ≤ ε₂ * (ρ y * q) := by gcongr
      set gy := (Gx_56f m (x n) r y)⁻¹ *ᵥ monoVec d m 0
      have hgy := hinv (Gx_56f m (x n) r y) (h2 y hyK)
      have e4 : uw_56f m K₁ (x n) r j y = N⁻¹ * ∑ α, mono α (r⁻¹ • (t - y)) * gy α := by
        unfold uw_56f; rw [Set.indicator_of_mem hyK]; exact nllpr_formula_56f m (x n) y j hty hNc
      rw [e4]
      have e5 : Kn n * ρ t * (N⁻¹ * ∑ α, mono α (r⁻¹ • (t - y)) * gy α) - W⁻¹ * ∑ α, mono α (r⁻¹ • (t - y)) * go_56f d m α =
          W⁻¹ * ∑ α, mono α (r⁻¹ • (t - y)) * (θ * (gy α - go_56f d m α) + (θ - 1) * go_56f d m α) := by
        have : ∀ α, mono α (r⁻¹ • (t - y)) * (θ * (gy α - go_56f d m α) + (θ - 1) * go_56f d m α) =
            θ * (mono α (r⁻¹ • (t - y)) * gy α) - mono α (r⁻¹ • (t - y)) * go_56f d m α := fun α => by ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, hθ]
        field_simp
      rw [e5, abs_mul, abs_of_pos (inv_pos.2 hW0), mul_comm ε]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hW0).le
      have hPu : ∀ α : MultiIdx d m, |mono α (r⁻¹ • (t - y))| ≤ 1 := fun α =>
        abs_mono_le_56f α (mem_closedBall_zero_iff.1 ((mem_scaled_56f hr y t).2 hty))
      have hθ2 : |θ| ≤ 2 := by
        have h7 := abs_le.1 hθ1
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ ∑ α, (2 * ε₁ + ε₂ * |go_56f d m α|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
            rw [abs_mul]
            calc _ ≤ 1 * |θ * (gy α - go_56f d m α) + (θ - 1) * go_56f d m α| := mul_le_mul_of_nonneg_right (hPu α) (abs_nonneg _)
              _ ≤ |θ| * |gy α - go_56f d m α| + |θ - 1| * |go_56f d m α| := by
                  rw [one_mul, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
              _ ≤ _ := add_le_add (mul_le_mul hθ2 (hgy α) (abs_nonneg _) zero_le_two) (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _))
        _ = 2 * ε₁ * cM + ε₂ * Mg := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcM, hMg]; ring
        _ ≤ ε := by
            have g1 : ε₁ ≤ ε / (4 * (cM + 1)) := min_le_right _ _
            have g2 : ε₂ ≤ ε / (2 * (Mg + cM + 1)) := min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at g1 g2
            nlinarith [mul_nonneg hε₂0.le hcM0]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      have : uw_56f m K₁ (x n) r j y = 0 := hsupp j y (by rw [dist_comm]; exact not_le.1 fun h => hy (mem_closedBall.2 h))
      rw [this]; simp
  have hai : Integrable a := by
    have h5 : Integrable (uw_56f m K₁ (x n) r j) := by
      refine (((integrable_indicator_iff (measurableSet_closedBall (x := t) (ε := r))).2
        (integrableOn_const measure_closedBall_lt_top.ne)) : Integrable ((closedBall t r).indicator fun _ : E =>
          Cu / (Kn n * r ^ d))).mono' (hmeas j).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ closedBall t r
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]; exact hbdd j y
      · rw [Set.indicator_of_notMem hy, hsupp j y (by rw [dist_comm]; exact not_le.1 fun h => hy (mem_closedBall.2 h)), norm_zero]
    exact h5.const_mul _
  have e6 : Kn n * ρ t * (∫ y, uw_56f m K₁ (x n) r j y) - 1 = ∫ y, (a y - b y) := by
    have e7 : ∫ y, a y = Kn n * ρ t * ∫ y, uw_56f m K₁ (x n) r j y := integral_const_mul _ _
    rw [integral_sub hai hbi, hbint, e7]
  have hii : Integrable ((closedBall t r).indicator fun _ : E => ε * W⁻¹) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  rw [e6, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hii (Eventually.of_forall hab)).trans (le_of_eq ?_)
  have hvt : volume.real (closedBall t r) = W := by
    rw [Measure.real, Measure.addHaar_closedBall' _ _ hr.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin]; rfl
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, hvt]
  field_simp

/-- **`lem:pd-weights`, first claim**: `sup_{z∈K₀}|nρ(z)∑_tu_t(z)∫u_t - 1| → 0`. -/
theorem pd_weights_eps_56f {s : ℝ} {D : Set E} (hDb : Bornology.IsBounded D) {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ}
    {x : ∀ n : ℕ, Fin (Kn n) → E} (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) {K₀ K₁ : Set E}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hK01 : K₀ ⊆ interior K₁) (hKD : K₁ ⊆ interior D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K₀, |Kn n * ρ z * (∑ j, uw_56f m K₁ (x n) (rr n) j z * ∫ y, uw_56f m K₁ (x n) (rr n) j y) - 1| ≤ ε := by
  classical
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  obtain ⟨CW, κ', Cu, -, -, hCW, hwt⟩ := weights_lpr_56f h hKn hK₁ hKD
  set a := min 1 (ε / (3 * CW)) with ha
  have hCW0 : 0 < CW := by linarith
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have huc := hDb.isCompact_closure.uniformContinuousOn_of_continuous h.rho_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δρ, hδρ, hρu⟩ := huc (a * cρ) (by positivity)
  filter_upwards [hwt, weights_mass_56f hDb h hKn hK₀ hK₁ hK01 hKD ha0, h.r_pos, h.r_lim.eventually_lt_const hδρ]
    with n ⟨_, _, hsum, hsupp, hone, _⟩ h1 hr hrs z hz
  set S := Finset.univ.filter fun j => dist (x n j) z ≤ rr n with hS
  have hout : ∀ j ∉ S, uw_56f m K₁ (x n) (rr n) j z = 0 := fun j hj => hsupp j z (by
    rw [hS, Finset.mem_filter, not_and] at hj; exact not_le.1 (hj (Finset.mem_univ j)))
  have hzK := interior_subset (hK01 hz)
  have hzD : z ∈ closure D := subset_closure (interior_subset (hKD hzK))
  have hxD : ∀ j, x n j ∈ closure D := fun j => subset_closure (h.mem n j)
  have key := MLEJets.P2_pd_weights_eps S (fun j => uw_56f m K₁ (x n) (rr n) j z)
    (fun j => ∫ y, uw_56f m K₁ (x n) (rr n) j y) (fun j => ρ (x n j)) (ρx := ρ z) (n := Kn n) (C := CW) (a := a) (b := a)
    (by rw [← hone z hzK]; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hout j hj)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans (hsum z))
    (fun j _ => (hcρ.trans_le (hρ _ (hxD j))).ne') (fun j hj => h1 j ⟨z, hz, (Finset.mem_filter.1 hj).2⟩)
    (fun j hj => by
      have h2 := hcρ.trans_le (hρ _ (hxD j))
      have h3 := hρu z hzD _ (hxD j) (by rw [dist_comm]; exact (Finset.mem_filter.1 hj).2.trans_lt hrs)
      rw [Real.dist_eq] at h3
      rw [div_sub_one h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2]
      exact h3.le.trans (mul_le_mul_of_nonneg_left (hρ _ (hxD j)) ha0.le)) ha0.le ha0.le
  have e : ∑ j, uw_56f m K₁ (x n) (rr n) j z * ∫ y, uw_56f m K₁ (x n) (rr n) j y =
      ∑ j ∈ S, uw_56f m K₁ (x n) (rr n) j z * ∫ y, uw_56f m K₁ (x n) (rr n) j y :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [hout j hj, zero_mul]).symm
  rw [e]
  refine key.trans ?_
  have h4 : a ≤ ε / (3 * CW) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h4
  nlinarith [mul_nonneg hCW0.le (mul_nonneg ha0.le (by linarith : 0 ≤ 1 - a))]

end MLEJets.DensityR56f
