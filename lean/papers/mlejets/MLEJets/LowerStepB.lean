import MLEJets.LowerHilbert

/-!
# `gd-thm:lower` inputs with the normalisations `b_j(K_n)` exposed

`LowerStepInputs` hides the normalisations `b = (b_j(K_n))_j` in an existential. For the lower half of
`gd-cor:intermediate` the growth `b_a(K_n) ≥ cK_n^{d/2-γ_a}` of `gd-ass:boundary` is needed, so:

* `LowerStepInputsB`: `LowerStepInputs` with `b` a parameter (`lowerStepInputs_of_B`: it implies `LowerStepInputs`);
* `lowerStepInputsB_of_boundary`: `lowerStepInputs_of_boundary` (same proof) with `b n j = bPaper s j (K n)`;
* `aa_lower_of_stepB`: **Construction 2 for `v = e_a`, from the `v_J = 1` inputs**: testing with
  `v = e_J + te_a` and letting `t → ∞` gives `(I_n)_{aa} ≥ X_j(1-a')c₁/4 · b_a(K_n)²` eventually, once
  `8q_cT ≤ c₁` (`η = 1/2`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix InnerProductSpace

/-- `LowerStepInputs` with the normalisations `b` given. -/
def LowerStepInputsB {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Set (Fin q → ℝ)) (b : ℕ → Fin q → ℝ) (d a a' ℓ Xj A' c₁ qc CR T η : ℝ) : Prop :=
  ∃ (o L : ℕ → ℝ) (sJ : ℕ → H) (w : ℕ → {i : Fin q // i ≠ J} → H)
      (Iv Elat Ediag : ℕ → (Fin q → ℝ) → ℝ), Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
    (1 - a) * (1 / d - o n) * Real.log n - ℓ ≤ L n ∧
    (A' - o n) * L n ≤ ‖sJ n‖ ^ 2 ∧
    (∀ x, 2 * c₁ * (x ⬝ᵥ x) ≤ ‖∑ i, x i • w n i‖ ^ 2) ∧
    (∀ i, |⟪sJ n, w n i⟫_ℝ| ≤ o n * ‖sJ n‖) ∧
    ∀ v ∈ V,
      ‖sJ n + ∑ i, xco (J := J) (b n) v i • w n i‖ ^ 2 -
          o n * (L n + xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v) ≤ Iv n v ∧
      Elat n v ≤ o n * (L n + xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v) ∧
      Ediag n v ≤ qc * (CR + (T + o n) * L n + (T + o n) * (xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v)) ∧
      Xj * (1 - a' - o n) * ((1 - η) * (Iv n v - Elat n v) - η⁻¹ * Ediag n v) ≤ v ⬝ᵥ (I n *ᵥ v)

lemma lowerStepInputs_of_B {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {J : Fin q} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : Set (Fin q → ℝ)} {b : ℕ → Fin q → ℝ}
    {d a a' ℓ Xj A' c₁ qc CR T η : ℝ} (h : LowerStepInputsB I J H V b d a a' ℓ Xj A' c₁ qc CR T η) :
    LowerStepInputs I J H V d a a' ℓ Xj A' c₁ qc CR T η := by
  obtain ⟨o, L, sJ, w, Iv, Elat, Ediag, ho, hev⟩ := h
  exact ⟨o, L, sJ, w, b, Iv, Elat, Ediag, ho, hev⟩

set_option maxHeartbeats 1000000 in
/-- **`lowerStepInputs_of_boundary` with `b = (b_j(K_n))_j` exposed** (`LowerStepInputsB`). An instance on `H = L²(ℝ^d)` from Assumption `gd-ass:boundary`** (item 3 of D5):
`s_J ↦ 1_{1≤|ω|≤K_n}s_J`, `w_j ↦ 1_{1≤|ω|≤K_n}s_j/b_j(K_n)`, `b = (b_j(K_n))_j`, `L = log K_n`,
`I_v = ∫_{ρ≤|ω|≤K}s_v²`, `E_lat = ElatC`, `E_diag = EdiagC`, `V = {v_J = 1}`, `ℓ = 0`, `A' = A|S^{d-1}|`,
`c₁ = c_G/2`, `q_c = q`, `C_R = C'R²·2d|B₁|`, `T = C'max(2d|B₁|, c_b⁻¹)τ²`. Hypotheses: the score part of
`gd-ass:boundary` with `A > 0`; the design (`K = h^{-(1-a)}`, `a < 1`, `log(1/h) ≥ (1/d - o)log n`); `ρ ≥ 1`,
`ρ → ∞`, `log ρ = o(log n)`; `ε' → 0` (Lemma `gd-lem:close`); `I_n ⪰ 0`; and the trace link `TraceLinkHyp`. -/
theorem lowerStepInputsB_of_boundary {d q : ℕ} (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {C Cd C₀ : ℝ} (hC : 0 ≤ C)
    (hCd : 0 ≤ Cd) :
    ∃ c₁ > 0, ∃ C' ≥ 0, ∃ cb > 0, ∀ (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (a a' Xj η R τ r : ℝ)
      (h K ρ ε' oh : ℕ → ℝ), a < 1 → a' < 1 → 0 ≤ Xj → 0 ≤ r →
      (∀ n, 0 < h n) → (∀ n, K n = h n ^ (-(1 - a))) → Tendsto oh atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) →
      (∀ n, 1 ≤ ρ n) → Tendsto ρ atTop atTop → Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) →
      Tendsto ε' atTop (𝓝 0) → (∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) →
      TraceLinkHyp I J s γ C Cd C₀ r R τ a' Xj η K ρ ε' →
      LowerStepInputsB I J (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {v | v J = 1}
        (fun n b => bPaper s b (K n)) d a a' 0 Xj
        (A * Vd d) c₁ q (C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)))
        (C' * max (2 * Vd d) cb⁻¹ * τ ^ 2) η := by
  obtain ⟨cG, hcG, hgram⟩ := hB.gram
  obtain ⟨cb, hcb, hbtK⟩ := hB.hbt hd
  obtain ⟨Cs, _, hCs⟩ := hB.envAll
  obtain ⟨cbl, hcbl, hbl⟩ := hB.blow
  obtain ⟨C', hC', h3⟩ := lower_step3_power_logK hd J γ hB.γJ hB.γa (C₀ := C₀) hC hCd
  obtain ⟨D, hD⟩ := hB.inner_bdd hd
  refine ⟨cG / 2, by positivity, C', hC', cb, hcb, fun I a a' Xj η R τ r h K ρ ε' oh ha ha' hXj hr hh hKh hoh
    hdes hρ1 hρ hρlog hε' hPSD htr => ?_⟩
  obtain ⟨hKpos, hlogK, hLK, hK, hρK, hrρK⟩ := design_inputs (r := r) hd ha hh hKh hoh hdes hρ1 hρ hρlog
  set bt : ℕ → Fin q → ℝ := fun n b => bPaper s b (K n)
  have hbt : ∀ᶠ n in atTop, ∀ b, b ≠ J → cb * bSqP d (γ b) (K n) ≤ bt n b ^ 2 := hK.eventually hbtK
  obtain ⟨o3, ho3, h3n⟩ := h3 K ρ ε' r bt R τ cb hr hcb hK hρ1 hrρK hbt hε'
  obtain ⟨ob, hob, hbn⟩ := lower_band_power hd J γ hB.γJ hB.γa s (fun b ω _ => hCs b ω) K ρ bt cb hcb hK hρ1
    (hρ.eventually_ge_atTop 2) hρK hbt
  set F : ℕ → ℝ := fun n => ∫ ω in (closedAnnulus 1 (K n) : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2
  obtain ⟨oA, hoA, hoA0, hAn⟩ := exists_o_of_forall_eventually (A' := A * Vd d) (L := fun n => Real.log (K n))
    (G := F) (hLK.eventually_gt_atTop 0) (fun ε hε => hK.eventually (hB.sJ_sq_lower hd ε hε))
  obtain ⟨oT, hoT, hTn⟩ := htr
  set sJ : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun n => cutLp (K n) (s J)
  set w : ℕ → {i : Fin q // i ≠ J} → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n i => cutLp (K n) (fun ω => s i ω / bPaper s i (K n))
  have hcs := continuous_score hB
  have hcw : ∀ n (i : {i : Fin q // i ≠ J}), Continuous fun ω => s i ω / bPaper s i (K n) :=
    fun n i => (hcs i).div_const _
  have hnormJ : ∀ n, ‖sJ n‖ ^ 2 = F n := fun n =>
    norm_sq_Lp_eq_setIntegral (closedAnnulus_measurableSet _ _) (cutLp_ae _ (hcs J))
  -- `‖s_J‖ → ∞`
  have hV := Vd_pos hd
  have hFlow : ∀ᶠ n in atTop, A * Vd d / 2 * Real.log (K n) ≤ F n := by
    filter_upwards [hK.eventually (hB.sJ_sq_lower hd (A * Vd d / 2) (by positivity))] with n hn
    exact le_trans (le_of_eq (by ring)) hn
  have hsJT : Tendsto (fun n => ‖sJ n‖) atTop atTop := by
    have h1 : Tendsto (fun n => Real.sqrt (A * Vd d / 2 * Real.log (K n))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hLK.const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hFlow] with n hn
    rw [← Real.sqrt_sq (norm_nonneg (sJ n)), hnormJ]
    exact Real.sqrt_le_sqrt hn
  set oe : ℕ → ℝ := fun n => |D| / ‖sJ n‖
  have hoe : Tendsto oe atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsJT
  set o : ℕ → ℝ := fun n => |oA n| + |oe n| + |ob n| + |o3 n| + |oT n| + |oh n|
  have ho : Tendsto o atTop (𝓝 0) := by
    have := (((((hoA.abs.add hoe.abs).add hob.abs).add ho3.abs).add hoT.abs).add hoh.abs)
    simpa [o] using this
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨o, fun n => Real.log (K n), sJ, w,
    fun n v => ∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))), (∑ b, v b * s b ω) ^ 2,
    fun n v => ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ),
    fun n v => EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ),
    ho, ?_⟩
  filter_upwards [hdes, hAn, hK.eventually hgram, hK.eventually hD, hK.eventually hbl, hK.eventually_ge_atTop 1,
    hsJT.eventually_gt_atTop 0, h3n, hbn, hTn, hrρK, hLK.eventually_ge_atTop 0, hlogn.eventually_ge_atTop 0,
    ho.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 1 - a'))]
    with n hdes_n hA_n hgram_n hD_n hbl_n hK1 hsJpos h3_n hb_n hT_n hrρK_n hL0 hlogn0 hosmall
  have a1 := abs_nonneg (oA n)
  have a2 := abs_nonneg (oe n)
  have a3 := abs_nonneg (ob n)
  have a4 := abs_nonneg (o3 n)
  have a5 := abs_nonneg (oT n)
  have a6 := abs_nonneg (oh n)
  have hoe_le : |oe n| ≤ o n := by simp only [o]; linarith
  have hob_le : |ob n| ≤ o n := by simp only [o]; linarith
  have ho3_le : |o3 n| ≤ o n := by simp only [o]; linarith
  have hoT_le : |oT n| ≤ o n := by simp only [o]; linarith
  have hoh_le : |oh n| ≤ o n := by simp only [o]; linarith
  have hoA_le : |oA n| ≤ o n := by simp only [o]; linarith
  have hbpos : ∀ i, i ≠ J → 0 < bt n i := fun i hi =>
    lt_of_lt_of_le (mul_pos hcbl (Real.rpow_pos_of_pos (by linarith) _)) (hbl_n i hi)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- design
    have h1 : (1 - a) * (1 / (d : ℝ) - o n) * Real.log n ≤ (1 - a) * ((1 / (d : ℝ) - oh n) * Real.log n) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hlogn0
      linarith [le_abs_self (oh n)]
    have h2 := mul_le_mul_of_nonneg_left hdes_n (by linarith : (0 : ℝ) ≤ 1 - a)
    rw [hlogK n]; linarith
  · -- `‖s_J‖² ≥ (A' - o)log K`
    rw [hnormJ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hL0) hA_n
    linarith [le_abs_self (oA n)]
  · -- Gram
    intro x
    have e := norm_sq_cut_comb (K n) 0 (hcs J) (hcw n) x
    rw [zero_smul, zero_add] at e
    simp only [zero_mul, zero_add] at e
    rw [e]
    have := hgram_n x
    linarith
  · -- `|⟪s_J, w_j⟫| ≤ o‖s_J‖`
    intro i
    rw [inner_cut (K n) (hcs J) (hcw n i)]
    refine (hD_n i.1 i.2).trans ?_
    have h1 : |D| = oe n * ‖sJ n‖ := by simp only [oe]; field_simp
    calc D ≤ |D| := le_abs_self D
      _ = oe n * ‖sJ n‖ := h1
      _ ≤ o n * ‖sJ n‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoe_le) (norm_nonneg _)
  · intro v hv
    set x := xco (J := J) (bt n) v
    have hX : 0 ≤ x ⬝ᵥ x := dot_self_nonneg' x
    have hLX : 0 ≤ Real.log (K n) + x ⬝ᵥ x := by linarith
    obtain ⟨hE1, hE2⟩ := h3_n v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- band
      have e := norm_sq_cut_comb (K n) 1 (hcs J) (hcw n) x
      rw [one_smul] at e
      have hint : ∀ ω, 1 * s J ω + ∑ i, x i * (s i ω / bPaper s i (K n)) = ∑ b, v b * s b ω := fun ω => by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ J, hv, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : bPaper s i.1 (K n) ≠ 0 := (hbpos i.1 i.2).ne'
        simp only [x, xco, bt]
        field_simp
      simp only [hint] at e
      change ‖sJ n + ∑ i, x i • w n i‖ ^ 2 - o n * (Real.log (K n) + x ⬝ᵥ x) ≤ _
      rw [e]
      have hcv : Continuous fun ω => (∑ b, v b * s b ω) ^ 2 :=
        (continuous_finsetSum _ fun b _ => continuous_const.mul (hcs b)).pow 2
      have hsplit := setIntegral_closedAnnulus_split_le (E := EuclideanSpace ℝ (Fin d)) volume
        (f := fun ω => (∑ b, v b * s b ω) ^ 2) (fun ω => sq_nonneg _)
        (hcv.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)) (hρ1 n) hrρK_n.2
      have hb2 := hb_n v hv
      have hb3 : ob n * (Real.log (K n) + x ⬝ᵥ x) ≤ o n * (Real.log (K n) + x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hob_le) hLX
      linarith
    · -- `E_lat`
      exact hE1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ho3_le) hLX)
    · -- `E_diag`
      refine hE2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
      have h1 : o3 n ≤ o n := (le_abs_self _).trans ho3_le
      have := mul_le_mul_of_nonneg_right h1 hL0
      have := mul_le_mul_of_nonneg_right h1 hX
      nlinarith
    · -- the trace link, with `o ≥ o_T`
      have hT := hT_n v hv
      set B := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
          (∑ b, v b * s b ω) ^ 2) -
        ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) -
        η⁻¹ * EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)
      have hcoef : 0 ≤ Xj * (1 - a' - o n) := mul_nonneg hXj (by linarith)
      by_cases hB0 : 0 ≤ B
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hB0) hT
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (oT n)]) hXj
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hcoef (by linarith)) (hPSD n v)

/-- `vᵀIv` for `v = e_J + te_a`. -/
lemma quad_single_add {q : ℕ} (I : Matrix (Fin q) (Fin q) ℝ) (J a : Fin q) (t : ℝ) :
    (Pi.single J 1 + t • Pi.single a 1 : Fin q → ℝ) ⬝ᵥ (I *ᵥ (Pi.single J 1 + t • Pi.single a 1)) =
      I J J + t * (I J a + I a J) + t ^ 2 * I a a := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, Matrix.mulVec_single_one, single_one_dotProduct, smul_eq_mul]
  simp
  ring

/-- The coordinates `x = (v_ib_i)_{i≠J}` of `v = e_J + te_a`: `x = tb_a e_a`. -/
lemma xco_single_add {q : ℕ} {J a : Fin q} (haJ : a ≠ J) (b : Fin q → ℝ) (t : ℝ) :
    xco (J := J) b (Pi.single J 1 + t • Pi.single a 1) = Pi.single (⟨a, haJ⟩ : {i : Fin q // i ≠ J}) (t * b a) := by
  funext i
  simp only [xco, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = ⟨a, haJ⟩
  · subst hi; simp [Pi.single_apply, haJ]
  · have hia : i.1 ≠ a := fun h => hi (Subtype.ext h)
    simp [Pi.single_apply, hia, i.2, hi]

lemma div_t_aux {K Q Iaa t : ℝ} (ht : 1 ≤ t) (h : K * t ^ 2 - Q * t ≤ t ^ 2 * Iaa) : K - Q / t ≤ Iaa := by
  have ht0 : 0 < t := by linarith
  have e : (K - Q / t) * t ^ 2 = K * t ^ 2 - Q * t := by field_simp
  have h2 : (K - Q / t) * t ^ 2 ≤ Iaa * t ^ 2 := by rw [e, mul_comm Iaa]; exact h
  exact le_of_mul_le_mul_right h2 (by positivity)

lemma le_of_forall_sub_div {K Q Iaa : ℝ} (h : ∀ t : ℝ, 1 ≤ t → K - Q / t ≤ Iaa) : K ≤ Iaa := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (max 1 (Q / ε)) (le_max_left _ _)
  have hpos : 0 < max 1 (Q / ε) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hQε : Q / max 1 (Q / ε) ≤ ε := by
    rw [div_le_iff₀ hpos]
    have := le_max_right 1 (Q / ε)
    rw [div_le_iff₀ hε] at this
    linarith [mul_comm ε (max 1 (Q / ε))]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Construction 2 for `v = e_a` from the `v_J = 1` inputs** (lower half of `gd-cor:intermediate`): with
`η = 1/2` and `8q_cT ≤ c₁`, testing `LowerStepInputsB` with `v = e_J + te_a` and letting `t → ∞` gives, eventually,
`X_j(1-a')/2 · c₁/2 · b_a² ≤ (I_n)_{aa}`. -/
theorem aa_lower_of_stepB {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {J a : Fin q} (haJ : a ≠ J) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ℕ → Fin q → ℝ} {d a₀ a' Xj A' c₁ qc CR T : ℝ}
    (h : LowerStepInputsB I J H {v | v J = 1} b d a₀ a' 0 Xj A' c₁ qc CR T (1 / 2))
    (hd : 0 < d) (ha₀ : a₀ < 1) (ha' : a' < 1) (hXj : 0 ≤ Xj) (hc₁ : 0 < c₁) (hqc : 0 ≤ qc) (hT0 : 0 ≤ T)
    (hT : 8 * qc * T ≤ c₁) (hPSD : ∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) :
    ∀ᶠ n in atTop, Xj * (1 - a') / 2 * (c₁ / 2) * b n a ^ 2 ≤ I n a a := by
  obtain ⟨o, L, sJ, w, Iv, Elat, Ediag, ho, hev⟩ := h
  set δ : ℝ := min (min 1 (c₁ / (4 * (2 + 2 * qc)))) (min ((1 - a') / 2) (1 / (2 * d))) with hδ
  have hδ0 : 0 < δ := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by linarith) (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ c₁ / (4 * (2 + 2 * qc)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (1 - a') / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 / (2 * d) := (min_le_right _ _).trans (min_le_right _ _)
  have hδc : δ * (2 + 2 * qc) ≤ c₁ / 4 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 + 2 * qc))] at hδ2
    linarith
  filter_upwards [hev, ho.eventually (Metric.closedBall_mem_nhds 0 hδ0), eventually_ge_atTop 1]
    with n hn hon hn1
  obtain ⟨hL1, -, hgram, hinner, hv⟩ := hn
  rw [Real.dist_eq, sub_zero] at hon
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hL0 : 0 ≤ L n := by
    have h1 : 1 / (2 * d) ≤ 1 / d - o n := by
      have : 1 / (2 * d) = 1 / d - 1 / (2 * d) := by field_simp; ring
      linarith [neg_abs_le (o n), le_abs_self (o n)]
    have h2 : 0 ≤ (1 - a₀) * (1 / d - o n) * Real.log n :=
      mul_nonneg (mul_nonneg (by linarith) ((by positivity : (0 : ℝ) ≤ 1 / (2 * d)).trans h1)) hlog
    linarith
  set ia : {i : Fin q // i ≠ J} := ⟨a, haJ⟩
  -- Gram at `x = e_a`
  have hw : 2 * c₁ ≤ ‖w n ia‖ ^ 2 := by
    have := hgram (Pi.single ia 1)
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this
  have hin : |⟪sJ n, w n ia⟫_ℝ| ≤ |o n| * ‖sJ n‖ :=
    (hinner ia).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  set Kc : ℝ := Xj * (1 - a') / 2 * (c₁ / 2)
  set E : ℝ := |o n| * L n + 2 * qc * (CR + (T + |o n|) * L n)
  set Q : ℝ := Xj * (1 - a') / 2 * |E| + |I n J J| + |I n J a + I n a J|
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ Xj * (1 - a') / 2 := by have := hXj; nlinarith
    positivity
  have key : ∀ t : ℝ, 1 ≤ t → Kc * b n a ^ 2 - Q / t ≤ I n a a := by
    intro t ht
    have ht0 : 0 < t := by linarith
    set v : Fin q → ℝ := Pi.single J 1 + t • Pi.single a 1
    have hvJ : v ∈ {v : Fin q → ℝ | v J = 1} := by
      simp [v, Pi.single_apply, Ne.symm haJ]
    obtain ⟨h1, h2, h3, h4⟩ := hv v hvJ
    set y := t * b n a
    have hx : xco (J := J) (b n) v = Pi.single ia y := xco_single_add haJ (b n) t
    have hxx : xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v = y ^ 2 := by
      rw [hx]; simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq', sq]
    have hsum : ∑ i, xco (J := J) (b n) v i • w n i = y • w n ia := by
      rw [hx]; simp [Pi.single_apply, ite_smul, Finset.sum_ite_eq']
    rw [hsum, hxx] at h1
    rw [hxx] at h2 h3
    have hquad := quad_single_add (I n) J a t
    -- `‖s_J + y w_a‖² ≥ (2c₁ - o²) y²`
    have hnorm : ‖sJ n + y • w n ia‖ ^ 2 =
        ‖sJ n‖ ^ 2 + 2 * (y * ⟪sJ n, w n ia⟫_ℝ) + y ^ 2 * ‖w n ia‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hyin : -(|y| * (|o n| * ‖sJ n‖)) ≤ y * ⟪sJ n, w n ia⟫_ℝ := by
      have := abs_le.1 (show |y * ⟪sJ n, w n ia⟫_ℝ| ≤ |y| * (|o n| * ‖sJ n‖) by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hin (abs_nonneg _))
      exact this.1
    have hsq : 0 ≤ (‖sJ n‖ - |o n| * |y|) ^ 2 := sq_nonneg _
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have hlow : (2 * c₁ - o n ^ 2) * y ^ 2 ≤ ‖sJ n + y • w n ia‖ ^ 2 := by
      rw [hnorm]
      have hw' : 2 * c₁ * y ^ 2 ≤ y ^ 2 * ‖w n ia‖ ^ 2 := by nlinarith [sq_nonneg y]
      have ho2 : |o n| ^ 2 = o n ^ 2 := sq_abs _
      nlinarith [abs_nonneg (o n), abs_nonneg y, norm_nonneg (sJ n)]
    -- the bracket `B`
    have hoa : |o n| ≤ δ := hon
    have hoL : o n * (L n + y ^ 2) ≤ |o n| * (L n + y ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hIv : (2 * c₁ - o n ^ 2 - |o n|) * y ^ 2 - |o n| * L n ≤ Iv n v := by nlinarith
    have hEl : Elat n v ≤ |o n| * (L n + y ^ 2) := h2.trans hoL
    have hEd : Ediag n v ≤ qc * (CR + (T + |o n|) * L n + (T + |o n|) * y ^ 2) := by
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hqc)
      have := le_abs_self (o n)
      have : (T + o n) * L n ≤ (T + |o n|) * L n := mul_le_mul_of_nonneg_right (by linarith) hL0
      have : (T + o n) * y ^ 2 ≤ (T + |o n|) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    set B := (1 - 1 / 2) * (Iv n v - Elat n v) - (1 / 2 : ℝ)⁻¹ * Ediag n v
    have hB : c₁ / 2 * y ^ 2 - E ≤ B := by
      have hos : o n ^ 2 ≤ |o n| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (o n)]
      have hcoef : c₁ / 2 ≤ (1 / 2) * (2 * c₁ - o n ^ 2 - |o n| - |o n|) - 2 * qc * (T + |o n|) := by
        have : |o n| * (2 + 2 * qc) ≤ c₁ / 4 := le_trans (mul_le_mul_of_nonneg_right hoa (by positivity)) hδc
        nlinarith
      simp only [B, E]
      norm_num
      nlinarith [sq_nonneg y]
    have hfac : (1 - a') / 2 ≤ 1 - a' - o n := by linarith [le_abs_self (o n)]
    have hvI : Xj * (1 - a') / 2 * (c₁ / 2 * y ^ 2 - E) ≤ v ⬝ᵥ (I n *ᵥ v) := by
      by_cases hB0 : 0 ≤ B
      · calc Xj * (1 - a') / 2 * (c₁ / 2 * y ^ 2 - E) ≤ Xj * (1 - a') / 2 * B :=
              mul_le_mul_of_nonneg_left hB (by have := hXj; nlinarith)
          _ ≤ Xj * (1 - a' - o n) * B := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfac hXj) hB0
          _ ≤ _ := h4
      · push Not at hB0
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by have := hXj; nlinarith) (by linarith)) (hPSD n v)
    rw [hquad] at hvI
    -- divide by `t²`
    have e1 : Xj * (1 - a') / 2 * (c₁ / 2 * y ^ 2 - E) = Kc * b n a ^ 2 * t ^ 2 - Xj * (1 - a') / 2 * E := by
      simp only [Kc, y]; ring
    rw [e1] at hvI
    have hE : -(Xj * (1 - a') / 2 * E) ≥ -(Xj * (1 - a') / 2 * |E|) := by
      have : 0 ≤ Xj * (1 - a') / 2 := by have := hXj; nlinarith
      nlinarith [le_abs_self E]
    have hJJ : I n J J ≤ |I n J J| := le_abs_self _
    have hJa : t * (I n J a + I n a J) ≤ t * |I n J a + I n a J| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
    have hX0 : 0 ≤ Xj * (1 - a') / 2 := by have := hXj; nlinarith
    have hQt : Xj * (1 - a') / 2 * |E| + |I n J J| ≤ (Xj * (1 - a') / 2 * |E| + |I n J J|) * t :=
      le_mul_of_one_le_right (by positivity) ht
    have eQ : Q * t = (Xj * (1 - a') / 2 * |E| + |I n J J|) * t + t * |I n J a + I n a J| := by
      simp only [Q]; ring
    have hmain : Kc * b n a ^ 2 * t ^ 2 - Q * t ≤ t ^ 2 * I n a a := by
      rw [eQ]; linarith
    exact div_t_aux ht hmain
  exact le_of_forall_sub_div key

end MLEJets.Part1Lower
