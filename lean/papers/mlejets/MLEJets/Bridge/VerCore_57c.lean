import MLEJets.Bridge.VerTools_57c

/-!
# `thm:lk-verify`: (E), (N), (F3), (F5), and (F1), (F2), (F4) in the bounded and in the truncated case
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **The envelopes** `M_a = C_*Δ_{aa}m_ae_n`. -/
def envM_57c (𝒟 : VerData_57c q N d) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℕ → ℝ) (Cs : ℝ) (n : ℕ) (a : Fin q)
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ := Cs * (𝒟.Δ n a * m n a ω * eW_57c κ n ω)

variable {𝒟 : VerData_57c q N d} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
  {κ : ℕ → ℝ} {γ' Cb : ℝ} {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))}

lemma one_le_W (ω : EuclideanSpace ℝ (Fin d)) : (1 : ℝ) ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]

lemma one_le_eW (hκ : ∀ n, 0 ≤ κ n) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) : 1 ≤ eW_57c κ n ω :=
  Real.one_le_rpow (one_le_W ω) (hκ n)

/-! ### The change of coordinates -/

lemma pt_eq (n : ℕ) (p : (Fin q → ℝ) × N) : 𝒟.pt n p = (𝒟.ϑ0 n, 0) + 𝒟.sc n p := by
  refine Prod.ext ?_ ?_
  · funext a; simp [VerData_57c.pt, VerData_57c.sc]
  · simp [VerData_57c.pt, VerData_57c.sc]

lemma pt_hasFDerivAt (n : ℕ) (p : (Fin q → ℝ) × N) : HasFDerivAt (𝒟.pt n) (𝒟.sc n) p := by
  have : 𝒟.pt n = fun p => (𝒟.ϑ0 n, (0 : N)) + 𝒟.sc n p := funext (pt_eq n)
  rw [this]; exact (𝒟.sc n).hasFDerivAt.const_add _

lemma sc_ea (n : ℕ) (a : Fin q) : 𝒟.sc n (VerData_57c.ea a) = 𝒟.Δ n a • (VerData_57c.ea a : (Fin q → ℝ) × N) := by
  refine Prod.ext ?_ ?_
  · funext b
    by_cases h : b = a
    · subst h; simp [VerData_57c.sc, VerData_57c.ea]
    · simp [VerData_57c.sc, VerData_57c.ea, h]
  · simp [VerData_57c.sc, VerData_57c.ea]

lemma sc_inr (n : ℕ) (x : N) : 𝒟.sc n ((0 : Fin q → ℝ), x) = (0, x) := by
  refine Prod.ext ?_ ?_
  · funext b; simp [VerData_57c.sc]
  · simp [VerData_57c.sc]

/-- **Differentiation in local coordinates**: `∂_{u_a} = Δ_{aa}∂_a`. -/
lemma jet_scale {n : ℕ} {ω : EuclideanSpace ℝ (Fin d)} {S : Set ((Fin q → ℝ) × N)}
    (h : C2Jet_57c (fun p => 𝒟.r n p ω) (fun p => 𝒟.D1 n p ω) (fun p => 𝒟.D2 n p ω) (𝒟.pt n '' S)) :
    C2Jet_57c (fun p => 𝒟.ru n p ω) (fun p => 𝒟.r1 n p ω) (fun p => 𝒟.r2 n p ω) S := by
  have hm : MapsTo (𝒟.pt n) S (𝒟.pt n '' S) := fun p hp => mem_image_of_mem _ hp
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, fun p hp x y => h.symm _ (hm hp) _ _⟩
  · exact (h.d1 _ (hm hp)).comp p (pt_hasFDerivAt n p).hasFDerivWithinAt hm
  · have h1 := (h.d2 _ (hm hp)).comp p (pt_hasFDerivAt n p).hasFDerivWithinAt hm
    have h2 := ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × N) ((Fin q → ℝ) × N) ℝ).flip (𝒟.sc n)).hasFDerivAt.comp_hasFDerivWithinAt
      p h1
    refine h2.congr_fderiv ?_
    ext x <;> rfl
  · have h1 : ContinuousOn (fun p => 𝒟.D2 n (𝒟.pt n p) ω) S :=
      h.cont.comp (fun p _ => (pt_hasFDerivAt n p).continuousAt.continuousWithinAt) hm
    have h2 : (fun p => 𝒟.r2 n p ω) = fun p =>
        ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × N) ((Fin q → ℝ) × N) ℝ).flip (𝒟.sc n)).comp
          ((𝒟.D2 n (𝒟.pt n p) ω).comp (𝒟.sc n)) := by
      funext p; ext x <;> rfl
    rw [h2]
    exact continuousOn_const.clm_comp (h1.clm_comp continuousOn_const)

/-- `C_*` of the theorem. -/
def Cst (Cb : ℝ) : ℝ := max 1 Cb

lemma r1_ea (n : ℕ) (p : (Fin q → ℝ) × N) (ω : EuclideanSpace ℝ (Fin d)) (a : Fin q) :
    𝒟.r1 n p ω (VerData_57c.ea a) = 𝒟.Δ n a * 𝒟.D1 n (𝒟.pt n p) ω (VerData_57c.ea a) := by
  show 𝒟.D1 n (𝒟.pt n p) ω (𝒟.sc n (VerData_57c.ea a)) = _
  rw [sc_ea, map_smul, smul_eq_mul]

/-- The bounds in local coordinates. -/
lemma bounds_57c (hκ : ∀ n, 0 ≤ κ n) (hm : ∀ a, 𝒟.noise ≠ some a → ∀ n ω, 0 ≤ m n a ω) (hΔ : ∀ᶠ n in atTop, ∀ a, 0 < 𝒟.Δ n a)
    (h2 : V2_57c 𝒟 𝒰 H m γ' κ Cb) :
    E_57c 𝒟 𝒰 H (envM_57c 𝒟 m κ (Cst Cb)) ∧
      N_57c 𝒟 𝒰 H (envM_57c 𝒟 m κ (Cst Cb)) (fun n ω => wW_57c γ' ω * eW_57c κ n ω) := by
  have hC1 : 1 ≤ Cst Cb := le_max_left _ _
  have hCb : Cb ≤ Cst Cb := le_max_right _ _
  constructor
  · filter_upwards [h2, hΔ] with n hn hΔn ω hω
    refine ⟨jet_scale (hn ω hω).1, fun u hu η hη => ?_⟩
    obtain ⟨b0, b1, b2, -, -, -⟩ := (hn ω hω).2 u hu η hη
    have he := one_le_eW (d := d) hκ n ω
    refine ⟨fun a ha => ?_, fun a b ha hb => ?_, fun e he => by rw [r1_ea, b0 e he, mul_zero]⟩
    · have hx := hm a ha n ω
      have hD := (hΔn a).le
      rw [r1_ea, abs_mul, abs_of_nonneg hD]
      calc _ ≤ 𝒟.Δ n a * (Cb * m n a ω * eW_57c κ n ω) := mul_le_mul_of_nonneg_left (b1 a ha) hD
        _ = Cb * (𝒟.Δ n a * m n a ω * eW_57c κ n ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCb (by positivity)
    · have hx := hm a ha n ω
      have hy := hm b hb n ω
      have hD := (hΔn a).le
      have hD' := (hΔn b).le
      have e1 : 𝒟.r2 n (u, η) ω (VerData_57c.ea a) (VerData_57c.ea b) =
          𝒟.Δ n a * 𝒟.Δ n b * 𝒟.D2 n (𝒟.pt n (u, η)) ω (VerData_57c.ea a) (VerData_57c.ea b) := by
        show 𝒟.D2 n (𝒟.pt n (u, η)) ω (𝒟.sc n (VerData_57c.ea a)) (𝒟.sc n (VerData_57c.ea b)) = _
        rw [sc_ea, sc_ea]
        rw [(𝒟.D2 n (𝒟.pt n (u, η)) ω).map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
        show 𝒟.Δ n b * (𝒟.Δ n a * 𝒟.D2 n (𝒟.pt n (u, η)) ω (VerData_57c.ea a) (VerData_57c.ea b)) = _
        ring
      rw [e1, abs_mul, abs_of_nonneg (mul_nonneg hD hD')]
      set e := eW_57c κ n ω
      have hp : 0 ≤ 𝒟.Δ n a * m n a ω * (𝒟.Δ n b * m n b ω) := by positivity
      calc _ ≤ 𝒟.Δ n a * 𝒟.Δ n b * (Cb * m n a ω * m n b ω * e) := mul_le_mul_of_nonneg_left (b2 a b ha hb) (by positivity)
        _ = Cb * ((𝒟.Δ n a * m n a ω * (𝒟.Δ n b * m n b ω)) * e) := by ring
        _ ≤ (Cst Cb * Cst Cb) * ((𝒟.Δ n a * m n a ω * (𝒟.Δ n b * m n b ω)) * (e * e)) := by
            refine mul_le_mul (hCb.trans (le_mul_of_one_le_left (by linarith) hC1))
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) he) hp) (by positivity) (by positivity)
        _ = _ := by unfold envM_57c; ring
  · refine ⟨Cst Cb, ?_⟩
    filter_upwards [h2, hΔ] with n hn hΔn ω hω u hu η hη
    obtain ⟨-, -, -, b3, b4, b5⟩ := (hn ω hω).2 u hu η hη
    have he := one_le_eW (d := d) hκ n ω
    have hw : 0 ≤ wW_57c γ' ω := by unfold wW_57c; positivity
    refine ⟨fun x => ?_, fun a ha x => ?_, fun x y => ?_⟩
    · show |𝒟.D1 n (𝒟.pt n (u, η)) ω (𝒟.sc n (0, x))| ≤ _
      rw [sc_inr]
      refine (b3 x).trans ?_
      rw [mul_assoc Cb]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb (by positivity)) (norm_nonneg _)
    · have hx := hm a ha n ω
      have hD := (hΔn a).le
      show |𝒟.D2 n (𝒟.pt n (u, η)) ω (𝒟.sc n (VerData_57c.ea a)) (𝒟.sc n (0, x))| ≤ _
      rw [sc_inr, sc_ea]
      rw [(𝒟.D2 n (𝒟.pt n (u, η)) ω).map_smul]
      show |𝒟.Δ n a * _| ≤ _
      rw [abs_mul, abs_of_nonneg hD]
      set e := eW_57c κ n ω
      have hp : 0 ≤ 𝒟.Δ n a * m n a ω * e * wW_57c γ' ω * ‖x‖ := by positivity
      calc _ ≤ 𝒟.Δ n a * (Cb * m n a ω * wW_57c γ' ω * e * ‖x‖) := mul_le_mul_of_nonneg_left (b5 a ha x) hD
        _ = Cb * (𝒟.Δ n a * m n a ω * e * wW_57c γ' ω * ‖x‖) := by ring
        _ ≤ Cst Cb * ((𝒟.Δ n a * m n a ω * e * wW_57c γ' ω * ‖x‖) * e) :=
            mul_le_mul hCb (le_mul_of_one_le_right hp he) hp (by linarith)
        _ = _ := by unfold envM_57c; ring
    · show |𝒟.D2 n (𝒟.pt n (u, η)) ω (𝒟.sc n (0, x)) (𝒟.sc n (0, y))| ≤ _
      rw [sc_inr, sc_inr]
      refine (b4 x y).trans ?_
      rw [mul_assoc Cb]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb (by positivity))
        (norm_nonneg _)) (norm_nonneg _)

/-! ### (F5) -/

/-- **(F5) from (V1)**. -/
theorem F5_of_V1 (hΩ : ∀ᶠ n in atTop, MeasurableSet (𝒟.Ω n))
    (h : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n in atTop, μ n ≤ ENNReal.ofReal C₀ • (volume.restrict (𝒟.Ω n))) : F5_57c 𝒟 μ := by
  obtain ⟨C₀, hC₀, h⟩ := h
  set v := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv : 0 ≤ v := measureReal_nonneg
  refine ⟨C₀ * max v 1, ?_⟩
  filter_upwards [h, hΩ] with n hn hΩ A hA g hg
  have key : ∀ (G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S →
      ∫⁻ ω in S, G ω ∂(μ n) ≤ ENNReal.ofReal C₀ * ∫⁻ ω in S ∩ 𝒟.Ω n, G ω := fun G S hS => by
    refine (lintegral_mono' (Measure.restrict_mono le_rfl hn) le_rfl).trans ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, Measure.restrict_restrict hS]
  refine ⟨fun B hB => ?_, ?_⟩
  · refine (key _ _ measurableSet_closedBall).trans ?_
    have h1 : ∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) A ∩ 𝒟.Ω n, ENNReal.ofReal |g ω| ≤
        ENNReal.ofReal (max B 0) * ENNReal.ofReal (A ^ d * v) := by
      refine (setLIntegral_mono' (measurableSet_closedBall.inter hΩ) (g := fun _ => ENNReal.ofReal (max B 0)) fun ω hω =>
        ENNReal.ofReal_le_ofReal ((hB ω hω.2 (by simpa using hω.1)).trans (le_max_left _ _))).trans ?_
      rw [setLIntegral_const]
      refine mul_le_mul_right ((measure_mono inter_subset_left).trans (le_of_eq ?_)) _
      rw [Measure.addHaar_closedBall volume 0 (by linarith : (0 : ℝ) ≤ A), finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne]
    rcases (closedBall (0 : EuclideanSpace ℝ (Fin d)) A ∩ 𝒟.Ω n).eq_empty_or_nonempty with h0 | ⟨ω, hω⟩
    · rw [h0]; simp
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω hω.2 (by simpa using hω.1))
    rw [max_eq_left hB0] at h1
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hC₀]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₀ * (B * (A ^ d * v)) = C₀ * v * A ^ d * B := by ring
      _ ≤ C₀ * max v 1 * A ^ d * B := by gcongr; exact le_max_left _ _
  · refine (key _ _ measurableSet_closedBall.compl).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact le_mul_of_one_le_right hC₀ (le_max_right _ _)

/-! ### The noise part -/

lemma rn_range {tr : Prop} (h3 : V3_57c 𝒟 tr 𝒰 μ m) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, c ≤ 1 + 𝒟.rn n u ∧ 1 + 𝒟.rn n u ≤ C := by
  cases hn : 𝒟.noise with
  | none =>
    refine ⟨1, 1, one_pos, Eventually.of_forall fun n u _ => ?_⟩
    have : 𝒟.rn n u = 0 := by unfold VerData_57c.rn; rw [hn]; rfl
    rw [this]; norm_num
  | some e => exact (h3.2 e hn).1

lemma rnd_jet {n : ℕ} {a : Fin q} (ha : 𝒟.noise ≠ some a) : 𝒟.rnd n a = 0 := by
  unfold VerData_57c.rnd; exact ite_eq_right ha

lemma rnd_small (hs : ∀ e, 𝒟.noise = some e → 0 < 𝒟.s) {tr : Prop} (h3 : V3_57c 𝒟 tr 𝒰 μ m)
    (hΔ : ∀ᶠ n in atTop, ∀ a, 0 < 𝒟.Δ n a) {ε : ℝ} (hε : 0 < ε) {e : Fin q} (he : 𝒟.noise = some e) :
    ∀ᶠ n in atTop, |𝒟.rnd n e| ≤ ε := by
  have h0 := hs e he
  filter_upwards [(h3.2 e he).2.2.eventually (gt_mem_nhds (by positivity : 0 < ε * 𝒟.s ^ 2)), hΔ] with n hn hp
  have h1 : 𝒟.rnd n e = 𝒟.Δ n e / 𝒟.s ^ 2 := by unfold VerData_57c.rnd; exact ite_eq_left he
  rw [h1, abs_of_pos (div_pos (hp e) (by positivity)), div_le_iff₀ (by positivity)]
  exact hn.le

/-! ### Bounded case -/

/-- **(F1), (F2), (F4) in the bounded case.** -/
theorem bdd_core (hS : Std_57c 𝒟 𝒰 H) (h2 : V2_57c 𝒟 𝒰 H m γ' κ Cb) (hb : V2bdd_57c 𝒟 𝒰 H κ) (h3 : V3_57c 𝒟 False 𝒰 μ m)
    (hμΩ : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ω ∈ 𝒟.Ω n) :
    F1_57c 𝒟 𝒰 H ∧ F2_57c 𝒟 𝒰 H ∧ F4_57c 𝒟 μ (envM_57c 𝒟 m κ (Cst Cb)) := by
  obtain ⟨hκ0, c, C, hc, hr⟩ := hb
  have hκ : ∀ n, 0 ≤ κ n := fun n => (hκ0 n).ge
  have hC1 : 1 ≤ Cst Cb := le_max_left _ _
  have hC0 : 0 < Cst Cb := by linarith
  have he : ∀ n (ω : EuclideanSpace ℝ (Fin d)), eW_57c κ n ω = 1 := fun n ω => by unfold eW_57c; rw [hκ0, Real.rpow_zero]
  have hM : ∀ n a ω, envM_57c 𝒟 m κ (Cst Cb) n a ω = Cst Cb * (𝒟.Δ n a * m n a ω) := fun n a ω => by
    unfold envM_57c; rw [he, mul_one]
  have hsup : ∀ a, 𝒟.noise ≠ some a → V3sup_57c 𝒟 m a := fun a ha => ((h3.1 a ha).2.2.2).resolve_right fun h => h.1
  have hsM : ∀ a, 𝒟.noise ≠ some a → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, envM_57c 𝒟 m κ (Cst Cb) n a ω ≤ ε := by
    intro a ha ε hε
    filter_upwards [hsup a ha (ε / Cst Cb) (by positivity)] with n hn ω hω
    rw [hM]
    calc _ ≤ Cst Cb * (ε / Cst Cb) := mul_le_mul_of_nonneg_left (hn ω hω) hC0.le
      _ = ε := by field_simp
  have hE := (bounds_57c hκ (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos h2).1
  refine ⟨?_, fun T ε hε => ?_, fun a ha => ⟨?_, ?_, ?_, fun A ε hε => ?_⟩, fun e he => ⟨(h3.2 e he).2.1, (h3.2 e he).2.2⟩⟩
  · obtain ⟨c', C', hc', hrn⟩ := rn_range h3
    refine ⟨min c c', |C| + |C'| + 1, lt_min hc hc', ?_⟩
    filter_upwards [hr, hrn, hS.good] with n h1 h4 hG u hu η hη
    have a1 := abs_nonneg C
    have a2 := abs_nonneg C'
    have h5 := h4 u hu
    refine ⟨spec_range_57c hG.F_nonneg hG.F_off (lt_min hc hc').le (by positivity) (fun ω hω => ?_) ?_,
      sigma_le_57c hG.F_nonneg hG.F_off (by positivity) (fun ω hω => ?_) ?_⟩
    · have := h1 u hu η hη ω hω
      exact ⟨(min_le_left _ _).trans this.1, by linarith [le_abs_self C, this.2]⟩
    · exact ⟨(min_le_right _ _).trans h5.1, by linarith [le_abs_self C', h5.2]⟩
    · have := h1 u hu η hη ω hω
      rw [abs_le]; constructor <;> linarith [le_abs_self C, this.1, this.2]
    · rw [abs_le]; constructor <;> linarith [le_abs_self C', h5.1, h5.2]
  · have h6 : ∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → ∀ ω ∈ 𝒟.Ω n, envM_57c 𝒟 m κ (Cst Cb) n a ω ≤ ε := by
      rw [eventually_all]; intro a
      by_cases ha : 𝒟.noise = some a
      · exact Eventually.of_forall fun n h => absurd ha h
      · filter_upwards [hsM a ha ε hε] with n hn _ using hn
    have h7 : ∀ᶠ n in atTop, ∀ a, 𝒟.noise = some a → |𝒟.rnd n a| ≤ ε := by
      rw [eventually_all]; intro a
      by_cases ha : 𝒟.noise = some a
      · filter_upwards [rnd_small hS.s_pos h3 hS.Δ_pos hε ha] with n hn _ using hn
      · exact Eventually.of_forall fun n h => absurd h ha
    filter_upwards [h6, h7, hE, hS.good] with n h6 h7 h8 hG u hu _ η hη a
    by_cases ha : 𝒟.noise = some a
    · refine sigma_le_57c hG.F_nonneg hG.F_off hε.le (fun ω hω => ?_) (h7 a ha)
      rw [((h8 ω hω).2 u hu η hη).2.2 a ha, abs_zero]; exact hε.le
    · refine sigma_le_57c hG.F_nonneg hG.F_off hε.le (fun ω hω => ?_) (by rw [rnd_jet ha, abs_zero]; exact hε.le)
      exact (((h8 ω hω).2 u hu η hη).1 a ha).trans (h6 a ha ω hω)
  · filter_upwards [hS.Δ_pos] with n hn ω
    rw [hM]; exact mul_nonneg hC0.le (mul_nonneg (hn a).le ((h3.1 a ha).2.1 n ω))
  · obtain ⟨C2, hC2⟩ := (h3.1 a ha).2.2.1
    refine ⟨Cst Cb ^ 2 * C2, hC2.mono fun n hn => ?_⟩
    simp only [hM, mul_pow (Cst Cb)]
    rw [show (fun ω => ENNReal.ofReal (Cst Cb ^ 2 * (𝒟.Δ n a * m n a ω) ^ 2)) = fun ω =>
      ENNReal.ofReal (Cst Cb ^ 2) * ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) from
      funext fun ω => ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right hn _
  · -- `∫M⁴ ≤ (sup M)²C_*²∫(Δm)²`
    obtain ⟨C2, hC2⟩ := (h3.1 a ha).2.2.1
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεt
    · exact Eventually.of_forall fun n => le_top
    set e := ε.toReal
    have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεt
    set K := Cst Cb ^ 2 * |C2| + 1
    have hK : 0 < K := by positivity
    filter_upwards [hsM a ha (√(e / K)) (by positivity), hC2, hS.Δ_pos, hμΩ] with n h4 h5 h6 h7
    calc ∫⁻ ω, ENNReal.ofReal (envM_57c 𝒟 m κ (Cst Cb) n a ω ^ 4) ∂(μ n)
        ≤ ∫⁻ ω, ENNReal.ofReal (e / K * Cst Cb ^ 2) * ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) := by
          refine lintegral_mono_ae (h7.mono fun ω hω => ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hx : 0 ≤ envM_57c 𝒟 m κ (Cst Cb) n a ω := by
            rw [hM]; exact mul_nonneg hC0.le (mul_nonneg (h6 a).le ((h3.1 a ha).2.1 n ω))
          have h8 := pow_le_pow_left₀ hx (h4 ω hω) 2
          rw [Real.sq_sqrt (by positivity)] at h8
          calc _ = envM_57c 𝒟 m κ (Cst Cb) n a ω ^ 2 * envM_57c 𝒟 m κ (Cst Cb) n a ω ^ 2 := by ring
            _ ≤ e / K * envM_57c 𝒟 m κ (Cst Cb) n a ω ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
            _ = _ := by rw [hM]; ring
      _ = ENNReal.ofReal (e / K * Cst Cb ^ 2) * ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (e / K * Cst Cb ^ 2) * ENNReal.ofReal |C2| :=
          mul_le_mul_right (h5.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _
      _ ≤ ε := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hεt]
          refine ENNReal.ofReal_le_ofReal ?_
          calc e / K * Cst Cb ^ 2 * |C2| = e * ((Cst Cb ^ 2 * |C2|) / K) := by ring
            _ ≤ e * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK).2 (by simp only [K]; linarith)) he0.le
            _ = e := mul_one _
  · exact (hsM a ha ε hε).mono fun n hn ω hω _ => hn ω hω

end MLEJets.Verify57c
