import MLEJets.Bridge.VerTrunc_57c

/-!
# `thm:lk-verify`: the measure, the base points `(ϑ₀,η)` and (B)
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- The spectral measure of the design at stage `n`. -/
def VerData_57c.muT (𝒟 : VerData_57c q N d) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) := muT_55e (𝒟.F n) 𝒟.s (𝒟.t n)

/-- **The representation at the base point `(ϑ₀,η)`**: base density `f_{ϑ₀,η} = F(1+r_{ϑ₀,η})`, symbol
`f_{ϑ,η'}/f_{ϑ₀,η} - 1 = (1+r_{ϑ,η'})/(1+r_{ϑ₀,η}) - 1`; the same design, noise, `ϑ₀`, `Δ`. -/
def VerData_57c.atBase (𝒟 : VerData_57c q N d) (η : N) : VerData_57c q N d where
  sz := 𝒟.sz
  t := 𝒟.t
  Ω := 𝒟.Ω
  F := fun n ω => 𝒟.F n ω * (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)
  s := 𝒟.s
  noise := 𝒟.noise
  ϑ0 := 𝒟.ϑ0
  Δ := 𝒟.Δ
  r := fun n p ω => (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹ * (1 + 𝒟.r n p ω) - 1
  D1 := fun n p ω => (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹ • 𝒟.D1 n p ω
  D2 := fun n p ω => (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹ • 𝒟.D2 n p ω

/-- **(B) at `η`**: at the base point `(ϑ₀,η)`, with a measure `μ` and envelopes `M`, (F2)-(F4) without the eigenvalue
condition and (E) hold with `H = {η}` and `𝒰ₙ = {|u| ≤ T}`, for every `T`; the same `Δ`. -/
def BaseB_57c (𝒟 : VerData_57c q N d) (η : N) (M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  F2_57c (𝒟.atBase η) (fun _ => univ) {η} ∧
  (∃ μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)), F3_57c (𝒟.atBase η) μ ∧ F4_57c (𝒟.atBase η) μ M) ∧
  ∀ T : ℝ, E_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} M

variable {𝒟 : VerData_57c q N d} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
  {κ : ℕ → ℝ} {γ' Cb : ℝ} {μ ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}

lemma F3_muT (hS : Std_57c 𝒟 𝒰 H) : F3_57c 𝒟 𝒟.muT :=
  hS.good.mono fun n hG => F3at_muT hG.F_meas hG.F_int hG.F_nonneg

/-- The spectral measure is at most any measure satisfying (F3). -/
lemma muT_le (hS : Std_57c 𝒟 𝒰 H) (h : F3_57c 𝒟 μ) : ∀ᶠ n in atTop, 𝒟.muT n ≤ μ n := by
  filter_upwards [hS.good, h] with n hG h2
  exact muT_le_of_F3 hG.F_meas hG.F_int hG.F_nonneg hG.indep h2

/-- (V3) passes to a measure `ν ≤ Kμ`. -/
lemma V3_mono {tr : Prop} {K : ℝ} (hK : 0 ≤ K) (hν : ∀ᶠ n in atTop, ν n ≤ ENNReal.ofReal K • μ n) (h3 : V3_57c 𝒟 tr 𝒰 μ m) :
    V3_57c 𝒟 tr 𝒰 ν m := by
  have hi : ∀ᶠ n in atTop, ∀ g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, ∫⁻ ω, g ω ∂(ν n) ≤ ENNReal.ofReal K * ∫⁻ ω, g ω ∂(μ n) := by
    filter_upwards [hν] with n hn g
    refine (lintegral_mono' hn le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  refine ⟨fun a ha => ?_, h3.2⟩
  obtain ⟨h1, h2, ⟨C, hC⟩, h4⟩ := h3.1 a ha
  refine ⟨h1, h2, ⟨K * C, ?_⟩, h4.imp_right fun h => ⟨h.1, ?_, h.2.2⟩⟩
  · filter_upwards [hi, hC] with n h5 h6
    rw [ENNReal.ofReal_mul hK]
    exact (h5 _).trans (mul_le_mul_right h6 _)
  · have h7 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) h.2.1 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h7
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h7 (Eventually.of_forall fun _ => bot_le)
      (hi.mono fun n hn => hn _)

lemma ae_Ω (hΩ : ∀ᶠ n in atTop, MeasurableSet (𝒟.Ω n))
    (h : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n in atTop, μ n ≤ ENNReal.ofReal C₀ • (volume.restrict (𝒟.Ω n))) :
    ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ω ∈ 𝒟.Ω n := by
  obtain ⟨C₀, -, h⟩ := h
  filter_upwards [h, hΩ] with n hn hΩ
  have h1 : μ n (𝒟.Ω n)ᶜ = 0 := by
    refine le_antisymm ((hn _).trans ?_) bot_le
    rw [Measure.smul_apply, Measure.restrict_apply hΩ.compl, compl_inter_self, measure_empty, smul_zero]
  exact h1

lemma ae_Ω_muT (hS : Std_57c 𝒟 𝒰 H) : ∀ᶠ n in atTop, ∀ᵐ ω ∂(𝒟.muT n), ω ∈ 𝒟.Ω n := by
  refine hS.good.mono fun n hG => ?_
  have h1 : 𝒟.muT n (𝒟.Ω n)ᶜ = 0 := by
    unfold VerData_57c.muT
    rw [muT_eq_57c hG.F_meas, withDensity_apply _ hG.Ω_meas.compl]
    refine (setLIntegral_congr_fun hG.Ω_meas.compl fun ω hω => ?_).trans (lintegral_zero)
    show ENNReal.ofReal (𝒟.F n ω) * _ = 0
    rw [hG.F_off ω hω, ENNReal.ofReal_zero, zero_mul]
  exact h1

/-! ### Gluing the balls -/

lemma F2_univ {η : N} (h : ∀ T : ℝ, F2_57c 𝒟 (fun _ => closedBall 0 T) {η}) : F2_57c 𝒟 (fun _ => univ) {η} := by
  intro T ε hε
  filter_upwards [h T T ε hε] with n hn u _ hu e he a
  exact hn u (by simpa using hu) hu e he a

/-! ### The base point `(ϑ₀,η)` in the bounded case -/

lemma pt_zero (n : ℕ) (η : N) : 𝒟.pt n (0, η) = (𝒟.ϑ0 n, η) := by
  refine Prod.ext ?_ rfl
  funext a; simp [VerData_57c.pt]

lemma C2Jet_57c.mono {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → ℝ} {D1 : P → P →L[ℝ] ℝ}
    {D2 : P → P →L[ℝ] P →L[ℝ] ℝ} {S S' : Set P} (h : C2Jet_57c f D1 D2 S) (hS : S' ⊆ S) : C2Jet_57c f D1 D2 S' :=
  ⟨fun p hp => (h.d1 p (hS hp)).mono hS, fun p hp => (h.d2 p (hS hp)).mono hS, h.cont.mono hS, fun p hp => h.symm p (hS hp)⟩

lemma C2Jet_57c.affine {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → ℝ} {D1 : P → P →L[ℝ] ℝ}
    {D2 : P → P →L[ℝ] P →L[ℝ] ℝ} {S : Set P} (h : C2Jet_57c f D1 D2 S) (k : ℝ) :
    C2Jet_57c (fun p => k * (1 + f p) - 1) (fun p => k • D1 p) (fun p => k • D2 p) S :=
  ⟨fun p hp => (((h.d1 p hp).const_add 1).const_mul k).sub_const 1, fun p hp => (h.d2 p hp).const_smul k,
    h.cont.const_smul k, fun p hp x y => by
      show k * D2 p x y = k * D2 p y x
      rw [h.symm p hp]⟩

/-- **(B) in the bounded case**: the hypotheses at the truth, on `𝒰ₙ × H`, give (B) at every `η ∈ H`. -/
theorem base_bdd (hP : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hS : Std_57c 𝒟 𝒰 H) (hF3 : F3_57c 𝒟 μ)
    (h2 : V2_57c 𝒟 𝒰 H m γ' κ Cb) (hb : V2bdd_57c 𝒟 𝒰 H κ) (h3 : V3_57c 𝒟 False 𝒰 μ m) {η : N} (hη : η ∈ H) :
    ∃ Cs : ℝ, 0 < Cs ∧ BaseB_57c 𝒟 η (envM_57c 𝒟 m κ Cs) := by
  obtain ⟨hκ0, c, C, hc, hr⟩ := id hb
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n := (hP 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  -- the ratio at `(0,η)`
  have hk : ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, c ≤ 1 + 𝒟.r n (𝒟.ϑ0 n, η) ω ∧ 1 + 𝒟.r n (𝒟.ϑ0 n, η) ω ≤ C := by
    filter_upwards [h0, hr] with n h1 h4 ω hω
    have := h4 0 h1 η hη ω hω
    unfold VerData_57c.ru at this
    rwa [pt_zero] at this
  set Cs := Cst (|Cb| / c)
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos (le_max_left _ _)
  set a := min c 1
  have ha : 0 < a := lt_min hc one_pos
  have hFb : ∀ᶠ n in atTop, ∀ ω, a * 𝒟.F n ω ≤ (𝒟.atBase η).F n ω ∧ (𝒟.atBase η).F n ω ≤ |C| * 𝒟.F n ω := by
    filter_upwards [hk, hS.good] with n h1 hG ω
    show _ ≤ 𝒟.F n ω * _ ∧ 𝒟.F n ω * _ ≤ _
    by_cases hω : ω ∈ 𝒟.Ω n
    · have h4 := h1 ω hω
      constructor
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h4.1) (hG.F_nonneg ω)
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h4.2.trans (le_abs_self _)) (hG.F_nonneg ω)
    · rw [hG.F_off ω hω]; simp
  have hr0m : ∀ᶠ n in atTop, Measurable (𝒟.r n (𝒟.ϑ0 n, η)) := by
    filter_upwards [h0, hS.r_meas] with n h1 h4
    have := h4 0 h1 η hη
    unfold VerData_57c.ru at this
    rwa [pt_zero] at this
  have hgood : ∀ᶠ n in atTop, StdAt_57c (𝒟.atBase η) n := by
    filter_upwards [hS.good, hFb, hr0m] with n hG h1 h4
    have hm' : Measurable ((𝒟.atBase η).F n) := hG.F_meas.mul (h4.const_add 1)
    have hF0 : ∀ ω, 0 ≤ (𝒟.atBase η).F n ω := fun ω => (mul_nonneg ha.le (hG.F_nonneg ω)).trans (h1 ω).1
    refine ⟨hG.Ω_meas, hm', hF0, ?_, fun ω hω => ?_, fun x hx => hG.indep x ?_⟩
    · refine (hG.F_int.const_mul |C|).mono' hm'.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]; exact (h1 ω).2
    · show 𝒟.F n ω * _ = 0
      rw [hG.F_off ω hω, zero_mul]
    · have h5 : ENNReal.ofReal a * vNormSq_55e (𝒟.F n) 𝒟.s (𝒟.t n) x ≤ vNormSq_55e ((𝒟.atBase η).F n) 𝒟.s (𝒟.t n) x := by
        unfold vNormSq_55e
        rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul ha.le]
        refine add_le_add (lintegral_mono fun ω => ?_)
          (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (min_le_right _ _)))
        rw [← ENNReal.ofReal_mul ha.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc a * (‖trig (𝒟.t n) x ω‖ ^ 2 * 𝒟.F n ω) = ‖trig (𝒟.t n) x ω‖ ^ 2 * (a * 𝒟.F n ω) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (h1 ω).1 (sq_nonneg _)
      have hx' : vNormSq_55e ((𝒟.atBase η).F n) 𝒟.s (𝒟.t n) x = 0 := hx
      rw [hx', nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h5
      exact h5.resolve_left (not_le.2 ha)
  -- the ratio of symbols
  have hru : ∀ n u e ω, 1 + (𝒟.atBase η).ru n (u, e) ω = (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹ * (1 + 𝒟.ru n (u, e) ω) := fun n u e ω => by
    show 1 + ((1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹ * (1 + 𝒟.r n (𝒟.pt n (u, e)) ω) - 1) = _
    unfold VerData_57c.ru; ring
  have hStd : ∀ T : ℝ, Std_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} := by
    intro T
    refine ⟨hS.sz_top, hgood, hS.s_nonneg, hS.s_pos, hS.Δ_pos, ?_, ?_⟩
    · filter_upwards [hP T, hS.r_meas, hr0m] with n h1 h4 h5 u hu e he
      rw [mem_singleton_iff.1 he]
      have h6 := h4 u (h1 hu) η hη
      have : (𝒟.atBase η).ru n (u, η) = fun ω => (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹ * (1 + 𝒟.ru n (u, η) ω) - 1 := by
        funext ω; have := hru n u η ω; linarith
      rw [this]; fun_prop
    · filter_upwards [hP T, hS.r_pos, hk] with n h1 h4 h5 u hu e he ω hω
      rw [mem_singleton_iff.1 he, hru]
      exact mul_nonneg (inv_nonneg.2 (hc.le.trans (h5 ω hω).1)) (h4 u (h1 hu) η hη ω hω)
  have h2' : ∀ T : ℝ, V2_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m γ' κ (|Cb| / c) := by
    intro T
    filter_upwards [h2, hP T, hk] with n h1 h4 h5 ω hω
    obtain ⟨hJ, hB⟩ := h1 ω hω
    set k := (1 + 𝒟.r n (𝒟.ϑ0 n, η) ω)⁻¹
    have hk0 : 0 ≤ k := inv_nonneg.2 (hc.le.trans (h5 ω hω).1)
    have hkc : k ≤ c⁻¹ := inv_anti₀ hc (h5 ω hω).1
    have hsub : (𝒟.atBase η).pt n '' (closedBall 0 T ×ˢ {η}) ⊆ 𝒟.pt n '' (𝒰 n ×ˢ H) := by
      rintro _ ⟨⟨u, e⟩, ⟨hu, he⟩, rfl⟩
      have he : e = η := he
      exact ⟨(u, e), ⟨h4 hu, by rw [he]; exact hη⟩, rfl⟩
    refine ⟨(hJ.affine k).mono hsub, fun u hu e he => ?_⟩
    rw [mem_singleton_iff.1 he]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB u (h4 hu) η hη
    -- `k·(Cb X) ≤ (|Cb|/c)·X`, `X ≥ 0`
    have key : ∀ x X : ℝ, 0 ≤ X → |x| ≤ Cb * X → |k * x| ≤ |Cb| / c * X := fun x X hX hx => by
      rw [abs_mul, abs_of_nonneg hk0]
      calc k * |x| ≤ c⁻¹ * (|Cb| * X) :=
            mul_le_mul hkc (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hw : 0 ≤ wW_57c γ' ω := by unfold wW_57c; positivity
    have he0 : 0 ≤ eW_57c κ n ω := by unfold eW_57c; positivity
    refine ⟨fun e he => ?_, fun a ha => ?_, fun a b ha hb => ?_, fun x => ?_, fun x y => ?_, fun a ha x => ?_⟩
    · exact (congrArg (k * ·) (b0 e he)).trans (mul_zero k)
    · have hm0 := (h3.1 a ha).2.1 n ω
      refine (key _ (m n a ω * eW_57c κ n ω) (by positivity) ((b1 a ha).trans (le_of_eq (by ring)))).trans (le_of_eq (by ring))
    · have hm0 := (h3.1 a ha).2.1 n ω
      have hm1 := (h3.1 b hb).2.1 n ω
      refine (key _ (m n a ω * m n b ω * eW_57c κ n ω) (by positivity) ((b2 a b ha hb).trans (le_of_eq (by ring)))).trans
        (le_of_eq (by ring))
    · refine (key _ (wW_57c γ' ω * eW_57c κ n ω * ‖x‖) (by positivity) ((b3 x).trans (le_of_eq (by ring)))).trans
        (le_of_eq (by ring))
    · refine (key _ (wW_57c γ' ω * eW_57c κ n ω * ‖x‖ * ‖y‖) (by positivity) ((b4 x y).trans (le_of_eq (by ring)))).trans
        (le_of_eq (by ring))
    · have hm0 := (h3.1 a ha).2.1 n ω
      refine (key _ (m n a ω * wW_57c γ' ω * eW_57c κ n ω * ‖x‖) (by positivity) ((b5 a ha x).trans (le_of_eq (by ring)))).trans
        (le_of_eq (by ring))
  have hb' : ∀ T : ℝ, V2bdd_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} κ := by
    intro T
    refine ⟨hκ0, (|C| + 1)⁻¹ * c, c⁻¹ * |C|, by positivity, ?_⟩
    filter_upwards [hr, hP T, hk] with n h1 h4 h5 u hu e he ω hω
    rw [mem_singleton_iff.1 he, hru]
    have h6 := h1 u (h4 hu) η hη ω hω
    have h7 := h5 ω hω
    have h8 : 0 < 1 + 𝒟.r n (𝒟.ϑ0 n, η) ω := hc.trans_le h7.1
    constructor
    · exact mul_le_mul (inv_anti₀ h8 (by linarith [le_abs_self C, h7.2])) h6.1 hc.le (inv_nonneg.2 h8.le)
    · exact mul_le_mul (inv_anti₀ hc h7.1) (h6.2.trans (le_abs_self _)) (hc.le.trans h6.1) (by positivity)
  have hν : ∀ᶠ n in atTop, (𝒟.atBase η).muT n ≤ ENNReal.ofReal (|C| / a) • μ n := by
    filter_upwards [hS.good, hgood, hFb, muT_le hS hF3] with n hG hG' h1 h4
    refine (base_mono_57c (s := 𝒟.s) (t := 𝒟.t n) hG.F_meas hG'.F_meas hG.F_nonneg ha (min_le_right _ _) (abs_nonneg C)
      (fun ω => (h1 ω).1) fun ω => (h1 ω).2).trans ?_
    exact Measure.le_iff.2 fun S hS => by
      rw [Measure.smul_apply, Measure.smul_apply]; exact mul_le_mul_right (h4 S) _
  have h3' : ∀ T : ℝ, V3_57c (𝒟.atBase η) False (fun _ => closedBall 0 T) (𝒟.atBase η).muT m := by
    intro T
    have h := V3_mono (by positivity) hν h3
    refine ⟨h.1, fun e he => ⟨?_, (h.2 e he).2⟩⟩
    obtain ⟨c', C', hc', h4⟩ := (h.2 e he).1
    exact ⟨c', C', hc', by filter_upwards [h4, hP T] with n h5 h6 u hu using h5 u (h6 hu)⟩
  have core := fun T : ℝ => bdd_core (hStd T) (h2' T) (hb' T) (h3' T) (ae_Ω_muT (hStd T))
  refine ⟨Cs, hCs, F2_univ fun T => (core T).2.1, ⟨_, F3_muT (hStd 0), (core 0).2.2⟩, fun T => ?_⟩
  exact (bounds_57c (𝒟 := 𝒟.atBase η) (fun n => (hκ0 n).ge) (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos (h2' T)).1

/-- **(B) from the hypotheses at the base point `(ϑ₀,η)`**, in either case: (V1)-(V3) without the eigenvalue bound at
`(ϑ₀,η)`, for `H = {η}` and every ball `𝒰ₙ = {|u| ≤ T}`, the constant `Cb` of the envelope bounds not depending on `T`. -/
theorem base_general {η : N}
    (h : ∀ T : ℝ, Std_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} ∧ V1_57c (𝒟.atBase η) μ ∧
      V2_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m γ' κ Cb ∧
      ((V2bdd_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} κ ∧ V3_57c (𝒟.atBase η) False (fun _ => closedBall 0 T) μ m) ∨
        (V2trunc_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m κ ∧
          V3_57c (𝒟.atBase η) True (fun _ => closedBall 0 T) μ m))) :
    BaseB_57c 𝒟 η (envM_57c 𝒟 m κ (Cst Cb)) := by
  have core : ∀ T : ℝ, F2_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} ∧
      F4_57c (𝒟.atBase η) (𝒟.atBase η).muT (envM_57c 𝒟 m κ (Cst Cb)) ∧
      E_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} (envM_57c 𝒟 m κ (Cst Cb)) := by
    intro T
    obtain ⟨hS, h1, h2, hc⟩ := h T
    have hle : ∀ᶠ n in atTop, (𝒟.atBase η).muT n ≤ ENNReal.ofReal 1 • μ n := by
      filter_upwards [muT_le hS h1.1] with n hn; rwa [ENNReal.ofReal_one, one_smul]
    rcases hc with ⟨hb, h3⟩ | ⟨ht, h3⟩
    · have := bdd_core hS h2 hb (V3_mono zero_le_one hle h3) (ae_Ω_muT hS)
      exact ⟨this.2.1, this.2.2, (bounds_57c (𝒟 := 𝒟.atBase η) (fun n => (hb.1 n).ge) (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos h2).1⟩
    · have := trunc_core hS h2 ht (V3_mono zero_le_one hle h3) (ae_Ω_muT hS)
        ⟨1, Eventually.of_forall fun n => by rw [ENNReal.ofReal_one, one_smul]; exact le_rfl⟩
      exact ⟨this.2.1, this.2.2, (bounds_57c (𝒟 := 𝒟.atBase η) ht.1 (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos h2).1⟩
  exact ⟨F2_univ fun T => (core T).1, ⟨_, F3_muT (h 0).1, (core 0).2.1⟩, fun T => (core T).2.2⟩

end MLEJets.Verify57c
