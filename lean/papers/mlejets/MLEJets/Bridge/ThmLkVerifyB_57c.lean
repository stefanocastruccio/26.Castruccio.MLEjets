import MLEJets.Bridge.ThmLkVerify_57c

/-!
# `thm:lk-verify`, clause (B) with the same constants for every nuisance value

"(B) holds at `η` if (V1)-(V3), except the eigenvalue bound, hold at the base point `(ϑ₀,η)` **with the same constants** and `Δ`."
`thm_lk_verify_BU_57c` replaces `thm_lk_verify_B_57c`: the constant `C_*` of the envelopes `M_a = C_*Δ_{aa}m_ae_n` and the bound of
(F4) are chosen before `η`.

* `BaseBC_57c 𝒟 η M C₄`: (B) at `η` ((F2)-(F4) without the eigenvalue condition, (E) on every ball), with the envelopes `M` and the bound
  `C₄` for `∫M_a²dμ` and `Δ_{εε}²n`.
* First part: for a set `Hs` of nuisance values at which (V1)-(V3) hold with common constants: `Cb` in (V2); in the truncated case `C`,
  `β₀` (`V2truncC_57c`); `C₂` in (V3) (`V3C_57c`). The measures `μ η` may depend on `η`. The constants `c`, `C`, `c_A`, `C_A` of the
  ratio bounds do not enter the constants of (B).
* Second part, bounded case: at every `η ∈ H`, from the hypotheses at the truth alone.

(F3) (`F3at_57c`) is asked for every measurable `g`; the paper's symbols are even. For a measure symmetric under `ω ↦ -ω`, as `μ_T`,
`μ_T^ε` and `Π(ω,ω)dω` are, the two are equivalent (replace `g²`, `|g|` by their even parts).

The thresholds "for large `n`" may depend on `η`; the constants do not. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **(B) at `η` with the envelopes `M` and the constant `C₄` of (F4).** -/
def BaseBC_57c (𝒟 : VerData_57c q N d) (η : N) (M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (C₄ : ℝ) : Prop :=
  F2_57c (𝒟.atBase η) (fun _ => univ) {η} ∧
  (∃ μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)), F3_57c (𝒟.atBase η) μ ∧ F4_57c (𝒟.atBase η) μ M ∧
    ∀ a, 𝒟.noise ≠ some a → ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (M n a ω ^ 2) ∂(μ n) ≤ ENNReal.ofReal C₄) ∧
  (∀ T : ℝ, E_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} M) ∧
  ∀ e, 𝒟.noise = some e → ∀ᶠ n in atTop, 𝒟.Δ n e ^ 2 * 𝒟.sz n ≤ C₄

/-- The constant of (V3): `Δ_{aa}²∫m_a²dμ ≤ C₂` for the jet coordinates, `Δ_{εε}²n ≤ C₂`. -/
def V3C_57c (𝒟 : VerData_57c q N d) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (C₂ : ℝ) : Prop :=
  (∀ a, 𝒟.noise ≠ some a → ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) ≤ ENNReal.ofReal C₂) ∧
  ∀ e, 𝒟.noise = some e → ∀ᶠ n in atTop, 𝒟.Δ n e ^ 2 * 𝒟.sz n ≤ C₂

/-- The truncated case of (V2) (`V2trunc_57c`) with the constants `C`, `β₀`. -/
def V2truncC_57c (𝒟 : VerData_57c q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℕ → ℝ) (C β₀ : ℝ) : Prop :=
  V2trunc_57c 𝒟 𝒰 H m κ ∧ (d : ℝ) < 2 * β₀ ∧ (∀ᶠ n in atTop, κ n * Real.log (𝒟.sz n) ≤ C) ∧
    (∀ᶠ n in atTop, ∀ ω, 𝒟.F n ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β₀))) ∧
    (∀ᶠ n in atTop, varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ C)) ∧
    (∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → ∀ ω ∈ 𝒟.Ω n,
      m n a ω ≤ C * Real.log (𝒟.sz n) + C * Real.log (1 + ‖ω‖)) ∧
    ∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → 𝒟.Δ n a ≤ (𝒟.sz n : ℝ) ^ C

variable {𝒟 : VerData_57c q N d} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
  {κ : ℕ → ℝ} {γ' Cb : ℝ} {μ ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}

/-- **(B) in the bounded case**, constants before `η`. -/
theorem base_bddU (hP : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hS : Std_57c 𝒟 𝒰 H) (hF3 : F3_57c 𝒟 μ)
    (h2 : V2_57c 𝒟 𝒰 H m γ' κ Cb) (hb : V2bdd_57c 𝒟 𝒰 H κ) (h3 : V3_57c 𝒟 False 𝒰 μ m) {C2 : ℝ} (hC2 : V3C_57c 𝒟 μ m C2) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ C₄ : ℝ, ∀ η ∈ H, BaseBC_57c 𝒟 η (envM_57c 𝒟 m κ Cs) C₄ := by
  obtain ⟨hκ0, c, C, hc, hr⟩ := id hb
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n := (hP 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hCs : 0 < Cst (|Cb| / c) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨Cst (|Cb| / c), hCs, max (Cst (|Cb| / c) ^ 2 * (|C| / min c 1 * |C2|)) C2, fun η hη => ?_⟩
  -- the ratio at `(0,η)`
  have hk : ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, c ≤ 1 + 𝒟.r n (𝒟.ϑ0 n, η) ω ∧ 1 + 𝒟.r n (𝒟.ϑ0 n, η) ω ≤ C := by
    filter_upwards [h0, hr] with n h1 h4 ω hω
    have := h4 0 h1 η hη ω hω
    unfold VerData_57c.ru at this
    rwa [pt_zero] at this
  set Cs := Cst (|Cb| / c)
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
  refine ⟨F2_univ fun T => (core T).2.1, ⟨_, F3_muT (hStd 0), (core 0).2.2, fun a' ha' => ?_⟩, fun T => ?_, fun e he =>
    (hC2.2 e he).mono fun n hn => hn.trans (le_max_right _ _)⟩
  · filter_upwards [hν, hC2.1 a' ha'] with n h4 h5
    have hM : ∀ ω, ENNReal.ofReal (envM_57c 𝒟 m κ Cs n a' ω ^ 2) =
        ENNReal.ofReal (Cs ^ 2) * ENNReal.ofReal ((𝒟.Δ n a' * m n a' ω) ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      unfold envM_57c eW_57c; rw [hκ0, Real.rpow_zero]; ring
    simp only [hM]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (Cs ^ 2) * (ENNReal.ofReal (|C| / a) * ENNReal.ofReal |C2|) := by
          refine mul_le_mul_right ((lintegral_mono' h4 le_rfl).trans ?_) _
          rw [lintegral_smul_measure, smul_eq_mul]
          exact mul_le_mul_right (h5.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · exact (bounds_57c (𝒟 := 𝒟.atBase η) (fun n => (hκ0 n).ge) (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos (h2' T)).1

/-- (V3) contains a bound `C₂` for all coordinates. -/
lemma V3.exists_const {tr : Prop} (h : V3_57c 𝒟 tr 𝒰 μ m) : ∃ C₂ : ℝ, V3C_57c 𝒟 μ m C₂ := by
  classical
  have h1 : ∀ a, ∃ C : ℝ, 𝒟.noise ≠ some a →
      ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) ≤ ENNReal.ofReal C := fun a => by
    by_cases ha : 𝒟.noise = some a
    · exact ⟨0, fun h => absurd ha h⟩
    · obtain ⟨C, hC⟩ := (h.1 a ha).2.2.1; exact ⟨C, fun _ => hC⟩
  have h2 : ∀ a, ∃ C : ℝ, 𝒟.noise = some a → ∀ᶠ n in atTop, 𝒟.Δ n a ^ 2 * 𝒟.sz n ≤ C := fun a => by
    by_cases ha : 𝒟.noise = some a
    · obtain ⟨C, hC⟩ := (h.2 a ha).2.1; exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose c1 h1 using h1
  choose c2 h2 using h2
  have hle : ∀ a, |c1 a| + |c2 a| ≤ ∑ b, (|c1 b| + |c2 b|) := fun a =>
    Finset.single_le_sum (f := fun b => |c1 b| + |c2 b|) (fun b _ => by positivity) (Finset.mem_univ a)
  refine ⟨∑ b, (|c1 b| + |c2 b|), fun a ha => (h1 a ha).mono fun n hn => hn.trans (ENNReal.ofReal_le_ofReal ?_),
    fun e he => (h2 e he).mono fun n hn => hn.trans ?_⟩
  · linarith [hle a, le_abs_self (c1 a), abs_nonneg (c2 a)]
  · linarith [hle e, le_abs_self (c2 e), abs_nonneg (c1 e)]

/-- `∫M_a²dμ_T ≤ C₄` in the truncated case, `C₄` depending only on `C`, `β₀`, `C₂`, `C_*` (and `d`). -/
theorem trunc_boundU (C β₀ C2 Cs : ℝ) (hCs : 0 ≤ Cs) : ∃ C₄ : ℝ, ∀ (𝒟 : VerData_57c q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℕ → ℝ) (tr : Prop), Std_57c 𝒟 𝒰 H → V2truncC_57c 𝒟 𝒰 H m κ C β₀ →
      V3_57c 𝒟 tr 𝒰 𝒟.muT m → V3C_57c 𝒟 𝒟.muT m C2 →
      ∀ a, 𝒟.noise ≠ some a → ∀ᶠ n in atTop,
        ∫⁻ ω, ENNReal.ofReal (envM_57c 𝒟 m κ Cs n a ω ^ 2) ∂(𝒟.muT n) ≤ ENNReal.ofReal C₄ := by
  by_cases hβ : (d : ℝ) < 2 * β₀
  swap
  · exact ⟨0, fun 𝒟 𝒰 H m κ tr _ ht => absurd ht.2.1 hβ⟩
  set kb := (2 * β₀ - d) / 4 with hkb
  have hkb0 : 0 < kb := by simp only [kb]; linarith
  have hδ : 0 < (2 * β₀ - d) / 2 := by linarith
  set K4 := 2 * (|C| + 2) with hK4
  obtain ⟨C₂, hT⟩ := truncation_55e (d := d) (β₀ := β₀) hδ C C 1 K4
  have hT := hT kb (by simp only [kb]; linarith)
  set Eb := Real.exp (1 + |C₂| * |C|)
  have hEb : 0 < Eb := Real.exp_pos _
  refine ⟨(Cs * Eb) ^ 2 * |C2| + 1, fun 𝒟 𝒰 H m κ tr hS ht h3 hC2 a ha => ?_⟩
  obtain ⟨⟨hκ0, hκt, -⟩, -, hκl, hF, hvk, hmg, hΔC⟩ := ht
  have hszt : Tendsto (fun n => (𝒟.sz n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.sz_top
  have hκ1 : ∀ᶠ n in atTop, κ n ≤ min 1 (kb / 4) := hκt.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hκ1, hF, hvk, hmg, hΔC, hS.Δ_pos, hS.sz_top.eventually_ge_atTop 2,
    hszt.eventually_ge_atTop (Cs * |C| * (1 + 1 / (kb / 4))), hS.good, hκl, hC2.1 a ha, ae_Ω_muT hS]
    with n k1 k2 k3 k4 k5 k6 k7 k8 hG k9 k10 k11
  have hX2 : (2 : ℝ) ≤ 𝒟.sz n := by exact_mod_cast k7
  have hX : (1 : ℝ) ≤ 𝒟.sz n := by linarith
  have hm0 := (h3.1 a ha).2.1 n
  have hmeas : Measurable (envI 𝒟 m κ Cs n a) := by
    refine Measurable.indicator ?_ hG.Ω_meas
    have := (h3.1 a ha).1 n
    unfold envM_57c eW_57c; fun_prop
  have hW := one_le_W (d := d)
  have hg0 : ∀ ω, 0 ≤ envI 𝒟 m κ Cs n a ω := fun ω => indicator_nonneg (fun ω _ => by
    have := (k6 a).le; have := hm0 ω; unfold envM_57c eW_57c; positivity) ω
  have hg1 : ∀ ω, envI 𝒟 m κ Cs n a ω ≤ (𝒟.sz n : ℝ) ^ (|C| + 2) * (1 + ‖ω‖) ^ (kb / 2) := by
    intro ω
    by_cases hω : ω ∈ 𝒟.Ω n
    · unfold envI; rw [indicator_of_mem hω]
      exact env_growth hX hCs hkb0 (hW ω) (k6 a).le (k5 a ha) (hm0 ω) (k4 a ha ω hω) (k1.trans (min_le_right _ _)) k8
    · unfold envI; rw [indicator_of_notMem hω]; positivity
  have hy1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ (𝒟.sz n : ℝ) ^ (|C| + 2) * (1 + ‖ω‖) ^ (kb / 2) := fun ω =>
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hX (by positivity)) (Real.one_le_rpow (hW ω) (by positivity))
  have hy2 : ∀ ω : EuclideanSpace ℝ (Fin d), ((𝒟.sz n : ℝ) ^ (|C| + 2) * (1 + ‖ω‖) ^ (kb / 2)) ^ 2 =
      (𝒟.sz n : ℝ) ^ K4 * (1 + ‖ω‖) ^ kb := fun ω => by
    have := hW ω
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (kb / 2)), ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith)]
    congr 2 <;> push_cast <;> ring
  have A := (hT (𝒟.sz n) k7 (𝒟.t n) 𝒟.s (𝒟.F n) _ hG.F_meas hmeas hG.F_nonneg k2 k3 (fun ω => by
    rw [abs_of_nonneg (hg0 ω), ← hy2]
    exact (hg1 ω).trans (by nlinarith [hy1 ω]))).2
  set S : Set (EuclideanSpace ℝ (Fin d)) := {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  rw [← lintegral_add_compl _ hSm, add_comm, ENNReal.ofReal_add (by positivity) zero_le_one]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∫⁻ ω in Sᶜ, ENNReal.ofReal ((Cs * Eb) ^ 2) * ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(𝒟.muT n) := by
          refine setLIntegral_mono' hSm.compl fun ω hω => ?_
          have hx : 0 ≤ 𝒟.Δ n a * m n a ω := mul_nonneg (k6 a).le (hm0 ω)
          have he := zero_le_one.trans (one_le_eW (d := d) hκ0 n ω)
          have hb := eW_band (κ := κ) (n := n) hX (hκ0 n) (k1.trans (min_le_left _ _)) k9 (not_lt.1 hω)
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hCs (mul_nonneg hx he)) ?_ 2)
          calc _ ≤ Cs * (𝒟.Δ n a * m n a ω * Eb) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hx) hCs
            _ = _ := by ring
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((Cs * Eb) ^ 2) * ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(𝒟.muT n) :=
          setLIntegral_le_lintegral _ _
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (k10.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _
  · calc _ = ∫⁻ ω in S, ENNReal.ofReal (envI 𝒟 m κ Cs n a ω ^ 2) ∂(𝒟.muT n) := by
          refine lintegral_congr_ae (ae_restrict_of_ae (k11.mono fun ω hω => ?_))
          show _ = ENNReal.ofReal (envI 𝒟 m κ Cs n a ω ^ 2)
          unfold envI; rw [indicator_of_mem hω]
      _ ≤ _ := A.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)))

/-- **Theorem `thm:lk-verify`, (B), with the same constants.** See the module docstring. -/
theorem thm_lk_verify_BU_57c (𝒟 : VerData_57c q N d) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : ℝ) (κ : ℕ → ℝ)
    (Cb : ℝ) :
    -- (V1)-(V3), without the eigenvalue bound, at the base points `(ϑ₀,η)`, `η ∈ Hs`, with common constants
    (∀ C β₀ C₂ : ℝ, ∃ C₄ : ℝ, ∀ (Hs : Set N) (μ : N → ℕ → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ η ∈ Hs, V3C_57c (𝒟.atBase η) (μ η) m C₂ ∧
        ∀ T : ℝ, Std_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} ∧ V1_57c (𝒟.atBase η) (μ η) ∧
          V2_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m γ' κ Cb ∧
          ((V2bdd_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} κ ∧
              V3_57c (𝒟.atBase η) False (fun _ => closedBall 0 T) (μ η) m) ∨
            (V2truncC_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m κ C β₀ ∧
              V3_57c (𝒟.atBase η) True (fun _ => closedBall 0 T) (μ η) m))) →
      ∀ η ∈ Hs, BaseBC_57c 𝒟 η (envM_57c 𝒟 m κ (Cst Cb)) C₄) ∧
    -- bounded case, from the hypotheses at the truth
    ∀ (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) →
      Std_57c 𝒟 𝒰 H → V1_57c 𝒟 μ → V2_57c 𝒟 𝒰 H m γ' κ Cb → V2bdd_57c 𝒟 𝒰 H κ → V3_57c 𝒟 False 𝒰 μ m →
      ∃ Cs : ℝ, 0 < Cs ∧ ∃ C₄ : ℝ, ∀ η ∈ H, BaseBC_57c 𝒟 η (envM_57c 𝒟 m κ Cs) C₄ := by
  refine ⟨fun C β₀ C₂ => ?_, fun 𝒰 H μ hP hS h1 h2 hb h3 => ?_⟩
  · have hCs : 0 ≤ Cst Cb := zero_le_one.trans (le_max_left _ _)
    obtain ⟨Ct, hCt⟩ := trunc_boundU (q := q) (N := N) (d := d) C β₀ C₂ (Cst Cb) hCs
    refine ⟨max (max Ct (Cst Cb ^ 2 * |C₂|)) C₂, fun Hs μ h η hη => ?_⟩
    obtain ⟨h3C, hT⟩ := h η hη
    obtain ⟨hS, h1, h2, hc⟩ := hT 0
    have hle : ∀ᶠ n in atTop, (𝒟.atBase η).muT n ≤ μ η n := muT_le hS h1.1
    have hle1 : ∀ᶠ n in atTop, (𝒟.atBase η).muT n ≤ ENNReal.ofReal 1 • μ η n := by
      filter_upwards [hle] with n hn; rwa [ENNReal.ofReal_one, one_smul]
    have h3C' : V3C_57c (𝒟.atBase η) (𝒟.atBase η).muT m C₂ :=
      ⟨fun a ha => by
        filter_upwards [h3C.1 a ha, hle] with n h4 h5 using (lintegral_mono' h5 le_rfl).trans h4, h3C.2⟩
    have core : ∀ T : ℝ, F2_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} ∧
        F4_57c (𝒟.atBase η) (𝒟.atBase η).muT (envM_57c 𝒟 m κ (Cst Cb)) ∧
        E_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} (envM_57c 𝒟 m κ (Cst Cb)) := by
      intro T
      obtain ⟨hS, h1, h2, hc⟩ := hT T
      rcases hc with ⟨hb, h3⟩ | ⟨ht, h3⟩
      · have := bdd_core hS h2 hb (V3_mono zero_le_one hle1 h3) (ae_Ω_muT hS)
        exact ⟨this.2.1, this.2.2,
          (bounds_57c (𝒟 := 𝒟.atBase η) (fun n => (hb.1 n).ge) (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos h2).1⟩
      · have := trunc_core hS h2 ht.1 (V3_mono zero_le_one hle1 h3) (ae_Ω_muT hS)
          ⟨1, Eventually.of_forall fun n => by rw [ENNReal.ofReal_one, one_smul]; exact le_rfl⟩
        exact ⟨this.2.1, this.2.2,
          (bounds_57c (𝒟 := 𝒟.atBase η) ht.1.1 (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos h2).1⟩
    refine ⟨F2_univ fun T => (core T).1, ⟨_, F3_muT hS, (core 0).2.1, fun a ha => ?_⟩, fun T => (core T).2.2,
      fun e he => (h3C.2 e he).mono fun n hn => hn.trans (le_max_right _ _)⟩
    rcases hc with ⟨hb, h3⟩ | ⟨ht, h3⟩
    · filter_upwards [h3C'.1 a ha] with n h5
      have hM : ∀ ω, ENNReal.ofReal (envM_57c 𝒟 m κ (Cst Cb) n a ω ^ 2) =
          ENNReal.ofReal (Cst Cb ^ 2) * ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) := fun ω => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        unfold envM_57c eW_57c; rw [hb.1, Real.rpow_zero]; ring
      simp only [hM]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ENNReal.ofReal (Cst Cb ^ 2) * ENNReal.ofReal |C₂| :=
            mul_le_mul_right (h5.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hCt (𝒟.atBase η) _ {η} m κ True hS ht (V3_mono zero_le_one hle1 h3) h3C' a ha).mono fun n hn =>
        hn.trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
  · obtain ⟨C2, hC2⟩ := V3.exists_const h3
    exact base_bddU hP hS h1.1 h2 hb h3 hC2

end MLEJets.Verify57c

#print axioms MLEJets.Verify57c.thm_lk_verify_BU_57c
