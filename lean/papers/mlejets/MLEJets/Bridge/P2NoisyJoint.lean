import MLEJets.Bridge.P2NoisyF5
import MLEJets.Bridge.P1JointC1

/-!
# The noisy representation on `noisyU × H`: the inputs of joint maximum likelihood

`noisy_mle_fixed` (`MLEJets.Bridge.P2NoisyMle`) used the inputs of `mle_conv_of_l2` on `noisyU × {η₀}`. For the
likelihood maximised jointly over `(ϑ^ε, η) ∈ Uₙ × H` (`H ⊆ H'`) they are needed on `noisyU × H`, with the nuisance
envelope `w_{γ'}`:

* `noisyRepM_range_eta`, `noisyRepM_specOn_H`, `noisyRepM_bddOn_H`, `noisyRepM_hE_H`: (F1), bounded symbols and
  (E) on `noisyU × H` (`ratio_bd`, `symb_bd` at `η ∈ H'`; the noise part does not depend on `η`);
* `noisyRepM_hN1on`: (N) first order, `|∂_ηR| ≤ e^{K_r}C_ℓw_{γ'}(ρ)` (the noise part does not depend on `η`);
* `noisyRepM_hW`: `HW` for `w_{γ'}` (`2γ' > d`): the field tail `2∫_{|ω|>A}(1+|ω|)^{-2γ'}` plus the noise atoms at
  radius `K^{1/d}`, `K(1+K^{1/d})^{-2γ'} ≤ A^{d-2γ'}` when `K^{1/d} > A`;
* `noisyRepM_regEnvN`, `noisyLη`, `noisyRepM_regDer_H`: envelopes and measurable derivative fields;
* `noisyRepM_hNmixOn`, `noisyRepM_hC1on_H`: mixed (N) and joint `C¹` on `noisyU × H` from `JointC2`
  (`ass:score`(a): `log f` is `C²` in `(ϑ,η)`), transported from the Part 1 representation (`rep_HNmixOn`,
  `rep_HC1on`) through `u ↦ jetRest u` (a Part 1 representation on the empty design carries the pointwise facts).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### (F1), bounded symbols, (E) at every `η ∈ H'` -/

lemma noisyRepM_range_eta (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    min (Real.exp (-P.Kr)) (Real.exp (-1)) ≤ 1 + (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η z ∧
      1 + (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η z ≤ max (Real.exp P.Kr) (Real.exp 1) := by
  cases z with
  | inl p =>
    have h := P.ratio_bd hu.1 hη p.1
    show _ ≤ 1 + (Real.exp _ / Real.exp _ - 1) ∧ 1 + (Real.exp _ / Real.exp _ - 1) ≤ _
    rw [add_sub_cancel]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  | inr j => exact P.noisyRepM_range K x Δ hΔ σ0sq hσ n hu (Sum.inr j)

variable {H : Set (P2Vec r)}

lemma noisyRepM_specOn_H (hH : H ⊆ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).SpecOn (P.noisyU Δ σ0sq) H
      (min (Real.exp (-P.Kr)) (Real.exp (-1))) (max (Real.exp P.Kr) (Real.exp 1)) :=
  ((P.noisyRepM K x Δ hΔ σ0sq hσ).specOn_of_range
    ((min_le_right _ _).trans ((Real.exp_le_exp.2 (by norm_num)).trans (le_max_right _ _)))
    (fun n u η => (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n u η).aestronglyMeasurable)
    (Eventually.of_forall fun n u hu η hη z => P.noisyRepM_range_eta K x Δ hΔ σ0sq hσ n hu (hH hη) z)).1

lemma noisyRepM_bddOn_H (hH : H ⊆ P.H') : (P.noisyRepM K x Δ hΔ σ0sq hσ).BddOn (P.noisyU Δ σ0sq) H :=
  Eventually.of_forall fun n u hu η hη => by
    refine ⟨max (Real.exp P.Kr) (Real.exp 1) + 1,
      (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n u η).aestronglyMeasurable, ae_of_all _ fun z => ?_⟩
    obtain ⟨h1, h2⟩ := P.noisyRepM_range_eta K x Δ hΔ σ0sq hσ n hu (hH hη) z
    have h0 : 0 ≤ min (Real.exp (-P.Kr)) (Real.exp (-1)) := le_min (Real.exp_pos _).le (Real.exp_pos _).le
    rw [abs_le]; constructor <;> linarith

lemma noisy_r_hasFDerivAt_eta (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (z : (E × Fin 2) ⊕ ℕ) :
    HasFDerivAt (fun v => (P.noisyRep K x Δ hΔ σ0sq hσ).r n v η z) ((P.noisyRep K x Δ hΔ σ0sq hσ).Dr n u η z) u := by
  cases z with
  | inl p => exact (P.hC2 K x (jetΔ Δ) n (jetRest q u) η p.1).1.comp u (jetRest q).hasFDerivAt
  | inr j => exact P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n u (Sum.inr j)

lemma noisy_Dr_hasFDerivAt_eta (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (z : (E × Fin 2) ⊕ ℕ)
    (a : Fin (q + 1)) :
    HasFDerivAt (fun v => (P.noisyRep K x Δ hΔ σ0sq hσ).Dr n v η z (Pi.single a 1))
      ((P.noisyRep K x Δ hΔ σ0sq hσ).D2r n a u η z) u := by
  cases z with
  | inl p =>
    show HasFDerivAt (fun v => P.noisyDr Δ σ0sq n v η (Sum.inl p) (Pi.single a 1))
      (P.noisyD2r Δ σ0sq n a u η (Sum.inl p)) u
    simp_rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, noisyD2r, Sum.elim_inl]; exact hasFDerivAt_const _ _
    · simp only [h, dite_false, noisyD2r, Sum.elim_inl]
      exact ((P.hC2 K x (jetΔ Δ) n (jetRest q u) η p.1).2 (a.castPred h)).comp u (jetRest q).hasFDerivAt
  | inr j => exact P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u (Sum.inr j) a

include hΔ in
lemma symb_at_eta (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) {η : P2Vec r} (hη : η ∈ P.H') :
    (∀ a ω, |P.DrE (jetΔ Δ) n (jetRest q u) η ω (Pi.single a 1)| ≤ P.Cb * (jetΔ Δ n a * P.m a ω)) ∧
    ∀ a b ω, |P.D2rE (jetΔ Δ) n a (jetRest q u) η ω (Pi.single b 1)| ≤
      P.Cb * ((jetΔ Δ n a * P.m a ω) * (jetΔ Δ n b * P.m b ω)) :=
  P.symb_bd (jetΔ Δ) (jetΔ_nonneg hΔ) (𝒰 := fun n => {w | p3Loc P.θ0 (jetΔ Δ n) w ∈ P.U})
    (fun _ _ hw => hw) (H := P.H') subset_rfl n (jetRest q u) hu.1 η hη

lemma noisy_bd1_eta (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) {η : P2Vec r} (hη : η ∈ P.H')
    (z : (E × Fin 2) ⊕ ℕ) (a : Fin (q + 1)) :
    |(P.noisyRep K x Δ hΔ σ0sq hσ).Dr n u η z (Pi.single a 1)| ≤ P.nCb * (Δ n a * P.noisyEnv σ0sq n a z) := by
  cases z with
  | inl p =>
    show |P.noisyDr Δ σ0sq n u η (Sum.inl p) (Pi.single a 1)| ≤ _
    rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · simp [h, noisyEnv]
    · simp only [h, dite_false, noisyEnv, Sum.elim_inl]
      have hb := (P.symb_at_eta Δ hΔ σ0sq n hu hη).1 (a.castPred h) p.1
      have e : jetΔ Δ n (a.castPred h) = Δ n a := by simp [jetΔ]
      rw [e] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right P.Cb_le_nCb (mul_nonneg (hΔ n a).le (P.m_bd _ _).1))
  | inr j => exact P.noisy_bd1 K x Δ hΔ σ0sq hσ n hu (Sum.inr j) a

lemma noisy_bd2_eta (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) {η : P2Vec r} (hη : η ∈ P.H')
    (z : (E × Fin 2) ⊕ ℕ) (a b : Fin (q + 1)) :
    |(P.noisyRep K x Δ hΔ σ0sq hσ).D2r n a u η z (Pi.single b 1)| ≤
      P.nCb * ((Δ n a * P.noisyEnv σ0sq n a z) * (Δ n b * P.noisyEnv σ0sq n b z)) := by
  have hCb0 : 0 ≤ P.nCb := (Real.exp_pos 1).le.trans P.exp1_le_nCb
  cases z with
  | inl p =>
    show |P.noisyD2r Δ σ0sq n a u η (Sum.inl p) (Pi.single b 1)| ≤ _
    rw [P.noisyD2r_inl]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, abs_zero]
      exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
        (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))
    · by_cases h' : b = Fin.last q
      · simp only [h, h', dite_true, dite_false, abs_zero]
        exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
          (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))
      · simp only [h, h', dite_false, noisyEnv, Sum.elim_inl]
        have hb := (P.symb_at_eta Δ hΔ σ0sq n hu hη).2 (a.castPred h) (b.castPred h') p.1
        have e : ∀ c (hc : c ≠ Fin.last q), jetΔ Δ n (c.castPred hc) = Δ n c := fun c hc => by simp [jetΔ]
        rw [e a h, e b h'] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right P.Cb_le_nCb
          (mul_nonneg (mul_nonneg (hΔ n a).le (P.m_bd _ _).1) (mul_nonneg (hΔ n b).le (P.m_bd _ _).1)))
  | inr j => exact P.noisy_bd2 K x Δ hΔ σ0sq hσ n hu (Sum.inr j) a b

lemma noisyRepM_hE_H (hH : H ⊆ P.H') : (P.noisyRepM K x Δ hΔ σ0sq hσ).HE (P.noisyU Δ σ0sq) H :=
  (P.noisyRepM K x Δ hΔ σ0sq hσ).hE_of_bounds (Δ := Δ) (mₑ := P.noisyEnv σ0sq) (Cb := P.nCb) (Cs := P.nCs)
    le_rfl (fun _ _ _ => rfl) (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))
    (Eventually.of_forall fun n u hu η hη z =>
      ⟨P.noisy_r_hasFDerivAt_eta K x Δ hΔ σ0sq hσ n u η z,
        fun a => P.noisy_Dr_hasFDerivAt_eta K x Δ hΔ σ0sq hσ n u η z a,
        fun a => P.noisy_bd1_eta K x Δ hΔ σ0sq hσ n hu (hH hη) z a,
        fun a b => P.noisy_bd2_eta K x Δ hΔ σ0sq hσ n hu (hH hη) z a b⟩)

/-! ### (N): the nuisance derivative of the noisy symbol -/

/-- `∂_ηR_{u,η} = (f_{ϑ,η}/f₀)∂_η log f_{ϑ,η} ⊕ 0` (the noise part does not depend on `η`). -/
def noisyLη (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) : (E × Fin 2) ⊕ ℕ → (P2Vec r →L[ℝ] ℝ) :=
  Sum.elim (P.LηP (jetΔ Δ) n (jetRest q u) η) fun _ => 0

lemma noisyLη_hasFDerivAt (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    HasFDerivAt (fun e => (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u e z) (P.noisyLη Δ n u η z) η := by
  cases z with
  | inl p =>
    have hθ : p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ P.U := hu.1
    have h := (((P.dη _ hθ η hη p.1).exp).mul_const (Real.exp (P.ℓ P.θ0 P.η0 p.1))⁻¹).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
    · show _ = P.LηP (jetΔ Δ) n (jetRest q u) η p
      rw [LηP, smul_smul, mul_comm]
    · show Real.exp _ / Real.exp _ - 1 = _
      rw [div_eq_mul_inv]; rfl
  | inr j =>
    show HasFDerivAt (fun _ => (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u P.η0 (Sum.inr j)) (0 : P2Vec r →L[ℝ] ℝ) η
    exact hasFDerivAt_const _ _

lemma norm_noisyLη_le (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    ‖P.noisyLη Δ n u η z‖ ≤ Real.exp P.Kr * P.Cℓ * wN P.γ' ((P.noisyRepM K x Δ hΔ σ0sq hσ).ρ n z) := by
  have hC := P.Cℓ_nonneg
  cases z with
  | inl p =>
    have hθ : p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ P.U := hu.1
    show ‖(Real.exp (P.ℓ _ η p.1) * (Real.exp (P.ℓ P.θ0 P.η0 p.1))⁻¹) • P.Dηℓ _ η p.1‖ ≤ _ * wN P.γ' ‖p.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_mul_inv]
    have hr := (P.ratio_bd hθ hη p.1).2
    have hb := P.bη _ hθ η hη p.1
    calc _ ≤ Real.exp P.Kr * (P.Cℓ * wN P.γ' ‖p.1‖) := mul_le_mul hr hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  | inr j =>
    show ‖(0 : P2Vec r →L[ℝ] ℝ)‖ ≤ _
    rw [norm_zero]; exact mul_nonneg (by positivity) (wN_nonneg _ _)

/-- **(N) first order on `noisyU × H`** with `w = w_{γ'}`. -/
lemma noisyRepM_hN1on (hH : H ⊆ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).HN1on (wN P.γ') (P.noisyU Δ σ0sq) H :=
  ⟨Real.exp P.Kr * P.Cℓ, Eventually.of_forall fun n u hu z => ⟨fun η => P.noisyLη Δ n u η z, fun _ hη =>
    ⟨(P.noisyLη_hasFDerivAt K x Δ hΔ σ0sq hσ n hu (hH hη) z).hasFDerivWithinAt,
      P.norm_noisyLη_le K x Δ hΔ σ0sq hσ n hu (hH hη) z⟩⟩⟩

/-- `RegEnv` for `w_{γ'}`. -/
lemma noisyRepM_regEnvN : (P.noisyRepM K x Δ hΔ σ0sq hσ).RegEnv (wN P.γ') := by
  have hρ : ∀ n, Measurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).ρ n) := fun n => measurable_radius _
  refine ⟨hρ, fun n => ?_, fun n a => (((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).aestronglyMeasurable,
    Eventually.of_forall fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => ?_⟩⟩
  · exact (((measurable_const.add (hρ n).abs).pow_const (-P.γ'))).aestronglyMeasurable
  · have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs

/-! ### Transport from the Part 1 representation on the empty design -/

/-- The empty design. -/
def emptyX : ∀ n, Fin ((fun _ : ℕ => 0) n) → E := fun _ i => i.elim0

/-- The (trivial) whitening of the Part 1 data on the empty design. -/
def emptyWh (Δ' : ℕ → Fin q → ℝ) : (P.cov (fun _ => 0) (emptyX (d := d)) Δ').Whitening :=
  ⟨fun _ => 1, fun _ => by simp, fun _ => by ext i; exact i.elim0⟩

lemma Cs_le_nCs : P.Cs ≤ P.nCs :=
  max_le (le_max_right _ _) (P.Cb_le_nCb.trans (le_max_left _ _))

/-- **Measurable derivative fields on `noisyU × H`** (`RegDer … noisyLη`). -/
lemma noisyRepM_regDer_H (hH : H ⊆ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).RegDer (P.noisyU Δ σ0sq) H (P.noisyLη Δ) := by
  have h0 := P.rep_RegDer (fun _ => 0) emptyX (jetΔ Δ) (P.emptyWh (jetΔ Δ))
    (𝒰 := P.locSet (jetΔ Δ) P.U) (Eventually.of_forall fun n u hu => hu) hH
  filter_upwards [h0] with n hn u hu η hη
  refine ⟨P.noisyRepM_Dr_meas K x Δ hΔ σ0sq hσ n u η, ?_⟩
  have h1 : AEStronglyMeasurable (P.LηP (jetΔ Δ) n (jetRest q u) η) (csMeas volume) := (hn _ hu.1 η hη).2
  have h2 : AEStronglyMeasurable (P.noisyLη Δ n u η ∘ Sum.inr) (natMeas (K n)) := aestronglyMeasurable_const
  exact ((measEmb_inl (Y := ℕ)).aestronglyMeasurable_map_iff.2 (show AEStronglyMeasurable
    (P.noisyLη Δ n u η ∘ Sum.inl) (csMeas volume) from h1)).add_measure
    ((measEmb_inr (X := E × Fin 2)).aestronglyMeasurable_map_iff.2 h2)

/-- **Mixed (N) on `noisyU × H`** (`HNmixOn (wN γ') … noisyLη`) from `JointC2`. -/
lemma noisyRepM_hNmixOn (hJ : P.JointC2) (hH : H ⊆ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).HNmixOn (wN P.γ') (P.noisyU Δ σ0sq) H (P.noisyLη Δ) := by
  have h0 := P.rep_HNmixOn (fun _ => 0) emptyX (jetΔ Δ) (P.emptyWh (jetΔ Δ))
    (𝒰 := P.locSet (jetΔ Δ) P.U) (Eventually.of_forall fun n u hu => hu) hH hJ (jetΔ_nonneg hΔ)
  have hCs0 : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
  filter_upwards [h0] with n hn u hu η hη z
  refine ⟨(P.noisyLη_hasFDerivAt K x Δ hΔ σ0sq hσ n hu (hH hη) z).hasFDerivWithinAt, ?_⟩
  have hM0 : ∀ a, 0 ≤ (P.noisyRepM K x Δ hΔ σ0sq hσ).M n a z * wN P.γ' ((P.noisyRepM K x Δ hΔ σ0sq hσ).ρ n z) :=
    fun a => mul_nonneg (mul_nonneg hCs0 (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))) (wN_nonneg _ _)
  cases z with
  | inl p =>
    obtain ⟨-, Lm, hLm, hb⟩ := hn (jetRest q u) hu.1 η hη p
    refine ⟨Lm.comp (jetRest q), hLm.comp u (jetRest q).hasFDerivAt.hasFDerivWithinAt fun v hv => hv.1,
      fun a => ?_⟩
    rw [ContinuousLinearMap.comp_apply]
    by_cases h : a = Fin.last q
    · subst h; rw [jetRest_single_last, map_zero, norm_zero]; exact hM0 _
    · rw [jetRest_single_ne h]
      refine (hb (a.castPred h)).trans ?_
      show P.Cs * (jetΔ Δ n (a.castPred h) * P.m (a.castPred h) p.1) * wN P.γ' ‖p.1‖ ≤
        P.nCs * (Δ n a * P.noisyEnv σ0sq n a (Sum.inl p)) * wN P.γ' ‖p.1‖
      have e1 : jetΔ Δ n (a.castPred h) = Δ n a := by simp [jetΔ]
      have e2 : P.noisyEnv σ0sq n a (Sum.inl p) = P.m (a.castPred h) p.1 := by simp [noisyEnv, h]
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.Cs_le_nCs
        (mul_nonneg (hΔ n a).le (P.m_bd _ _).1)) (wN_nonneg _ _)
  | inr j =>
    refine ⟨0, ?_, fun a => ?_⟩
    · show HasFDerivWithinAt (fun _ => (0 : P2Vec r →L[ℝ] ℝ)) _ _ _
      exact hasFDerivWithinAt_const _ _ _
    · show ‖(0 : (Fin (q + 1) → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ) (Pi.single a 1)‖ ≤ _
      rw [show (0 : (Fin (q + 1) → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ) (Pi.single a 1) = 0 from rfl, norm_zero]; exact hM0 a

/-- `(v,η) ↦ (jetRest v, η)`. -/
def jetT : ((Fin (q + 1) → ℝ) × P2Vec r) →L[ℝ] ((Fin q → ℝ) × P2Vec r) :=
  (jetRest q).prodMap (ContinuousLinearMap.id ℝ (P2Vec r))

/-- **Joint `C¹` of the noisy symbol on `noisyU × H`** from `JointC2` (field part: `rep_HC1on` through `jetT`;
noise part: does not depend on `η`). -/
lemma noisyRepM_hC1on_H (hJ : P.JointC2) (hH : H ⊆ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).HC1on (P.noisyU Δ σ0sq) H := by
  have h0 := P.rep_HC1on (fun _ => 0) emptyX (jetΔ Δ) (P.emptyWh (jetΔ Δ))
    (𝒰 := P.locSet (jetΔ Δ) P.U) (Eventually.of_forall fun n u hu => hu) hH hJ
  filter_upwards [h0] with n hn
  obtain ⟨Dj, B, hd, hc, hm, hb⟩ := hn
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  set F := ContinuousLinearMap.fst ℝ (Fin (q + 1) → ℝ) (P2Vec r)
  set T := jetT (q := q) (r := r)
  have hmaps : MapsTo T (P.noisyU Δ σ0sq n ×ˢ H) (P.locSet (jetΔ Δ) P.U n ×ˢ H) := fun w hw => ⟨hw.1.1, hw.2⟩
  have hCb : 0 ≤ P.nCb := (Real.exp_pos 1).le.trans P.exp1_le_nCb
  set Bn := (q + 1 : ℕ) * (P.nCb * ((∑ a, Δ n a) * max 1 σ0sq⁻¹))
  refine ⟨fun w => Sum.elim (fun p => (Dj (T w) p).comp T) fun j => (R.Dr n w.1 P.η0 (Sum.inr j)).comp F,
    max (B * ‖T‖) Bn, fun z w hw => ?_, fun z => ?_, fun w hw => ?_, fun z w hw => ?_⟩
  · cases z with
    | inl p => exact (hd p (T w) (hmaps hw)).comp w T.hasFDerivAt.hasFDerivWithinAt hmaps
    | inr j =>
      have h := (P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n w.1 (Sum.inr j)).comp w (hasFDerivAt_fst (p := w))
      exact h.hasFDerivWithinAt
  · cases z with
    | inl p =>
      exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) ((Fin q → ℝ) × P2Vec r) ℝ).flip
        T).continuous.comp_continuousOn ((hc p).comp T.continuous.continuousOn hmaps)
    | inr j =>
      have hc' : Continuous fun u => R.Dr n u P.η0 (Sum.inr j) := by
        have e : (fun u => R.Dr n u P.η0 (Sum.inr j)) = fun u => ∑ a, R.Dr n u P.η0 (Sum.inr j) (Pi.single a 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) a :=
          funext fun u => clm_eq_sum_single _
        rw [e]
        exact continuous_finsetSum _ fun a _ => (continuous_iff_continuousAt.2 fun u =>
          (P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u (Sum.inr j) a).continuousAt).smul continuous_const
      exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℝ) ℝ).flip
        F).continuous.comp_continuousOn (hc'.comp continuous_fst).continuousOn
  · have h1 : AEStronglyMeasurable (fun p => (Dj (T w) p).comp T) (csMeas volume) :=
      ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) ((Fin q → ℝ) × P2Vec r) ℝ).flip
        T).continuous.comp_aestronglyMeasurable (hm (T w) (hmaps hw))
    set G := (Sum.elim (fun p => (Dj (T w) p).comp T) fun j => (R.Dr n w.1 P.η0 (Sum.inr j)).comp F :
      (E × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) × P2Vec r) →L[ℝ] ℝ)
    have h2 : AEStronglyMeasurable (G ∘ Sum.inr) (natMeas (K n)) := by
      show AEStronglyMeasurable (fun _ : ℕ => (R.Dr n w.1 P.η0 (Sum.inr 0)).comp F) (natMeas (K n))
      exact aestronglyMeasurable_const
    exact ((measEmb_inl (Y := ℕ)).aestronglyMeasurable_map_iff.2 (show AEStronglyMeasurable (G ∘ Sum.inl)
      (csMeas volume) from h1)).add_measure ((measEmb_inr (X := E × Fin 2)).aestronglyMeasurable_map_iff.2 h2)
  · cases z with
    | inl p =>
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hb p (T w) (hmaps hw)) (norm_nonneg _))).trans (le_max_left _ _)
    | inr j =>
      refine le_trans ?_ (le_max_right _ _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
      have hsum : ∀ a, Δ n a ≤ ∑ b, Δ n b := fun a =>
        Finset.single_le_sum (f := fun b => Δ n b) (fun b _ => (hΔ n b).le) (Finset.mem_univ a)
      have hD : ‖R.Dr n w.1 P.η0 (Sum.inr j)‖ ≤ Bn :=
        norm_clm_le_of_single fun a => (P.noisy_bd1 K x Δ hΔ σ0sq hσ n hw.1 (Sum.inr j) a).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul (hsum a) (P.noisyEnv_le σ0sq n a _)
            (P.noisyEnv_nonneg hσ n a _) (Finset.sum_nonneg fun b _ => (hΔ n b).le)) hCb)
      have h0 : 0 ≤ Bn := by
        have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => (hΔ n b).le
        positivity
      calc ‖R.Dr n w.1 P.η0 (Sum.inr j)‖ * ‖F‖ ≤ Bn * 1 := mul_le_mul hD hF (norm_nonneg _) h0
        _ = Bn := mul_one _

/-- The noise atoms at radius `t = K^{1/d} > A ≥ 1`: `K w_{γ'}(t)² ≤ A^{d-2γ'}`. -/
lemma noise_tail_le (hd : 1 ≤ d) (K' : ℕ) {A : ℝ} (hA : 1 ≤ A) (hAt : A < ((K' : ℕ) : ℝ) ^ (1 / (d : ℝ))) :
    (K' : ℝ) * wN P.γ' (((K' : ℕ) : ℝ) ^ (1 / (d : ℝ))) ^ 2 ≤ A ^ ((d : ℝ) - 2 * P.γ') := by
  set t := ((K' : ℕ) : ℝ) ^ (1 / (d : ℝ))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have ht0 : 0 < t := hA0.trans hAt
  have hγ : (d : ℝ) - 2 * P.γ' ≤ 0 := by linarith [P.γ'_gt]
  have hK : (K' : ℝ) = t ^ (d : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (by exact_mod_cast (show d ≠ 0 by omega)),
      Real.rpow_one]
  have hw : wN P.γ' t ^ 2 ≤ t ^ (-(2 * P.γ')) := by
    rw [wN_sq_eq P.γ' ht0.le]
    exact Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith [P.γ'_nonneg])
  calc (K' : ℝ) * wN P.γ' t ^ 2 ≤ t ^ (d : ℝ) * t ^ (-(2 * P.γ')) := by
        rw [hK]; exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = t ^ ((d : ℝ) - 2 * P.γ') := by rw [← Real.rpow_add ht0]; ring_nf
    _ ≤ A ^ ((d : ℝ) - 2 * P.γ') := Real.rpow_le_rpow_of_nonpos hA0 hAt.le hγ

/-- **`HW` for `noisyRepM` and `w_{γ'}`** (`d ≥ 1`, `2γ' > d`): `∫_{ρ>A}w_{γ'}(ρ)²dν ≤ 2∫_{|ω|>A}(1+|ω|)^{-2γ'} +
A^{d-2γ'} → 0`. -/
lemma noisyRepM_hW (hd : 1 ≤ d) : (P.noisyRepM K x Δ hΔ σ0sq hσ).HW (wN P.γ') := by
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  have hpos : 0 < P.γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith [P.γ'_gt]
  have hr : (Module.finrank ℝ E : ℝ) < 2 * P.γ' := by rw [finrank_euclideanSpace_fin]; exact P.γ'_gt
  set G : ℝ → E → ℝ := fun A => Set.indicator {ω | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * P.γ'))) with hG
  have hI := integrable_one_add_norm (μ := (volume : Measure E)) hr
  refine ⟨fun t => ⟨wN_nonneg _ t, wN_le_one hpos.le t⟩, (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop),
      fun A => 2 * (∫ ω, G A ω) + A ^ ((d : ℝ) - 2 * P.γ'), ?_, Eventually.of_forall fun n A hA => ?_⟩
  · have h1 := (tendsto_integral_tail_one_add_norm (μ := (volume : Measure E)) hr).const_mul 2
    have h2 : Tendsto (fun A : ℝ => A ^ ((d : ℝ) - 2 * P.γ')) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < 2 * P.γ' - d by linarith [P.γ'_gt])
      refine this.congr fun A => ?_; rw [neg_sub]
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    exact h3
  set t := ((K n : ℕ) : ℝ) ^ (1 / (d : ℝ))
  set S := {z | A < R.ρ n z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_radius _)
  have hfull : Integrable (fun p : E × Fin 2 => wN P.γ' ‖p.1‖ ^ 2) (csMeas volume) := by
    have e : ∀ i : Fin 2, (fun ω : E => wN P.γ' ‖(ω, i).1‖ ^ 2) = fun ω => (1 + ‖ω‖) ^ (-(2 * P.γ')) := fun i => by
      funext ω; exact wN_sq_eq P.γ' (norm_nonneg _)
    exact integrable_csMeas (by rw [e]; exact hI) (by rw [e]; exact hI)
  have hint : Integrable (fun z => wN P.γ' (R.ρ n z) ^ 2) (R.ν n) :=
    integrable_sumMeas (f := fun z => wN P.γ' (R.ρ n z) ^ 2) hfull (integrable_natMeas _)
  refine ⟨hint.restrict, ?_⟩
  rw [← integral_indicator hS]
  have hind : Integrable (S.indicator fun z => wN P.γ' (R.ρ n z) ^ 2) (R.ν n) := hint.indicator hS
  have hi1 : Integrable (fun p : E × Fin 2 => S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl p))
      (csMeas volume) := (measEmb_inl (Y := ℕ)).integrable_map_iff.1 (hind.mono_measure
        (Measure.le_add_right le_rfl))
  have hint2 : ∫ z, S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) z ∂R.ν n =
      ∫ p, S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl p) ∂csMeas volume +
        ∫ j, S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inr j) ∂natMeas (K n) :=
    integral_sumMeas (f := S.indicator fun z => wN P.γ' (R.ρ n z) ^ 2) hi1 (integrable_natMeas _)
  rw [hint2]
  -- field part
  have e2 : ∀ i : Fin 2, (fun ω : E => S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl (ω, i))) = G A :=
    fun i => by
      funext ω
      show _ = Set.indicator {ω : E | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * P.γ'))) ω
      by_cases hω : A < ‖ω‖
      · rw [Set.indicator_of_mem (show Sum.inl (ω, i) ∈ S from hω),
          Set.indicator_of_mem (show ω ∈ {ω : E | A < ‖ω‖} from hω)]
        exact wN_sq_eq P.γ' (norm_nonneg _)
      · rw [Set.indicator_of_notMem (show Sum.inl (ω, i) ∉ S from hω),
          Set.indicator_of_notMem (show ω ∉ {ω : E | A < ‖ω‖} from hω)]
  have hGi : Integrable (G A) := hI.indicator (measurableSet_lt measurable_const measurable_norm)
  have h0 : Integrable (fun ω : E => S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl (ω, 0))) := by
    rw [e2]; exact hGi
  have h1 : Integrable (fun ω : E => S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl (ω, 1))) := by
    rw [e2]; exact hGi
  have hf : ∫ p, S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl p) ∂csMeas volume = 2 * ∫ ω, G A ω := by
    rw [integral_csMeas (f := fun p => S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inl p)) h0 h1,
      integral_add h0 h1, e2, e2]; ring
  -- noise part
  have hconst : (fun j => S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inr j)) =
      fun _ : ℕ => if A < t then wN P.γ' t ^ 2 else 0 := by
    funext j
    by_cases h : A < t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Set.indicator_of_mem (show Sum.inr j ∈ S from h)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Set.indicator_of_notMem (show Sum.inr j ∉ S from h)]
  have hcount : (natMeas (K n)).real univ = K n := by
    rw [Measure.real, natMeas, Measure.map_apply measurable_from_top MeasurableSet.univ, preimage_univ,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; simp
  have hn : ∫ j, S.indicator (fun z => wN P.γ' (R.ρ n z) ^ 2) (Sum.inr j) ∂natMeas (K n) ≤
      A ^ ((d : ℝ) - 2 * P.γ') := by
    rw [hconst, integral_const, smul_eq_mul, hcount]
    by_cases h : A < t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact P.noise_tail_le hd (K n) hA h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]; exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _).le
  rw [hf]
  show _ ≤ 2 * (∫ ω, G A ω) + A ^ ((d : ℝ) - 2 * P.γ')
  linarith

/-- **`thm:part2`(b), maximum likelihood with the nuisance maximised jointly, on the noisy model** (any norming `Δ`
satisfying (V3), designs in a bounded set, `d ≥ 1`): every maximiser selection `(ϑ̂^ε, η̂)` of the noisy
log-likelihood over `Uₙ × H` (`H ⊆ H'` compact, convex, `η₀ ∈ H`) satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ + o_P(1)`
under the truth.

Hypotheses beyond those of `noisy_mle_fixed`: `hJ` (`ass:score`(a): `log f` is `C²` in `(ϑ,η)` on the open set
`U × H'`) and the KL lower bound `hkl` on `Uₙ × H` (Supplement `ass:identeps`, an assumption of the paper).
(F5), `HW` (`w_{γ'}`), (N) and the regularity on `noisyU × H` are derived. -/
theorem noisy_mle_joint (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0) U H S) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  show ConvP (Pb C.covData.toExper P.η0) _
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  exact mle_conv_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    (P.noisyRepM_whitens K x Δ hΔ σ0sq hσ) rfl C.covData_isDeriv hL.1 (P.noisyU_convex Δ σ0sq hσ) hball hUball
    hhull hHv hHc hη₀ subset_rfl hc₁ (P.noisyRepM_specOn_H K x Δ hΔ σ0sq hσ hH)
    hL.2.1 h5 (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hC1on_H K x Δ hΔ σ0sq hσ hJ hH)
    (P.noisyRepM_hNmixOn K x Δ hΔ σ0sq hσ hJ hH) (P.noisyRepM_regDer_H K x Δ hΔ σ0sq hσ hH)
    hkl hEig hη₀ (fun _ h => h) hS

section Paper

open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance maximised jointly, from the paper's conditions**
(natural norming of the truth, the parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates (`noisyLocSet`)
and `H ⊆ H'` compact convex with `η₀ ∈ H`). Named beyond the paper's conditions at the truth: `hJ`
(`ass:score`(a), `log f` jointly `C²`) and `hkl` (`ass:identeps` on the parameter set × `H`), both paper assumptions. -/
theorem noisy_mle_joint_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr
  exact P.noisy_mle_joint K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hJ hHc hHv hη₀ hH
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig hS

end Paper

end P1ScoreFamily

end

end MLEJets.Bridge
