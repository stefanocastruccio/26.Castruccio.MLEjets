import MLEJets.Bridge.FarSetting_56c
import MLEJets.FarBoxCover

/-!
# `lem:far-brackets` (supp/tool_far.tex), full statement

Setting: `FarSetting` (the standing assumptions of `sec:far-brackets`), brackets `f^±_Q = br f p_Q (±C₄ρ)` with
`C₄ = qC/2` (`C4 q C`), `Σ^±_Q = SigBr noise f t p_Q (±C₄ρ) (±ρ)`, a cube `Q ⊂ 𝒫'` of side `ρ` and centre `p_Q` is
`closedBall p_Q (ρ/2)` in the sup norm of `ℝ^q`. All constants are chosen before the family, the cube, `ρ` and the design.

| paper | Lean |
|---|---|
| (i) order of the densities and of the matrices, every design, with or without noise | `far_brackets_i_paper_56c`, 1, 2 |
| (i) brackets even, continuous, two-sided with smoothness `β_Q ∓ C₄ρ/2`, `C¹` off the origin with `|∇ log f^±| ≤ Cw₁` | `far_brackets_i_paper_56c`, 3 (`σ = ±1`) |
| (ii) `f⁺_{Q,h} ≤ e^{C'ρL}f⁻_{Q,h}`, `|log f⁺_{Q,h} - log f_{p_Q,h}| ≤ C'ρL` on `ℝ^d`; matrix order; log-determinant; (FR1) | `far_brackets_ii_paper_56c` |
| (iii) from `λ_min(Σ⁻_Q) ≥ n^{-C_λ}`, `ρ ≥ n^{-C_ρ}`: `Σ⁺_Q ≤ e^δΣ⁻_Q`, `δ = C'ρ log n`, `δ'_n = C'ρ log n` | `far_brackets_iii_paper_56c` |
| (iii) "this holds if the points are at least `n^{-C_s}` apart (without noise)" | `far_brackets_iii_sep_56c` |
| (iii) "or with noise whose variance ranges over a compact subset of `(0,∞)`" | `far_brackets_iii_noise_56c` |
| the cover in (FR1): `𝒩 ≤ (4R/ρ+2)^q` cubes `Q ⊂ 𝒫'` with centres in `𝒫_far` | `far_cover_56c` |

`lem_far_brackets_paper_56c` is the conjunction. No `sorry`, no `axiom`; the eigenvalue bound under separation is
`wendland_gauss` (through `hypMinEig_sep`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean Metric

namespace MLEJets.Far56c

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

local instance nontrivialE_56c : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  infer_instance

/-- The cube `Q` of side `ρ` and centre `p_Q`. -/
abbrev cube {q : ℕ} (pQ : Fin q → ℝ) (ρ : ℝ) : Set (Fin q → ℝ) := closedBall pQ (ρ / 2)

/-- `λ_min(Σ) ≥ λ`, as a bound of the quadratic form. -/
def MinEigGe {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Prop :=
  ∀ b : Fin n → ℝ, lam * ∑ i, b i ^ 2 ≤ b ⬝ᵥ (M *ᵥ b)

lemma sBr_none {q : ℕ} (pQ : Fin q → ℝ) (r : ℝ) : sBr none pQ r = 0 := rfl

lemma specCov_quad {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g) (s : ℝ) (b : Fin n → ℝ) :
    b ⬝ᵥ ((specCov volume t g + s • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ b) =
      gramForm volume (innerSL ℝ) t g b + s * ∑ i, b i ^ 2 := by
  rw [specCov_eq_covMat]; exact covMat_add_smul_one_quad volume (innerSL ℝ) t hg s b

/-- `ρ₀`: `C₄ρ₀ ≤ 1` and `C₄ρ₀ ≤ (2β₋-d)/8`. -/
def rho0 (d q : ℕ) (βlo C : ℝ) : ℝ := min 1 ((2 * βlo - d) / 8) / C4 q C

section
variable {q : ℕ} {iβ : Fin q}

lemma rho0_spec {βlo C : ℝ} (iβ : Fin q) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ ≤ rho0 d q βlo C) :
    0 < C4 q C * ρ ∧ C4 q C * ρ ≤ 1 ∧ C4 q C * ρ ≤ (2 * βlo - d) / 8 := by
  have h4 := C4_pos iβ hC
  rw [rho0, le_div_iff₀ h4, mul_comm] at h
  exact ⟨by positivity, h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

lemma rho0_pos {βlo C : ℝ} (iβ : Fin q) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo) : 0 < rho0 d q βlo C := by
  have h4 := C4_pos iβ hC
  have : 0 < (2 * βlo - d) / 8 := by linarith
  unfold rho0; positivity

/-- **`lem:far-brackets`(i).** -/
theorem far_brackets_i_paper_56c (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβ : (d : ℝ) / 2 < βlo) :
    ∃ ρ₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ (noise : Option (Fin q)) (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ noise P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' →
      (∀ p ∈ cube pQ ρ, ∀ ω, br f pQ (-(C4 q C * ρ)) ω ≤ f p ω ∧ f p ω ≤ br f pQ (C4 q C * ρ) ω) ∧
      (∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), ∀ p ∈ cube pQ ρ,
        (SigP noise f t p - SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
        (SigBr noise f t pQ (C4 q C * ρ) ρ - SigP noise f t p).PosSemidef) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → (∀ ω, br f pQ (σ * (C4 q C * ρ)) (-ω) = br f pQ (σ * (C4 q C * ρ)) ω) ∧
        Continuous (br f pQ (σ * (C4 q C * ρ))) ∧
        (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * (pQ iβ - σ * (C4 q C * ρ / 2)))) ≤ br f pQ (σ * (C4 q C * ρ)) ω ∧
          br f pQ (σ * (C4 q C * ρ)) ω ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * (pQ iβ - σ * (C4 q C * ρ / 2))))) ∧
        ∀ ω, ω ≠ 0 → ContDiffAt ℝ 1 (br f pQ (σ * (C4 q C * ρ))) ω ∧
          ‖fderiv ℝ (fun x => Real.log (br f pQ (σ * (C4 q C * ρ)) x)) ω‖ ≤ C₁ * (1 + ‖ω‖)⁻¹) := by
  refine ⟨rho0 d q βlo C, rho0_pos iβ hC hβ, c * exp (-1), by positivity, C * exp 1 + (C + 1), by positivity,
    fun noise P' f S pQ ρ hρ hρ0 hQ => ?_⟩
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ hρ0
  have hpQ : pQ ∈ P' := hQ (mem_closedBall_self (by positivity))
  have hle : ∀ p ∈ cube pQ ρ, ∀ ω, br f pQ (-(C4 q C * ρ)) ω ≤ f p ω ∧ f p ω ≤ br f pQ (C4 q C * ρ) ω :=
    fun p hp ω => S.br_le hc hC hpQ (hQ hp) (by rw [← dist_eq_norm]; exact hp) ω
  refine ⟨hle, fun n t p hp => ?_, fun σ hσ => ?_⟩
  · have im := S.br_integrable hc hC hpQ (a := -(C4 q C * ρ)) (by rw [abs_neg, abs_of_pos a0]; exact a1)
      (by linarith)
    have ip := S.br_integrable hc hC hpQ (a := C4 q C * ρ) (by rw [abs_of_pos a0]; exact a1) (by linarith)
    have i0 := S.integrable hc hC (hQ hp)
    have hs : sBr noise pQ (-ρ) ≤ nvar noise p ∧ nvar noise p ≤ sBr noise pQ ρ := by
      cases noise with
      | none => exact ⟨le_rfl, le_rfl⟩
      | some a =>
        have h1 : ‖p - pQ‖ ≤ ρ / 2 := by rw [← dist_eq_norm]; exact hp
        have h2 := (norm_le_pi_norm (p - pQ) a).trans h1
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h2
        exact ⟨show pQ a + -ρ ≤ p a by linarith [h2.1], show p a ≤ pQ a + ρ by linarith [h2.2]⟩
    unfold SigP SigBr
    simp only [specCov_eq_covMat]
    constructor
    · have := posSemidef_of_noise_form_le volume (innerSL ℝ) t im i0 1 (sBr noise pQ (-ρ)) (nvar noise p) fun b => by
        have := gramForm_mono volume (innerSL ℝ) t im i0 (fun ω => (hle p hp ω).1) b
        have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hs.1 hb2]
      simpa using this
    · have := posSemidef_of_noise_form_le volume (innerSL ℝ) t i0 ip 1 (nvar noise p) (sBr noise pQ ρ) fun b => by
        have := gramForm_mono volume (innerSL ℝ) t i0 ip (fun ω => (hle p hp ω).2) b
        have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hs.2 hb2]
      simpa using this
  · have hσa : |σ * (C4 q C * ρ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos a0]; rcases hσ with rfl | rfl <;> simpa using a1
    refine ⟨fun ω => by unfold br; rw [S.even pQ hpQ, norm_neg], S.br_cont hpQ _, fun ω => ?_, fun ω hω => ⟨?_, ?_⟩⟩
    · have h := S.br_twoSided hc hC hpQ hσa ω
      rw [mul_div_assoc] at h
      refine ⟨h.1, h.2.trans ?_⟩
      gcongr
      linarith
    · refine (S.c1 pQ hpQ ω hω).mul ?_
      refine (contDiffAt_const.mul (contDiffAt_const.add ((contDiffAt_const.add (contDiffAt_norm ℝ hω)).log ?_))).exp
      exact ne_of_gt (by have := norm_nonneg ω; show 0 < 1 + ‖ω‖; linarith)
    · have hd : DifferentiableAt ℝ (fun x => Real.log (f pQ x)) ω :=
        ((S.c1 pQ hpQ ω hω).differentiableAt (by norm_num)).log (S.pos hc hpQ ω).ne'
      obtain ⟨D, hD, hDn⟩ := far_brackets_i_grad (S.pos hc hpQ) hω hd.hasFDerivAt (S.grad pQ hpQ ω hω)
        (σ * (C4 q C * ρ))
      have : fderiv ℝ (fun x => Real.log (br f pQ (σ * (C4 q C * ρ)) x)) ω = D := hD.fderiv
      rw [this]
      refine hDn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : 0 < C * exp 1 := by positivity
      linarith

/-- **`lem:far-brackets`(ii)**, grids: `h > 0` with `L = log(1/h) ≥ 1`. -/
theorem far_brackets_ii_paper_56c (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβ : (d : ℝ) / 2 < βlo) :
    ∃ ρ₀ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ none P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' →
      ∀ h : ℝ, 0 < h → 1 ≤ Real.log (1 / h) →
      (∀ ω, foldEu h (br f pQ (C4 q C * ρ)) ω ≤
        exp (C' * ρ * Real.log (1 / h)) * foldEu h (br f pQ (-(C4 q C * ρ))) ω) ∧
      (∀ ω, |Real.log (foldEu h (br f pQ (C4 q C * ρ)) ω) - Real.log (foldEu h (f pQ) ω)| ≤
        C' * ρ * Real.log (1 / h)) ∧
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective t →
        (∀ i, ∃ m : Fin d → ℤ, t i = WithLp.toLp 2 (h • intVec m)) →
        (exp (C' * ρ * Real.log (1 / h)) • SigBr none f t pQ (-(C4 q C * ρ)) (-ρ) -
          SigBr none f t pQ (C4 q C * ρ) ρ).PosSemidef ∧
        Real.log ((SigBr none f t pQ (-(C4 q C * ρ)) (-ρ))⁻¹ * SigBr none f t pQ (C4 q C * ρ) ρ).det ≤
          C' * n * ρ * Real.log (1 / h) ∧
        (SigBr none f t pQ (-(C4 q C * ρ)) (-ρ)).PosDef ∧ (SigBr none f t pQ (C4 q C * ρ) ρ).PosDef := by
  have h4 := C4_pos iβ hC
  obtain ⟨K, hK, hfold⟩ := foldEu_weight_le (d := d) (c := c * exp (-1)) (C := C * exp 1) (slo := 2 * βlo)
    (shi := 2 * βhi + 1) (by positivity) (by positivity) (by linarith)
  refine ⟨rho0 d q βlo C, rho0_pos iβ hC hβ, 2 * K * C4 q C, by positivity,
    fun P' f S pQ ρ hρ hρ0 hQ h hh hL => ?_⟩
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ hρ0
  have hpQ : pQ ∈ P' := hQ (mem_closedBall_self (by positivity))
  obtain ⟨r1, r2⟩ := S.range pQ hpQ
  set a := C4 q C * ρ
  have am : |-a| ≤ 1 := by rw [abs_neg, abs_of_pos a0]; exact a1
  have ap : |a| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have hwp : br f pQ a = fun ω => br f pQ (-a) ω * exp (2 * a * (1 + Real.log (1 + ‖ω‖))) := by
    funext ω; unfold br; rw [mul_assoc (f pQ ω), ← exp_add]; congr 2; ring
  have hL0 : 0 < Real.log (1 / h) := by linarith
  -- `f⁺_h ≤ e^{..} f⁻_h`
  have h1 : ∀ ω, foldEu h (br f pQ a) ω ≤ exp (2 * K * C4 q C * ρ * Real.log (1 / h)) * foldEu h (br f pQ (-a)) ω := by
    intro ω
    have := (hfold (br f pQ (-a)) (2 * (pQ iβ - -a / 2)) (by linarith) (by linarith)
      (fun ω => (S.br_twoSided hc hC hpQ am ω).1) (fun ω => (S.br_twoSided hc hC hpQ am ω).2) (2 * a) (by linarith)
      (by linarith) h hh hL ω).2
    rw [hwp]
    refine this.trans (le_of_eq ?_)
    congr 2; simp only [a]; ring
  -- `f_h ≤ f⁺_h ≤ e^{..} f_h`
  have hf0 : ∀ ω, 0 < foldEu h (f pQ) ω := by
    intro ω
    have h0 : ∀ ω, 0 ≤ f pQ ω := fun ω => (S.pos hc hpQ ω).le
    have hs := summable_fold_of_le (g := fun η => f pQ (WithLp.toLp 2 η)) (C := C) (s := 2 * pQ iβ) hh (by linarith)
      (fun η => h0 _) (fun η => (S.upper pQ hpQ _).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (by positivity) (by linarith [(norm_compare η).1])
          (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
              linarith)) hC.le)) (WithLp.ofLp ω)
    exact hs.tsum_pos (fun q => h0 _) 0 (S.pos hc hpQ _)
  have h2 : ∀ ω, foldEu h (f pQ) ω ≤ foldEu h (br f pQ a) ω ∧
      foldEu h (br f pQ a) ω ≤ exp (K * a * Real.log (1 / h)) * foldEu h (f pQ) ω := by
    intro ω
    refine hfold (f pQ) (2 * pQ iβ) (by linarith) (by linarith) (fun ω => (?_ : _ ≤ _).trans (S.lower pQ hpQ ω))
      (fun ω => (S.upper pQ hpQ ω).trans ?_) a a0.le (by linarith) h hh hL ω
    · have : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    · have : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
  have hb0 : ∀ s ω, 0 ≤ br f pQ s ω := fun s ω => (S.br_pos hc hpQ s ω).le
  refine ⟨h1, fun ω => ?_, fun n t ht hgr => ?_⟩
  · obtain ⟨g1, g2⟩ := h2 ω
    have g0 := hf0 ω
    have l1 := Real.log_le_log g0 g1
    have l2 := Real.log_le_log (g0.trans_le g1) g2
    rw [Real.log_mul (exp_pos _).ne' g0.ne', Real.log_exp] at l2
    rw [abs_of_nonneg (by linarith)]
    have : 0 ≤ K * a * Real.log (1 / h) := by positivity
    calc _ ≤ K * a * Real.log (1 / h) := by linarith
      _ ≤ 2 * (K * a * Real.log (1 / h)) := by linarith
      _ = _ := by simp only [a]; ring
  · have eM : ∀ s r, SigBr none f t pQ s r = specCov volume t (br f pQ s) := fun s r => by
      unfold SigBr; rw [sBr_none, zero_smul, add_zero]
    have im := S.br_integrable hc hC hpQ (a := -a) am (by linarith)
    have ip := S.br_integrable hc hC hpQ (a := a) ap (by linarith)
    have pm : (specCov volume t (br f pQ (-a))).PosDef := specCov_posDef ht im (S.br_pos hc hpQ _)
    have pp : (specCov volume t (br f pQ a)).PosDef := specCov_posDef ht ip (S.br_pos hc hpQ _)
    rw [eM, eM]
    have hle := specCov_grid_le hh (exp_pos (2 * K * C4 q C * ρ * Real.log (1 / h))).le t hgr (S.br_cont hpQ a)
      (S.br_cont hpQ (-a)) (hb0 a) (hb0 (-a)) (K₁ := C * exp 1) (K₂ := C * exp 1)
      (r₁ := 2 * (pQ iβ - a / 2)) (r₂ := 2 * (pQ iβ - -a / 2)) (by positivity) (by positivity) (by linarith)
      (by linarith) (fun ω => (S.br_twoSided hc hC hpQ ap ω).2) (fun ω => (S.br_twoSided hc hC hpQ am ω).2) h1
    refine ⟨hle, ?_, pm, pp⟩
    have hdet := det_le_det_of_loewner pp (pm.smul (exp_pos _)) hle
    rw [det_smul, Fintype.card_fin, ← exp_natCast_mul] at hdet
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    have dm := pm.det_pos
    have dp := pp.det_pos
    rw [inv_mul_eq_div]
    calc _ ≤ Real.log (exp (n * (2 * K * C4 q C * ρ * Real.log (1 / h)))) := by
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ dm]; exact hdet
      _ = _ := by rw [Real.log_exp]; ring

lemma posDef_of_minEig {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ} {s lam : ℝ}
    (hlam : 0 < lam) (h : MinEigGe (specCov volume t g + s • (1 : Matrix (Fin n) (Fin n) ℝ)) lam) :
    (specCov volume t g + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun b hb => ?_
  · rw [specCov_eq_covMat]; exact covMat_add_smul_one_isHermitian volume (innerSL ℝ) t g s
  · rw [star_trivial]
    refine lt_of_lt_of_le (mul_pos hlam ?_) (h b)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have : b i ≠ 0 := hi; positivity⟩

/-- **`lem:far-brackets`(iii)**, any design: no noise, or noise variance at least `σ_lo > 0`. -/
theorem far_brackets_iii_paper_56c (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβ : (d : ℝ) / 2 < βlo) {σlo : ℝ} (hσ : 0 < σlo) :
    ∃ ρ₀ > (0 : ℝ), ∀ Cρ Cl : ℝ, ∃ C' > (0 : ℝ), ∃ n₀ : ℕ, ∀ (noise : Option (Fin q)) (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ noise P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' → (∀ a, noise = some a → σlo ≤ pQ a) →
      ∀ (n : ℕ), n₀ ≤ n → (n : ℝ) ^ (-Cρ) ≤ ρ → ∀ t : Fin n → EuclideanSpace ℝ (Fin d),
        MinEigGe (SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)) ((n : ℝ) ^ (-Cl)) →
        (exp (C' * ρ * Real.log n) • SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ) -
          SigBr noise f t pQ (C4 q C * ρ) ρ).PosSemidef ∧
        (SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)).PosDef ∧
        ∀ k : EuclideanSpace ℝ (Fin d), ‖k‖ ≤ n →
          |Real.log (br f pQ (C4 q C * ρ) k) - Real.log (f pQ k)| ≤ C' * ρ * Real.log n := by
  have h4 := C4_pos iβ hC
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  set gap := 2 * βlo - d with hgap
  have hg0 : 0 < gap := by simp only [hgap]; linarith
  set s := (d : ℝ) + gap / 2
  refine ⟨min (rho0 d q βlo C) (σlo / 2), lt_min (rho0_pos iβ hC hβ) (by positivity), fun Cρ Cl => ?_⟩
  set A := |Cρ| + |Cl| + 2
  have hA : 0 < A := by positivity
  set C₂ := A / (gap / 2)
  have hC₂ : 0 < C₂ := by positivity
  set C' := 8 * C4 q C * (C₂ + 1) + 2 + 8 / σlo + 3 * C4 q C
  have hC' : 0 < C' := by positivity
  have hσi : 0 < 8 / σlo := by positivity
  have hq1 : 0 < 8 * C4 q C * (C₂ + 1) := by positivity
  set Kt := C * exp 1 * Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (2 * Kt / C') (4 * Kt / (C' * σlo)))
  refine ⟨C', hC', max 3 n₁, fun noise P' f S pQ ρ hρ hρ0 hQ hno n hn hρn t hmin => ?_⟩
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ (hρ0.trans (min_le_left _ _))
  have hpQ : pQ ∈ P' := hQ (mem_closedBall_self (by positivity))
  obtain ⟨r1, r2⟩ := S.range pQ hpQ
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by simp
  have im := S.br_integrable hc hC hpQ (a := -(C4 q C * ρ)) (by rw [abs_neg, abs_of_pos a0]; exact a1) (by linarith)
  have ip := S.br_integrable hc hC hpQ (a := C4 q C * ρ) (by rw [abs_of_pos a0]; exact a1) (by linarith)
  have hm0 : ∀ ω, 0 ≤ br f pQ (-(C4 q C * ρ)) ω := fun ω => (S.br_pos hc hpQ _ ω).le
  have hfp : ∀ ω, br f pQ (C4 q C * ρ) ω =
      br f pQ (-(C4 q C * ρ)) ω * exp (2 * (C4 q C * ρ) * (1 + Real.log (1 + ‖ω‖))) := by
    intro ω; unfold br; rw [mul_assoc (f pQ ω), ← exp_add]; congr 2; ring
  have hfpC : ∀ ω, br f pQ (C4 q C * ρ) ω ≤ C * exp 1 * (1 + ‖ω‖) ^ (-s) := by
    intro ω
    refine (S.br_twoSided hc hC hpQ (by rw [abs_of_pos a0]; exact a1) ω).2.trans ?_
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_) (by positivity)
    simp only [s, hgap]; linarith
  have hsd : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < s := by rw [hfr]; simp only [s]; linarith
  have hC₂g : C₂ * (s - Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) = A := by
    rw [hfr]; simp only [s, C₂]; field_simp; ring
  have hCρ := le_abs_self Cρ
  have hCl := le_abs_self Cl
  have hCl0 := abs_nonneg Cl
  have hpd : (SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)).PosDef := posDef_of_minEig (rpow_pos_of_pos hn0 _) hmin
  refine ⟨?_, hpd, fun k hk => ?_⟩
  · cases noise with
    | none =>
      have hmin' : HypMinEig volume (innerSL ℝ) t (br f pQ (-(C4 q C * ρ))) (n : ℝ) Cl := fun b => by
        have h := hmin b
        rw [SigBr, specCov_quad t im, sBr_none, zero_mul, add_zero] at h
        exact h
      have h := far_brackets_iii volume (innerSL ℝ) t im ip hm0 (C := C * exp 1) (s := s) (n := n) (C₂ := C₂)
        (C₄ := C4 q C) (C' := C') (ρ := ρ) (Cρ := Cρ) (Cl := Cl) hfp hfpC hsd (by rw [hcard]; exact hn3) hcard.symm
        hC₂.le h4.le hρ.le hρn (by simp only [C']; linarith) (by simp only [C']; linarith)
        (by rw [hC₂g]; simp only [A]; linarith) (((le_max_left _ _).trans hn₁).trans hnn) hmin'
      simpa only [SigBr, sBr_none, zero_smul, add_zero, specCov_eq_covMat] using h
    | some a =>
      have hσa := hno a rfl
      have hρσ : ρ ≤ σlo / 2 := hρ0.trans (min_le_right _ _)
      have h := nlbrackets_matrix volume (innerSL ℝ) t im ip hm0 (C := C * exp 1) (s := s) (n := n) (C₂ := C₂)
        (C₄ := C4 q C) (C' := C') (ρ := ρ) (Cρ := Cρ) (σ2 := pQ a) (σlo := σlo) hfp hfpC hsd
        (by rw [hcard]; exact hn3) hcard.symm hC₂.le h4.le hσ hσa (by linarith) hρn
        (by simp only [C']; linarith)
        (by
          have : 8 / σlo ≤ C' := by simp only [C']; linarith
          rwa [div_le_iff₀ hσ] at this)
        (by rw [hC₂g]; simp only [A]; linarith) (((le_max_right _ _).trans hn₁).trans hnn)
      simpa only [SigBr, sBr, Option.elim, specCov_eq_covMat, sub_eq_add_neg] using h
  · have e : Real.log (br f pQ (C4 q C * ρ) k) - Real.log (f pQ k) = C4 q C * ρ * (1 + Real.log (1 + ‖k‖)) := by
      unfold br; rw [Real.log_mul (S.pos hc hpQ k).ne' (exp_pos _).ne', Real.log_exp]; ring
    rw [e, abs_of_nonneg (mul_nonneg a0.le (brW_nonneg' k))]
    refine (far_brackets_iii_deltaPrime hn3 a0.le (norm_nonneg k) hk).trans ?_
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    gcongr
    simp only [C']; linarith

/-- **`lem:far-brackets`(iii), the eigenvalue bound without noise**, for points at least `n^{-C_s}` apart. -/
theorem far_brackets_iii_sep_56c (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβ : (d : ℝ) / 2 < βlo) :
    ∃ ρ₀ > (0 : ℝ), ∀ Cs : ℝ, ∃ Cl : ℝ, ∃ n₀ : ℕ, ∀ (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ none P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' →
      ∀ (n : ℕ), n₀ ≤ n → ∀ t : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ i j, i ≠ j → (n : ℝ) ^ (-Cs) ≤ dist (t i) (t j)) →
        MinEigGe (SigBr none f t pQ (-(C4 q C * ρ)) (-ρ)) ((n : ℝ) ^ (-Cl)) := by
  refine ⟨rho0 d q βlo C, rho0_pos iβ hC hβ, fun Cs => ?_⟩
  set B := max βhi βlo + 1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB : (d : ℝ) / 2 < B := by have := le_max_right βhi βlo; simp only [B]; linarith
  obtain ⟨cW, hcW, hW⟩ := MLEJets.QuFar.hypMinEig_sep (d := d) (β := B) (by linarith)
  have hk : 0 < cW * (c * exp (-1)) := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (1 / (cW * (c * exp (-1))))
  refine ⟨|Cs| * (2 * B - d) + 1, max 1 n₁, fun P' f S pQ ρ hρ hρ0 hQ n hn t hsep => ?_⟩
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ hρ0
  have hpQ : pQ ∈ P' := hQ (mem_closedBall_self (by positivity))
  obtain ⟨r1, r2⟩ := S.range pQ hpQ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have am : |-(C4 q C * ρ)| ≤ 1 := by rw [abs_neg, abs_of_pos a0]; exact a1
  have im := S.br_integrable hc hC hpQ (a := -(C4 q C * ρ)) am (by linarith)
  intro b
  have hlo : ∀ ω : E, c * exp (-1) * (1 + ‖ω‖) ^ (-(2 * B)) ≤ br f pQ (-(C4 q C * ρ)) ω := fun ω => by
    refine le_trans ?_ (S.br_twoSided hc hC hpQ am ω).1
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_) (by positivity)
    have := le_max_left βhi βlo
    simp only [B]; linarith
  have hr0 : 0 < (n : ℝ) ^ (-|Cs|) := rpow_pos_of_pos hn0 _
  have h := hW (br f pQ (-(C4 q C * ρ))) im (c * exp (-1)) (by positivity) hlo ((n : ℝ) ^ (-|Cs|)) hr0
    (rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [abs_nonneg Cs])) n t
    (fun i j hij => (rpow_le_rpow_of_exponent_le hn1 (by linarith [le_abs_self Cs])).trans (hsep i j hij)) b
  rw [SigBr, specCov_quad t im, sBr_none, zero_mul, add_zero]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)) h
  rw [← rpow_mul hn0.le, show -(|Cs| * (2 * B - d) + 1) = -|Cs| * (2 * B - d) + -1 by ring, rpow_add hn0,
    rpow_neg_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hn0 _).le
  rw [inv_le_comm₀ hn0 hk, ← one_div]
  exact hn₁.trans hnn

/-- **`lem:far-brackets`(iii), the eigenvalue bound with noise**, whose variance is at least `σ_lo > 0`; any design,
any `C_λ > 0`. -/
theorem far_brackets_iii_noise_56c (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβ : (d : ℝ) / 2 < βlo) {σlo : ℝ} (hσ : 0 < σlo) :
    ∃ ρ₀ > (0 : ℝ), ∀ Cl > (0 : ℝ), ∃ n₀ : ℕ, ∀ (noise : Option (Fin q)) (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ noise P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' → (∃ a, noise = some a ∧ σlo ≤ pQ a) →
      ∀ (n : ℕ), n₀ ≤ n → ∀ t : Fin n → EuclideanSpace ℝ (Fin d),
        MinEigGe (SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)) ((n : ℝ) ^ (-Cl)) := by
  refine ⟨min (rho0 d q βlo C) (σlo / 2), lt_min (rho0_pos iβ hC hβ) (by positivity), fun Cl hCl => ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-Cl)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hCl).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < σlo / 2)))
  refine ⟨n₀, fun noise P' f S pQ ρ hρ hρ0 hQ hno n hn t b => ?_⟩
  obtain ⟨a, rfl, hσa⟩ := hno
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ (hρ0.trans (min_le_left _ _))
  have hpQ : pQ ∈ P' := hQ (mem_closedBall_self (by positivity))
  have im := S.br_integrable hc hC hpQ (a := -(C4 q C * ρ)) (by rw [abs_neg, abs_of_pos a0]; exact a1) (by
    have := S.βlo_gt; linarith)
  rw [SigBr, specCov_quad t im]
  have h1 := gramForm_nonneg volume (innerSL ℝ) t (fun ω => (S.br_pos hc hpQ (-(C4 q C * ρ)) ω).le) b
  have h2 : (n : ℝ) ^ (-Cl) ≤ sBr (some a) pQ (-ρ) := by
    have := hn₀ n hn
    have h3 : ρ ≤ σlo / 2 := hρ0.trans (min_le_right _ _)
    show _ ≤ pQ a + -ρ
    linarith
  have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h2 hb2]

/-- **The cover in (FR1)**: for `𝒫` compact in the open `𝒫'` and small `ρ`, every nonempty `𝒫_far ⊆ 𝒫` is covered by at
most `(4R/ρ+2)^q` cubes of side `ρ`, contained in `𝒫'`, with centres in `𝒫_far`. -/
theorem far_cover_56c {P P' : Set (Fin q → ℝ)} (hP : IsCompact P) (hP' : IsOpen P') (hPP : P ⊆ P') :
    ∃ ρ₀ > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ Pfar ⊆ P, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ s : Finset (Fin q → ℝ), (∀ pQ ∈ s, pQ ∈ Pfar ∧ cube pQ ρ ⊆ P') ∧ (Pfar ⊆ ⋃ pQ ∈ s, cube pQ ρ) ∧
        (s.card : ℝ) ≤ (4 * R / ρ + 2) ^ q := by
  classical
  obtain ⟨δ, hδ, hsub⟩ := hP.exists_cthickening_subset_open hP' hPP
  obtain ⟨R, hR⟩ := hP.isBounded.exists_norm_le
  refine ⟨δ, hδ, max R 0, le_max_right _ _, fun Pfar hfar ρ hρ hρδ => ?_⟩
  obtain ⟨s, ctr, h1, h2, h3⟩ := box_cover Pfar (half_pos hρ) (le_max_right R 0)
    (fun p hp i => ((norm_le_pi_norm p i).trans (hR p (hfar hp))).trans (le_max_left _ _))
  refine ⟨s.image ctr, fun pQ hpQ => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hpQ
    refine ⟨h1 k hk, (closedBall_subset_cthickening (hfar (h1 k hk)) _).trans
      ((cthickening_mono (by linarith) P).trans hsub)⟩
  · obtain ⟨k, hk, hkp⟩ := h2 p hp
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem ctr hk)) ?_
    rw [mem_closedBall, dist_eq_norm]; exact hkp
  · refine (Nat.cast_le.2 Finset.card_image_le).trans (h3.trans (le_of_eq ?_))
    congr 1; field_simp; ring

/-- **Lemma `lem:far-brackets`** (supp/tool_far.tex): the conjunction of its parts; see the module docstring. -/
theorem lem_far_brackets_paper_56c (d q : ℕ) [NeZero d] (iβ : Fin q) (βlo βhi c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hβ : (d : ℝ) / 2 < βlo) (σlo : ℝ) (hσ : 0 < σlo) :
    (type_of% (far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ)) ∧
    (type_of% (far_brackets_ii_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ)) ∧
    (type_of% (far_brackets_iii_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ hσ)) ∧
    (type_of% (far_brackets_iii_sep_56c (d := d) (βhi := βhi) iβ hc hC hβ)) ∧
    (type_of% (far_brackets_iii_noise_56c (d := d) (βhi := βhi) iβ hc hC hβ hσ)) ∧
    (type_of% (@far_cover_56c q)) :=
  ⟨far_brackets_i_paper_56c iβ hc hC hβ, far_brackets_ii_paper_56c iβ hc hC hβ, far_brackets_iii_paper_56c iβ hc hC hβ hσ,
    far_brackets_iii_sep_56c iβ hc hC hβ, far_brackets_iii_noise_56c iβ hc hC hβ hσ, @far_cover_56c q⟩

end

end MLEJets.Far56c

#print axioms MLEJets.Far56c.lem_far_brackets_paper_56c
