import MLEJets.Bridge.P1L2VerifyLink
import MLEJets.Bridge.L2SpecSplit
import MLEJets.Skeleton.Part1

/-!
# `thm:lk-verify`, truncated case, for the Part 1 `L²` representation on an arbitrary design

`supp/tool_lik.tex`, Theorem `thm:lk-verify`, **truncated case** (`e_n = (1+|ω|)^{κ_n}`, truncation radius
`A = Aₙ`), and `lem:tr-sigma`(a); for the representation of `P1CovData` (noiseless Part 1 model on an arbitrary design,
`MLEJets.Bridge.P1L2VerifyLink`), not for a finite `FinRep` (`MLEJets.Bridge.LkVerifyTrunc`). The symbol
`r_{u,η} = f_{u,η}/f₀ − 1` is bounded only on a band `{|ω| ≤ Aₙ}`; beyond, only `1 + r ≥ 0` and the tails against the
design measure `μ_T = D_n dω` (`D_n = gD n = k_{T_n}f₀`) are used.

General facts on the design density (any `P1CovData`):
* `gD`, `abs_gD_le`: `|D_n| ≤ S_n f₀` (`k_{T_n}` is a bounded trigonometric polynomial);
* `integrable_mul_gD`: `h f₀ ∈ L¹ ⇒ h D_n ∈ L¹`; `integrable_rE_mul_gD`: `r_{u,η}D_n ∈ L¹` for every `(n,u,η)`;
* `integrable_fst_mul_chrW`, `integral_fst_mul_chrW`, `setIntegral_fst_mul_chrW`: the trace link
  `∫ h(ω)Π((ω,i)) dν = ∫ h dμ_T` for **unbounded** `h` with `h D_n ∈ L¹` (the bounded case is
  `integral_chrW_eq_μT`);
* **`eig_trunc`**: (F1) at one point, truncated: `c ≤ 1 + r ≤ C` on `{|ω| ≤ A}`, `1 + r ≥ 0` beyond,
  `∫_{|ω|>A} dμ_T ≤ ε`, `∫_{|ω|>A}(1+r) dμ_T ≤ ε'` give the spectrum of `I + E` in `[c(1−ε), C + ε']`;
* **`norm_l2Mat_trunc`**: `lem:tr-sigma`(a) in the `L²` form: `|g| ≤ B` on `{|ω| ≤ A}` gives
  `σ(g) = ‖ΠgΠ‖ ≤ B + ∫_{|ω|>A}|g| dμ_T`.

The skeleton representation with general envelopes:
* **`P1CovData.toRepTr`**: as `toRep` (`μ = μ_T`, (F1) the spectrum of `I + Eₙ(u,η)`, `σ(∂_{u_a}R)`, (F3) the trace
  link, (E) pointwise) but with an arbitrary envelope `M n a ω` (the paper's `M_a = C_*Δ_{aa}m_a e_n`).
  `toRep` is the case `M = C_*Δm` (`toRep_eq_toRepTr`, by `rfl`).
* `hF1_tr`, `hF2_tr`, `hF3_tr`, `hF4_tr`, `hF5_tr`, `hE_tr`, `hN_tr`, `hB_tr`: the hypotheses of `sec:lk-hyp`
  for `toRepTr` from the band bounds and the tails; **`hyps_tr`** their conjunction (`pa-lem:verify`, truncated);
  **`allHyp_tr`** with (P) and (K); **`mle_near_far_tr`**: maximum likelihood with a near and a far region
  (`mle_near_far`) for this representation.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.Skeleton.LK
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace P1CovData

variable {q : ℕ} {N : Type*} {d : ℕ} (C : P1CovData q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The design density `D_n = k_{T_n}f₀` as a real function. -/
noncomputable def gD (n : ℕ) (ω : E) : ℝ := gramDens volume (C.x n) C.f0 ω

lemma measurable_gD (n : ℕ) : Measurable (C.gD n) := measurable_gramDens _ C.f0_meas

/-- `|D_n| ≤ S_n f₀`: `k_{T_n}` is a trigonometric polynomial with bounded coefficients. -/
lemma abs_gD_le (n : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ ω, |C.gD n ω| ≤ S * C.f0 ω := by
  set A := (specCov volume (C.x n) C.f0)⁻¹
  refine ⟨∑ j, ∑ k, |A j k|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun ω => ?_⟩
  have hf := (C.f0_pos ω).le
  have h1 : |∑ j, ∑ k, A j k * Real.cos ⟪ω, C.x n j - C.x n k⟫_ℝ| ≤ ∑ j, ∑ k, |A j k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  simp only [gD, gramDens]
  rw [abs_mul, abs_of_nonneg hf, mul_comm (∑ j, ∑ k, |A j k|)]
  exact mul_le_mul_of_nonneg_left h1 hf

/-- `h f₀ ∈ L¹ ⇒ h D_n ∈ L¹`. -/
lemma integrable_mul_gD (n : ℕ) {h : E → ℝ} (hm : AEStronglyMeasurable h volume)
    (hi : Integrable (fun ω => h ω * C.f0 ω)) : Integrable (fun ω => h ω * C.gD n ω) := by
  obtain ⟨S, hS, hle⟩ := C.abs_gD_le n
  refine (hi.norm.const_mul S).mono' (hm.mul (C.measurable_gD n).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  rw [abs_of_pos (C.f0_pos ω)]
  calc |h ω| * |C.gD n ω| ≤ |h ω| * (S * C.f0 ω) := mul_le_mul_of_nonneg_left (hle ω) (abs_nonneg _)
    _ = S * (|h ω| * C.f0 ω) := by ring

lemma measurable_rE (n : ℕ) (u : Fin q → ℝ) (η : N) : Measurable (C.rE n u η) :=
  ((C.F_meas n u η).div C.f0_meas).sub_const 1

/-- `r_{u,η} f₀ = f_{u,η} − f₀ ∈ L¹`. -/
lemma integrable_rE_mul_f0 (n : ℕ) (u : Fin q → ℝ) (η : N) :
    Integrable (fun ω => C.rE n u η ω * C.f0 ω) := by
  refine ((C.F_int n u η).sub C.f0_int).congr (Eventually.of_forall fun ω => ?_)
  simp only [rE, Pi.sub_apply]
  rw [sub_mul, div_mul_cancel₀ _ (C.f0_pos ω).ne', one_mul]

/-- `r_{u,η}D_n ∈ L¹` for every `(n,u,η)` (no hypothesis). -/
lemma integrable_rE_mul_gD (n : ℕ) (u : Fin q → ℝ) (η : N) :
    Integrable (fun ω => C.rE n u η ω * C.gD n ω) :=
  C.integrable_mul_gD n (C.measurable_rE n u η).aestronglyMeasurable (C.integrable_rE_mul_f0 n u η)

lemma integrable_gD (n : ℕ) : Integrable (C.gD n) := by
  simpa using C.integrable_mul_gD n (h := fun _ => (1 : ℝ)) aestronglyMeasurable_const
    (by simpa using C.f0_int)

variable {C}

/-- The two slices of the Christoffel weight are nonnegative and add up to `D_n`. -/
lemma chrW_slice_le (Wh : C.Whitening) (n : ℕ) (ω : E) (i : Fin 2) :
    0 ≤ chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, i) ∧
      chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, i) ≤ C.gD n ω := by
  have h := chrW_add_eq_DT (Wh := Wh) n ω
  have h0 := chrW_nonneg (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, 0)
  have h1 := chrW_nonneg (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, 1)
  refine ⟨chrW_nonneg _ _, ?_⟩
  simp only [gD]
  fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

lemma integrable_chrW_slice (Wh : C.Whitening) (n : ℕ) (i : Fin 2) :
    Integrable (fun ω : E => chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, i)) volume := by
  have hchr : Integrable (chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)) (csMeas volume) :=
    integrable_chrW ((C.l2Rep Wh 0 0 0).ortho n)
  have h1 : Integrable (chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹))
      ((volume : Measure E).map fun ω => (ω, i)) := by
    fin_cases i
    · exact hchr.left_of_add_measure
    · exact hchr.right_of_add_measure
  exact (emb (V := E) i).integrable_map_iff.1 h1

lemma integrable_slice_mul (Wh : C.Whitening) (n : ℕ) {h : E → ℝ} (hm : AEStronglyMeasurable h volume)
    (hi : Integrable (fun ω => h ω * C.gD n ω)) (i : Fin 2) :
    Integrable (fun ω => h ω * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, i)) volume := by
  refine hi.norm.mono' (hm.mul (integrable_chrW_slice Wh n i).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨h0, h1⟩ := chrW_slice_le Wh n ω i
  simp only [Real.norm_eq_abs, abs_mul]
  rw [abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (abs_nonneg _)

/-- `h(ω)Π((ω,i)) ∈ L¹(ν)` when `h D_n ∈ L¹` (unbounded `h`). -/
theorem integrable_fst_mul_chrW (Wh : C.Whitening) (n : ℕ) {h : E → ℝ} (hm : AEStronglyMeasurable h volume)
    (hi : Integrable (fun ω => h ω * C.gD n ω)) :
    Integrable (fun p : E × Fin 2 => h p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p) (csMeas volume) :=
  integrable_csMeas (integrable_slice_mul Wh n hm hi 0) (integrable_slice_mul Wh n hm hi 1)

/-- **Trace link for unbounded symbols**: `∫ h(ω)Π((ω,i)) dν = ∫ h D_n dω` when `h D_n ∈ L¹`. -/
theorem integral_fst_mul_chrW (Wh : C.Whitening) (n : ℕ) {h : E → ℝ} (hm : AEStronglyMeasurable h volume)
    (hi : Integrable (fun ω => h ω * C.gD n ω)) :
    ∫ p, h p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ∂csMeas volume = ∫ ω, h ω * C.gD n ω := by
  rw [integral_csMeas (f := fun p : E × Fin 2 => h p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p)
    (integrable_slice_mul Wh n hm hi 0) (integrable_slice_mul Wh n hm hi 1)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [gD]
  rw [← chrW_add_eq_DT (Wh := Wh) n ω]
  ring

/-- The trace link on a set of frequencies `B`. -/
theorem setIntegral_fst_mul_chrW (Wh : C.Whitening) (n : ℕ) {h : E → ℝ} (hm : Measurable h)
    (hi : Integrable (fun ω => h ω * C.gD n ω)) {B : Set E} (hB : MeasurableSet B) :
    ∫ p in Prod.fst ⁻¹' B, h p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ∂csMeas volume =
      ∫ ω in B, h ω * C.gD n ω := by
  rw [← integral_indicator (hB.preimage measurable_fst), ← integral_indicator hB]
  have e1 : (Prod.fst ⁻¹' B).indicator (fun p : E × Fin 2 => h p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p) =
      fun p => B.indicator h p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p := by
    funext p
    by_cases hp : p.1 ∈ B
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' B from hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' B from hp), indicator_of_notMem hp, zero_mul]
  have e2 : B.indicator (fun ω => h ω * C.gD n ω) = fun ω => B.indicator h ω * C.gD n ω := by
    funext ω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, indicator_of_mem hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hi' : Integrable (fun ω => B.indicator h ω * C.gD n ω) := by rw [← e2]; exact hi.indicator hB
  rw [e1, e2]
  exact integral_fst_mul_chrW Wh n (hm.indicator hB).aestronglyMeasurable hi'

/-- **(F1) at one point, truncated case** (`lem:tr-sigma`, `L²` form): `c ≤ 1 + r_{u,η} ≤ C'` on `{|ω| ≤ A}`,
`1 + r_{u,η} ≥ 0` beyond, `∫_{|ω|>A} D_n ≤ ε` and `∫_{|ω|>A}(1+r_{u,η})D_n ≤ ε'` give every eigenvalue of
`I + Eₙ(u,η)` in `[c(1−ε), C' + ε']`. -/
theorem eig_trunc (Wh : C.Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    {n : ℕ} {u : Fin q → ℝ} {η : N} {A c C' ε ε' : ℝ} (hc : 0 ≤ c) (hC' : 0 ≤ C')
    (hin : ∀ ω : E, ‖ω‖ ≤ A → c ≤ 1 + C.rE n u η ω ∧ 1 + C.rE n u η ω ≤ C')
    (hout : ∀ ω : E, A < ‖ω‖ → 0 ≤ 1 + C.rE n u η ω)
    (hε : ∫ ω in (Metric.closedBall (0 : E) A)ᶜ, C.gD n ω ≤ ε)
    (hε' : ∫ ω in (Metric.closedBall (0 : E) A)ᶜ, (1 + C.rE n u η ω) * C.gD n ω ≤ ε') (i : Fin (C.K n)) :
    c * (1 - ε) ≤ 1 + (l2Mat_isHermitian (ν := csMeas volume) ((C.l2Rep Wh DrE D2rE Me).φ n)
        ((C.l2Rep Wh DrE D2rE Me).r n u η)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := csMeas volume) ((C.l2Rep Wh DrE D2rE Me).φ n)
        ((C.l2Rep Wh DrE D2rE Me).r n u η)).eigenvalues i ≤ C' + ε' := by
  set B : Set E := Metric.closedBall 0 A
  have hBm : MeasurableSet Bᶜ := measurableSet_closedBall.compl
  have hrm := C.measurable_rE n u η
  have hri := C.integrable_rE_mul_gD n u η
  have hgi : Integrable (fun p : E × Fin 2 => |C.rE n u η p.1| *
      chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p) (csMeas volume) :=
    integrable_fst_mul_chrW Wh n hrm.abs.aestronglyMeasurable (hri.norm.congr (Eventually.of_forall fun ω => by
      simp only [Real.norm_eq_abs, abs_mul, gD, abs_of_nonneg (gramDens_nonneg Wh n ω)]))
  have h1i : Integrable (fun ω => (1 : ℝ) * C.gD n ω) := by simpa using C.integrable_gD n
  have h2i : Integrable (fun ω => (1 + C.rE n u η ω) * C.gD n ω) := by
    exact ((C.integrable_gD n).add hri).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring)
  have e1 : ∫ p in (Prod.fst ⁻¹' B)ᶜ, chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ∂csMeas volume =
      ∫ ω in Bᶜ, C.gD n ω := by
    have := setIntegral_fst_mul_chrW Wh n (h := fun _ => (1 : ℝ)) measurable_const h1i hBm
    simpa using this
  have e2 : ∫ p in (Prod.fst ⁻¹' B)ᶜ, (1 + C.rE n u η p.1) * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p
      ∂csMeas volume = ∫ ω in Bᶜ, (1 + C.rE n u η ω) * C.gD n ω :=
    setIntegral_fst_mul_chrW Wh n (measurable_const.add hrm) h2i hBm
  refine eigen_l2Mat_of_range_split ((C.l2Rep Wh DrE D2rE Me).ortho n)
    (g := fun p : E × Fin 2 => C.rE n u η p.1) (hrm.comp measurable_fst).aestronglyMeasurable hgi
    (measurableSet_closedBall.preimage measurable_fst) hc hC' (fun p hp => hin p.1 (by simpa [B] using hp))
    (fun p hp => hout p.1 (by simpa [B] using hp)) (e1 ▸ hε) (e2 ▸ hε') i

/-- **`lem:tr-sigma`(a), `L²` form**: `|g| ≤ B` on `{|ω| ≤ A}` and `|g|D_n ∈ L¹` give
`‖ΠgΠ‖ ≤ B + ∫_{|ω|>A}|g|D_n`. -/
theorem norm_l2Mat_trunc (Wh : C.Whitening) (n : ℕ) {g : E → ℝ} (hgm : Measurable g)
    (hgi : Integrable (fun ω => |g ω| * C.gD n ω)) {A B : ℝ} (hB : 0 ≤ B)
    (hin : ∀ ω : E, ‖ω‖ ≤ A → |g ω| ≤ B) :
    ‖l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)‖ ≤
      B + ∫ ω in (Metric.closedBall (0 : E) A)ᶜ, |g ω| * C.gD n ω := by
  set S : Set E := (Metric.closedBall (0 : E) A)ᶜ
  have hSm : MeasurableSet S := measurableSet_closedBall.compl
  have hhm : Measurable (S.indicator fun ω => |g ω|) := hgm.abs.indicator hSm
  have e2 : S.indicator (fun ω => |g ω| * C.gD n ω) = fun ω => S.indicator (fun ω => |g ω|) ω * C.gD n ω := by
    funext ω
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, indicator_of_mem hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hhi : Integrable (fun ω => S.indicator (fun ω => |g ω|) ω * C.gD n ω) := by
    rw [← e2]; exact hgi.indicator hSm
  have key := norm_l2Mat_le_split ((C.l2Rep Wh 0 0 0).ortho n) (g := fun p : E × Fin 2 => g p.1)
    (h := fun p => S.indicator (fun ω => |g ω|) p.1) (hgm.comp measurable_fst).aestronglyMeasurable
    (hhm.comp measurable_fst).aestronglyMeasurable
    (fun p => by
      by_cases hp : p.1 ∈ S
      · simp only [indicator_of_mem hp]; exact abs_nonneg _
      · simp only [indicator_of_notMem hp, le_refl])
    (integrable_fst_mul_chrW Wh n hhm.aestronglyMeasurable hhi) hB (fun p => by
      by_cases hp : p.1 ∈ S
      · simp only [indicator_of_mem hp]; linarith [abs_nonneg (g p.1)]
      · simp only [indicator_of_notMem hp, add_zero]
        exact hin p.1 (by simpa [S] using hp))
  refine key.trans (le_of_eq ?_)
  congr 1
  have := integral_fst_mul_chrW Wh n hhm.aestronglyMeasurable hhi
  refine this.trans ?_
  rw [← integral_indicator hSm, e2]

variable (C)

/-- **The skeleton representation of Part 1 with general envelopes** (truncated case of `thm:lk-verify`): as
`toRep`, with the envelope `M n a ω` arbitrary (the paper's `M_a = C_*Δ_{aa}m_a e_n`, `e_n = (1+|ω|)^{κ_n}`). -/
noncomputable def toRepTr (Wh : C.Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) : Rep q N d where
  μ := C.μT
  M := Me
  w' := 0
  F1pt c C' n u η := ∀ i,
    c ≤ 1 + (l2Mat_isHermitian (ν := csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n)
      ((C.l2Rep Wh DrE D2rE 0).r n u η)).eigenvalues i ∧
    1 + (l2Mat_isHermitian (ν := csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n)
      ((C.l2Rep Wh DrE D2rE 0).r n u η)).eigenvalues i ≤ C'
  sigDR n a u η := ‖l2Mat (csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n) ((C.l2Rep Wh DrE D2rE 0).dr n a u η)‖
  Bessel n := ∀ (g : E → ℝ) (B : ℝ), Measurable g → (∀ ω, |g ω| ≤ B) →
    ∑ i, ∑ l, l2Mat (csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n) (fun p => g p.1) i l ^ 2 ≤
      ∫ ω, g ω ^ 2 ∂C.μT n ∧
    (l2Mat (csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n) (fun p => g p.1)).trace = ∫ ω, g ω ∂C.μT n
  Ept n u η := ∀ ω,
    HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
    (∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u) ∧
    (∀ a, |DrE n u η ω (Pi.single a 1)| ≤ Me n a ω) ∧
    ∀ a b, |D2rE n a u η ω (Pi.single b 1)| ≤ Me n a ω * Me n b ω
  N1pt _ n u η := u ∈ 𝒰 n ∧ η ∈ H
  N2pt _ n u η := u ∈ 𝒰 n ∧ η ∈ H
  Bpt η := η ∈ H
  kl₁ := kl₁
  kl₂ := kl₂

/-- `toRep` is `toRepTr` with the envelope `C_*Δ_{aa}m_a`. -/
theorem toRep_eq_toRepTr (Wh : C.Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Δ : ℕ → Fin q → ℝ) (m : Fin q → E → ℝ)
    (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    C.toRep Wh DrE D2rE Δ m Cs 𝒰 H kl₁ kl₂ =
      C.toRepTr Wh DrE D2rE (fun n a ω => Cs * (Δ n a * m a ω)) 𝒰 H kl₁ kl₂ := rfl

end P1CovData

open P1CovData

section Hyps

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} (Wh : C.Whitening)
  (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
  (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
  (Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
  (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **(F1), truncated case**: band range `1 + r ∈ [c,C']` on `{|ω| ≤ Aₙ}`, `1 + r ≥ 0` beyond, the tail of `μ_T`
beyond `Aₙ` eventually at most `ε < 1` and the tails `∫_{|ω|>Aₙ}(1+r)dμ_T` bounded. (The paper has `∫_{|ω|>Aₙ}dμ_T → 0`
and `∫_{|ω|>Aₙ}|r|dμ_T → 0`, `lem:tr-sigma`(b); less is used.) -/
theorem hF1_tr {Atr : ℕ → ℝ} {c C' ε ε' : ℝ} (hc : 0 < c) (hcC : c ≤ C') (hε1 : ε < 1)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω : E, ‖ω‖ ≤ Atr n →
      c ≤ 1 + C.rE n u η ω ∧ 1 + C.rE n u η ω ≤ C')
    (hout : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω : E, Atr n < ‖ω‖ → 0 ≤ 1 + C.rE n u η ω)
    (ht0 : ∀ᶠ n in atTop, ∫ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, C.gD n ω ≤ ε)
    (ht1 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∫ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, (1 + C.rE n u η ω) * C.gD n ω ≤ ε') :
    HF1 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H := by
  refine ⟨c * (1 - ε), C' + ε', mul_pos hc (by linarith), ?_⟩
  filter_upwards [hrange, hout, ht0, ht1] with n h1 h2 h3 h4 u hu η hη i
  have hC' : 0 ≤ C' := hc.le.trans hcC
  exact eig_trunc Wh DrE D2rE 0 hc.le hC' (h1 u hu η hη) (h2 u hu η hη) h3 (h4 u hu η hη) i

/-- **(F2), truncated case**: `|∂_{u_a}r| ≤ ε` on `{|ω| ≤ Aₙ}` and `∫_{|ω|>Aₙ}|∂_{u_a}r|dμ_T ≤ ε`, uniformly on
`|u| ≤ T`, `η ∈ H`, for every `ε > 0` eventually (`σ(∂_{u_a}R) ≤ sup_{band}|∂_{u_a}r| + ∫_{tail}|∂_{u_a}r|dμ_T`,
`norm_l2Mat_trunc`). -/
theorem hF2_tr {Atr : ℕ → ℝ} (hdrm : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hdri : ∀ n a u η, Integrable (fun ω => |DrE n u η ω (Pi.single a 1)| * C.gD n ω))
    (hsup : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a, ∀ ω : E,
      ‖ω‖ ≤ Atr n → |DrE n u η ω (Pi.single a 1)| ≤ ε)
    (htail : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a,
      ∫ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, |DrE n u η ω (Pi.single a 1)| * C.gD n ω ≤ ε) :
    HF2 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) H := by
  intro T ε hε
  filter_upwards [hsup T (ε / 2) (by linarith), htail T (ε / 2) (by linarith)] with n h1 h2 u hu η hη a
  have := norm_l2Mat_trunc Wh n (hdrm n a u η) (hdri n a u η) (by linarith : (0 : ℝ) ≤ ε / 2)
    (h1 u hu η hη a)
  have h2' := h2 u hu η hη a
  exact this.trans (by linarith)

/-- **(F3)** holds for `toRepTr` (Bessel and the trace link). -/
theorem hF3_tr : HF3 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) :=
  Eventually.of_forall fun n _ _ hgm hg =>
    ⟨hs_le_integral_μT (Wh := Wh) n hgm hg, trace_eq_integral_μT (Wh := Wh) n hgm hg⟩

/-- **(F5)** for `toRepTr` from the density bound `D_n ≤ C₀` (`gd-lem:christ`, `lem:gdhs`(b)). -/
theorem hF5_tr (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀) :
    HF5 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) := by
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  obtain ⟨Cv, hv⟩ := vol_ball_le d
  refine ⟨C₀ * max Cv 1, fun n A hA g hg => ⟨fun B hB => ?_, ?_⟩⟩
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp; linarith))
    show ∫⁻ ω in Metric.closedBall 0 A, ENNReal.ofReal |g ω| ∂(volume.withDensity (C.DT n)) ≤ _
    rw [restrict_withDensity measurableSet_closedBall,
      lintegral_withDensity_eq_lintegral_mul _ (C.measurable_DT n) (by fun_prop)]
    calc ∫⁻ ω in Metric.closedBall 0 A, (C.DT n * fun ω => ENNReal.ofReal |g ω|) ω
        ≤ ∫⁻ _ in Metric.closedBall 0 A, ENNReal.ofReal C₀ * ENNReal.ofReal B := by
          refine setLIntegral_mono measurable_const fun ω hω => ?_
          exact mul_le_mul' (hD n ω) (ENNReal.ofReal_le_ofReal (hB ω (by simpa using hω)))
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal B * volume (Metric.closedBall (0 : E) A) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal B * ENNReal.ofReal (max Cv 1 * A ^ d) := by
          gcongr
          refine (hv A hA).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · show ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2) ∂(volume.withDensity (C.DT n)) ≤ _
    rw [restrict_withDensity measurableSet_closedBall.compl,
      lintegral_withDensity_eq_lintegral_mul _ (C.measurable_DT n) (by fun_prop)]
    calc ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, (C.DT n * fun ω => ENNReal.ofReal (g ω ^ 2)) ω
        ≤ ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal C₀ * ENNReal.ofReal (g ω ^ 2) :=
          lintegral_mono fun ω => mul_le_mul' (hD n ω) le_rfl
      _ = ENNReal.ofReal C₀ * ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          nlinarith [le_max_right Cv 1]

/-- **(E)** for `toRepTr`: the `C²` regularity of the symbol and the pointwise envelope bounds
`|∂_{u_a}r| ≤ M_a`, `|∂_{u_a}∂_{u_b}r| ≤ M_aM_b` on `𝒰ₙ × H`. -/
theorem hE_tr (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω : E,
      HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      (∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u) ∧
      (∀ a, |DrE n u η ω (Pi.single a 1)| ≤ Me n a ω) ∧
      ∀ a b, |D2rE n a u η ω (Pi.single b 1)| ≤ Me n a ω * Me n b ω) :
    HE (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H := h

/-- **(E), product form** (`thm:lk-verify`, truncated case): with `e_n ≥ 1`, `M_a = C_*Δ_{aa}m_a e_n`,
`C_* ≥ max{C_b,1}`, the bounds `|∂_{u_a}r| ≤ C_bΔ_{aa}m_a e_n` and
`|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_{aa}Δ_{bb}m_am_b min{e_n(a),e_n(b)}` give (E). -/
theorem hE_tr_prod {Δm e : ℕ → Fin q → E → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a ω, Me n a ω = Cs * Δm n a ω * e n a ω) (hΔm : ∀ n a ω, 0 ≤ Δm n a ω)
    (he1 : ∀ n a ω, 1 ≤ e n a ω)
    (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω : E,
      HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      (∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u) ∧
      (∀ a, |DrE n u η ω (Pi.single a 1)| ≤ Cb * Δm n a ω * e n a ω) ∧
      ∀ a b, |D2rE n a u η ω (Pi.single b 1)| ≤
        Cb * (Δm n a ω * Δm n b ω) * min (e n a ω) (e n b ω)) :
    HE (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H := by
  have hCs1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCbs : Cb ≤ Cs := (le_max_left _ _).trans hCs
  refine hE_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂ ?_
  filter_upwards [h] with n hn u hu η hη ω
  obtain ⟨h1, h2, h3, h4⟩ := hn u hu η hη ω
  refine ⟨h1, h2, fun a => (h3 a).trans ?_, fun a b => (h4 a b).trans ?_⟩
  · rw [hM]
    have := mul_nonneg (hΔm n a ω) (zero_le_one.trans (he1 n a ω))
    calc Cb * Δm n a ω * e n a ω = Cb * (Δm n a ω * e n a ω) := by ring
      _ ≤ Cs * (Δm n a ω * e n a ω) := mul_le_mul_of_nonneg_right hCbs this
      _ = _ := by ring
  · rw [hM, hM]
    have ha := he1 n a ω
    have hb := he1 n b ω
    have hp := mul_nonneg (hΔm n a ω) (hΔm n b ω)
    have hmin : min (e n a ω) (e n b ω) ≤ e n a ω * e n b ω :=
      (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) hb)
    have hCC : Cb ≤ Cs * Cs := hCbs.trans (le_mul_of_one_le_right (by linarith) hCs1)
    calc Cb * (Δm n a ω * Δm n b ω) * min (e n a ω) (e n b ω)
        ≤ Cb * (Δm n a ω * Δm n b ω) * (e n a ω * e n b ω) :=
          mul_le_mul_of_nonneg_left hmin (mul_nonneg hCb hp)
      _ ≤ (Cs * Cs) * (Δm n a ω * Δm n b ω) * (e n a ω * e n b ω) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hp)
          exact mul_nonneg (by linarith) (by linarith)
      _ = _ := by ring

/-- (N) and (B) atoms of `toRepTr` on `𝒰 × H` (membership, as for `toRep`). -/
theorem hNB_tr : (HN1 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H ∧
    HN2 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H) ∧ HB (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) H :=
  ⟨⟨⟨0, Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩⟩, ⟨0, Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩⟩⟩,
    fun _ hη => hη⟩

/-- **(F4), envelope part, truncated case**, product form: `M_a = C_*Δ_{aa}m_a e_n` (`Δm := Δ_{aa}m_a`) with
`e_n ≤ C_e` on `{|ω| ≤ Aₙ}`, `Aₙ → ∞`; (V3) `∫(Δm)²dμ_T ≤ C`, `∫(Δm)⁴dμ_T → 0`, `sup_{|ω|≤Aₙ}Δm → 0`; and the
tails `∫_{|ω|>Aₙ}M_a²dμ_T ≤ C`, `∫_{|ω|>Aₙ}M_a⁴dμ_T → 0`. -/
theorem hF4_tr_prod {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hEig : EigBdd Γ) {Atr : ℕ → ℝ}
    (hA : Tendsto Atr atTop atTop) {Δm e : ℕ → Fin q → E → ℝ} {Cs Ce : ℝ} (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hM : ∀ n a ω, Me n a ω = Cs * Δm n a ω * e n a ω) (hΔm : ∀ n a ω, 0 ≤ Δm n a ω)
    (he0 : ∀ n a ω, 0 ≤ e n a ω) (he : ∀ᶠ n in atTop, ∀ a, ∀ ω : E, ‖ω‖ ≤ Atr n → e n a ω ≤ Ce)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal (Δm n a ω ^ 2) ∂C.μT n ≤ ENNReal.ofReal C')
    (hL4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Δm n a ω ^ 4) ∂C.μT n) atTop (𝓝 0))
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω : E, ‖ω‖ ≤ Atr n → Δm n a ω ≤ ε)
    (ht2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, ENNReal.ofReal (Me n a ω ^ 2) ∂C.μT n ≤ ENNReal.ofReal C')
    (ht4 : ∀ a, Tendsto (fun n =>
      ∫⁻ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, ENNReal.ofReal (Me n a ω ^ 4) ∂C.μT n) atTop (𝓝 0)) :
    HF4 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) Γ := by
  have hM0 : ∀ n a ω, 0 ≤ Me n a ω := fun n a ω => by
    rw [hM]; exact mul_nonneg (mul_nonneg hCs (hΔm n a ω)) (he0 n a ω)
  -- band bound `M^k ≤ (C_*C_e)^k (Δm)^k`
  have hband : ∀ n, (∀ a, ∀ ω : E, ‖ω‖ ≤ Atr n → e n a ω ≤ Ce) → ∀ (k : ℕ) a,
      ∫⁻ ω in Metric.closedBall (0 : E) (Atr n), ENNReal.ofReal (Me n a ω ^ k) ∂C.μT n ≤
        ENNReal.ofReal ((Cs * Ce) ^ k) * ∫⁻ ω, ENNReal.ofReal (Δm n a ω ^ k) ∂C.μT n := by
    intro n hen k a
    calc ∫⁻ ω in Metric.closedBall (0 : E) (Atr n), ENNReal.ofReal (Me n a ω ^ k) ∂C.μT n
        ≤ ∫⁻ ω in Metric.closedBall (0 : E) (Atr n), ENNReal.ofReal ((Cs * Ce) ^ k) *
            ENNReal.ofReal (Δm n a ω ^ k) ∂C.μT n := by
          refine setLIntegral_mono' measurableSet_closedBall fun ω hω => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hM0 n a ω) ?_ k)
          rw [hM]
          have h1 := hen a ω (by simpa using hω)
          calc Cs * Δm n a ω * e n a ω ≤ Cs * Δm n a ω * Ce :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg hCs (hΔm n a ω))
            _ = Cs * Ce * Δm n a ω := by ring
      _ = ENNReal.ofReal ((Cs * Ce) ^ k) * ∫⁻ ω in Metric.closedBall (0 : E) (Atr n),
            ENNReal.ofReal (Δm n a ω ^ k) ∂C.μT n := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  have hsplit : ∀ n (f : E → ℝ≥0∞), ∫⁻ ω, f ω ∂C.μT n =
      ∫⁻ ω in Metric.closedBall (0 : E) (Atr n), f ω ∂C.μT n +
        ∫⁻ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, f ω ∂C.μT n := fun n f =>
    (lintegral_add_compl f measurableSet_closedBall).symm
  obtain ⟨C2, hC2⟩ := hL2
  obtain ⟨T2, hT2⟩ := ht2
  refine ⟨hEig, hM0, ⟨(Cs * Ce) ^ 2 * max C2 0 + max T2 0, ?_⟩, fun a => ?_, fun a A ε hε => ?_⟩
  · filter_upwards [he, hC2, hT2] with n hen h2 h3 a
    show ∫⁻ ω, ENNReal.ofReal (Me n a ω ^ 2) ∂C.μT n ≤ _
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal ((Cs * Ce) ^ 2) * ENNReal.ofReal (max C2 0) + ENNReal.ofReal (max T2 0) := by
          refine add_le_add ((hband n hen 2 a).trans ?_) ((h3 a).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          have := (h2 a).trans (ENNReal.ofReal_le_ofReal (le_max_left C2 0))
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (le_max_right _ _)]
  · have hup : Tendsto (fun n => ENNReal.ofReal ((Cs * Ce) ^ 4) * ∫⁻ ω, ENNReal.ofReal (Δm n a ω ^ 4) ∂C.μT n +
        ∫⁻ ω in (Metric.closedBall (0 : E) (Atr n))ᶜ, ENNReal.ofReal (Me n a ω ^ 4) ∂C.μT n) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (hL4 a) (Or.inr ENNReal.ofReal_ne_top)).add (ht4 a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => bot_le) (he.mono fun n hen => ?_)
    show ∫⁻ ω, ENNReal.ofReal (Me n a ω ^ 4) ∂C.μT n ≤ _
    rw [hsplit]
    gcongr
    exact hband n hen 4 a
  · have hK : 0 < Cs * Ce + 1 := by positivity
    have hε' : 0 < ε / (Cs * Ce + 1) := div_pos hε hK
    filter_upwards [he, hsup a _ hε', hA.eventually_ge_atTop A] with n hen hs hAn ω hω
    show Me n a ω ≤ ε
    have hb : ‖ω‖ ≤ Atr n := hω.trans hAn
    rw [hM]
    have h1 := hs ω hb
    have h2 := hen a ω hb
    calc Cs * Δm n a ω * e n a ω ≤ Cs * (ε / (Cs * Ce + 1)) * Ce := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hCs) h2 (he0 n a ω)
          exact mul_nonneg hCs hε'.le
      _ = ε * (Cs * Ce / (Cs * Ce + 1)) := by field_simp
      _ ≤ ε * 1 := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          rw [div_le_one hK]; linarith
      _ = ε := mul_one ε

/-- **`thm:lk-verify`, truncated case, for the Part 1 `L²` representation** (`pa-lem:verify` with the truncated
verification): (F1)–(F5), (E), (N), (B) on `𝒰ₙ × H` for `toRepTr` from (F1) `hF1_tr`, (F2) `hF2_tr`, (F4)
`hF4`, (F5) the density bound and (E) `hE`. -/
theorem hyps_tr {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (h1 : HF1 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H)
    (h2 : HF2 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) H) (h4 : HF4 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) Γ)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hE : HE (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H) :
    let R := C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂
    HF1 R 𝒰 H ∧ HF2 R H ∧ HF3 R ∧ HF4 R Γ ∧ HF5 R ∧ HE R 𝒰 H ∧ HN1 R 𝒰 H ∧ HN2 R 𝒰 H ∧ HB R H :=
  ⟨h1, h2, hF3_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂, h4, hF5_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂ hdens, hE,
    (hNB_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂).1.1, (hNB_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂).1.2,
    (hNB_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂).2⟩

end Hyps

section Assembly

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : P1CovData q N d} {Wh : C.Whitening}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **All the hypotheses of `sec:lk-hyp`** for `toRepTr` on the near region: (P) and (K) on `Uₙ^near`, the
truncated verification (`hyps_tr`). -/
theorem allHyp_tr {X : Exper Ω q N} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N} (hP : HypP U 𝒰 H H₁ X.η₀)
    (h1 : HF1 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H)
    (h2 : HF2 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) H)
    (h4 : HF4 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) (fun n => X.Γ n X.η₀))
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hE : HE (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰 H)
    (hK : HK (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) U) :
    AllHyp X (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) U 𝒰 H H₁ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hyps_tr Wh DrE D2rE Me 𝒰 H kl₁ kl₂ h1 h2 h4 hdens hE
  exact ⟨hP, a1, a2, a3, a4, a5, a6, a7, a8, hK, a9⟩

/-- **Maximum likelihood with a near and a far region for `toRepTr`** (`mle_near_far`, the argument of
`prop:qumle`): with `thm:lk-main` (`LikThm`, named tool), all the hypotheses on `Uₙ^near` (`allHyp_tr`), the far
bound and the Markov bound at `(0,η₁)`, every maximiser over `Uₙ × H₁` has `û = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem mle_near_far_tr [MeasurableSpace N] {X : Exper Ω q N} {O : Opq Ω q N}
    (hLK : LikThm X (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) O)
    {U Unear : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (hAll : AllHyp X (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ X.L n u η ω})
      atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    (hMarkov : ∀ n (M : ℝ), Pb X η₁ n {ω | X.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) :=
  mle_near_far hLK hAll hsub hfar hη₁ hMarkov hS

end Assembly

end MLEJets.Bridge
