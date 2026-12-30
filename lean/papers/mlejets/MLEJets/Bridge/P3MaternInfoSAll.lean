import MLEJets.Bridge.P3MaternInfoS
import GaussianLean.Lattice.CubeEnvUpper

/-!
# `thm:grid`(c) on the Matérn grid model (`d ≥ 4`, smoothness unknown) without the small-spacing hypothesis

`P3MaternInfoS` kept the hypothesis `h_n < h₀` (Assumption G's growth part was only available for small `h`).
Here it is removed:

* `rhoH_ge_nsq`: aliases are no shorter on the cell, `|ω|² ≤ |ω + 2πq/h|²`;
* `sSymb_two_neg`: `s_β(ω) < 0` on the corner cube `[π/(2h), π/h]^d ⊂ C_h` (`d ≥ 4`);
* `sSymb_one_ne`: `s_a(ω) ≠ 0` everywhere;
* **`integral_centSym_sq_pos`**: `∫_{C_h} s_a² > 0` for every coordinate and every `h ∈ (0,1]`;
* **`matern_hG_seq_all`**: the growth input `hG` along any spacings `0 < h_n ≤ 1`, `h_n → 0` (finitely many
  spacings `≥ h₀`, each with a positive information);
* `matern_infoS_all`, `matern_infoS_limit_d5_all`, `matern_infoS_limit_d4_all`, `matern_onestepS_d5_all`,
  `matern_onestepS_d4_all`: the statements of `P3MaternInfoS` with `hh₀` dropped.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge.MaternInfoS

open Real MeasureTheory Filter Topology Matrix GaussianLean MLEJets.Partials19b MLEJets.Bridge
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On the cell, aliases are no shorter: `|ω|² ≤ |ω + 2πq/h|²`. -/
lemma rhoH_ge_nsq {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ cellH d h) (q : Fin d → ℤ) :
    nsq ω ≤ rhoH h ω q := by
  unfold nsq rhoH
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hω.1 i
  have h2 := hω.2 i
  have hi : |ω i| ≤ π / h := abs_le.2 ⟨by simp only at h1; linarith [neg_div h π], by simpa using h2⟩
  have := GaussianLean.CubeEnv.abs_le_abs_add_alias hh hi (q i)
  rw [show ω i + 2 * π * (q i : ℝ) / h = ω i + 2 * π / h * (q i : ℝ) by ring]
  exact sq_le_sq.2 this

lemma summable_rpow_rhoH {a₀ β h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β) (hh : 0 < h) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => (a₀ + rhoH h ω q) ^ (-β) := by
  simpa only [nsq_fold] using summable_rpow_fold ha hβ hh ω

lemma tsum_rpow_rhoH_pos {a₀ β h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β) (hh : 0 < h) (ω : Fin d → ℝ) :
    0 < ∑' q : Fin d → ℤ, (a₀ + rhoH h ω q) ^ (-β) := by
  have hr : ∀ q, 0 ≤ rhoH h ω q := fun q => Finset.sum_nonneg fun i _ => sq_nonneg _
  exact (summable_rpow_rhoH ha hβ hh ω).tsum_pos (fun q => by have := hr q; positivity) 0
    (by have := hr 0; positivity)

/-- `s_a ≠ 0` (it is `-β₀` times a positive weighted average of positive numbers). -/
lemma sSymb_one_ne {a₀ β₀ h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) (hh : 0 < h) (ω : Fin d → ℝ) :
    sSymb a₀ β₀ h ω 1 ≠ 0 := by
  have hβ0 : 0 < β₀ := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hβ1 : (d : ℝ) < 2 * (β₀ + 1) := by linarith
  simp only [sSymb, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [tsum_mul_left]
  have h1 := tsum_rpow_rhoH_pos ha hβ1 hh ω
  rw [show -(β₀ + 1) = -β₀ - 1 by ring] at h1
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hβ0.ne') h1.ne') (tsum_rpow_rhoH_pos ha hβ hh ω).ne'

/-- **`s_β < 0` on the corner cube `[π/(2h), π/h]^d`** (`d ≥ 4`): there `|ω|² ≥ π²/h² > h⁻²`, and `s_β` is at most
`-log(a₀+|ω|²) + 2log(1/h)`, since every alias is at least as long as `ω`. -/
lemma sSymb_two_neg (hd : 4 ≤ d) {a₀ β₀ h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) (hh : 0 < h)
    {ω : Fin d → ℝ} (hω : ω ∈ Set.Icc (fun _ => π / (2 * h)) (fun _ => π / h)) :
    sSymb a₀ β₀ h ω 2 < 0 := by
  have hp := pi_pos
  have hcell : ω ∈ cellH d h := by
    refine ⟨fun i => ?_, fun i => hω.2 i⟩
    have := hω.1 i
    have : -π / h ≤ π / (2 * h) := by
      rw [neg_div]; exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    simp only; linarith
  have hr : ∀ q, 0 ≤ rhoH h ω q := fun q => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn0 : 0 ≤ nsq ω := Finset.sum_nonneg fun i _ => sq_nonneg _
  have s1 := summable_rpow_rhoH ha hβ hh ω
  have s2 : Summable fun q : Fin d → ℤ => (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q)) := by
    have := (summable_rpow_log_fold ha hβ hh ω).neg
    simpa only [nsq_fold, mul_neg] using this
  have hden := tsum_rpow_rhoH_pos ha hβ hh ω
  have hnum : ∑' q, (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q)) ≤
      -Real.log (a₀ + nsq ω) * ∑' q, (a₀ + rhoH h ω q) ^ (-β₀) := by
    rw [← tsum_mul_left]
    refine s2.tsum_le_tsum (fun q => ?_) (s1.mul_left _)
    have := hr q
    rw [mul_comm (-Real.log (a₀ + nsq ω))]
    refine mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (by positivity) ?_)) (by positivity)
    linarith [rhoH_ge_nsq hh hcell q]
  have hq : (∑' q, (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q))) /
      ∑' q, (a₀ + rhoH h ω q) ^ (-β₀) ≤ -Real.log (a₀ + nsq ω) := (div_le_iff₀ hden).2 hnum
  -- `|ω|² ≥ π²/h² > 1/h²`
  have hsq : (1 / h) ^ 2 < a₀ + nsq ω := by
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin d)), (π / (2 * h)) ^ 2 ≤ ω i ^ 2 := fun i _ =>
      pow_le_pow_left₀ (by positivity) (hω.1 i) 2
    have hs := Finset.sum_le_sum hi
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : 4 * (π / (2 * h)) ^ 2 ≤ nsq ω := by
      unfold nsq; nlinarith [sq_nonneg (π / (2 * h))]
    have hpi : (1 / h) ^ 2 < 4 * (π / (2 * h)) ^ 2 := by
      rw [show 4 * (π / (2 * h)) ^ 2 = π ^ 2 * (1 / h) ^ 2 by field_simp; ring]
      have : 1 < π ^ 2 := by nlinarith [pi_gt_three]
      have : 0 < (1 / h) ^ 2 := by positivity
      nlinarith
    linarith
  have hlog : 2 * Real.log (1 / h) < Real.log (a₀ + nsq ω) := by
    rw [show (2 : ℝ) * Real.log (1 / h) = Real.log ((1 / h) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) hsq
  simp only [sSymb, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linarith

/-- **`∫_{C_h} s_a² > 0` for every coordinate and every `h ∈ (0, 1]`** (Matérn jet, `d ≥ 4`). -/
theorem integral_centSym_sq_pos (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (a : Fin 3) :
    0 < ∫ ω in gridCube (d := d) h 0, centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω *
      centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω := by
  set s := centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a with hs
  obtain ⟨K, hK, hb⟩ := centSym_bounds (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matX0_mem ha) matL_logScale
  have hm : Measurable s := measurable_centSym (matern_assF hd ha) (matU_isOpen a₀ β₀) (matX0_mem ha) h a
  have hint : IntegrableOn (fun ω => s ω * s ω) (gridCube (d := d) h 0) := by
    refine Integrable.mono' (integrableOn_gridCube (((continuous_centEnv (d := d) (p := 1)
      (γ := fun _ => (2 : ℝ)) hh a).pow 2).const_mul (K ^ 2)) _ _) (hm.mul hm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul_self, ← _root_.sq]
    have h1 := (hb h hh hh1 a ω).1
    have : s ω ^ 2 ≤ (K * centEnv (fun _ => (2 : ℝ)) h a ω) ^ 2 :=
      sq_le_sq.2 (h1.trans (le_abs_self _))
    rw [mul_pow] at this
    exact this
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω => mul_self_nonneg _) hint]
  have hp := pi_pos
  have hR : Set.Icc (fun _ : Fin d => π / (2 * h)) (fun _ => π / h) ⊆
      Function.support (fun ω => s ω * s ω) ∩ gridCube (d := d) h 0 := by
    intro ω hω
    have hcell : ω ∈ cellH d h := by
      refine ⟨fun i => ?_, fun i => hω.2 i⟩
      have := hω.1 i
      have : -π / h ≤ π / (2 * h) := by
        rw [neg_div]; exact (neg_nonpos.2 (by positivity)).trans (by positivity)
      simp only; linarith
    refine ⟨?_, by rw [gridCube_zero_eq_cellH]; exact hcell⟩
    rw [Function.mem_support, hs, centSym_matL hd ha hβ hh]
    refine mul_self_ne_zero.2 ?_
    fin_cases a
    · simp [sSymb]
    · exact sSymb_one_ne ha hβ hh ω
    · exact (sSymb_two_neg hd ha hβ hh hω).ne
  refine lt_of_lt_of_le ?_ (measure_mono hR)
  rw [Real.volume_Icc_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact div_lt_div_of_pos_left hp hh (by linarith)

/-- **The growth input `hG` of `thm:infoS` along any spacings `0 < h_n ≤ 1`, `h_n → 0`** (no small-spacing
hypothesis): below `h₀` this is `matern_hG`; the finitely many spacings `≥ h₀` have positive information. -/
theorem matern_hG_seq_all (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {Dd : Set E}
    (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) :
    ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv (p := 1) (fun _ => (2 : ℝ)) (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a ω *
          centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a ω) := by
  obtain ⟨h₀, hh₀, C₀, hC₀⟩ := matern_hG hd (τ₀ := τ₀) ha hβ hDd0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 h₀ hh₀)
  set V := (volume (closure Dd)).toReal
  set En : ℕ → Fin 3 → ℝ := fun n a =>
    ∫ ω in gridCube (d := d) (h n) 0, centEnv (p := 1) (fun _ => (2 : ℝ)) (h n) a ω ^ 2
  set Jn : ℕ → Fin 3 → ℝ := fun n a => V / (2 * π) ^ d / 2 *
    ∫ ω in gridCube (d := d) (h n) 0, centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a ω *
      centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a ω
  have hp := pi_pos
  have hJ : ∀ n a, 0 < Jn n a := fun n a =>
    mul_pos (by positivity) (integral_centSym_sq_pos hd ha hβ (hh n) (hh1 n) a)
  have hE : ∀ n a, 0 ≤ En n a := fun n a => integral_nonneg fun ω => sq_nonneg _
  have hr : ∀ n a, 0 ≤ En n a / Jn n a := fun n a => div_nonneg (hE n a) (hJ n a).le
  set S := ∑ n ∈ Finset.range N, ∑ a, En n a / Jn n a
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => hr n a
  refine ⟨|C₀| + S, fun n a => ?_⟩
  show En n a ≤ (|C₀| + S) * Jn n a
  rcases lt_or_ge n N with hn | hn
  · have h1 : En n a / Jn n a ≤ S :=
      (Finset.single_le_sum (fun a _ => hr n a) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun n => ∑ a, En n a / Jn n a)
          (fun n _ => Finset.sum_nonneg fun a _ => hr n a) (Finset.mem_range.2 hn))
    have h2 : En n a = En n a / Jn n a * Jn n a := by field_simp [(hJ n a).ne']
    rw [h2]
    have := hJ n a
    nlinarith [abs_nonneg C₀]
  · have h1 : En n a ≤ C₀ * Jn n a := hC₀ (h n) (hh n) (hN n hn) a
    have h2 : 0 ≤ (|C₀| - C₀ + S) * Jn n a :=
      mul_nonneg (by linarith [le_abs_self C₀]) (hJ n a).le
    nlinarith

section MainAll

variable {r : ℕ}

/-- **`thm:grid`(c), part (a) with the smoothness unknown, on the Matérn grid model (`d ≥ 4`)**: for the Matérn jet
`ϑ = (τ, a, β)` (`log f = τ - β log(a+|ω|²)`, `a₀ > 0`, `β₀ > d/2`) in centred coordinates (`centModel`, `τ^c`),
the Fisher information `I_h` of the grid data `G_h = hℤ^d ∩ D` and the Whittle information `J_h = Jh`
(`|D̄|/(2(2π)^d)∫_{C_h}ss^⊤`) satisfy `Δ_h(I_h - J_h)Δ_h → 0`, `Δ_h = diag(J_h)^{-1/2}`. Assumptions E–G are
derived (`matern_assE`, `matern_assF`, `matern_hG_seq`). -/
theorem matern_infoS_all (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0 - Jh d (volume (closure Dd)).toReal a₀ β₀ (h n)))
      atTop (𝓝 0) := by
  intro Mo
  have := P3_thm_infoS' (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale (by omega) N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend) Aₜ
  refine this.congr fun n => ?_
  congr 2
  ext a b
  exact p3JmatS_matL hd ha hβ hh _ n a b

/-- **`thm:grid`(c)(a), with the limit**: under the limit part of Assumption G (`Δ_hJ_hΔ_h → Γ`), also
`Δ_hI_hΔ_h → Γ`, so the asymptotic variances are explicit. -/
theorem matern_infoS_limit_all (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlim : ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) → ∀ a b,
      Tendsto (fun n => 1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a a) *
        Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a b *
          (1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) b b))) atTop (𝓝 (Γ a b)))
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0)) atTop (𝓝 Γ) := by
  intro Mo
  have h1 := P3_thm_infoS' (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale (by omega) N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend) Aₜ
  have h2 := matern_hG2 hd (τ₀ := τ₀) ha hβ hlim hh htend
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [P3norm_sub]
  exact sub_add_cancel _ _

/-- **`thm:grid`(c)(b) on the Matérn grid model, generic `Γ`**: the centred one-step estimator from a pilot
`O_P(Δ_h)` (with `Î = I_h` or `J_h` at the pilot) is efficient, given the limit part of Assumption G. -/
theorem matern_onestepS_of_all (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlim : ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) → ∀ a b,
      Tendsto (fun n => 1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a a) *
        Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a b *
          (1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) b b))) atTop (𝓝 (Γ a b)))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (1 + 2) 0 (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (1 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (1 + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
        (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
        (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
        hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_onestepS_paper (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale (by omega) N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend) (matern_hG2 hd ha hβ hlim hh htend) hΓ A

/-- **`thm:grid`(c)(b) on the Matérn grid model, `d ≥ 5`** (`cor:matern`(c), `ν` unknown): the centred one-step
estimator is efficient, `Γ = gramLim d β₀` (Assumption G from `gammaS_b_d5_full`). -/
theorem matern_onestepS_d5_all (hd5 : 5 ≤ d) (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (1 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (1 + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
        (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
        (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
        hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 (gramLim d β₀)⁻¹)) := by
  have hG := (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2
  exact matern_onestepS_of_all hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) hG.posDef A

/-- **`thm:grid`(c)(b) on the Matérn grid model, `d = 4`** (`cor:matern`(b), `ν` unknown): the centred one-step
estimator is efficient, `Γ = gamma4 ρ₀` (Assumption G from `gammaS_b_d4_full`). -/
theorem matern_onestepS_d4_all (hd : 4 ≤ 4) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M := centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (1 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (1 + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
        (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
        (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
        hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 (gamma4 (rho0 4 β₀))⁻¹)) := by
  have hG := (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1
  exact matern_onestepS_of_all hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) hG.posDef A

/-- `thm:grid`(c)(a), `d ≥ 5`: `Δ_hI_hΔ_h → gramLim d β₀`. -/
theorem matern_infoS_limit_d5_all (hd5 : 5 ≤ d) (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0)) atTop (𝓝 (gramLim d β₀)) := by
  have hG := (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2
  exact matern_infoS_limit_all hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) Aₜ

/-- `thm:grid`(c)(a), `d = 4`: `Δ_hI_hΔ_h → gamma4 ρ₀`. -/
theorem matern_infoS_limit_d4_all (hd : 4 ≤ 4) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq_all hd ha hβ hDd0 hh hh1 htend)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0)) atTop (𝓝 (gamma4 (rho0 4 β₀))) := by
  have hG := (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1
  exact matern_infoS_limit_all hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) Aₜ

end MainAll

end MLEJets.Bridge.MaternInfoS
