import MLEJets.Bridge.P3CentOneStepPaper
import MLEJets.Bridge.P3InfoS
import MLEJets.GammaSAssEFG
import MLEJets.AssFSup

/-!
# `thm:grid`(c) on the Matérn grid model with the smoothness unknown (`d ≥ 4`)

Paper: `paper/sections/part1.tex`, `thm:grid`(c) ("parts (a) and (b) hold with the smoothness unknown"), proved in
`supp/part3.tex` Section `sec:unknown` by `thm:infoS` and the centred one-step (`thm:onestep`, unknown smoothness).
The Matérn jet `log f = τ - β log(a + |ω|²)` (`matL`, `a = α²`, `β = ν + d/2`, `τ = log(C_νσ²α^{2ν})`) satisfies
Assumptions E–G (`thm:gammaS`(b), `gammaS_b_d5_full`, `gammaS_b_d4_full`). This file connects the form of
Assumption G proved there (`AssG` with `Jh`, `matEnv`, `cellH`) to the form used by `P3_thm_infoS'` and
`P3_thm_onestepS_paper` (`centSym`, `centEnv`, `gridCube`, `centDelta`).

* `centSym_matL`: the centred folded scores of the Matérn jet are the symbols `sSymb` of `thm:gammaS`;
* `p3JmatS_matL`: `J_h` of `thm:infoS` is `Jh` (`Dv = |D̄|`);
* `centEnv_sq_le_matEnv_sq`: `(M^h_a)² ≤ K·matEnv²` on `C_h` (sup-norm vs Euclidean envelopes);
* `matern_hG`: the first part of Assumption G in the `P3_thm_infoS` form, for all `0 < h < h₀`;
* **`matern_infoS`** (`thm:grid`(c)(a)) and **`matern_onestepS`** (`thm:grid`(c)(b)).

Kept hypothesis (beyond the design): the spacings satisfy `h_n < h₀` for an explicit-in-existence `h₀ > 0`
(Assumption G is a small-`h` statement; the positivity `J_{h,ββ} > 0` at a fixed large `h` is not derived).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge.MaternInfoS

open Real MeasureTheory Filter Topology Matrix GaussianLean MLEJets.Partials19b MLEJets.Bridge
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma nsq_fold (h : ℝ) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    nsq (ω + (2 * π / h) • intVec q) = rhoH h ω q := by
  unfold nsq rhoH; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]; ring

/-- Summability of `q ↦ (a₀ + |ω + 2πq/h|²)^{-β}` for `2β > d`. -/
lemma summable_rpow_fold {a₀ β h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β) (hh : 0 < h) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => (a₀ + nsq (ω + (2 * π / h) • intVec q)) ^ (-β) := by
  obtain ⟨c, C, hc, hC, hb⟩ := assE_sup (matern_assE (τ₀ := 0) ha hβ)
  have e : ∀ η : Fin d → ℝ, Real.exp (matL (matX0 0 a₀ β) η) = (a₀ + nsq η) ^ (-β) := fun η => by
    rw [(matL_scores 0 a₀ β ha η).1, Real.exp_zero, one_mul]
  refine summable_fold_of_le (C := C) (s := 2 * β) hh hβ (g := fun η => (a₀ + nsq η) ^ (-β))
    (fun η => by have := nsq_nonneg η; positivity) (fun η => ?_) ω
  have := (hb η).2
  rw [e] at this
  simpa [matX0] using this

/-- `|y^{-β} log y| ≤ |log a₀| y^{-β} + ε⁻¹ y^{-(β-ε)}` for `y ≥ a₀ > 0`. -/
lemma abs_rpow_mul_log_le {a₀ y β ε : ℝ} (ha : 0 < a₀) (hy : a₀ ≤ y) (hε : 0 < ε) :
    |y ^ (-β) * Real.log y| ≤ |Real.log a₀| * y ^ (-β) + ε⁻¹ * y ^ (-(β - ε)) := by
  have hy0 : 0 < y := ha.trans_le hy
  have hp : 0 < y ^ (-β) := rpow_pos_of_pos hy0 _
  have hl1 : Real.log y ≤ y ^ ε / ε := Real.log_le_rpow_div hy0.le hε
  have hl2 : Real.log a₀ ≤ Real.log y := Real.log_le_log ha hy
  have hyε : 0 ≤ y ^ ε / ε := by positivity
  have habs : |Real.log y| ≤ |Real.log a₀| + y ^ ε / ε := by
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log a₀); linarith
    · have := abs_nonneg (Real.log a₀); linarith
  have e : y ^ (-β) * (y ^ ε / ε) = ε⁻¹ * y ^ (-(β - ε)) := by
    rw [show -(β - ε) = -β + ε by ring, rpow_add hy0]; field_simp
  rw [abs_mul, abs_of_pos hp]
  calc y ^ (-β) * |Real.log y| ≤ y ^ (-β) * (|Real.log a₀| + y ^ ε / ε) :=
        mul_le_mul_of_nonneg_left habs hp.le
    _ = _ := by rw [mul_add, e]; ring

/-- Summability of `q ↦ (a₀+ρ_q)^{-β}log(a₀+ρ_q)` for `2β > d`. -/
lemma summable_rpow_log_fold {a₀ β h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β) (hh : 0 < h)
    (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => (a₀ + nsq (ω + (2 * π / h) • intVec q)) ^ (-β) *
      Real.log (a₀ + nsq (ω + (2 * π / h) • intVec q)) := by
  set ε := (2 * β - d) / 4 with hεdef
  have hε : 0 < ε := by simp only [ε]; linarith
  have hβ' : (d : ℝ) < 2 * (β - ε) := by simp only [ε]; linarith
  refine Summable.of_norm_bounded
    (((summable_rpow_fold ha hβ hh ω).mul_left |Real.log a₀|).add
      ((summable_rpow_fold ha hβ' hh ω).mul_left ε⁻¹)) fun q => ?_
  rw [Real.norm_eq_abs]
  exact abs_rpow_mul_log_le ha (by linarith [nsq_nonneg (ω + (2 * π / h) • intVec q)]) hε

lemma matL_differentiableAt (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (ω : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y => matL (d := d) y ω) (matX0 τ₀ a₀ β₀) :=
  (((matern_assF (τ₀ := τ₀) (β₀ := β₀) hd ha).smooth ω).contDiffAt
    ((matU_isOpen a₀ β₀).mem_nhds (matX0_mem ha))).differentiableAt (by norm_num)

/-- **The centred folded scores of the Matérn jet are the symbols `sSymb` of `thm:gammaS`.** -/
theorem centSym_matL (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h)
    (a : Fin 3) (ω : Fin d → ℝ) :
    centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω = sSymb a₀ β₀ h ω a := by
  have hdiff := fun η => matL_differentiableAt (τ₀ := τ₀) (β₀ := β₀) hd ha (d := d) η
  have hLS : ∀ x ω, matL (d := d) x ω = x.1 + matL (0, x.2) ω := matL_logScale
  have hE := Real.exp_pos τ₀
  set S0 := ∑' q : Fin d → ℤ, (a₀ + rhoH h ω q) ^ (-β₀) with hS0
  have hS0pos : 0 < S0 := by
    obtain ⟨c, C, hc, hC, hb⟩ := assE_sup (matern_assE (τ₀ := 0) ha hβ (d := d))
    have hpos := foldSum_pos_of_pos (h := h) (f := fun η => (a₀ + nsq η) ^ (-β₀))
      (fun η => by have := nsq_nonneg η; positivity) (C := C) (s := 2 * β₀) (fun η => by
        have := (hb η).2
        rw [(matL_scores 0 a₀ β₀ ha η).1, Real.exp_zero, one_mul] at this
        simpa [matX0] using this) hβ hh ω
    unfold foldSum at hpos
    simpa only [nsq_fold] using hpos
  have hden : foldSum h (fun η => Real.exp (matL (matX0 τ₀ a₀ β₀) η)) ω = Real.exp τ₀ * S0 := by
    unfold foldSum
    simp_rw [fun η => (matL_scores τ₀ a₀ β₀ ha (d := d) η).1, nsq_fold]
    rw [tsum_mul_left]
  unfold centSym
  rw [hden]
  fin_cases a
  · -- `τ`
    show foldSum h (fun η => Real.exp (matL (matX0 τ₀ a₀ β₀) η) *
      pd matL (matX0 τ₀ a₀ β₀) (centLin h (EuclideanSpace.single (0 : Fin (1 + 2)) 1)) η) ω / _ = sSymb a₀ β₀ h ω 0
    simp_rw [pd_centLin_tau (hdiff _) hLS, mul_one]
    show foldSum h (fun η => Real.exp (matL (matX0 τ₀ a₀ β₀) η)) ω / _ = _
    rw [hden, div_self (by positivity)]; simp [sSymb]
  · -- `a`
    show foldSum h (fun η => Real.exp (matL (matX0 τ₀ a₀ β₀) η) *
      pd matL (matX0 τ₀ a₀ β₀) (centLin h (EuclideanSpace.single (Fin.succ (Fin.castSucc (0 : Fin 1))) 1)) η) ω /
        _ = sSymb a₀ β₀ h ω 1
    simp_rw [pd_centLin_theta (hdiff _) hLS]
    unfold foldSum
    simp_rw [fun η => (matL_scores τ₀ a₀ β₀ ha (d := d) η).2.1, nsq_fold]
    rw [tsum_mul_left, mul_div_mul_left _ _ hE.ne']
    simp [sSymb, hS0]
  · -- `β`
    show foldSum h (fun η => Real.exp (matL (matX0 τ₀ a₀ β₀) η) *
      pd matL (matX0 τ₀ a₀ β₀) (centLin h (EuclideanSpace.single (Fin.succ (Fin.last 1)) 1)) η) ω /
        _ = sSymb a₀ β₀ h ω 2
    simp_rw [pd_centLin_beta (hdiff _) hLS, mul_add]
    unfold foldSum
    have hs1 := (summable_rpow_log_fold (h := h) ha hβ hh ω).mul_left (-Real.exp τ₀)
    have hs2 := (summable_rpow_fold (h := h) ha hβ hh ω).mul_left (Real.exp τ₀ * (2 * Real.log (1 / h)))
    simp_rw [fun η => (matL_scores τ₀ a₀ β₀ ha (d := d) η).2.2, fun η => (matL_scores τ₀ a₀ β₀ ha (d := d) η).1]
    rw [Summable.tsum_add (by convert hs1 using 1; funext q; ring) (by convert hs2 using 1; funext q; ring)]
    simp_rw [nsq_fold]
    rw [tsum_mul_left, show (fun q => Real.exp τ₀ * (a₀ + rhoH h ω q) ^ (-β₀) * (2 * Real.log (1 / h))) =
      fun q => (Real.exp τ₀ * (2 * Real.log (1 / h))) * (a₀ + rhoH h ω q) ^ (-β₀) by funext q; ring,
      tsum_mul_left]
    simp only [sSymb, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← hS0]
    field_simp

/-- `C_h = C_h^0` (`gridCube`) is the cell `cellH` of `thm:gammaS`. -/
lemma gridCube_zero_eq_cellH (h : ℝ) : gridCube (d := d) h 0 = cellH d h := by
  ext ω; simp [gridCube, cellH, neg_div]

/-- `J_h` of `thm:infoS` (`p3JmatS` of the centred scores) is the Whittle information `Jh` of `thm:gammaS`. -/
theorem p3JmatS_matL (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (V : ℝ) (n : ℕ) (a b : Fin 3) :
    p3JmatS h (fun n a => centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a) (V / (2 * π) ^ d) n a b =
      Jh d V a₀ β₀ (h n) a b := by
  simp only [p3JmatS, Jh, Matrix.of_apply, gridCube_zero_eq_cellH]
  simp_rw [centSym_matL hd ha hβ (hh n)]
  ring

/-- The envelopes of `thm:infoS` are dominated on `C_h` by those of `thm:gammaS`: `(M^h_a)² ≤ (1+d)²·matEnv²`. -/
lemma centEnv_sq_le_matEnv_sq (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ cellH d h)
    (a : Fin 3) :
    centEnv (p := 1) (fun _ => (2 : ℝ)) h a ω ^ 2 ≤ (1 + d) ^ 2 * matEnv h ω a ^ 2 := by
  have hn : ‖ω‖ ≤ π / h := by
    rw [← gridCube_zero_eq_cellH] at hω
    have := (mem_gridCube (d := d) (h := h) (δ := 0) (by simp; positivity)).1 hω; simpa using this
  have hinf : Metric.infDist ω (dualLattice h) = ‖ω‖ := by
    have := infDist_dualLattice_eq hh ω 0 (by simpa using hn); simpa using this
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he1 := norm_le_eNorm ω
  have he2 := eNorm_le_sqrt_mul_norm ω
  have hsd : √(d : ℝ) ≤ d := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hsd1 : 1 ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; exact hd1
  have hno := norm_nonneg ω
  have hK : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  fin_cases a
  · show (1 : ℝ) ^ 2 ≤ (1 + d) ^ 2 * 1 ^ 2
    simpa using hK
  · show mEnv h 2 ω ^ 2 ≤ (1 + d) ^ 2 * Partials19b.wEnv 2 ω ^ 2
    have hm : mEnv h 2 ω = ((1 + ‖ω‖) ^ 2)⁻¹ := by
      unfold mEnv; rw [hinf, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hm, wEnv_two]
    set e := Partials19b.eNorm ω
    have h1 : 1 + e ≤ √(d : ℝ) * (1 + ‖ω‖) := by nlinarith
    have hp : 0 < 1 + ‖ω‖ := by linarith
    have hq : 0 < 1 + e := by linarith
    have key : (1 + e) ^ 2 ≤ ((1 : ℝ) + d) * (1 + ‖ω‖) ^ 2 := by
      have := pow_le_pow_left₀ hq.le h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at this
      nlinarith [sq_nonneg (1 + ‖ω‖)]
    have hle : ((1 + ‖ω‖) ^ 2)⁻¹ ≤ ((1 : ℝ) + d) * ((1 + e) ^ 2)⁻¹ := by
      calc ((1 + ‖ω‖) ^ 2)⁻¹ = (1 + e) ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ * ((1 + e) ^ 2)⁻¹ := by field_simp
        _ ≤ ((1 : ℝ) + d) * (1 + ‖ω‖) ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ * ((1 + e) ^ 2)⁻¹ := by gcongr
        _ = ((1 : ℝ) + d) * ((1 + e) ^ 2)⁻¹ := by field_simp
    have h0 : 0 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
    calc (((1 + ‖ω‖) ^ 2)⁻¹) ^ 2 ≤ (((1 : ℝ) + d) * ((1 + e) ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = _ := by ring
  · show LambdaBar h (dualLattice h) ω ^ 2 ≤ (1 + d) ^ 2 * lamEnv h ω ^ 2
    have hx : 0 < h * (1 + ‖ω‖) := by positivity
    have hy : 0 < h * (1 + Partials19b.eNorm ω) := by have := eNorm_nonneg ω; positivity
    have hxy : h * (1 + ‖ω‖) ≤ h * (1 + Partials19b.eNorm ω) := mul_le_mul_of_nonneg_left (by linarith) hh.le
    have hdiff : Real.log (h * (1 + Partials19b.eNorm ω)) - Real.log (h * (1 + ‖ω‖)) ≤ (d : ℝ) := by
      rw [← Real.log_div hy.ne' hx.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hx]
      have : 1 + Partials19b.eNorm ω ≤ √(d : ℝ) * (1 + ‖ω‖) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hh.le]
    have hlog : Real.log (h * (1 + ‖ω‖)) ≤ Real.log (h * (1 + Partials19b.eNorm ω)) := Real.log_le_log hx hxy
    have hLB : LambdaBar h (dualLattice h) ω ≤ ((1 : ℝ) + d) * lamEnv h ω := by
      unfold LambdaBar lamEnv; rw [hinf]
      have : |Real.log (h * (1 + ‖ω‖))| ≤ |Real.log (h * (1 + Partials19b.eNorm ω))| + (d : ℝ) := by
        rw [abs_le]; constructor
        · have := neg_abs_le (Real.log (h * (1 + Partials19b.eNorm ω))); linarith
        · have := le_abs_self (Real.log (h * (1 + Partials19b.eNorm ω))); linarith
      have h0 := abs_nonneg (Real.log (h * (1 + Partials19b.eNorm ω)))
      nlinarith
    have h0 : 0 ≤ LambdaBar h (dualLattice h) ω := zero_le_one.trans (one_le_LambdaBar _ _ _)
    calc LambdaBar h (dualLattice h) ω ^ 2 ≤ (((1 : ℝ) + d) * lamEnv h ω) ^ 2 := pow_le_pow_left₀ h0 hLB 2
      _ = _ := by ring

/-- **The first part of Assumption G in the form of `thm:infoS`**, for the Matérn jet, for all small `h`. -/
theorem matern_hG (hd : 4 ≤ d) {τ₀ a₀ β₀ Dv : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) (hDv : 0 < Dv) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < h₀ → ∀ a : Fin 3,
      ∫ ω in gridCube (d := d) h 0, centEnv (p := 1) (fun _ => (2 : ℝ)) h a ω ^ 2 ≤
        C * (Dv / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) h 0, centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω *
            centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω) := by
  obtain ⟨C, hC⟩ := matern_growth (d := d) (by omega) hDv hβ ha
  obtain ⟨h₀, hh₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hC
  refine ⟨h₀, hh₀, (1 + d) ^ 2 * C, fun h hh hlt a => ?_⟩
  obtain ⟨hint, hle⟩ := hsub ⟨hh, hlt⟩ a
  have hJ : Dv / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) h 0,
      centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω =
        Jh d Dv a₀ β₀ h a a := by
    simp only [Jh, Matrix.of_apply, gridCube_zero_eq_cellH]
    simp_rw [centSym_matL hd ha hβ hh]
    ring
  rw [hJ, gridCube_zero_eq_cellH]
  have hcont : Continuous fun ω => centEnv (d := d) (p := 1) (fun _ => (2 : ℝ)) h a ω ^ 2 :=
    (continuous_centEnv hh a).pow 2
  calc ∫ ω in cellH d h, centEnv (p := 1) (fun _ => (2 : ℝ)) h a ω ^ 2
      ≤ ∫ ω in cellH d h, (1 + d) ^ 2 * matEnv h ω a ^ 2 :=
        setIntegral_mono_on (hcont.continuousOn.integrableOn_compact isCompact_Icc) (hint.const_mul _)
          measurableSet_Icc fun ω hω => centEnv_sq_le_matEnv_sq (by omega) hh hω a
    _ = (1 + d) ^ 2 * ∫ ω in cellH d h, matEnv h ω a ^ 2 := integral_const_mul _ _
    _ ≤ (1 + d) ^ 2 * (C * Jh d Dv a₀ β₀ h a a) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

/-- `(c_D/2)∫_{C_h}s_a² = J_{h,aa}` for the Matérn jet. -/
lemma centJ_matL (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h)
    (V : ℝ) (a : Fin 3) :
    V / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) h 0,
      centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) h a ω =
        Jh d V a₀ β₀ h a a := by
  simp only [Jh, Matrix.of_apply, gridCube_zero_eq_cellH]
  simp_rw [centSym_matL hd ha hβ hh]
  ring

/-- The threshold `h₀` below which the first part of Assumption G holds in the form of `thm:infoS`. -/
noncomputable def maternH0 (hd : 4 ≤ d) (τ₀ : ℝ) {a₀ β₀ Dv : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (hDv : 0 < Dv) : ℝ :=
  (matern_hG hd (τ₀ := τ₀) ha hβ hDv).choose

lemma maternH0_pos (hd : 4 ≤ d) (τ₀ : ℝ) {a₀ β₀ Dv : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (hDv : 0 < Dv) : 0 < maternH0 hd τ₀ ha hβ hDv :=
  (matern_hG hd (τ₀ := τ₀) ha hβ hDv).choose_spec.1

/-- The hypothesis `hG` of `P3_thm_infoS'` / `P3_thm_onestepS_paper` for the Matérn jet, along any spacings
`0 < h_n < h₀`. -/
theorem matern_hG_seq (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {Dd : Set E}
    (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0) :
    ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv (p := 1) (fun _ => (2 : ℝ)) (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a ω *
          centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a ω) := by
  obtain ⟨C, hC⟩ := (matern_hG hd (τ₀ := τ₀) ha hβ hDd0).choose_spec.2
  exact ⟨C, fun n a => hC (h n) (hh n) (hh₀ n) a⟩

lemma rpow_neg_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = 1 / √x := by
  rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx, one_div, one_div]

/-- The second part of Assumption G in the form of `thm:infoS`: `Δ_hJ_hΔ_h → Γ` with `Δ_h = centDelta`, from
the limit part of `AssG` for `Jh`. -/
theorem matern_hG2 (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) {Dd : Set E}
    {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlim : ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) → ∀ a b,
      Tendsto (fun n => 1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a a) *
        Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a b *
          (1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) b b))) atTop (𝓝 (Γ a b)))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => P3norm (fun a => centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h n a)
      (p3JmatS h (fun n a => centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a)
        ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ) := by
  have hT : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  refine (hlim h hh hT a b).congr fun n => ?_
  have hJ0 : ∀ c, 0 ≤ Jh d (volume (closure Dd)).toReal a₀ β₀ (h n) c c := fun c => by
    rw [← centJ_matL hd (τ₀ := τ₀) ha hβ (hh n)]
    exact mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
  rw [P3norm_apply, p3JmatS_matL hd ha hβ hh]
  unfold centDelta
  rw [centJ_matL hd ha hβ (hh n), centJ_matL hd ha hβ (hh n), rpow_neg_half_eq (hJ0 a), rpow_neg_half_eq (hJ0 b)]

section Main

variable {r : ℕ}

/-- **`thm:grid`(c), part (a) with the smoothness unknown, on the Matérn grid model (`d ≥ 4`)**: for the Matérn jet
`ϑ = (τ, a, β)` (`log f = τ - β log(a+|ω|²)`, `a₀ > 0`, `β₀ > d/2`) in centred coordinates (`centModel`, `τ^c`),
the Fisher information `I_h` of the grid data `G_h = hℤ^d ∩ D` and the Whittle information `J_h = Jh`
(`|D̄|/(2(2π)^d)∫_{C_h}ss^⊤`) satisfy `Δ_h(I_h - J_h)Δ_h → 0`, `Δ_h = diag(J_h)^{-1/2}`. Assumptions E–G are
derived (`matern_assE`, `matern_assF`, `matern_hG_seq`). -/
theorem matern_infoS (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0)
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0 - Jh d (volume (closure Dd)).toReal a₀ β₀ (h n)))
      atTop (𝓝 0) := by
  intro Mo
  have := P3_thm_infoS' (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale (by omega) N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid (matern_hG_seq hd ha hβ hDd0 hh hh₀) Aₜ
  refine this.congr fun n => ?_
  congr 2
  ext a b
  exact p3JmatS_matL hd ha hβ hh _ n a b

/-- **`thm:grid`(c)(a), with the limit**: under the limit part of Assumption G (`Δ_hJ_hΔ_h → Γ`), also
`Δ_hI_hΔ_h → Γ`, so the asymptotic variances are explicit. -/
theorem matern_infoS_limit (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlim : ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) → ∀ a b,
      Tendsto (fun n => 1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a a) *
        Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a b *
          (1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) b b))) atTop (𝓝 (Γ a b)))
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0)) atTop (𝓝 Γ) := by
  intro Mo
  have h1 := P3_thm_infoS' (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale (by omega) N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid (matern_hG_seq hd ha hβ hDd0 hh hh₀) Aₜ
  have h2 := matern_hG2 hd (τ₀ := τ₀) ha hβ hlim hh htend
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [P3norm_sub]
  exact sub_add_cancel _ _

/-- **`thm:grid`(c)(b) on the Matérn grid model, generic `Γ`**: the centred one-step estimator from a pilot
`O_P(Δ_h)` (with `Î = I_h` or `J_h` at the pilot) is efficient, given the limit part of Assumption G. -/
theorem matern_onestepS_of (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlim : ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) → ∀ a b,
      Tendsto (fun n => 1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a a) *
        Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) a b *
          (1 / √(Jh d (volume (closure Dd)).toReal a₀ β₀ (hs n) b b))) atTop (𝓝 (Γ a b)))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (1 + 2) 0 (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (1 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (1 + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
        (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
        (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
        hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_onestepS_paper (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale (by omega) N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid (matern_hG_seq hd ha hβ hDd0 hh hh₀) (matern_hG2 hd ha hβ hlim hh htend) hΓ A

/-- **`thm:grid`(c)(b) on the Matérn grid model, `d ≥ 5`** (`cor:matern`(c), `ν` unknown): the centred one-step
estimator is efficient, `Γ = gramLim d β₀` (Assumption G from `gammaS_b_d5_full`). -/
theorem matern_onestepS_d5 (hd5 : 5 ≤ d) (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0)
    (A : P3Atoms (1 + 2) 0 (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (1 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (1 + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
        (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
        (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
        hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 (gramLim d β₀)⁻¹)) := by
  have hG := (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2
  exact matern_onestepS_of hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hh₀
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) hG.posDef A

/-- **`thm:grid`(c)(b) on the Matérn grid model, `d = 4`** (`cor:matern`(b), `ν` unknown): the centred one-step
estimator is efficient, `Γ = gamma4 ρ₀` (Assumption G from `gammaS_b_d4_full`). -/
theorem matern_onestepS_d4 (hd : 4 ≤ 4) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0)
    (A : P3Atoms (1 + 2) 0 (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M := centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (1 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (1 + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
        (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
        (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
        hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 (gamma4 (rho0 4 β₀))⁻¹)) := by
  have hG := (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1
  exact matern_onestepS_of hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hh₀
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) hG.posDef A

/-- `thm:grid`(c)(a), `d ≥ 5`: `Δ_hI_hΔ_h → gramLim d β₀`. -/
theorem matern_infoS_limit_d5 (hd5 : 5 ≤ d) (hd : 4 ≤ d) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0)
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd matL (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0)) atTop (𝓝 (gramLim d β₀)) := by
  have hG := (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2
  exact matern_infoS_limit hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hh₀
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) Aₜ

/-- `thm:grid`(c)(a), `d = 4`: `Δ_hI_hΔ_h → gamma4 ρ₀`. -/
theorem matern_infoS_limit_d4 (hd : 4 ≤ 4) {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh₀ : ∀ n, h n < maternH0 hd τ₀ ha hβ hDd0)
    (Aₜ : P3Atoms (1 + 2) r (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.N) :
    let Mo := (centModel (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
      (matU_convex a₀ β₀) (matX0_mem ha) matL_logScale N η0 (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos (matern_assF hd ha) (by omega) hh hh1 hDd0 (matern_hG_seq hd ha hβ hDd0 hh hh₀)) hh hh1
      hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0)) atTop (𝓝 (gamma4 (rho0 4 β₀))) := by
  have hG := (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1
  exact matern_infoS_limit hd ha hβ N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hh₀
    (fun hs hpos hT a b => hG.limit hs hpos hT a b) Aₜ

end Main

end MLEJets.Bridge.MaternInfoS
