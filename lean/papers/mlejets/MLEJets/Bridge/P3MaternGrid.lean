import MLEJets.Bridge.P3GridBPaperH
import MLEJets.Bridge.P3OneStepNuisPaperH
import GaussianLean.Elementary.MaternKernel
import MLEJets.Bridge.P3FoldCovN
import MLEJets.GridEnvLambda

/-!
# The Matérn model on grids, `d ≤ 3`, known smoothness: an instance of the hypotheses of `thm:grid`(b),(d)

`cor:matern`(a) (`paper/sections/part1.tex`), known `ν`: `f = C_ν φ (α² + |ω|²)^{-ν-d/2}`, `φ = σ²α^{2ν}`. The jet
coordinate is `ϑ = log(C_ν φ)` (`log φ` up to the known shift `log C_ν`, which changes neither the information nor the
asymptotic variance) and the nuisance is the range `α`, ranging over a compact interval `H = [c-ρ, c+ρ] ⊂ (0,∞)`
(the closed ball of radius `ρ` about `c` in `ℝ¹`). The jet parameter set is `U = {ϑ : L < ϑ < R}`.

* `MaternParams`, `MaternParams.model`: the model as a `P3FoldModelABH 1 1 d` (Assumptions A–B on `U × H`, with
  `γ = 0`, `s = 2ν+d`, `d_ϑ f = ∂²_ϑ f = f`).
* `MaternParams.assBC2H`, `.assB2`, `.evenH`, `.assHi` (`d ≤ 3`: `γ' = 2 > d/2`), `.hC1`, `.hC2` (`Γ = 1`),
  `.hAssD`: every hypothesis of `P3FoldModelABH.P3_thm_grid_b_paper_H` and `P3_thm_onestep_nuis_paper` that is a
  property of `f`, derived for the Matérn density.
* `MaternParams.Jmat_eq`: the Whittle information `J_h = |D̄|/(2h^d)` (`= n/2` to first order).
* **`MaternParams.matern_grid_a`**: `thm:grid`(a) on the Matérn grid model (any `d ≥ 1`): `Δ_h(I_h - J_h)Δ_h → 0`.
* **`MaternParams.matern_grid_b`**: `thm:grid`(b) / `cor:matern`(a), known `ν`, on the Matérn grid model: the maximum
  likelihood estimator of `ϑ = log(C_νφ)`, with the range fixed at any `α* ∈ H` or maximised jointly over `H`, is
  `ϑ₀ + Δₙ(N(0,1) + o_P(1))`, `Δₙ² = 2h^d/|D̄|`, under every true range `α₀ ∈ H`.
* **`MaternParams.matern_onestep`**: `thm:grid`(d) on the same model: the one-step estimator from a pilot `O_P(Δₙ)`
  statistic of the grid data.

Kept hypotheses: the design (`D` bounded, measurable, `|D̄| > 0`, `|∂D| = 0`, grid `D ∩ hℤ^d`, `h → 0`), the box
`[lo, hi] ⊂ U` around `ϑ₀` of the maximisation, and for the one-step estimator the pilot (`O_P(Δₙ)`, the spectral
moment estimator of the paper).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge.MaternGrid

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The Matérn density** `e^ϑ (α² + |ω|²)^{-ν-d/2}` at `(ϑ, α)` (`ϑ = log(C_νφ)`). -/
noncomputable def maternF (ν : ℝ) (p : P3Vec 1 × P3Vec 1) (ω : Fin d → ℝ) : ℝ :=
  exp (p.1.ofLp 0) * maternKernel (ν + d / 2) (p.2.ofLp 0) ω

/-- `|v₀ - c₀| ≤ ‖v - c‖` in `ℝ¹`. -/
lemma abs_coord_sub_le (v c : P3Vec 1) : |v.ofLp 0 - c.ofLp 0| ≤ ‖v - c‖ := by
  have := PiLp.norm_apply_le (v - c) 0
  simpa [Real.norm_eq_abs] using this

/-- `‖v‖ = |v₀|` in `ℝ¹`. -/
lemma norm_eq_abs_coord (v : P3Vec 1) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

/-- The parameters of the Matérn grid model. -/
structure MaternParams (d : ℕ) where
  ν : ℝ
  ν_pos : 0 < ν
  ϑ0 : P3Vec 1
  η0 : P3Vec 1
  /-- centre and radius of `H`, and of the open neighbourhood `H'` of `ass:H`(i) -/
  c : P3Vec 1
  ρ : ℝ
  ρ' : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < ρ'
  ρ'_lt : ρ' < c.ofLp 0
  η0_mem : η0 ∈ Metric.closedBall c ρ
  L : ℝ
  R : ℝ
  L_lt : L < ϑ0.ofLp 0
  lt_R : ϑ0.ofLp 0 < R
  N : ℕ → ℕ
  h : ℕ → ℝ
  m : ∀ n, Fin (N n) → (Fin d → ℤ)
  Δ : ℕ → Fin 1 → ℝ
  Δ_pos : ∀ n a, 0 < Δ n a
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  hm : ∀ n, Function.Injective (m n)

namespace MaternParams

variable (P : MaternParams d)

/-- `p = ν + d/2`. -/
noncomputable def pw : ℝ := P.ν + d / 2

lemma pw_nonneg : 0 ≤ P.pw := by unfold pw; have := P.ν_pos; positivity

/-- `a' = c - ρ' > 0`, `b' = c + ρ'`: `H' ⊆ (a', b')`. -/
noncomputable def a' : ℝ := P.c.ofLp 0 - P.ρ'
noncomputable def b' : ℝ := P.c.ofLp 0 + P.ρ'

lemma a'_pos : 0 < P.a' := by unfold a'; linarith [P.ρ'_lt]

/-- `U = {ϑ : L < ϑ < R}`. -/
def U : Set (P3Vec 1) := {t | t.ofLp 0 ∈ Ioo P.L P.R}

lemma U_open : IsOpen P.U :=
  isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))

lemma U_convex : Convex ℝ P.U := by
  intro x hx y hy a b ha hb hab
  simp only [U, mem_ofPred_eq, mem_Ioo] at hx hy ⊢
  have e : (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 := by simp
  rw [e]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left (x.ofLp 0 - P.L) (y.ofLp 0 - P.L)) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (x.ofLp 0 - P.L) (y.ofLp 0 - P.L)) hb
    have h3 : 0 < min (x.ofLp 0 - P.L) (y.ofLp 0 - P.L) := lt_min (by linarith) (by linarith)
    have h4 : a * x.ofLp 0 + b * y.ofLp 0 - P.L = a * (x.ofLp 0 - P.L) + b * (y.ofLp 0 - P.L) := by
      have : P.L = (a + b) * P.L := by rw [hab, one_mul]
      linear_combination -this
    have h5 : a * min (x.ofLp 0 - P.L) (y.ofLp 0 - P.L) + b * min (x.ofLp 0 - P.L) (y.ofLp 0 - P.L) =
        min (x.ofLp 0 - P.L) (y.ofLp 0 - P.L) := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left (P.R - x.ofLp 0) (P.R - y.ofLp 0)) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (P.R - x.ofLp 0) (P.R - y.ofLp 0)) hb
    have h3 : 0 < min (P.R - x.ofLp 0) (P.R - y.ofLp 0) := lt_min (by linarith) (by linarith)
    have h4 : P.R - (a * x.ofLp 0 + b * y.ofLp 0) = a * (P.R - x.ofLp 0) + b * (P.R - y.ofLp 0) := by
      have : P.R = (a + b) * P.R := by rw [hab, one_mul]
      linear_combination this
    have h5 : a * min (P.R - x.ofLp 0) (P.R - y.ofLp 0) + b * min (P.R - x.ofLp 0) (P.R - y.ofLp 0) =
        min (P.R - x.ofLp 0) (P.R - y.ofLp 0) := by rw [← add_mul, hab, one_mul]
    linarith

lemma mem_H' {e : P3Vec 1} (he : e ∈ Metric.ball P.c P.ρ') : P.a' < e.ofLp 0 ∧ e.ofLp 0 < P.b' := by
  have h1 := abs_coord_sub_le e P.c
  rw [Metric.mem_ball, dist_eq_norm] at he
  have := abs_lt.1 (h1.trans_lt he)
  unfold a' b'; constructor <;> linarith [this.1, this.2]

lemma mem_H {e : P3Vec 1} (he : e ∈ Metric.closedBall P.c P.ρ) : P.a' < e.ofLp 0 ∧ e.ofLp 0 < P.b' :=
  P.mem_H' (Metric.closedBall_subset_ball P.ρ_lt he)

lemma abs_H {e : P3Vec 1} (he : e ∈ Metric.closedBall P.c P.ρ) : P.a' ≤ |e.ofLp 0| ∧ |e.ofLp 0| ≤ P.b' := by
  have h := P.mem_H he; have := P.a'_pos
  rw [abs_of_pos (by linarith [h.1])]; exact ⟨h.1.le, h.2.le⟩

/-- the derivative of `τ ↦ f(p + τ e_a)` (`ϑ`-direction) -/
lemma hasDeriv_ϑ (p : P3Vec 1 × P3Vec 1) (a : Fin 1) (ω : Fin d → ℝ) :
    HasDerivAt (fun τ : ℝ => maternF P.ν (p + τ • ((EuclideanSpace.single a 1 : P3Vec 1), (0 : P3Vec 1))) ω)
      (maternF P.ν p ω) 0 := by
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  have e : (fun τ : ℝ => maternF P.ν (p + τ • ((EuclideanSpace.single 0 1 : P3Vec 1), (0 : P3Vec 1))) ω) =
      fun τ => exp (p.1.ofLp 0 + τ) * maternKernel (P.ν + d / 2) (p.2.ofLp 0) ω := by
    ext τ; simp [maternF]
  rw [e]
  have h := (((hasDerivAt_id (0 : ℝ)).const_add (p.1.ofLp 0)).exp).mul_const
    (maternKernel (P.ν + d / 2) (p.2.ofLp 0) ω)
  simpa [maternF] using h

/-- **The Matérn grid model** as a `P3FoldModelABH 1 1 d`. -/
noncomputable def model : P3FoldModelABH 1 1 d where
  N := P.N
  ϑ0 := P.ϑ0
  η0 := P.η0
  Δ := P.Δ
  noise := none
  h := P.h
  m := P.m
  U := P.U
  H := Metric.closedBall P.c P.ρ
  fθ := maternF P.ν
  dθ p _ := maternF P.ν p
  d2θ p _ _ := maternF P.ν p
  γ _ := 0
  c := exp P.L * max (P.b' ^ 2) 1 ^ (-P.pw)
  C := exp P.R * (min (P.a' ^ 2) 1 / 2) ^ (-P.pw)
  A := 1
  s := 2 * P.pw
  hAB :=
    { c_pos := mul_pos (exp_pos _) (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _)
      A_nonneg := zero_le_one
      s_gt := by unfold pw; have := P.ν_pos; linarith
      γ_nonneg := fun _ => le_rfl
      lo := fun θ hθ ω => by
        obtain ⟨hU, hH⟩ := hθ
        have hb := P.abs_H hH
        have h1 := maternKernel_lo (d := d) P.pw_nonneg P.a'_pos hb.1 hb.2 ω
        have h2 : exp P.L ≤ exp (θ.1.ofLp 0) := exp_le_exp.2 hU.1.le
        show _ ≤ exp (θ.1.ofLp 0) * maternKernel (P.ν + d / 2) (θ.2.ofLp 0) ω
        rw [mul_assoc]
        exact mul_le_mul h2 h1 (by positivity) (exp_pos _).le
      hi := fun θ hθ ω => by
        obtain ⟨hU, hH⟩ := hθ
        have hb := P.abs_H hH
        have h1 := maternKernel_hi (d := d) P.pw_nonneg P.a'_pos hb.1 ω
        have h2 : exp (θ.1.ofLp 0) ≤ exp P.R := exp_le_exp.2 hU.2.le
        show exp (θ.1.ofLp 0) * maternKernel (P.ν + d / 2) (θ.2.ofLp 0) ω ≤ _
        rw [mul_assoc]
        exact mul_le_mul h2 h1
          (maternKernel_pos _ (abs_pos.1 (by linarith [P.a'_pos, hb.1])) ω).le (exp_pos _).le
      d1 := fun θ hθ a ω => by
        obtain ⟨hU, hH⟩ := hθ
        have hb := P.abs_H hH
        have hpos : 0 < maternF P.ν θ ω :=
          mul_pos (exp_pos _) (maternKernel_pos _ (abs_pos.1 (by linarith [P.a'_pos, hb.1])) ω)
        simp [abs_of_pos hpos]
      d2 := fun θ hθ a b ω => by
        obtain ⟨hU, hH⟩ := hθ
        have hb := P.abs_H hH
        have hpos : 0 < maternF P.ν θ ω :=
          mul_pos (exp_pos _) (maternKernel_pos _ (abs_pos.1 (by linarith [P.a'_pos, hb.1])) ω)
        simp [abs_of_pos hpos] }
  U_open := P.U_open
  ϑ0_mem := ⟨P.L_lt, P.lt_R⟩
  η0_mem := P.η0_mem
  hdiff := fun p _ a ω => P.hasDeriv_ϑ p a ω
  fθ_meas := fun p hp => by
    have hb := P.abs_H hp.2
    exact ((continuous_maternKernel _ (abs_pos.1 (by linarith [P.a'_pos, hb.1]))).const_mul _).measurable
  dθ_meas := fun p hp _ => by
    have hb := P.abs_H hp.2
    exact ((continuous_maternKernel _ (abs_pos.1 (by linarith [P.a'_pos, hb.1]))).const_mul _).measurable
  Δ_pos := P.Δ_pos
  hh := P.hh
  hh1 := P.hh1
  hm := P.hm

lemma f_pos_of {e : P3Vec 1} (he : P.a' < e.ofLp 0) (θ : P3Vec 1) (ω : Fin d → ℝ) :
    0 < maternF P.ν (θ, e) ω :=
  mul_pos (exp_pos _) (maternKernel_pos _ (by have := P.a'_pos; exact (by linarith : (0:ℝ) < e.ofLp 0).ne') ω)

/-- the `ϑ`-derivative in the coordinates `ℝ¹` -/
lemma hasFDeriv_t (p : (Fin 1 → ℝ) × P3Vec 1) (ω : Fin d → ℝ) :
    HasFDerivAt (fun t : Fin 1 → ℝ => maternF P.ν (WithLp.toLp 2 t, p.2) ω)
      (∑ a : Fin 1, maternF P.ν (WithLp.toLp 2 p.1, p.2) ω •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) a) p.1 := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) p.1).exp).mul_const
    (maternKernel (P.ν + d / 2) (p.2.ofLp 0) ω)
  have e1 : (fun t : Fin 1 → ℝ => maternF P.ν (WithLp.toLp 2 t, p.2) ω) =
      fun y => rexp (y 0) * maternKernel (P.ν + d / 2) (p.2.ofLp 0) ω := by
    ext t; simp [maternF]
  rw [e1]; refine h.congr_fderiv ?_
  ext v; simp [maternF]; ring

/-- **The `C²`-in-`ϑ` clause of Assumption B** for the Matérn model. -/
theorem assBC2H : P.model.AssBC2H where
  open_slice e := by
    by_cases he : e ∈ Metric.closedBall P.c P.ρ
    · have : {t : Fin 1 → ℝ | (t, e) ∈ P.model.ΘcH} = {t | t 0 ∈ Ioo P.L P.R} := by
        ext t
        show (WithLp.toLp 2 t ∈ P.U ∧ e ∈ Metric.closedBall P.c P.ρ) ↔ t 0 ∈ Ioo P.L P.R
        simp only [he, and_true]; rfl
      rw [this]; exact isOpen_Ioo.preimage (continuous_apply 0)
    · have : {t : Fin 1 → ℝ | (t, e) ∈ P.model.ΘcH} = ∅ := by
        ext t
        show (WithLp.toLp 2 t ∈ P.U ∧ e ∈ Metric.closedBall P.c P.ρ) ↔ False
        simp only [he, and_false]
      rw [this]; exact isOpen_empty
  d1 p _ ω := P.hasFDeriv_t p ω
  d2 p _ _ ω := P.hasFDeriv_t p ω
  cont2 e a b ω := by
    have : Continuous (fun t : Fin 1 → ℝ => maternF P.ν (WithLp.toLp 2 t, e) ω) := by
      unfold maternF; simp only [WithLp.ofLp_toLp]
      exact (continuous_exp.comp (continuous_apply 0)).mul continuous_const
    exact this.continuousOn

/-- the `ω`-gradient of the Matérn density -/
noncomputable def fω (p : P3Vec 1 × P3Vec 1) (ω : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  exp (p.1.ofLp 0) • maternKernelDω P.pw (p.2.ofLp 0) ω

/-- `A_ω = 3pd/min(a'²,1)` -/
noncomputable def Aω : ℝ := 3 * P.pw * d / min (P.a' ^ 2) 1

lemma Aω_nonneg : 0 ≤ P.Aω :=
  div_nonneg (by have := P.pw_nonneg; positivity) (le_min (by positivity) zero_le_one)

lemma hasFDeriv_ω (p : P3Vec 1 × P3Vec 1) (hp : p.2.ofLp 0 ≠ 0) (ω : Fin d → ℝ) :
    HasFDerivAt (maternF P.ν p) (P.fω p ω) ω :=
  (hasFDerivAt_maternKernel_ω P.pw hp ω).const_mul (exp (p.1.ofLp 0))

lemma norm_fω_le (p : P3Vec 1 × P3Vec 1) (hp : P.a' ≤ |p.2.ofLp 0|) (ω : Fin d → ℝ) :
    ‖P.fω p ω‖ ≤ P.Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * maternF P.ν p ω := by
  rw [fω, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have := norm_maternKernelDω_le P.pw_nonneg P.a'_pos hp ω
  calc exp (p.1.ofLp 0) * ‖maternKernelDω P.pw (p.2.ofLp 0) ω‖
      ≤ exp (p.1.ofLp 0) * (3 * P.pw * d / min (P.a' ^ 2) 1 * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ *
        maternKernel P.pw (p.2.ofLp 0) ω) := mul_le_mul_of_nonneg_left this (exp_pos _).le
    _ = _ := by unfold maternF Aω pw; ring

lemma abs_H_mem {p : P3Vec 1 × P3Vec 1} (hp : p ∈ P.model.U ×ˢ P.model.H) : P.a' ≤ |p.2.ofLp 0| :=
  (P.abs_H hp.2).1

lemma ne_H_mem {p : P3Vec 1 × P3Vec 1} (hp : p ∈ P.model.U ×ˢ P.model.H) : p.2.ofLp 0 ≠ 0 :=
  abs_pos.1 (lt_of_lt_of_le P.a'_pos (P.abs_H_mem hp))

/-- **(B2) of Assumption B** for the Matérn model. -/
theorem assB2 : P.model.P3AssB2OnH (fun p => P.fω p) (fun p _ => P.fω p) P.Aω where
  Aω_nonneg := P.Aω_nonneg
  hf p hp η := P.hasFDeriv_ω p (P.ne_H_mem hp) η
  hf' p hp η := P.norm_fω_le p (P.abs_H_mem hp) η
  hd p hp a η := P.hasFDeriv_ω p (P.ne_H_mem hp) η
  hd' p hp a η := by
    show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
    rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le p (P.abs_H_mem hp) η

/-- Evenness in `ω`. -/
theorem evenH : P.model.EvenH := fun p _ ω => by
  show maternF P.ν p (-ω) = maternF P.ν p ω
  unfold maternF; rw [maternKernel_neg]

/-- the `α`-derivative of the Matérn density -/
noncomputable def fη (p : P3Vec 1 × P3Vec 1) (ω : Fin d → ℝ) : P3Vec 1 →L[ℝ] ℝ :=
  (exp (p.1.ofLp 0) * maternKernelDα P.pw (p.2.ofLp 0) ω) • (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ)

/-- `C_N = 4pb'/min(a'²,1)` -/
noncomputable def CN : ℝ := 4 * P.pw * P.b' / min (P.a' ^ 2) 1

lemma norm_proj_le : ‖(EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using PiLp.norm_apply_le v 0

lemma hasFDeriv_η (θ : P3Vec 1) {e : P3Vec 1} (he : e.ofLp 0 ≠ 0) (ω : Fin d → ℝ) :
    HasFDerivAt (fun e' => maternF P.ν (θ, e') ω) (P.fη (θ, e) ω) e := by
  have h0 : HasDerivAt (fun t => maternKernel P.pw t ω) (maternKernelDα P.pw (e.ofLp 0) ω)
      ((EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ) e) := hasDerivAt_maternKernel_α P.pw he ω
  have h1 := (h0.comp_hasFDerivAt e (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).hasFDerivAt).const_mul
    (exp (θ.ofLp 0))
  have e1 : (fun e' => maternF P.ν (θ, e') ω) =
      fun y => rexp (θ.ofLp 0) * ((fun t => maternKernel P.pw t ω) ∘
        (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ)) y := by
    ext v; simp [maternF, pw]
  rw [e1]; refine h1.congr_fderiv ?_
  ext v; simp [fη, smul_smul]

lemma norm_fη_le {θ e : P3Vec 1} (he : e ∈ Metric.ball P.c P.ρ') (ω : Fin d → ℝ) :
    ‖P.fη (θ, e) ω‖ ≤ P.CN * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2:ℝ)) * maternF P.ν (θ, e) ω := by
  have hb := P.mem_H' he
  have h := abs_maternKernelDα_le (d := d) P.pw_nonneg P.a'_pos hb.1.le hb.2.le ω
  calc ‖P.fη (θ, e) ω‖ ≤ |exp (θ.ofLp 0) * maternKernelDα P.pw (e.ofLp 0) ω| * 1 := by
        rw [fη, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left norm_proj_le (abs_nonneg _)
    _ = exp (θ.ofLp 0) * |maternKernelDα P.pw (e.ofLp 0) ω| := by
        rw [mul_one, abs_mul, abs_of_pos (exp_pos _)]
    _ ≤ exp (θ.ofLp 0) * (4 * P.pw * P.b' / min (P.a' ^ 2) 1 * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2:ℝ)) *
          maternKernel P.pw (e.ofLp 0) ω) := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by unfold maternF CN pw; ring

/-- **`ass:H`(i) for the Matérn range** on `U × H'`, `H' = (c-ρ', c+ρ')`, `γ' = 2` (`d ≤ 3`). -/
theorem assHi (hd3 : d ≤ 3) :
    P.model.P3AssHi (Metric.ball P.c P.ρ') 2 P.CN (fun p => P.fη p) (fun p _ => P.fη p) where
  isOpen := Metric.isOpen_ball
  convex := convex_ball _ _
  γ'_gt := by have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
              linarith
  CN_nonneg := by
    have := P.pw_nonneg; have := P.a'_pos
    have hb : 0 < P.b' := by unfold b' a' at *; linarith [P.ρ'_lt, P.ρ_pos, P.ρ_lt]
    exact div_nonneg (by positivity) (le_min (by positivity) zero_le_one)
  U_convex := P.U_convex
  H_compact := isCompact_closedBall _ _
  H_sub := Metric.closedBall_subset_ball P.ρ_lt
  pos θ _ e he ω := P.f_pos_of (P.mem_H' he).1 θ ω
  C2 ω := by
    intro p hp
    have hne : (p.2.ofLp 0) ^ 2 + MaternKernel.sq ω ≠ 0 := by
      have := (P.mem_H' hp.2).1; have := P.a'_pos
      exact (base_pos (by linarith : (0:ℝ) < p.2.ofLp 0).ne' ω).ne'
    have hc1 : ContDiff ℝ 2 (fun p : P3Vec 1 × P3Vec 1 => p.1.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hc2 : ContDiff ℝ 2 (fun p : P3Vec 1 × P3Vec 1 => p.2.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hbase : ContDiffAt ℝ 2 (fun p : P3Vec 1 × P3Vec 1 => (p.2.ofLp 0) ^ 2 + MaternKernel.sq ω) p :=
      ((hc2.pow 2).add contDiff_const).contDiffAt
    have hr := (contDiffAt_rpow_const_of_ne (p := -(P.ν + d / 2)) hne).comp p hbase
    exact ((contDiff_exp.comp hc1).contDiffAt.mul hr).contDiffWithinAt
  hasDeriv_a θ _ e _ a ω := P.hasDeriv_ϑ (θ, e) a ω
  hasDeriv_fJ θ _ e he ω := P.hasFDeriv_η θ (by have := (P.mem_H' he).1; have := P.a'_pos; linarith) ω
  hasDeriv_dJ θ _ e he a ω := P.hasFDeriv_η θ (by have := (P.mem_H' he).1; have := P.a'_pos; linarith) ω
  bd_fJ θ _ e he ω := P.norm_fη_le he ω
  bd_dJ θ _ e he a ω := by
    show _ ≤ _ * (_ * (1 + _) ^ (-(0:ℝ))) * _
    rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fη_le he ω

/-! ## The information hypotheses `hC1`, `hC2` (`Γ = 1`) and identifiability `hAssD` -/

/-- `f_{h} > 0` on `U × H`. -/
lemma fold_pos (n : ℕ) {p : P3Vec 1 × P3Vec 1} (hp : p ∈ P.model.U ×ˢ P.model.H) (ω : Fin d → ℝ) :
    0 < foldSum (P.h n) (maternF P.ν p) ω := by
  have hs : (d : ℝ) < P.model.s := P.model.hAB.s_gt
  refine foldSum_pos_of_pos (C := P.model.C) (s := P.model.s) (fun η => ?_) (fun η => ?_) hs (P.hh n) ω
  · have hb := P.abs_H hp.2
    exact mul_pos (exp_pos _) (maternKernel_pos _ (abs_pos.1 (by linarith [P.a'_pos, hb.1])) η)
  · have h1 := P.model.hAB.hi p hp η
    have hC : 0 ≤ P.model.C := by
      show 0 ≤ exp P.R * (min (P.a' ^ 2) 1 / 2) ^ (-P.pw)
      have : 0 < min (P.a' ^ 2) 1 := lt_min (by have := P.a'_pos; positivity) one_pos
      positivity
    have hle : ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := by
      simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : E)
    have hs0 : 0 ≤ P.model.s := (Nat.cast_nonneg d).trans hs.le
    calc maternF P.ν p η = P.model.fθ p η := rfl
      _ ≤ _ := h1
      _ ≤ P.model.C * (1 + ‖η‖) ^ (-P.model.s) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hC

lemma mem0 : (P.ϑ0, P.η0) ∈ P.model.U ×ˢ P.model.H := ⟨P.model.ϑ0_mem, P.model.η0_mem⟩

/-- The score symbol of `ϑ = log(C_νφ)` is `1`. -/
lemma sym0_eq (n : ℕ) (a : Fin 1) (ω : Fin d → ℝ) : P.model.toAB.sym0 n a ω = 1 := by
  unfold P3FoldModelAB.sym0 p3Sym
  show foldSum (P.h n) (maternF P.ν (P.model.pH (P.ϑ0, P.η0))) ω /
    foldSum (P.h n) (maternF P.ν (P.model.pH (P.ϑ0, P.η0))) ω = 1
  rw [P3FoldModelABH.pH_of_mem _ P.model.η0_mem]
  exact div_self (P.fold_pos n P.mem0 ω).ne'

/-- **The Whittle information** `J_h = c_D/2 · (2π/h)^d`. -/
lemma Jmat_eq (cD : ℝ) (n : ℕ) (a b : Fin 1) : P.model.toAB.Jmat cD n a b = cD / 2 * (2 * π / P.h n) ^ d := by
  simp only [P3FoldModelAB.Jmat, Matrix.of_apply, P.sym0_eq, mul_one, setIntegral_const, smul_eq_mul,
    measureReal_def]
  rw [show P.model.toAB.h n = P.h n from rfl, MLEJets.volume_gridCube_zero (P.hh n)]

/-- With `c_D = |D̄|/(2π)^d`: `J_h = |D̄|/(2h^d)` (`= n/2` to first order, `n ≈ |D̄|h^{-d}`). -/
lemma Jmat_eq_paper (V : ℝ) (n : ℕ) (a b : Fin 1) :
    P.model.toAB.Jmat (V / (2 * π) ^ d) n a b = V / (2 * P.h n ^ d) := by
  rw [P.Jmat_eq]
  have := P.hh n; have := pi_pos
  rw [div_pow]; field_simp

lemma Jmat_pos {cD : ℝ} (hcD : 0 < cD) (n : ℕ) (a b : Fin 1) : 0 < P.model.toAB.Jmat cD n a b := by
  rw [P.Jmat_eq]; have := P.hh n; have := pi_pos; positivity

/-- **`hC2` with `Γ = 1`**: `Δ_hJ_hΔ_h = 1` for every `h`. -/
lemma normJ_eq_one {cD : ℝ} (hcD : 0 < cD) (n : ℕ) :
    P3norm ((P.model.toAB.withJNorm cD).Δ n) (P.model.toAB.Jmat cD n) = 1 := by
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  rw [P3norm_apply]
  show P.model.toAB.normD cD n 0 * _ * P.model.toAB.normD cD n 0 = _
  have hJ := P.Jmat_pos hcD n 0 0
  unfold P3FoldModelAB.normD
  rw [ite_eq_left hJ, Matrix.one_apply_eq]
  set J := P.model.toAB.Jmat cD n 0 0
  rw [mul_comm, ← mul_assoc, ← rpow_add hJ]
  rw [show (-(1:ℝ) / 2 + -1 / 2) = -1 by norm_num, rpow_neg_one, inv_mul_cancel₀ hJ.ne']

lemma hC2 {cD : ℝ} (hcD : 0 < cD) :
    Tendsto (fun n => P3norm ((P.model.toAB.withJNorm cD).Δ n) (P.model.toAB.Jmat cD n)) atTop (𝓝 1) := by
  simp only [P.normJ_eq_one hcD]; exact tendsto_const_nhds

/-- **`hC1`** (`γ = 0`: `∫_{C_h} m_0² = |C_h| ≤ (2/c_D) J_h`). -/
lemma hC1 {cD : ℝ} (hcD : 0 < cD) :
    ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (P.model.h n) 0, mEnv (P.model.h n) (P.model.γ a) ω ^ 2 ≤
      C * P.model.toAB.Jmat cD n a a := by
  refine ⟨2 / cD, fun n a => le_of_eq ?_⟩
  have h1 : ∀ ω : Fin d → ℝ, mEnv (P.model.h n) (P.model.γ a) ω ^ 2 = 1 := fun ω => by
    show mEnv _ 0 ω ^ 2 = 1
    unfold mEnv; simp
  simp only [h1, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [show P.model.h n = P.h n from rfl, MLEJets.volume_gridCube_zero (P.hh n), P.Jmat_eq]
  field_simp

/-- **`hAssD`** (identifiability on the box): `∫_{C_h}(f_{ϑ₀+Δu,h}/f_{ϑ₀,h} - 1)² ≥ c|u|²`. -/
lemma hAssD {cD : ℝ} (hcD : 0 < cD) {lo hi : Fin 1 → ℝ} :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec 1,
      P3FoldModelAB.InBox lo hi ((P.model.toAB.withJNorm cD).pt n u P.model.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (P.model.h n) : Set E),
        (foldE (P.model.h n) (P.model.fθ ((P.model.toAB.withJNorm cD).pt n u P.model.η0)) ω /
          foldE (P.model.h n) (P.model.fθ (P.model.ϑ0, P.model.η0)) ω - 1) ^ 2 := by
  set K := max (hi 0 - P.ϑ0.ofLp 0) (P.ϑ0.ofLp 0 - lo 0)
  refine ⟨2 * exp (-2 * K) / cD, 0, by positivity, Eventually.of_forall fun n u hbox => ?_⟩
  set δ := P.model.toAB.normD cD n 0
  set x := δ * u.ofLp 0
  have hJ := P.Jmat_pos hcD n 0 0
  -- the density along the path is `e^x f₀`
  have hf : P.model.fθ ((P.model.toAB.withJNorm cD).pt n u P.model.η0) =
      fun ω => exp x * P.model.fθ (P.model.ϑ0, P.model.η0) ω := by
    ext ω
    show maternF P.ν (P.ϑ0 + WithLp.toLp 2 (fun b => P.model.toAB.normD cD n b * u.ofLp b), P.η0) ω =
      exp x * maternF P.ν (P.ϑ0, P.η0) ω
    unfold maternF
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp]
    rw [exp_add]; ring
  have hratio : ∀ ω : E, foldE (P.model.h n) (P.model.fθ ((P.model.toAB.withJNorm cD).pt n u P.model.η0)) ω /
      foldE (P.model.h n) (P.model.fθ (P.model.ϑ0, P.model.η0)) ω = exp x := fun ω => by
    rw [hf]
    unfold foldE foldSum
    rw [tsum_mul_left]
    have hp := P.fold_pos n P.mem0 (WithLp.ofLp ω)
    unfold foldSum at hp
    exact mul_div_cancel_right₀ _ hp.ne'
  simp only [hratio]
  rw [show P.model.h n = P.h n from rfl, MLEJets.PcLower.Ch_eq_preimage (P.hh n)]
  rw [MLEJets.PcLower.setIntegral_ofLp (gridCube (d := d) (P.h n) 0) (fun _ => (exp x - 1) ^ 2)]
  rw [setIntegral_const, smul_eq_mul, measureReal_def, MLEJets.volume_gridCube_zero (P.hh n)]
  -- the box bound on `x`
  have hx : |x| ≤ K := by
    have h0 := hbox 0
    have e : ((P.model.toAB.withJNorm cD).pt n u P.model.η0).1.ofLp 0 = P.ϑ0.ofLp 0 + x := by
      show (P.ϑ0 + WithLp.toLp 2 (fun b => P.model.toAB.normD cD n b * u.ofLp b)).ofLp 0 = _
      simp [x, δ]
    rw [e] at h0
    rw [abs_le]; constructor
    · have := le_max_right (hi 0 - P.ϑ0.ofLp 0) (P.ϑ0.ofLp 0 - lo 0); linarith [h0.1]
    · have := le_max_left (hi 0 - P.ϑ0.ofLp 0) (P.ϑ0.ofLp 0 - lo 0); linarith [h0.2]
  have hexp := sq_exp_sub_one_ge hx
  -- `δ² = 1/J = 2/(c_D V)`
  have hV : 0 < (2 * π / P.h n) ^ d := by have := P.hh n; have := pi_pos; positivity
  have hδ2 : δ ^ 2 * (cD / 2 * (2 * π / P.h n) ^ d) = 1 := by
    have hJe := P.Jmat_eq cD n 0 0
    show (P.model.toAB.normD cD n 0) ^ 2 * _ = 1
    unfold P3FoldModelAB.normD; rw [ite_eq_left hJ, ← hJe, ← rpow_natCast, ← rpow_mul hJ.le]
    norm_num; rw [rpow_neg_one, inv_mul_cancel₀ hJ.ne']
  have hu : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by rw [norm_eq_abs_coord, sq_abs]
  rw [hu, sub_zero]
  have hx2 : x ^ 2 = δ ^ 2 * (u.ofLp 0) ^ 2 := by simp only [x]; ring
  rw [hx2] at hexp
  have key : 2 * exp (-2 * K) / cD * u.ofLp 0 ^ 2 =
      (2 * π / P.h n) ^ d * (exp (-2 * K) * (δ ^ 2 * u.ofLp 0 ^ 2)) := by
    have hVδ : (2 * π / P.h n) ^ d * δ ^ 2 = 2 / cD := by
      rw [eq_div_iff hcD.ne']; linear_combination 2 * hδ2
    rw [show (2 * π / P.h n) ^ d * (exp (-2 * K) * (δ ^ 2 * u.ofLp 0 ^ 2)) =
      exp (-2 * K) * u.ofLp 0 ^ 2 * ((2 * π / P.h n) ^ d * δ ^ 2) by ring, hVδ]
    ring
  rw [key]
  exact mul_le_mul_of_nonneg_left hexp hV.le

lemma hΘ {lo hi : Fin 1 → ℝ} (hL : P.L < lo 0) (hR : hi 0 < P.R) :
    ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ P.model.U := fun ϑ hb =>
  ⟨by linarith [(hb 0).1], by linarith [(hb 0).2]⟩

lemma interior_H_nonempty : (interior P.model.H).Nonempty :=
  ⟨P.c, by
    show P.c ∈ interior (Metric.closedBall P.c P.ρ)
    rw [interior_closedBall _ P.ρ_pos.ne']; exact Metric.mem_ball_self P.ρ_pos⟩

lemma cD_pos {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal) :
    0 < (volume (closure Dd)).toReal / (2 * π) ^ d := by
  have := pi_pos; positivity

/-- **`thm:grid`(b) / `cor:matern`(a), known `ν`, on the Matérn grid model (`1 ≤ d ≤ 3`)**: every hypothesis of
`P3FoldModelABH.P3_thm_grid_b_paper_H` on `f` is derived (`Γ = 1`, `Δₙ² = J_h⁻¹ = 2h^d/|D̄|` by `Jmat_eq_paper`).
For every range `α* ∈ H` at which the range is fixed, and for the joint maximiser over `H`: the maximum likelihood
estimator of `ϑ = log(C_νφ)` on the box satisfies the efficient expansion and `ûₙ ⇒ N(0,1)` under every true
range `α ∈ H` (for the fixed-range maximiser, when it is a statistic of the grid data). Kept: the design and the box. -/
theorem matern_grid_b (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    let M := P.model
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN P.CN)) A)
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1), Pm.IsMax Pm.L (M'.boxU lo hi) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1), Pm.IsMax Pm.L (M'.boxU lo hi) M.H uh eh →
      (Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))))) := by
  have hcD := cD_pos hDd0
  have h := P3FoldModelABH.P3_thm_grid_b_paper_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf hgrid
    P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs
    (P.hC2 hcD) Matrix.PosDef.one (P.hAssD hcD) (P.assHi hd3) (convex_closedBall _ _) P.interior_H_nonempty
  simp only [inv_one] at h
  exact h

/-- **`thm:grid`(d) on the Matérn grid model (`1 ≤ d ≤ 3`, known `ν`)**: the one-step estimator from a pilot
`ûₙ = O_P(1)` (in the local scale `Δₙ`; the spectral moment estimator in the paper) that is a statistic of the grid
data, with the observed or Whittle information at the range `α* ∈ H`, satisfies the efficient expansion and
`⇒ N(0,1)` under every true range `α ∈ H`. Every hypothesis of `P3_thm_onestep_nuis_paper` on `f` is derived. -/
theorem matern_onestep (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ηs : P3Vec 1} (hηs : ηs ∈ P.model.H) :
    let M := P.model
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (ut : ℕ → Pm.Ω → P3Vec 1) (Ihat : ℕ → Pm.Ω → Matrix (Fin 1) (Fin 1) ℝ) (T : ℕ → Pm.Ω → P3Vec 1),
      P3OP (Pm.QM Pm.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      Pm.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, Pm.Expand T η ∧ ((∀ n, AEMeasurable (T n) (Pm.QM η)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hcD := cD_pos hDd0
  have h0 := P.mem0
  have h := P3FoldModelABH.P3_thm_onestep_nuis_paper P.model one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf hgrid
    P.Aω_nonneg (fun η => P.hasFDeriv_ω _ (P.ne_H_mem h0) η) (fun η => P.norm_fω_le _ (P.abs_H_mem h0) η)
    (fun η => P.evenH _ h0 η) (fun a η => P.evenH _ h0 η)
    (g' := fun _ => P.fω (P.ϑ0, P.η0)) (fun a η _ => P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun a η _ => by
      show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
      rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le _ (P.abs_H_mem h0) η)
    hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs (P.hC2 hcD) Matrix.PosDef.one (P.assHi hd3)
    (fH := fun e => P.fω (P.ϑ0, e))
    (fun e he ω => P.hasFDeriv_ω _ (P.ne_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω)
    (fun e he ω => P.norm_fω_le _ (P.abs_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω) hηs
  simp only [inv_one] at h
  exact h

/-- **`thm:grid`(a) on the Matérn grid model (`d ≥ 1`, known `ν`)**: `Δ_h(I_h - J_h)Δ_h → 0` at the truth, with the
Whittle information `J_h = |D̄|/(2h^d)` (`Jmat_eq_paper`) and `Δ_h = J_h^{-1/2}`. Every hypothesis of
`P3_thm_info_AB_closed` on `f` is derived (no restriction on `d` here). -/
theorem matern_grid_a (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : P3Atoms 1 1 P.N) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := P.model.toAB.withJNorm cD
    Tendsto (fun n => P3norm ((M'.toFoldCov.toCovData.toModel A).Δ n)
      ((M'.toFoldCov.toCovData.toModel A).Info n 0 (M'.toFoldCov.toCovData.toModel A).η0 -
        P.model.toAB.Jmat cD n)) atTop (𝓝 0) := by
  have hcD := cD_pos hDd0
  have h0 := P.mem0
  have e : P.model.toAB.fθ (P.model.toAB.ϑ0, P.model.toAB.η0) = maternF P.ν (P.ϑ0, P.η0) :=
    P3FoldModelABH.toAB_fθ _ P.model.η0_mem
  have e' : ∀ a, P.model.toAB.dθ (P.model.toAB.ϑ0, P.model.toAB.η0) a = maternF P.ν (P.ϑ0, P.η0) := fun a =>
    congrFun (P3FoldModelABH.toAB_dθ P.model (p := (P.ϑ0, P.η0)) P.model.η0_mem) a
  refine P3_thm_info_AB_closed P.model.toAB hd hDm hDd hDd0 hDf hgrid A P.Aω_nonneg
    (f' := P.fω (P.ϑ0, P.η0)) (fun η => e ▸ P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun η => e ▸ P.norm_fω_le _ (P.abs_H_mem h0) η)
    (fun η => by rw [e]; exact P.evenH _ h0 η) (fun a η => by rw [e' a]; exact P.evenH _ h0 η)
    (g' := fun _ => P.fω (P.ϑ0, P.η0)) (fun a η _ => (e' a) ▸ P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun a η _ => by
      rw [e]
      show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
      rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le _ (P.abs_H_mem h0) η)
    hh0 (fun _ => by simp [model, P3FoldModelABH.toAB]) (P.hC1 hcD)

end MaternParams

/-- Satisfiability of `MaternParams` (any `d`, `ν = 1`, `H = [1,3]`, `U = (-1,1)`, `h = 1`). -/
lemma maternParams_nonempty : Nonempty (MaternParams d) :=
  ⟨{ ν := 1, ν_pos := one_pos, ϑ0 := 0, η0 := WithLp.toLp 2 (fun _ => 2), c := WithLp.toLp 2 (fun _ => 2),
     ρ := 1, ρ' := 3 / 2, ρ_pos := one_pos, ρ_lt := by norm_num, ρ'_lt := by simp; norm_num,
     η0_mem := Metric.mem_closedBall_self zero_le_one, L := -1, R := 1, L_lt := by simp, lt_R := by simp,
     N := fun _ => 0, h := fun _ => 1, m := fun _ => Fin.elim0, Δ := fun _ _ => 1, Δ_pos := fun _ _ => one_pos,
     hh := fun _ => one_pos, hh1 := fun _ => le_rfl, hm := fun _ => fun a => Fin.elim0 a }⟩

end MLEJets.Bridge.MaternGrid
