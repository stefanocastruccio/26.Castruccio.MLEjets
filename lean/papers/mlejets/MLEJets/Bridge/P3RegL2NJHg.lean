import MLEJets.Bridge.P3AssNJHg
import MLEJets.Bridge.P3RegL2NJH
import MLEJets.Bridge.P3AllMatchesL2N
import GaussianLean.Lattice.MeasFDerivConvex

/-!
# Joint `C¹`, mixed (N) and measurable derivative fields for `l2RepN`, Assumptions A–B only on `U × H`

As `P3RegL2NJH`, under `P3AssNJHg` ((H)(i) for `g` on `U × H'`, `g = fθ` on `U × H`): the termwise derivatives
of the folded `g` are taken on the open region `ORegionG = U × (H' ∩ {dist(·,H) < 1})`, where Assumption A–B
bounds are not available. There they are replaced by bounds that follow from (H)(i) and Assumptions A–B at a
point `e ∈ H` with `|t - e| < 1` (segment in `H' ∩ B(e,1)`):

* `g_le_thick`: `g_{ϑ,t} ≤ e^{C_N} g_{ϑ,e} ≤ e^{C_N} C(1+|ξ|)^{-s}` (`|∂_η log g| ≤ C_N`);
* `gd_le_thick`: `|∂_ag_{ϑ,t}| ≤ |∂_af_{ϑ,e}| + sup ‖∂_η∂_ag‖·|t-e| ≤ (A + C_Ne^{C_N}) C(1+|ξ|)^{-s}` (mean value
  inequality, `|∂_η∂_ag| ≤ C_N g`);
* `norm_DfG_le_thick`, `norm_DfG_inr_le_thick`: the sup bounds of `D_{(ϑ,η)}g` and `∂_ηg` on `ORegionG`.

Measurability of `ξ ↦ D_pg(ξ)v` at `p ∈ U × H` uses only measurability of `f` on `U × H`
(`GaussianLean.measurable_apply_of_hasFDerivAt_convex`, `U × H` convex with nonempty interior).

* `l2RepN_HC1on_JHg`, `l2RepN_RegDer_JHg`, `l2RepN_HNmixOn_JHg`, `l2RepN_regMatchesL2Hg`, `l2RepN_lk_d_JHg`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `D_pg(ξ)`. -/
noncomputable def DfG (g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ) (p : P3Vec q × P3Vec r) (ξ : Fin d → ℝ) :
    (P3Vec q × P3Vec r) →L[ℝ] ℝ :=
  fderiv ℝ (fun p' => g p' ξ) p

/-- `D²_pg(ξ)`. -/
noncomputable def D2fG (g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ) (p : P3Vec q × P3Vec r) (ξ : Fin d → ℝ) :
    (P3Vec q × P3Vec r) →L[ℝ] (P3Vec q × P3Vec r) →L[ℝ] ℝ :=
  fderiv ℝ (fun p' => DfG g p' ξ) p

/-- The open region `U × (H' ∩ {dist(·,H) < 1})`. -/
noncomputable def ORegionG (U : Set (P3Vec q)) (H H' : Set (P3Vec r)) : Set (P3Vec q × P3Vec r) :=
  U ×ˢ (H' ∩ Metric.thickening 1 H)

lemma euclidW_le_one' {γ : ℝ} (hγ : 0 ≤ γ) (ξ : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))])
    (by linarith)

section Deriv

variable (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
include hJ

lemma isOpen_ORegionG : IsOpen (ORegionG U H H') :=
  hJ.U_open.prod (hJ.isOpen.inter Metric.isOpen_thickening)

lemma ORegionG_sub {p : P3Vec q × P3Vec r} (hp : p ∈ ORegionG U H H') : p ∈ U ×ˢ H' := ⟨hp.1, hp.2.1⟩

lemma mem_ORegionG {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H) : p ∈ ORegionG U H H' :=
  ⟨hp.1, hJ.H_sub hp.2, Metric.self_subset_thickening one_pos H hp.2⟩

lemma hasFDerivAt_DfG {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    HasFDerivAt (fun p' => g p' ξ) (DfG g p ξ) p :=
  (((hJ.C2 ξ).contDiffAt ((hJ.U_open.prod hJ.isOpen).mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt

lemma hasFDerivAt_D2fG {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    HasFDerivAt (fun p' => DfG g p' ξ) (D2fG g p ξ) p := by
  have h := (hJ.C2 ξ).contDiffAt ((hJ.U_open.prod hJ.isOpen).mem_nhds hp)
  exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

lemma continuousOn_DfG (ξ : Fin d → ℝ) : ContinuousOn (fun p => DfG g p ξ) (U ×ˢ H') :=
  (hJ.C2 ξ).continuousOn_fderiv_of_isOpen (hJ.U_open.prod hJ.isOpen) (by norm_num)

lemma DfG_single {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) :
    DfG g (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) = gd (θ, e) a ξ := by
  set v : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have h1 : HasDerivAt (fun τ : ℝ => (θ, e) + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (θ, e)
  exact ((hasFDerivAt_DfG hJ hp ξ).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique
    (hJ.hasDeriv_a θ hp.1 e hp.2 a ξ)

lemma DfG_inr {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    (DfG g (θ, e) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)) = dηfJ (θ, e) ξ :=
  ((hasFDerivAt_DfG hJ hp ξ).comp e (hasFDerivAt_prodMk_right θ e)).unique (hJ.hasDeriv_fJ θ hp.1 e hp.2 ξ)

lemma D2fG_mixed {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ)
    (w : P3Vec r) :
    D2fG g (θ, e) ξ (0, w) ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) = dηdJ (θ, e) a ξ w := by
  set v : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have hφ : HasFDerivAt (fun p' => DfG g p' ξ v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (D2fG g (θ, e) ξ)) (θ, e) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (θ, e) (hasFDerivAt_D2fG hJ hp ξ)
  have h2 := hφ.comp e (hasFDerivAt_prodMk_right θ e)
  have hev : (fun e' => DfG g (θ, e') ξ v) =ᶠ[𝓝 e] fun e' => gd (θ, e') a ξ := by
    filter_upwards [hJ.isOpen.mem_nhds hp.2] with e' he'
    exact DfG_single hJ (θ := θ) (e := e') ⟨hp.1, he'⟩ a ξ
  have h3 := (hJ.hasDeriv_dJ θ hp.1 e hp.2 a ξ).congr_of_eventuallyEq hev
  have := congrArg (fun T => T w) (h2.unique h3)
  simpa using this

lemma D2fG_symm {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) (v w : P3Vec q × P3Vec r) :
    D2fG g p ξ v w = D2fG g p ξ w v :=
  second_derivative_symmetric_of_eventually (f := fun p' => g p' ξ) (f' := fun p' => DfG g p' ξ)
    (Filter.mem_of_superset ((hJ.U_open.prod hJ.isOpen).mem_nhds hp) fun _ hy => hasFDerivAt_DfG hJ hy ξ)
    (hasFDerivAt_D2fG hJ hp ξ) v w

lemma D2fG_single_inr {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) :
    (D2fG g (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))).comp
      (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)) = dηdJ (θ, e) a ξ := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, D2fG_symm hJ hp]
  exact D2fG_mixed hJ hp a ξ w

lemma g_nonneg {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) : 0 ≤ g p ξ :=
  (hJ.pos p.1 hp.1 p.2 hp.2 ξ).le

lemma γ'_nonnegG : 0 ≤ γ' := by linarith [hJ.γ'_gt, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

lemma norm_dηfJ_leG {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    ‖dηfJ p ξ‖ ≤ CN * g p ξ := by
  obtain ⟨θ, e⟩ := p
  refine (hJ.bd_fJ θ hp.1 e hp.2 ξ).trans ?_
  have := mul_le_mul_of_nonneg_left (euclidW_le_one' (γ'_nonnegG hJ) ξ) hJ.CN_nonneg
  exact mul_le_mul_of_nonneg_right (by simpa using this) (g_nonneg hJ hp ξ)

lemma norm_dηdJ_leG {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) :
    ‖dηdJ p a ξ‖ ≤ CN * g p ξ := by
  obtain ⟨θ, e⟩ := p
  refine (hJ.bd_dJ θ hp.1 e hp.2 a ξ).trans ?_
  have h1 := (mul_le_mul (euclidW_le_one' (γ'_nonnegG hJ) ξ) (euclidW_le_one' (M.hAB.γ_nonneg a) ξ)
    (by positivity) zero_le_one).trans (le_of_eq (one_mul 1))
  have := mul_le_mul_of_nonneg_left h1 hJ.CN_nonneg
  exact mul_le_mul_of_nonneg_right (by simpa using this) (g_nonneg hJ hp ξ)

/-- `g = fθ` on `U × H`, with the sup-norm bounds of Assumption A there. -/
lemma g_bounds {θ : P3Vec q} {e : P3Vec r} (hθ : θ ∈ U) (he : e ∈ H) :
    (∀ ξ, M.c * (max 1 √d) ^ (-M.s) * (1 + ‖ξ‖) ^ (-M.s) ≤ g (θ, e) ξ) ∧
      (∀ ξ, g (θ, e) ξ ≤ M.C * (1 + ‖ξ‖) ^ (-M.s)) := by
  rw [hJ.agree_f θ hθ e he]; exact M.sup_bounds (hJ.AB θ hθ e he)

/-- `g_{ϑ,t} ≤ e^{C_N} g_{ϑ,e}` for `t ∈ H' ∩ B(e,1)`. -/
lemma g_grow {θ : P3Vec q} (hθ : θ ∈ U) {e t : P3Vec r} (he : e ∈ H') (ht : t ∈ H' ∩ Metric.ball e 1)
    (ξ : Fin d → ℝ) : g (θ, t) ξ ≤ g (θ, e) ξ * exp CN := by
  have hSc : Convex ℝ (H' ∩ Metric.ball e 1) := hJ.convex.inter (convex_ball e 1)
  have heS : e ∈ H' ∩ Metric.ball e 1 := ⟨he, Metric.mem_ball_self one_pos⟩
  have hCN := hJ.CN_nonneg
  have h1 := le_mul_exp_of_norm_fderiv_le_mul (g := fun t => g (θ, t) ξ) (g' := fun t => dηfJ (θ, t) ξ)
    (K := CN) hSc (fun t ht => hJ.pos θ hθ t ht.1 ξ) (fun t ht => hJ.hasDeriv_fJ θ hθ t ht.1 ξ)
    (fun t ht => norm_dηfJ_leG hJ ⟨hθ, ht.1⟩ ξ) heS ht
  refine h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hJ.pos θ hθ e he ξ).le)
  have hd : ‖t - e‖ < 1 := by rw [← dist_eq_norm]; exact ht.2
  nlinarith [norm_nonneg (t - e)]

/-- A point of `ORegionG` is within `1` of some `e ∈ H`. -/
lemma exists_near {θ : P3Vec q} {t : P3Vec r} (hp : (θ, t) ∈ ORegionG U H H') :
    ∃ e ∈ H, t ∈ H' ∩ Metric.ball e 1 := by
  obtain ⟨e, he, hd⟩ := Metric.mem_thickening_iff.1 hp.2.2
  exact ⟨e, he, hp.2.1, hd⟩

/-- `g ≤ e^{C_N}C(1+|ξ|)^{-s}` on `ORegionG`. -/
lemma g_le_thick {θ : P3Vec q} {t : P3Vec r} (hp : (θ, t) ∈ ORegionG U H H') (ξ : Fin d → ℝ) :
    g (θ, t) ξ ≤ exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := by
  obtain ⟨e, he, ht⟩ := exists_near hJ hp
  have h1 := g_grow hJ hp.1 (hJ.H_sub he) ht ξ
  have h2 := (g_bounds hJ hp.1 he).2 ξ
  have := (exp_pos CN).le
  nlinarith

/-- `|∂_ag| ≤ (A + C_Ne^{C_N})C(1+|ξ|)^{-s}` on `ORegionG` (mean value inequality from `e ∈ H`). -/
lemma gd_le_thick {θ : P3Vec q} {t : P3Vec r} (hp : (θ, t) ∈ ORegionG U H H') (a : Fin q) (ξ : Fin d → ℝ) :
    |gd (θ, t) a ξ| ≤ (M.A + CN * exp CN) * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := by
  obtain ⟨e, he, ht⟩ := exists_near hJ hp
  have hθ := hp.1
  have hCN := hJ.CN_nonneg
  set W := M.C * (1 + ‖ξ‖) ^ (-M.s) with hW
  have hG0 := (g_bounds hJ hθ he).2 ξ
  have hSc : Convex ℝ (H' ∩ Metric.ball e 1) := hJ.convex.inter (convex_ball e 1)
  have heS : e ∈ H' ∩ Metric.ball e 1 := ⟨hJ.H_sub he, Metric.mem_ball_self one_pos⟩
  have hbd : ∀ s ∈ H' ∩ Metric.ball e 1, ‖dηdJ (θ, s) a ξ‖ ≤ CN * (exp CN * W) := fun s hs => by
    refine (norm_dηdJ_leG hJ (p := (θ, s)) ⟨hθ, hs.1⟩ a ξ).trans (mul_le_mul_of_nonneg_left ?_ hCN)
    have := g_grow hJ hθ (hJ.H_sub he) hs ξ
    have := (exp_pos CN).le
    nlinarith
  have hmv := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun s => gd (θ, s) a ξ) (fun s (hs : s ∈ H' ∩ Metric.ball e 1) => (hJ.hasDeriv_dJ θ hθ s hs.1 a ξ).hasFDerivWithinAt) hbd heS ht
  have hte : ‖t - e‖ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 ht.2).le
  have he0 : |gd (θ, e) a ξ| ≤ M.A * W := by
    rw [hJ.agree_d θ hθ e he]
    refine (M.hAB.d1 _ (hJ.AB θ hθ e he) a ξ).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (euclidW_le_one' (M.hAB.γ_nonneg a) ξ) M.hAB.A_nonneg
    have h2 := (M.sup_bounds (hJ.AB θ hθ e he)).2 ξ
    have h3 := M.f_nonneg (hJ.AB θ hθ e he) ξ
    calc M.A * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a) * M.fθ (θ, e) ξ
        ≤ M.A * 1 * M.fθ (θ, e) ξ := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ M.A * W := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 M.hAB.A_nonneg
  have hW0 : 0 ≤ W := by have := M.C_nonneg; positivity
  have hE0 : 0 ≤ CN * (exp CN * W) := mul_nonneg hCN (mul_nonneg (exp_pos CN).le hW0)
  rw [Real.norm_eq_abs] at hmv
  have : |gd (θ, t) a ξ| ≤ |gd (θ, e) a ξ| + |gd (θ, t) a ξ - gd (θ, e) a ξ| := by
    have := abs_add_le (gd (θ, e) a ξ) (gd (θ, t) a ξ - gd (θ, e) a ξ)
    simpa using this
  have h4 : |gd (θ, t) a ξ - gd (θ, e) a ξ| ≤ CN * (exp CN * W) :=
    hmv.trans (by nlinarith)
  nlinarith

/-- The constant `q(A + C_Ne^{C_N}) + C_Ne^{C_N}`. -/
noncomputable def Kthick (M : P3FoldModelAB q r d) (CN : ℝ) : ℝ := q * (M.A + CN * exp CN) + CN * exp CN

lemma Kthick_nonneg : 0 ≤ M.Kthick CN := by
  have := hJ.CN_nonneg; have := M.hAB.A_nonneg; unfold Kthick; positivity

/-- `‖D_{(ϑ,η)}g‖ ≤ K C(1+|ξ|)^{-s}` on `ORegionG`. -/
lemma norm_DfG_le_thick {p : P3Vec q × P3Vec r} (hp : p ∈ ORegionG U H H') (ξ : Fin d → ℝ) :
    ‖DfG g p ξ‖ ≤ M.Kthick CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := by
  obtain ⟨θ, t⟩ := p
  have hp' := ORegionG_sub hJ hp
  refine (norm_clm_euclid_prod_le _).trans ?_
  rw [DfG_inr hJ hp']
  have h1 : ∀ a, ‖DfG g (θ, t) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))‖ ≤
      (M.A + CN * exp CN) * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := fun a => by
    rw [DfG_single hJ hp', Real.norm_eq_abs]; exact gd_le_thick hJ hp a ξ
  have h2 : ‖dηfJ (θ, t) ξ‖ ≤ CN * exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := by
    refine (norm_dηfJ_leG hJ hp' ξ).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (g_le_thick hJ hp ξ) hJ.CN_nonneg
  calc ∑ a, ‖DfG g (θ, t) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))‖ + ‖dηfJ (θ, t) ξ‖
      ≤ ∑ _a : Fin q, (M.A + CN * exp CN) * (M.C * (1 + ‖ξ‖) ^ (-M.s)) +
          CN * exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
        add_le_add (Finset.sum_le_sum fun a _ => h1 a) h2
    _ = M.Kthick CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := by simp [Kthick]; ring

/-- `‖∂_ηg‖ ≤ C_Ne^{C_N}C(1+|ξ|)^{-s}` on `ORegionG`. -/
lemma norm_DfG_inr_le_thick {p : P3Vec q × P3Vec r} (hp : p ∈ ORegionG U H H') (ξ : Fin d → ℝ) :
    ‖(DfG g p ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))‖ ≤
      CN * exp CN * M.C * (1 + ‖ξ‖) ^ (-M.s) := by
  obtain ⟨θ, t⟩ := p
  have hp' := ORegionG_sub hJ hp
  rw [DfG_inr hJ hp']
  refine (norm_dηfJ_leG hJ hp' ξ).trans ?_
  have := mul_le_mul_of_nonneg_left (g_le_thick hJ hp ξ) hJ.CN_nonneg
  calc CN * g (θ, t) ξ ≤ CN * (exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s))) := this
    _ = _ := by ring

/-- `‖D_pg‖ ≤ (qA + C_N) g_p` on `U × H`. -/
lemma norm_DfG_le {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H) (ξ : Fin d → ℝ) :
    ‖DfG g p ξ‖ ≤ (q * M.A + CN) * g p ξ := by
  obtain ⟨θ, e⟩ := p
  have hp' : (θ, e) ∈ U ×ˢ H' := ⟨hp.1, hJ.H_sub hp.2⟩
  have hf := g_nonneg hJ hp' ξ
  refine (norm_clm_euclid_prod_le _).trans ?_
  rw [DfG_inr hJ hp']
  have h1 : ∀ a, ‖DfG g (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))‖ ≤ M.A * g (θ, e) ξ :=
    fun a => by
      rw [DfG_single hJ hp', Real.norm_eq_abs, hJ.agree_d θ hp.1 e hp.2, hJ.agree_f θ hp.1 e hp.2]
      refine (M.hAB.d1 _ (hJ.AB _ hp.1 e hp.2) a ξ).trans ?_
      have := mul_le_mul_of_nonneg_left (euclidW_le_one' (M.hAB.γ_nonneg a) ξ) M.hAB.A_nonneg
      rw [← hJ.agree_f θ hp.1 e hp.2]
      exact mul_le_mul_of_nonneg_right (by simpa using this) hf
  have h2 := norm_dηfJ_leG hJ hp' ξ
  calc ∑ a, ‖DfG g (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))‖ + ‖dηfJ (θ, e) ξ‖
      ≤ ∑ _a : Fin q, M.A * g (θ, e) ξ + CN * g (θ, e) ξ :=
        add_le_add (Finset.sum_le_sum fun a _ => h1 a) h2
    _ = (q * M.A + CN) * g (θ, e) ξ := by simp; ring

/-- `ξ ↦ D_pg(ξ)v` is measurable at `p ∈ U × H` (`H` convex with nonempty interior). -/
lemma measurable_DfG_apply (hHv : Convex ℝ H) (hHi : (interior H).Nonempty) {p : P3Vec q × P3Vec r}
    (hp : p ∈ U ×ˢ H) (v : P3Vec q × P3Vec r) : Measurable fun ξ => DfG g p ξ v := by
  have hC : Convex ℝ (U ×ˢ H) := hJ.U_convex.prod hHv
  have hint : (interior (U ×ˢ H)).Nonempty := by
    rw [interior_prod_eq, hJ.U_open.interior_eq]
    obtain ⟨e, he⟩ := hHi
    exact ⟨(M.ϑ0, e), hJ.ϑ0_mem, he⟩
  refine measurable_apply_of_hasFDerivAt_convex (g := fun p ξ => g p ξ) hC hint hp
    (fun ξ => hasFDerivAt_DfG hJ ⟨hp.1, hJ.H_sub hp.2⟩ ξ) (fun p' hp' => ?_) v
  obtain ⟨θ', e'⟩ := p'
  show Measurable (g (θ', e'))
  rw [hJ.agree_f θ' hp'.1 e' hp'.2]
  exact M.fθ_meas _ (hJ.AB _ hp'.1 e' hp'.2)

end Deriv

/-! ### The chart and the derivative fields for `g` -/

lemma chart_memG {n : ℕ} {u : Fin q → ℝ} {η : P3Vec r} (h : M.NRegionH U H n u η) :
    M.chart n (u, η) ∈ U ×ˢ H :=
  ⟨h.1.1, h.1.2.1⟩

lemma l2RepN_r_chartG (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (Cs : ℝ) {n : ℕ} {u : Fin q → ℝ}
    {η : P3Vec r} (h : M.NRegionH U H n u η) (x : E × Fin 2) :
    (M.l2RepN Cs).r n u η x =
      foldSumV (M.h n) (g (M.chart n (u, η))) (WithLp.ofLp x.1) * (M.Zc n (WithLp.ofLp x.1))⁻¹ - 1 := by
  rw [l2RepN_r, ptS_eta h.2 h.1.2.2, div_eq_mul_inv]
  show _ = foldSum (M.h n) (g (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), η)) (WithLp.ofLp x.1) * _ - 1
  rw [hJ.agree_f _ h.1.1 η h.1.2.1]

/-- `∂_{(u,η)}r_{u,η}(x) = Z⁻¹ ∑_q D_{chart}g(ω_q) ∘ chartL`. -/
noncomputable def DjNG (M : P3FoldModelAB q r d) (g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ) (n : ℕ)
    (w : (Fin q → ℝ) × P3Vec r) (x : E × Fin 2) : ((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ :=
  (M.Zc n (WithLp.ofLp x.1))⁻¹ •
    foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) (WithLp.ofLp x.1)

/-- `∂_ηr_{u,η}(x) = Z⁻¹ ∑_q D_{chart}g(ω_q) ∘ inr`. -/
noncomputable def LηNG (M : P3FoldModelAB q r d) (g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) : P3Vec r →L[ℝ] ℝ :=
  (M.Zc n (WithLp.ofLp x.1))⁻¹ • foldSumV (M.h n)
    (fun ξ => (DfG g (M.chart n (u, η)) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))) (WithLp.ofLp x.1)

section Fields

variable (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hHi : (interior H).Nonempty)
include hJ

include hHv hHi in
/-- **Joint `C¹` of `r` on `𝒰ₙ × H₀`** for `l2RepN`, (H)(i) for `g`, region `NRegionH U H`. -/
theorem l2RepN_HC1on_JHg (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H n u η) :
    (M.l2RepN Cs).HC1on 𝒰 H₀ := by
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hC0 := M.C_nonneg
  have hK0 : 0 ≤ (q : ℝ) * M.A + CN :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg q) M.hAB.A_nonneg) hJ.CN_nonneg
  have hKt := Kthick_nonneg hJ
  have hbase := M.sup_bounds M.mem0
  filter_upwards [h𝒰] with n hn
  set S := M.chart n ⁻¹' ORegionG U H H'
  have hSo : IsOpen S := (isOpen_ORegionG hJ).preimage (continuous_chart n)
  have hsubH : ∀ w ∈ 𝒰 n ×ˢ H₀, M.chart n w ∈ U ×ˢ H := fun w hw => chart_memG (hn w.1 hw.1 w.2 hw.2)
  have hsub : 𝒰 n ×ˢ H₀ ⊆ S := fun w hw => mem_ORegionG hJ (hsubH w hw)
  set K := ((q : ℝ) * M.A + CN) * ‖M.chartL n‖
  have hK : 0 ≤ K := mul_nonneg hK0 (norm_nonneg _)
  set B := (exp CN + M.Kthick CN * ‖M.chartL n‖) * M.C
  have hGb : ∀ t ∈ S, ∀ ξ, ‖g (M.chart n t) ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) := fun t ht ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg hJ (ORegionG_sub hJ ht) ξ)]
    have h1 := g_le_thick hJ (θ := (M.chart n t).1) (t := (M.chart n t).2) ht ξ
    have : 0 ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by positivity
    have := mul_nonneg (mul_nonneg hKt (norm_nonneg (M.chartL n))) this
    calc g (M.chart n t) ξ ≤ exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := h1
      _ ≤ _ := by nlinarith
  have hG'b : ∀ t ∈ S, ∀ ξ, ‖(DfG g (M.chart n t) ξ).comp (M.chartL n)‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) :=
    fun t ht ξ => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := mul_le_mul_of_nonneg_right (norm_DfG_le_thick hJ ht ξ) (norm_nonneg (M.chartL n))
      have : 0 ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by positivity
      have := mul_nonneg (exp_pos CN).le this
      calc ‖DfG g (M.chart n t) ξ‖ * ‖M.chartL n‖
          ≤ M.Kthick CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) * ‖M.chartL n‖ := h1
        _ ≤ _ := by nlinarith
  refine ⟨M.DjNG g n, K * (foldOneConst M.C M.s d / M.cS), fun x w hw => ?_, fun x => ?_, fun w hw => ?_,
    fun x w hw => ?_⟩
  · set ω := WithLp.ofLp x.1
    have hd := hasFDerivAt_foldSumV_param hSo (G := fun t => g (M.chart n t))
      (G' := fun t ξ => (DfG g (M.chart n t) ξ).comp (M.chartL n)) M.hAB.s_gt (M.hh n)
      (fun t ht ξ => (hasFDerivAt_DfG hJ (ORegionG_sub hJ ht) ξ).comp t (hasFDerivAt_chart n t)) hGb hG'b
      (hsub hw) ω
    have core := (hd.mul_const (M.Zc n ω)⁻¹).sub_const 1
    have eD : M.DjNG g n w x = (M.Zc n ω)⁻¹ •
        foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) ω := rfl
    rw [eD]
    refine core.hasFDerivWithinAt.congr (fun v hv => ?_) ?_
    · exact l2RepN_r_chartG hJ Cs (hn v.1 hv.1 v.2 hv.2) x
    · exact l2RepN_r_chartG hJ Cs (hn w.1 hw.1 w.2 hw.2) x
  · have eD : (fun w => M.DjNG g n w x) = fun w => (M.Zc n (WithLp.ofLp x.1))⁻¹ •
        foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) (WithLp.ofLp x.1) := rfl
    rw [eD]
    have hc := continuousOn_foldSumV_param (S := S) (h := M.h n) M.hAB.s_gt (M.hh n)
      (G := fun t ξ => (DfG g (M.chart n t) ξ).comp (M.chartL n)) (fun ξ => ?_) hG'b (WithLp.ofLp x.1)
    · exact (ContinuousOn.const_smul hc ((M.Zc n (WithLp.ofLp x.1))⁻¹)).mono hsub
    have h1 : ContinuousOn (fun t => DfG g (M.chart n t) ξ) S :=
      (continuousOn_DfG hJ ξ).comp (continuous_chart n).continuousOn (fun t ht => ORegionG_sub hJ ht)
    exact ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × P3Vec r) (P3Vec q × P3Vec r) ℝ).flip
      (M.chartL n)).continuous.comp_continuousOn h1
  · have hp := hsub hw
    refine aestronglyMeasurable_clm_of_apply fun v => ?_
    have e : (fun x : E × Fin 2 => M.DjNG g n w x v) = fun x => (M.Zc n (WithLp.ofLp x.1))⁻¹ *
        foldSum (M.h n) (fun ξ => DfG g (M.chart n w) ξ (M.chartL n v)) (WithLp.ofLp x.1) := by
      funext x
      rw [DjNG, smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (hG'b w hp), smul_eq_mul]
      rfl
    rw [e]
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (measurable_DfG_apply hJ hHv hHi (hsubH w hw) _)
      _).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst))).aestronglyMeasurable
  · have hpH := hsubH w hw
    have hpΘ : M.chart n w ∈ M.Θ' := hJ.AB _ hpH.1 _ hpH.2
    set ω := WithLp.ofLp x.1
    have hZ := Zc_pos (M := M) n ω
    have hpe := M.sup_bounds hpΘ
    have hgw : g (M.chart n w) = M.fθ (M.chart n w) := hJ.agree_f _ hpH.1 _ hpH.2
    have hG'k : ∀ ξ, ‖(DfG g (M.chart n w) ξ).comp (M.chartL n)‖ ≤ K * M.fθ (M.chart n w) ξ := fun ξ =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have := mul_le_mul_of_nonneg_right (norm_DfG_le hJ hpH ξ) (norm_nonneg (M.chartL n))
        rw [hgw] at this
        calc _ ≤ _ := this
          _ = K * M.fθ (M.chart n w) ξ := by ring)
    have hv := norm_foldSumV_le (M.hh n) M.hAB.s_gt hG'k (fun ξ => by
      have := mul_le_mul_of_nonneg_left (hpe.2 ξ) hK
      calc _ ≤ _ := this
        _ = K * M.C * (1 + ‖ξ‖) ^ (-M.s) := by ring) ω
    rw [foldSum_const_mul] at hv
    have hr := (fold_ratio_bounds hcS hpe.1 hpe.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).2.2
    rw [DjNG, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hZ]
    calc (M.Zc n ω)⁻¹ * ‖foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) ω‖
        ≤ (M.Zc n ω)⁻¹ * (K * foldSum (M.h n) (M.fθ (M.chart n w)) ω) :=
          mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hZ.le)
      _ = K * (foldSum (M.h n) (M.fθ (M.chart n w)) ω / M.Zc n ω) := by rw [div_eq_mul_inv]; ring
      _ ≤ K * (foldOneConst M.C M.s d / M.cS) := mul_le_mul_of_nonneg_left hr hK

include hHv hHi in
/-- **Measurable derivative fields** (`RegDer`) for `l2RepN` with `Lη = LηNG`, (H)(i) for `g`. -/
theorem l2RepN_RegDer_JHg (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H n u η) :
    (M.l2RepN Cs).RegDer 𝒰 H₀ (M.LηNG g) := by
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  filter_upwards [h𝒰] with n hn u hu η hη
  have hpH := chart_memG (hn u hu η hη)
  have hp := mem_ORegionG hJ hpH
  refine ⟨aestronglyMeasurable_clm_of_apply fun v => ?_, aestronglyMeasurable_clm_of_apply fun v => ?_⟩
  · have e : (fun x => (M.l2RepN Cs).Dr n u η x v) = fun x : E × Fin 2 => ∑ a,
        M.Δ n a * foldSum (M.h n) (M.dθ (M.ptS n (WithLp.toLp 2 u) η) a) (WithLp.ofLp x.1) /
          M.Zc n (WithLp.ofLp x.1) * v a := by
      funext x; show M.DrC n u η x v = _; simp [DrC]
    rw [e]
    exact (Finset.measurable_fun_sum _ fun a _ => (((measurable_const.mul
      ((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ η) a) _).comp hof)).div (measurable_Zc n)).mul_const
      _)).aestronglyMeasurable
  · have e : (fun x => M.LηNG g n u η x v) = fun x : E × Fin 2 => (M.Zc n (WithLp.ofLp x.1))⁻¹ *
        foldSum (M.h n) (fun ξ => DfG g (M.chart n (u, η)) ξ (0, v)) (WithLp.ofLp x.1) := by
      funext x
      rw [LηNG, smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (norm_DfG_inr_le_thick hJ hp), smul_eq_mul]
      rfl
    rw [e]
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (measurable_DfG_apply hJ hHv hHi hpH _) _).comp
      hof)).aestronglyMeasurable

/-- **Mixed (N) on `𝒰ₙ × H₀`** for `l2RepN C_s` with `Lη = LηNG`, (H)(i) for `g`, when `C_NC₁/c' ≤ C_s`. -/
theorem l2RepN_HNmixOn_JHg {Cs : ℝ} (hCs : M.KN CN ≤ Cs) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H n u η) :
    (M.l2RepN Cs).HNmixOn (wN γ') 𝒰 H₀ (M.LηNG g) := by
  set R := M.l2RepN Cs
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hK := M.foldOneConst_pos
  have hC0 := M.C_nonneg
  have hCN := hJ.CN_nonneg
  have hγ0 := γ'_nonnegG hJ
  have hKN : 0 ≤ M.KN CN := mul_nonneg hCN (div_nonneg hK.le hcS.le)
  have hbase := M.sup_bounds M.mem0
  have hE := (exp_pos CN).le
  set Pinr : ((P3Vec q × P3Vec r) →L[ℝ] ℝ) →L[ℝ] (P3Vec r →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (P3Vec r) (P3Vec q × P3Vec r) ℝ).flip
      (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))
  have hP : ∀ T, Pinr T = T.comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)) := fun T => rfl
  filter_upwards [h𝒰] with n hn u hu η hη x
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hZ : 0 < Z := Zc_pos n ω
  have hpH := chart_memG (hn u hu η hη)
  have hpη := mem_ORegionG hJ hpH
  constructor
  · set S := {e | M.chart n (u, e) ∈ ORegionG U H H'}
    have hSo : IsOpen S := (isOpen_ORegionG hJ).preimage
      ((continuous_chart n).comp (continuous_const.prodMk continuous_id))
    have hd := hasFDerivAt_foldSumV_param hSo (G := fun e => g (M.chart n (u, e)))
      (G' := fun e ξ => (DfG g (M.chart n (u, e)) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)))
      (B := M.C * exp CN * (1 + CN)) M.hAB.s_gt (M.hh n)
      (fun e he ξ => (hasFDerivAt_DfG hJ (ORegionG_sub hJ he) ξ).comp e
        (hasFDerivAt_prodMk_right (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u)) e))
      (fun e he ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg hJ (ORegionG_sub hJ he) ξ)]
        have h1 := g_le_thick hJ (θ := (M.chart n (u, e)).1) (t := (M.chart n (u, e)).2) he ξ
        have hw : 0 ≤ (1 + ‖ξ‖) ^ (-M.s) := by positivity
        calc g (M.chart n (u, e)) ξ ≤ exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := h1
          _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC0 hE) hCN) hw])
      (fun e he ξ => (norm_DfG_inr_le_thick hJ he ξ).trans (by
        have hw : 0 ≤ (1 + ‖ξ‖) ^ (-M.s) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hC0 hE) hw])) hpη ω
    have core := (hd.mul_const Z⁻¹).sub_const 1
    have eL : M.LηNG g n u η x = Z⁻¹ • foldSumV (M.h n)
        (fun ξ => (DfG g (M.chart n (u, η)) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))) ω := rfl
    rw [eL]
    exact core.hasFDerivWithinAt.congr (fun e he => l2RepN_r_chartG hJ Cs (hn u hu e he) x)
      (l2RepN_r_chartG hJ Cs (hn u hu η hη) x)
  · set S := {v | M.chart n (v, η) ∈ ORegionG U H H'}
    have hSo : IsOpen S := (isOpen_ORegionG hJ).preimage
      ((continuous_chart n).comp (continuous_id.prodMk continuous_const))
    set G : (Fin q → ℝ) → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ := fun v ξ => Pinr (DfG g (M.chart n (v, η)) ξ)
    set G' : (Fin q → ℝ) → (Fin d → ℝ) → (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ := fun v ξ =>
      Pinr.comp ((D2fG g (M.chart n (v, η)) ξ).comp
        ((M.chartL n).comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))))
    have hG : ∀ v ∈ S, ∀ ξ, HasFDerivAt (fun v => G v ξ) (G' v ξ) v := fun v hv ξ =>
      Pinr.hasFDerivAt.comp v ((hasFDerivAt_D2fG hJ (ORegionG_sub hJ hv) ξ).comp v
        (HasFDerivAt.comp (g := M.chart n) (f := fun e : Fin q → ℝ => (e, η)) v (hasFDerivAt_chart n (v, η))
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) v η)))
    have hG'1 : ∀ v ∈ S, ∀ ξ b, G' v ξ (Pi.single b 1) = M.Δ n b • dηdJ (M.chart n (v, η)) b ξ := by
      intro v hv ξ b
      show Pinr (D2fG g (M.chart n (v, η)) ξ (M.chartL n (Pi.single b 1, 0))) = _
      rw [chartL_single, map_smul, map_smul, hP]
      exact congrArg _ (D2fG_single_inr hJ (ORegionG_sub hJ hv) b ξ)
    set B := CN * exp CN * M.C * (1 + ∑ b, M.Δ n b)
    have hSum : 0 ≤ ∑ b, M.Δ n b := Finset.sum_nonneg fun b _ => (M.Δ_pos n b).le
    have hGb : ∀ v ∈ S, ∀ ξ, ‖G v ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) := fun v hv ξ => by
      show ‖Pinr (DfG g (M.chart n (v, η)) ξ)‖ ≤ _
      rw [hP]
      refine (norm_DfG_inr_le_thick hJ hv ξ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := mul_nonneg (mul_nonneg hCN hE) hC0
      nlinarith
    have hG'b : ∀ v ∈ S, ∀ ξ, ‖G' v ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) := fun v hv ξ => by
      refine (norm_clm_pi_le _).trans ?_
      have hf := g_le_thick hJ (θ := (M.chart n (v, η)).1) (t := (M.chart n (v, η)).2) hv ξ
      have hw : 0 ≤ (1 + ‖ξ‖) ^ (-M.s) := by positivity
      have h1 : ∀ b, ‖G' v ξ (Pi.single b 1)‖ ≤ M.Δ n b * (CN * exp CN * M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
        fun b => by
          rw [hG'1 v hv ξ b, norm_smul, Real.norm_of_nonneg (M.Δ_pos n b).le]
          refine mul_le_mul_of_nonneg_left ((norm_dηdJ_leG hJ (ORegionG_sub hJ hv) b ξ).trans ?_)
            (M.Δ_pos n b).le
          have := mul_le_mul_of_nonneg_left hf hCN
          calc CN * g (M.chart n (v, η)) ξ ≤ CN * (exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s))) := this
            _ = _ := by ring
      refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
      rw [← Finset.sum_mul]
      have := mul_nonneg (mul_nonneg (mul_nonneg hCN hE) hC0) hw
      calc (∑ b, M.Δ n b) * (CN * exp CN * M.C * (1 + ‖ξ‖) ^ (-M.s))
          ≤ (1 + ∑ b, M.Δ n b) * (CN * exp CN * M.C * (1 + ‖ξ‖) ^ (-M.s)) := by nlinarith
        _ = B * (1 + ‖ξ‖) ^ (-M.s) := by ring
    have hu' : u ∈ S := hpη
    have hd := hasFDerivAt_foldSumV_param hSo M.hAB.s_gt (M.hh n) hG hGb hG'b hu' ω
    refine ⟨Z⁻¹ • foldSumV (M.h n) (G' u) ω, ?_, fun a => ?_⟩
    · have eL : (fun v => M.LηNG g n v η x) = fun v => Z⁻¹ • foldSumV (M.h n) (G v) ω := rfl
      rw [eL]; exact (hd.const_smul Z⁻¹).hasFDerivWithinAt
    · set p := M.chart n (u, η)
      have hpΘ : p ∈ M.Θ' := hJ.AB _ hpH.1 _ hpH.2
      have hpe := M.sup_bounds hpΘ
      have hgp : g p = M.fθ p := hJ.agree_f _ hpH.1 _ hpH.2
      have hΔ := (M.Δ_pos n a).le
      have hm0 := mEnv_nonneg (M.h n) (M.γ a) ω
      have hm1 := mEnv_nonneg (M.h n) γ' ω
      have hρ : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
      have hda : ∀ ξ, ‖M.Δ n a • dηdJ p a ξ‖ ≤ (M.Δ n a * CN * M.C) * (1 + ‖ξ‖) ^ (-M.s) := fun ξ => by
        rw [norm_smul, Real.norm_of_nonneg hΔ, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_dηdJ_leG hJ (ORegionG_sub hJ hpη) a ξ).trans ?_) hΔ
        rw [hgp]
        exact mul_le_mul_of_nonneg_left (hpe.2 ξ) hCN
      have e1 : (Z⁻¹ • foldSumV (M.h n) (G' u) ω) (Pi.single a 1) =
          Z⁻¹ • foldSumV (M.h n) (fun ξ => M.Δ n a • dηdJ p a ξ) ω := by
        rw [smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (hG'b u hu') ω]
        congr 2; funext ξ; exact hG'1 u hu' ξ a
      rw [e1, hρ]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (le_trans hKN hCs)
        (mul_nonneg hΔ hm0)) hm1) fun w => ?_
      rw [smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt hda ω, smul_eq_mul, Real.norm_eq_abs]
      have e2 : foldSumV (M.h n) (fun ξ => (M.Δ n a • dηdJ p a ξ) w) ω =
          M.Δ n a * foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω := by
        rw [← foldSum_const_mul]; rfl
      rw [e2]
      have hv := fold_value_div_le (g := fun ξ => dηdJ p a ξ w) (A := CN * ‖w‖) (γ := γ' + M.γ a) hcS
        hpe.1 hpe.2 hbase.1 hbase.2 M.hAB.s_gt (add_nonneg hγ0 (M.hAB.γ_nonneg a)) (M.hh n) (M.hh1 n)
        (mul_nonneg hCN (norm_nonneg w)) (fun ξ => by
          rw [← Real.norm_eq_abs]; refine ((dηdJ p a ξ).le_opNorm w).trans ?_
          have := hJ.bd_dJ _ hpH.1 _ (hJ.H_sub hpH.2) a ξ
          rw [hgp] at this
          have hw1 := euclidW_le_wEnv hγ0 ξ
          have hw2 := euclidW_le_wEnv (M.hAB.γ_nonneg a) ξ
          have h3 := M.f_nonneg hpΘ ξ
          rw [wEnv_add]
          calc ‖dηdJ p a ξ‖ * ‖w‖ ≤ CN * ((1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
                (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ p ξ * ‖w‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg w)
            _ ≤ CN * (wEnv γ' ξ * wEnv (M.γ a) ξ) * M.fθ p ξ * ‖w‖ := by
                gcongr
                exact wEnv_nonneg _ _
            _ = CN * ‖w‖ * (wEnv γ' ξ * wEnv (M.γ a) ξ) * M.fθ p ξ := by ring) ω
      rw [mEnv_add] at hv
      show |Z⁻¹ * (M.Δ n a * foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω)| ≤
        Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) * mEnv (M.h n) γ' ω * ‖w‖
      have e3 : Z⁻¹ * (M.Δ n a * foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω) =
          M.Δ n a * (foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω / Z) := by rw [div_eq_inv_mul]; ring
      rw [e3, abs_mul, abs_of_nonneg hΔ]
      have hmm := mul_nonneg (mul_nonneg hm1 hm0) (norm_nonneg w)
      calc M.Δ n a * |foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω / Z|
          ≤ M.Δ n a * (CN * ‖w‖ * (foldOneConst M.C M.s d / M.cS) *
              (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω)) := mul_le_mul_of_nonneg_left hv hΔ
        _ = M.Δ n a * (M.KN CN * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω * ‖w‖)) := by unfold KN; ring
        _ ≤ M.Δ n a * (Cs * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCs hmm) hΔ
        _ = _ := by ring

include hHv hHi

/-- **`P3RegMatchesL2` for `l2RepN` with the nuisance atoms `nuisAtomsH U H`, (H)(i) for `g`.** -/
theorem l2RepN_regMatchesL2Hg (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (A : P3Atoms q r M.N) :
    P3RegMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))) (M.l2RepN Cs) where
  reg := fun calU H₀ h5 _ hN => by
    obtain ⟨C₀, hC₀⟩ := h5
    obtain ⟨n₀, hn₀⟩ := hC₀.exists
    have h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}, ∀ η ∈ H₀,
        M.NRegionH U H n u η := hN.mono fun n hn u hu η hη => (hn _ hu η hη).1
    exact ⟨wN γ', C₀, d, M.LηNG g, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩, l2RepN_hW hJ.γ'_gt Cs,
      l2RepN_regEnv Cs γ', l2RepN_bddOn Cs _ H₀, l2RepN_HN1on_JHg hJ Cs h𝒰, l2RepN_HE_JH hB hCs h𝒰,
      l2RepN_HC1on_JHg hJ hHv hHi Cs h𝒰, l2RepN_HNmixOn_JHg hJ hCsN h𝒰, l2RepN_RegDer_JHg hJ hHv hHi Cs h𝒰⟩

/-- **(d3), (d1) Step 1 and Step 2 of (d) for `l2RepN`, (H)(i) for `g`**, given `P3AllMatchesL2`. -/
theorem l2RepN_lk_d_JHg (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N) (nobs : ℕ → ℝ)
    (hA : P3AllMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs)) :
    let P := M.toFoldCov.toCovData.toModel
      (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  p3Lk_d_of_l2 (l2RepN_repMatchesL2H hL A U H nobs) hA (l2RepN_regMatchesL2Hg hJ hHv hHi hB hCs hCsN A)

/-- The atoms of the `L²` route with the nuisance region `NRegionH U H`: `l2AtomsH U H`. -/
theorem l2RepN_allMatchesL2Hg (Cs : ℝ) (A : P3Atoms q r M.N) :
    P3AllMatchesL2 (M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => M.toFoldCov.toCovData.kl_law n u)
    (l2RepN_nuis_JHg hJ Cs _ M.toFoldCov.toCovData.SigU)

/-- **(d) for `l2RepN`, (H)(i) for `g`** (as `l2RepN_lk_d_JH_full`). -/
theorem l2RepN_lk_d_JHg_full (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs) (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N)
    (nobs : ℕ → ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A)
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  l2RepN_lk_d_JHg hJ hHv hHi hB hCs hCsN hL (A.withL2Spec (M.l2RepN Cs)) nobs
    (l2RepN_allMatchesL2Hg hJ hHv hHi Cs A)

end Fields


end P3FoldModelAB

end MLEJets.Bridge
