import MLEJets.Bridge.SemiparGridTransfer_52e
import MLEJets.Bridge.P3JointMlePaperH

/-!
# `thm:semipar`, grid branches: `lem:semiaug` for Assumption (H)(i)

`supp/semipar.tex`, proof of `lem:semiaug`: `∂_t log f = h_⋆/(1+th_⋆)` is bounded by `Cw_{γ'}`, the mixed derivatives
in `(ϑ,t)` vanish, the other bounds are those of the working family, uniformly on `Θ' × H' × (-δ, 1+δ)`.

`P3AssHi` states (H)(i) in the form `‖∂_η f‖ ≤ C_N w_{γ'} f`, `‖∂_η ∂_a f‖ ≤ C_N w_{γ'} w_a f` on `U × H'`. For the
augmented density `f(1 + th_⋆)` the `t`-derivative of `∂_a f_aug` is `(∂_a f) h_⋆`, so the transfer needs
`|∂_a f| ≤ K w_a f` on `U × H'`, which `P3AssHi` gives only through Assumption B on `U × H`. It is recovered here on
`U × (H' ∩ B(0,R))`, `H ⊆ B(0,R)`, by the mean value theorem along segments (`HiAux.dθ_bound`):

* `HiAux.f_ratio`: `f_{ϑ,e₂} ≤ e^{C_N|e₂-e₁|} f_{ϑ,e₁}` on a convex `S ⊆ H'` (`|∂_η log f| ≤ C_N`);
* `HiAux.dθ_bound`: `|∂_a f_{ϑ,e}| ≤ (A + 2RC_N)e^{2RC_N} w_a f_{ϑ,e}` on `U × (H' ∩ B(0,R))`.

**`HStar.aug_Hi`**: the augmented model satisfies `P3AssHi` with `H'' = (H' ∩ B(0,R)) × (-δ, 1+δ)`, the same `γ'`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set Filter Topology MeasureTheory GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

namespace HiAux

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
include hJ

lemma wt_le_one' (ω : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') ≤ 1 := by
  have : 0 ≤ γ' := by have := hJ.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  exact rpow_le_one_of_one_le_of_nonpos
    (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))]) (by linarith)

/-- **`|∂_η log f| ≤ C_N`: the ratio bound** `f_{ϑ,e₂} ≤ e^{C_N|e₂-e₁|} f_{ϑ,e₁}` on a convex `S ⊆ H'`. -/
lemma f_ratio {S : Set (P3Vec r)} (hS : Convex ℝ S) (hSH : S ⊆ H') {θ : P3Vec q} (hθ : θ ∈ M.U)
    {e₁ e₂ : P3Vec r} (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S) (ω : Fin d → ℝ) :
    M.fθ (θ, e₂) ω ≤ exp (CN * ‖e₂ - e₁‖) * M.fθ (θ, e₁) ω := by
  set g : P3Vec r → ℝ := fun e => log (M.fθ (θ, e) ω)
  have hder : ∀ e ∈ S, HasFDerivWithinAt g ((M.fθ (θ, e) ω)⁻¹ • dηfJ (θ, e) ω) S e := fun e he =>
    ((hJ.hasDeriv_fJ θ hθ e (hSH he) ω).log (hJ.pos θ hθ e (hSH he) ω).ne').hasFDerivWithinAt
  have hbd : ∀ e ∈ S, ‖(M.fθ (θ, e) ω)⁻¹ • dηfJ (θ, e) ω‖ ≤ CN := fun e he => by
    have hp := hJ.pos θ hθ e (hSH he) ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_le_iff₀ hp]
    refine (hJ.bd_fJ θ hθ e (hSH he) ω).trans ?_
    have := HiAux.wt_le_one' hJ ω
    have := hJ.CN_nonneg
    calc CN * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * M.fθ (θ, e) ω
        ≤ CN * 1 * M.fθ (θ, e) ω := by gcongr
      _ = M.fθ (θ, e) ω * CN := by ring
  have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd h₁ h₂
  rw [Real.norm_eq_abs] at hmv
  have hlog : g e₂ ≤ g e₁ + CN * ‖e₂ - e₁‖ := by linarith [le_abs_self (g e₂ - g e₁)]
  have hp1 := hJ.pos θ hθ e₁ (hSH h₁) ω
  have hp2 := hJ.pos θ hθ e₂ (hSH h₂) ω
  calc M.fθ (θ, e₂) ω = exp (g e₂) := (exp_log hp2).symm
    _ ≤ exp (g e₁ + CN * ‖e₂ - e₁‖) := exp_le_exp.2 hlog
    _ = exp (CN * ‖e₂ - e₁‖) * M.fθ (θ, e₁) ω := by rw [exp_add, exp_log hp1, mul_comm]

/-- **The score symbol bound on `U × (H' ∩ B(0,R))`** (mean value theorem from `η₀ ∈ H`, Assumption B on `U × H`):
`|∂_a f_{ϑ,e}| ≤ (A + 2RC_N)e^{2RC_N} w_a f_{ϑ,e}`. -/
lemma dθ_bound {R : ℝ} (hR : M.H ⊆ Metric.ball 0 R) {θ : P3Vec q} (hθ : θ ∈ M.U) {e : P3Vec r}
    (he : e ∈ H' ∩ Metric.ball 0 R) (a : Fin q) (ω : Fin d → ℝ) :
    |M.dθ (θ, e) a ω| ≤ (M.A + 2 * R * CN) * exp (2 * R * CN) *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a) * M.fθ (θ, e) ω := by
  set S := H' ∩ Metric.ball (0 : P3Vec r) R
  have hS : Convex ℝ S := hJ.convex.inter (convex_ball _ _)
  have hSH : S ⊆ H' := inter_subset_left
  have h0 : M.η0 ∈ S := ⟨hJ.H_sub M.η0_mem, hR M.η0_mem⟩
  have hCN := hJ.CN_nonneg
  have hRpos : 0 ≤ R := by
    have := hR M.η0_mem; rw [Metric.mem_ball, dist_zero_right] at this; linarith [norm_nonneg M.η0]
  set W := 1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
  have hW : 0 < W := by positivity
  set wa := W ^ (-M.γ a)
  have hwa : 0 ≤ wa := by positivity
  set Ex := exp (2 * R * CN)
  have hfe := hJ.pos θ hθ e (hSH he) ω
  -- `f_{ϑ,e'} ≤ e^{2RC_N} f_{ϑ,e}` for `e' ∈ S`
  have hrat : ∀ e' ∈ S, M.fθ (θ, e') ω ≤ Ex * M.fθ (θ, e) ω := fun e' he' => by
    refine (HiAux.f_ratio hJ hS hSH hθ he he' ω).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hfe.le)
    have h1 : ‖e'‖ < R := by simpa using he'.2
    have h2 : ‖e‖ < R := by simpa using he.2
    have : ‖e' - e‖ ≤ 2 * R := by linarith [norm_sub_le e' e]
    nlinarith
  have hder : ∀ e' ∈ S, HasFDerivWithinAt (fun e'' => M.dθ (θ, e'') a ω) (dηdJ (θ, e') a ω) S e' :=
    fun e' he' => (hJ.hasDeriv_dJ θ hθ e' (hSH he') a ω).hasFDerivWithinAt
  have hbd : ∀ e' ∈ S, ‖dηdJ (θ, e') a ω‖ ≤ CN * wa * Ex * M.fθ (θ, e) ω := fun e' he' => by
    refine (hJ.bd_dJ θ hθ e' (hSH he') a ω).trans ?_
    have := HiAux.wt_le_one' hJ ω
    calc CN * (W ^ (-γ') * wa) * M.fθ (θ, e') ω ≤ CN * (1 * wa) * (Ex * M.fθ (θ, e) ω) := by
          have := hJ.pos θ hθ e' (hSH he') ω
          gcongr
          exact hrat e' he'
      _ = CN * wa * Ex * M.fθ (θ, e) ω := by ring
  have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd h0 he
  rw [Real.norm_eq_abs] at hmv
  have hd0 : |M.dθ (θ, M.η0) a ω| ≤ M.A * wa * M.fθ (θ, M.η0) ω :=
    M.hAB.d1 (θ, M.η0) ⟨hθ, M.η0_mem⟩ a ω
  have hf0 : M.fθ (θ, M.η0) ω ≤ Ex * M.fθ (θ, e) ω := hrat _ h0
  have hdist : ‖e - M.η0‖ ≤ 2 * R := by
    have h1 : ‖M.η0‖ < R := by simpa using h0.2
    have h2 : ‖e‖ < R := by simpa using he.2
    linarith [norm_sub_le e M.η0]
  have hA := M.hAB.A_nonneg
  have hEx : 0 ≤ Ex := (exp_pos _).le
  have hX : 0 ≤ CN * wa * Ex * M.fθ (θ, e) ω := by positivity
  calc |M.dθ (θ, e) a ω| ≤ |M.dθ (θ, M.η0) a ω| + |M.dθ (θ, e) a ω - M.dθ (θ, M.η0) a ω| := by
        have := abs_add_le (M.dθ (θ, M.η0) a ω) (M.dθ (θ, e) a ω - M.dθ (θ, M.η0) a ω)
        simpa using this
    _ ≤ M.A * wa * (Ex * M.fθ (θ, e) ω) + CN * wa * Ex * M.fθ (θ, e) ω * (2 * R) := by
        gcongr
        · exact hd0.trans (mul_le_mul_of_nonneg_left hf0 (by positivity))
        · exact hmv.trans (mul_le_mul_of_nonneg_left hdist hX)
    _ = (M.A + 2 * R * CN) * Ex * wa * M.fθ (θ, e) ω := by ring

end HiAux

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (M : P3FoldModelABH q r d)

/-- The `η`-derivative of the augmented density, `∂_{(η,t)}[f(1+th_⋆)]`. -/
noncomputable def augFJ (g : (Fin d → ℝ) → ℝ) (M : P3FoldModelABH q r d)
    (dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (p : P3Vec q × P3Vec (r + 1))
    (ω : Fin d → ℝ) : P3Vec (r + 1) →L[ℝ] ℝ :=
  M.fθ (pη p) ω • (g ω • augL) + (1 + augL p.2 * g ω) • (dηfJ (pη p) ω).comp augP

/-- The `η`-derivative of the augmented score symbol. -/
noncomputable def augDJ (g : (Fin d → ℝ) → ℝ) (M : P3FoldModelABH q r d)
    (dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (p : P3Vec q × P3Vec (r + 1)) (a : Fin q)
    (ω : Fin d → ℝ) : P3Vec (r + 1) →L[ℝ] ℝ :=
  M.dθ (pη p) a ω • (g ω • augL) + (1 + augL p.2 * g ω) • (dηdJ (pη p) a ω).comp augP

lemma norm_smul_augL_le (x : ℝ) : ‖x • (augL : P3Vec (r + 1) →L[ℝ] ℝ)‖ ≤ |x| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) opNorm_augL_le

lemma norm_comp_augP_le (D : P3Vec r →L[ℝ] ℝ) : ‖D.comp (augP : P3Vec (r + 1) →L[ℝ] P3Vec r)‖ ≤ ‖D‖ :=
  (D.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) opNorm_augP_le)

/-- **`lem:semiaug` for Assumption (H)(i)**: the augmented model satisfies `P3AssHi` on
`U × ((H' ∩ B(0,R)) × (-δ, 1+δ))`, with the same `γ'`. -/
theorem aug_Hi {H' : Set (P3Vec r)} {CN : ℝ}
    {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    ∃ (H'' : Set (P3Vec (r + 1))) (CN'' : ℝ),
      (hH.aug M).P3AssHi H'' γ' CN'' (augFJ hs M dηfJ) (augDJ hs M dηdJ) := by
  obtain ⟨R, -, hR⟩ := hJ.H_compact.isBounded.subset_ball_lt 0 (0 : P3Vec r)
  set S := H' ∩ Metric.ball (0 : P3Vec r) R
  set K := (M.A + 2 * R * CN) * exp (2 * R * CN)
  have hK : 0 ≤ K := by
    have hRpos : 0 ≤ R := by
      have := hR M.η0_mem; rw [Metric.mem_ball, dist_zero_right] at this; linarith [norm_nonneg M.η0]
    have := M.hAB.A_nonneg; have := hJ.CN_nonneg; positivity
  have hcl := hH.cl_pos
  have hCh := hH.Ch_nonneg
  have hCN := hJ.CN_nonneg
  refine ⟨augSet S (Ioo (-hH.δ) (1 + hH.δ)), CN + (1 + K) * Ch / hH.cl, ?_⟩
  exact
  { isOpen := augSet_open (hJ.isOpen.inter Metric.isOpen_ball) isOpen_Ioo
    convex := augSet_convex (hJ.convex.inter (convex_ball _ _)) (convex_Ioo _ _)
    γ'_gt := hJ.γ'_gt
    CN_nonneg := by positivity
    U_convex := hJ.U_convex
    H_compact := augSet_compact hJ.H_compact isCompact_Icc
    H_sub := augSet_mono (subset_inter hJ.H_sub hR) hH.Icc_sub_Ioo
    pos := fun θ hθ e he ω => mul_pos (hJ.pos θ hθ (augP e) he.1.1 ω) (hH.fac_pos_Ioo he.2 ω)
    C2 := fun ω => by
      have hg : ContDiff ℝ 2 (fun p : P3Vec q × P3Vec (r + 1) => (p.1, augP p.2)) :=
        contDiff_fst.prodMk (augP.contDiff.comp contDiff_snd)
      have h1 := (hJ.C2 ω).comp (hg.contDiffOn (s := M.U ×ˢ augSet S (Ioo (-hH.δ) (1 + hH.δ))))
        (fun p hp => ⟨hp.1, hp.2.1.1⟩)
      have h2 : ContDiff ℝ 2 (fun p : P3Vec q × P3Vec (r + 1) => 1 + augL p.2 * hs ω) :=
        contDiff_const.add ((augL.contDiff.comp contDiff_snd).mul contDiff_const)
      exact h1.mul h2.contDiffOn
    hasDeriv_a := fun θ hθ e he a ω => by
      have h := (hJ.hasDeriv_a θ hθ (augP e) he.1.1 a ω).mul_const (1 + augL e * hs ω)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      simp [aug, pη]
    hasDeriv_fJ := fun θ hθ e he ω => by
      have h1 := (hJ.hasDeriv_fJ θ hθ (augP e) he.1.1 ω).comp e augP.hasFDerivAt
      have h2 : HasFDerivAt (fun e' : P3Vec (r + 1) => 1 + augL e' * hs ω) (hs ω • augL) e :=
        (augL.hasFDerivAt.mul_const (hs ω)).const_add 1
      exact h1.mul h2
    hasDeriv_dJ := fun θ hθ e he a ω => by
      have h1 := (hJ.hasDeriv_dJ θ hθ (augP e) he.1.1 a ω).comp e augP.hasFDerivAt
      have h2 : HasFDerivAt (fun e' : P3Vec (r + 1) => 1 + augL e' * hs ω) (hs ω • augL) e :=
        (augL.hasFDerivAt.mul_const (hs ω)).const_add 1
      exact h1.mul h2
    bd_fJ := fun θ hθ e he ω => by
      set W := 1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
      set wg := W ^ (-γ')
      have hwg : 0 ≤ wg := by positivity
      set F := M.fθ (θ, augP e) ω
      have hF := hJ.pos θ hθ (augP e) he.1.1 ω
      set φ := 1 + augL e * hs ω
      have hφ := hH.fac_lo_Ioo he.2 ω
      have hφ0 : 0 < φ := lt_of_lt_of_le hcl hφ
      have h1 : ‖F • (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))‖ ≤ F * (Ch * wg) := by
        rw [norm_smul, Real.norm_of_nonneg hF.le]
        exact mul_le_mul_of_nonneg_left ((norm_smul_augL_le _).trans (hH.bd ω)) hF.le
      have h2 : ‖φ • (dηfJ (θ, augP e) ω).comp augP‖ ≤ φ * (CN * wg * F) := by
        rw [norm_smul, Real.norm_of_nonneg hφ0.le]
        exact mul_le_mul_of_nonneg_left ((norm_comp_augP_le _).trans (hJ.bd_fJ θ hθ _ he.1.1 ω)) hφ0.le
      have hk : 1 ≤ (1 + K) * φ / hH.cl := by
        rw [le_div_iff₀ hcl]; nlinarith
      have hX : 0 ≤ F * (Ch * wg) := by positivity
      show ‖F • (hs ω • augL) + φ • (dηfJ (θ, augP e) ω).comp augP‖ ≤ _ * wg * (F * φ)
      calc ‖F • (hs ω • augL) + φ • (dηfJ (θ, augP e) ω).comp augP‖ ≤ F * (Ch * wg) + φ * (CN * wg * F) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ F * (Ch * wg) * ((1 + K) * φ / hH.cl) + φ * (CN * wg * F) :=
            add_le_add_left (le_mul_of_one_le_right hX hk) _
        _ = (CN + (1 + K) * Ch / hH.cl) * wg * (F * φ) := by ring
    bd_dJ := fun θ hθ e he a ω => by
      set W := 1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖
      set wg := W ^ (-γ')
      have hwg : 0 ≤ wg := by positivity
      set wa := W ^ (-M.γ a)
      have hwa : 0 ≤ wa := by positivity
      set F := M.fθ (θ, augP e) ω
      have hF := hJ.pos θ hθ (augP e) he.1.1 ω
      set φ := 1 + augL e * hs ω
      have hφ := hH.fac_lo_Ioo he.2 ω
      have hφ0 : 0 < φ := lt_of_lt_of_le hcl hφ
      have hdb : |M.dθ (θ, augP e) a ω| ≤ K * wa * F := HiAux.dθ_bound hJ hR hθ he.1 a ω
      have h1 : ‖M.dθ (θ, augP e) a ω • (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))‖ ≤ K * wa * F * (Ch * wg) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hdb ((norm_smul_augL_le _).trans (hH.bd ω)) (norm_nonneg _) (by positivity)
      have h2 : ‖φ • (dηdJ (θ, augP e) a ω).comp augP‖ ≤ φ * (CN * (wg * wa) * F) := by
        rw [norm_smul, Real.norm_of_nonneg hφ0.le]
        exact mul_le_mul_of_nonneg_left ((norm_comp_augP_le _).trans (hJ.bd_dJ θ hθ _ he.1.1 a ω)) hφ0.le
      have hk : K ≤ (1 + K) * φ / hH.cl := by
        rw [le_div_iff₀ hcl]; nlinarith
      have hX : 0 ≤ wa * F * (Ch * wg) := by positivity
      show ‖M.dθ (θ, augP e) a ω • (hs ω • augL) + φ • (dηdJ (θ, augP e) a ω).comp augP‖ ≤
        _ * (wg * wa) * (F * φ)
      calc ‖M.dθ (θ, augP e) a ω • (hs ω • augL) + φ • (dηdJ (θ, augP e) a ω).comp augP‖
          ≤ K * wa * F * (Ch * wg) + φ * (CN * (wg * wa) * F) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = K * (wa * F * (Ch * wg)) + φ * (CN * (wg * wa) * F) := by ring
        _ ≤ (1 + K) * φ / hH.cl * (wa * F * (Ch * wg)) + φ * (CN * (wg * wa) * F) :=
            add_le_add_left (mul_le_mul_of_nonneg_right hk hX) _
        _ = (CN + (1 + K) * Ch / hH.cl) * (wg * wa) * (F * φ) := by ring }

end HStar

end SemiparGrid52e

end MLEJets.Bridge
