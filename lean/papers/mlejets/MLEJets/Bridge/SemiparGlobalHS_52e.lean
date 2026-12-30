import MLEJets.Bridge.SemiparGlobalAug_52e

/-!
# `thm:semipar`, branch (vi): `lem:semiaug` for Assumptions F and H (unknown smoothness)

`supp/semipar.tex`, `lem:semiaug`: for `L_aug (η,t) = L η + log(1 + t h_⋆)` (`augLS`):

* `HStar.augLS_assF`: Assumption F transfers at every `(η,t)`, `t ∈ [0,1]` (the jet derivatives are unchanged; (iii)
  needs `h_⋆` to be `C¹`, and `|∇_ω log(1+th_⋆)| ≤ √d C_⋆ w_{γ'}w_1/min(1,c_⋆)`);
* **`HStar.aug_AssHS`**: Assumption H (unknown smoothness, `AssHS`) for the augmented family, with nuisance set
  `H × [0,1]`, `H' × (-δ, 1+δ)`, base nuisance `(η₀,0)`, the same `γ'`, and `C_N' = C_N + C_⋆/c_l`
  (`∂_t log(1+th_⋆) = h_⋆/(1+th_⋆)`, mixed derivatives in `(ϑ,t)` vanish).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set Filter Topology MeasureTheory GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

lemma gradNorm_eq_norm (F : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    gradNorm F ω = ‖(WithLp.toLp 2 (fun i => pdw F i ω) : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold gradNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma hasDerivAt_line (F : (Fin d → ℝ) → ℝ) {F' : (Fin d → ℝ) →L[ℝ] ℝ} {ω : Fin d → ℝ} (hF : HasFDerivAt F F' ω)
    (i : Fin d) : HasDerivAt (fun t : ℝ => F (ω + t • Pi.single i 1)) (F' (Pi.single i 1)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => ω + t • (Pi.single i 1 : Fin d → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Fin d → ℝ)).const_add ω
  have hF' : HasFDerivAt F F' (ω + (0 : ℝ) • (Pi.single i 1 : Fin d → ℝ)) := by simpa using hF
  exact hF'.comp_hasDerivAt 0 hl

lemma gradNorm_add_le {F G : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hF : DifferentiableAt ℝ F ω)
    (hG : DifferentiableAt ℝ G ω) : gradNorm (fun ω => F ω + G ω) ω ≤ gradNorm F ω + gradNorm G ω := by
  have e : (fun i => pdw (fun ω => F ω + G ω) i ω) = (fun i => pdw F i ω) + (fun i => pdw G i ω) := by
    funext i
    unfold pdw
    simp only [Pi.add_apply]
    exact ((hasDerivAt_line F hF.hasFDerivAt i).add (hasDerivAt_line G hG.hasFDerivAt i)).deriv.trans
      (by rw [(hasDerivAt_line F hF.hasFDerivAt i).deriv, (hasDerivAt_line G hG.hasFDerivAt i).deriv])
  rw [gradNorm_eq_norm, gradNorm_eq_norm, gradNorm_eq_norm, e, WithLp.toLp_add]
  exact norm_add_le _ _

lemma gradNorm_le_of_pdw_le {F : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i, |pdw F i ω| ≤ K) : gradNorm F ω ≤ √d * K := by
  unfold gradNorm
  calc √(∑ i, pdw F i ω ^ 2) ≤ √(∑ _i : Fin d, K ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = √d * K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq hK]

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch)
include hH

/-- `|∂_{ω_i} log(1 + t h_⋆)| ≤ C_⋆ w_{γ'}w_1/min(1,c_⋆)` for `t ∈ [0,1]`. -/
lemma pdw_log_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin d) (ω : Fin d → ℝ) :
    |pdw (fun ω => Real.log (1 + t * hs ω)) i ω| ≤ Ch / min 1 ch * wEnv 1 ω := by
  have hφ := hH.fac_pos_Icc ht ω
  have hl := hasDerivAt_line hs (hH.deriv ω) i
  have hg : HasDerivAt (fun τ : ℝ => Real.log (1 + t * hs (ω + τ • Pi.single i 1)))
      ((1 + t * hs ω)⁻¹ * (t * hs' ω (Pi.single i 1))) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => 1 + t * hs (ω + τ • Pi.single i 1)) (t * hs' ω (Pi.single i 1)) 0 :=
      (hl.const_mul t).const_add 1
    have h2 := h1.log (by simpa using hφ.ne')
    simpa [div_eq_inv_mul] using h2
  unfold pdw
  rw [hg.deriv]
  have hm := hH.min_pos
  have hlo := hH.fac_lo_Icc ht ω
  have he : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h]
  have hv : ‖hs' ω (Pi.single i 1)‖ ≤ ‖hs' ω‖ :=
    ((hs' ω).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hb := hH.deriv_bd ω
  rw [wEnv_eq] at hb
  have hw1 : wEnv γ' ω ≤ 1 := by rw [← wEnv_eq]; exact wt_le_one hH.γ'_nonneg ω
  have hw0 : 0 ≤ wEnv 1 ω := by
    unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
  have hinv : (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)⁻¹ = wEnv 1 ω := by
    rw [← wEnv_eq, Real.rpow_neg_one]
  rw [hinv] at hb
  have hCh := hH.Ch_nonneg
  rw [abs_mul, abs_inv, abs_of_pos hφ, abs_mul, abs_of_nonneg ht.1]
  have h3 : |hs' ω (Pi.single i 1)| ≤ Ch * wEnv 1 ω := by
    rw [← Real.norm_eq_abs]
    calc ‖hs' ω (Pi.single i 1)‖ ≤ Ch * wEnv γ' ω * wEnv 1 ω := hv.trans hb
      _ ≤ Ch * 1 * wEnv 1 ω := by gcongr
      _ = Ch * wEnv 1 ω := by ring
  calc (1 + t * hs ω)⁻¹ * (t * |hs' ω (Pi.single i 1)|) ≤ (min 1 ch)⁻¹ * (1 * (Ch * wEnv 1 ω)) :=
        mul_le_mul (inv_anti₀ hm hlo) (mul_le_mul ht.2 h3 (abs_nonneg _) zero_le_one)
          (mul_nonneg ht.1 (abs_nonneg _)) (inv_nonneg.2 hm.le)
    _ = Ch / min 1 ch * wEnv 1 ω := by ring

/-- **Assumption F transfers** to `L_aug (η,t)`, `t ∈ [0,1]`, when `h_⋆` is `C¹`. -/
theorem augLS_assF (hs1 : ContDiff ℝ 1 hs) {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ} {e : P3Vec (r + 1)} (hF : AssF (L (augP e)) x₀ U γ) (ht : augL e ∈ Icc (0 : ℝ) 1) :
    AssF (augLS L hs e) x₀ U γ where
  order := hF.order
  smooth ω := (hF.smooth ω).add contDiffOn_const
  first := by
    obtain ⟨C, hC⟩ := hF.first
    exact ⟨C, fun x hx ω => by simp only [pd_augLS]; exact hC x hx ω⟩
  second := by
    obtain ⟨C, hC⟩ := hF.second
    exact ⟨C, fun x hx ω => by simp only [pd2_augLS]; exact hC x hx ω⟩
  regular := by
    obtain ⟨h1, h2, h3, h4⟩ := hF.regular
    have hlog : ContDiff ℝ 1 (fun ω => Real.log (1 + augL e * hs ω)) :=
      (contDiff_const.add (contDiff_const.mul hs1)).log fun ω => (hH.fac_pos_Icc ht ω).ne'
    have ep : ∀ v, pd (augLS L hs e) x₀ v = pd (L (augP e)) x₀ v := fun v => funext fun ω => pd_augLS L hs e x₀ v ω
    refine ⟨h1.add hlog, ?_, fun j => ?_, ?_⟩
    · rw [ep]; exact h2
    · rw [ep]; exact h3 j
    · rw [ep]; exact h4
  grad := by
    obtain ⟨C, hC⟩ := hF.grad
    obtain ⟨h1, -, -, -⟩ := hF.regular
    have hm := hH.min_pos
    have hCh := hH.Ch_nonneg
    have ep : ∀ v, pd (augLS L hs e) x₀ v = pd (L (augP e)) x₀ v := fun v => funext fun ω => pd_augLS L hs e x₀ v ω
    refine ⟨C + √d * (Ch / min 1 ch), fun ω => ?_⟩
    obtain ⟨g1, g2, g3⟩ := hC ω
    have hw0 : 0 ≤ wEnv 1 ω := by
      unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
    have hK : 0 ≤ Ch / min 1 ch * wEnv 1 ω := by positivity
    have hdiffL : DifferentiableAt ℝ (L (augP e) x₀) ω := (h1.differentiable (by norm_num)) ω
    have hdiffG : DifferentiableAt ℝ (fun ω => Real.log (1 + augL e * hs ω)) ω :=
      ((((hH.deriv ω).differentiableAt).const_mul _).const_add 1).log (hH.fac_pos_Icc ht ω).ne'
    have hsplit : gradNorm (augLS L hs e x₀) ω ≤
        gradNorm (L (augP e) x₀) ω + gradNorm (fun ω => Real.log (1 + augL e * hs ω)) ω :=
      gradNorm_add_le hdiffL hdiffG
    have hG := gradNorm_le_of_pdw_le hK fun i => hH.pdw_log_le ht i ω
    have hd0 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
    refine ⟨?_, fun j => ?_, ?_⟩
    · calc gradNorm (augLS L hs e x₀) ω ≤ C * wEnv 1 ω + √d * (Ch / min 1 ch * wEnv 1 ω) :=
            hsplit.trans (add_le_add g1 hG)
        _ = (C + √d * (Ch / min 1 ch)) * wEnv 1 ω := by ring
    · rw [ep]
      refine (g2 j).trans ?_
      have hj : 0 ≤ wEnv (γ j) ω * wEnv 1 ω := by
        have : 0 ≤ wEnv (γ j) ω := by
          unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
        positivity
      have : 0 ≤ √d * (Ch / min 1 ch) := by positivity
      nlinarith
    · have e2 : (fun ω => pd (augLS L hs e) x₀ eBe ω + Real.log (1 + nsq ω)) =
          fun ω => pd (L (augP e)) x₀ eBe ω + Real.log (1 + nsq ω) := by rw [ep]
      rw [e2]
      refine g3.trans ?_
      have : 0 ≤ √d * (Ch / min 1 ch) := by positivity
      nlinarith

omit hH in
/-- The `(η,t)`-derivative of the augmented log-density. -/
noncomputable def augDL (g : (Fin d → ℝ) → ℝ) (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (e : P3Vec (r + 1)) (x : Jet p) (ω : Fin d → ℝ) : P3Vec (r + 1) →L[ℝ] ℝ :=
  (dηL (augP e) x ω).comp augP + (1 + augL e * g ω)⁻¹ • (g ω • augL)

omit hH in
/-- The `(η,t)`-derivative of the augmented jet derivatives (the `t`-part vanishes). -/
noncomputable def augDpd (dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (e : P3Vec (r + 1)) (x v : Jet p) (ω : Fin d → ℝ) : P3Vec (r + 1) →L[ℝ] ℝ :=
  (dηpd (augP e) x v ω).comp augP

omit hH in
lemma norm_comp_augP_le' (D : P3Vec r →L[ℝ] ℝ) : ‖D.comp (augP : P3Vec (r + 1) →L[ℝ] P3Vec r)‖ ≤ ‖D‖ :=
  (D.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) opNorm_augP_le)

/-- **`lem:semiaug` for Assumption H, unknown smoothness**: the augmented log-density `L + log(1 + t h_⋆)` satisfies
`AssHS` with nuisance set `H × [0,1]`, `H' × (-δ, 1+δ)`, base nuisance `(η₀,0)`, the same `γ'` and
`C_N' = C_N + C_⋆/c_l` (`h_⋆` of order `γ'` and `C¹`). -/
theorem aug_AssHS (hs1 : ContDiff ℝ 1 hs) {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    AssHS (augLS L hs) x₀ U γ (augSet H (Icc 0 1)) (augSet H' (Ioo (-hH.δ) (1 + hH.δ))) (augJ η0 0) γ'
      (CN + Ch / hH.cl) (augDL hs dηL) (augDpd dηpd) := by
  have hcl := hH.cl_pos
  have hCh := hH.Ch_nonneg
  have hCN := hA.CN_nonneg
  have hk : CN ≤ CN + Ch / hH.cl := le_add_of_nonneg_right (by positivity)
  have hw0 : ∀ (γ : ℝ) (ω : Fin d → ℝ), 0 ≤ wEnv γ ω := fun γ ω => by
    unfold wEnv; have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _; positivity
  exact
  { isOpen := augSet_open hA.isOpen isOpen_Ioo
    convex := augSet_convex hA.convex (convex_Ioo _ _)
    H_compact := augSet_compact hA.H_compact isCompact_Icc
    H_sub := augSet_mono hA.H_sub hH.Icc_sub_Ioo
    η0_mem := augJ_mem_augSet.2 ⟨hA.η0_mem, le_rfl, zero_le_one⟩
    γ'_gt := hA.γ'_gt
    CN_nonneg := by positivity
    C2 := fun ω => by
      have hg : ContDiff ℝ 2 (fun z : Jet p × P3Vec (r + 1) => (z.1, augP z.2)) :=
        contDiff_fst.prodMk (augP.contDiff.comp contDiff_snd)
      have h1 := (hA.C2 ω).comp (hg.contDiffOn (s := U ×ˢ augSet H' (Ioo (-hH.δ) (1 + hH.δ))))
        (fun z hz => ⟨hz.1, hz.2.1⟩)
      have h2 : ContDiffOn ℝ 2 (fun z : Jet p × P3Vec (r + 1) => Real.log (1 + augL z.2 * hs ω))
          (U ×ˢ augSet H' (Ioo (-hH.δ) (1 + hH.δ))) :=
        (contDiff_const.add ((augL.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffOn.log
          fun z hz => (hH.fac_pos_Ioo hz.2.2 ω).ne'
      exact h1.add h2
    hasDeriv_L := fun x hx e he ω => by
      have h1 := (hA.hasDeriv_L x hx (augP e) he.1 ω).comp e augP.hasFDerivAt
      have h2 := ((augL.hasFDerivAt (x := e)).mul_const (hs ω)).const_add 1 |>.log (hH.fac_pos_Ioo he.2 ω).ne'
      exact h1.add h2
    hasDeriv_pd := fun x hx e he v ω => by
      have h1 := (hA.hasDeriv_pd x hx (augP e) he.1 v ω).comp e augP.hasFDerivAt
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun e' => ?_)
      exact pd_augLS L hs e' x v ω
    bd_L := fun x hx e he ω => by
      have hφ := hH.fac_lo_Ioo he.2 ω
      have hφ0 : 0 < 1 + augL e * hs ω := lt_of_lt_of_le hcl hφ
      have h1 : ‖(dηL (augP e) x ω).comp augP‖ ≤ CN * wEnv γ' ω :=
        (norm_comp_augP_le' _).trans (hA.bd_L x hx (augP e) he.1 ω)
      have h2 : ‖(1 + augL e * hs ω)⁻¹ • (hs ω • (augL : P3Vec (r + 1) →L[ℝ] ℝ))‖ ≤ Ch / hH.cl * wEnv γ' ω := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hφ0.le), Real.norm_eq_abs]
        have hL : ‖(augL : P3Vec (r + 1) →L[ℝ] ℝ)‖ ≤ 1 := opNorm_augL_le
        calc (1 + augL e * hs ω)⁻¹ * (|hs ω| * ‖(augL : P3Vec (r + 1) →L[ℝ] ℝ)‖)
            ≤ hH.cl⁻¹ * (Ch * wEnv γ' ω * 1) :=
              mul_le_mul (inv_anti₀ hcl hφ) (mul_le_mul (hH.bd_wEnv ω) hL (norm_nonneg _)
                (by have := hw0 γ' ω; positivity)) (by positivity) (inv_nonneg.2 hcl.le)
          _ = Ch / hH.cl * wEnv γ' ω := by ring
      calc ‖augDL hs dηL e x ω‖ ≤ CN * wEnv γ' ω + Ch / hH.cl * wEnv γ' ω :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (CN + Ch / hH.cl) * wEnv γ' ω := by ring
    bd_tau := fun x hx e he ω => by
      refine (norm_comp_augP_le' _).trans ((hA.bd_tau x hx (augP e) he.1 ω).trans ?_)
      exact mul_le_mul_of_nonneg_right hk (hw0 γ' ω)
    bd_th := fun x hx e he j ω => by
      refine (norm_comp_augP_le' _).trans ((hA.bd_th x hx (augP e) he.1 j ω).trans ?_)
      exact mul_le_mul_of_nonneg_right hk (mul_nonneg (hw0 γ' ω) (hw0 (γ j) ω))
    bd_be := fun x hx e he ω => by
      refine (norm_comp_augP_le' _).trans ((hA.bd_be x hx (augP e) he.1 ω).trans ?_)
      exact mul_le_mul_of_nonneg_right hk (hw0 γ' ω)
    E := fun e he => hH.augLS_assE (hA.E (augP e) he.1) he.2
    F := fun e he => hH.augLS_assF hs1 (hA.F (augP e) he.1) he.2
    logScale := fun e he x ω => by
      unfold augLS
      rw [hA.logScale (augP e) he.1 x ω]
      ring }

end HStar

end SemiparGrid52e

end MLEJets.Bridge
