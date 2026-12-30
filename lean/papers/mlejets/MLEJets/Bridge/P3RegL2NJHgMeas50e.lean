import MLEJets.Bridge.P3RegL2NJHg

/-!
# The measurable derivative fields of `l2RepN` without an interior point of `H`

`measurable_DfG_apply` (`P3RegL2NJHg`) proves measurability of `ξ ↦ D_pg(ξ)v` at `p ∈ U × H` by difference quotients
inside the convex set `U × H`, which needs `(interior H).Nonempty`. Here the same measurability is obtained by
difference quotients inside `U × H'` (open), from measurability of `g` on `U × H'` (`hgm`); the downstream results
(`l2RepN_HC1on_JHg`, `l2RepN_RegDer_JHg`, `l2RepN_regMatchesL2Hg`, `l2RepN_lk_d_JHg`, `l2RepN_allMatchesL2Hg`,
`l2RepN_lk_d_JHg_full`) are restated with `hgm` in place of `hHi` (suffix `_m`; proofs those of `P3RegL2NJHg`).

`hgm` holds for instance for the density `g' (ϑ,e) = f(ϑ,η₀)` constant in `e` (`P3RegL2NJHgSingle50e`), which is
how a single-point `H = {η₀}` is treated.

No `sorry`, no `axiom`.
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

/-- `ξ ↦ D_pg(ξ)v` is measurable at `p ∈ U × H` when `g` is measurable on `U × H'` (no interior point of `H`
needed). -/
lemma measurable_DfG_apply_m (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    (hgm : ∀ θ ∈ U, ∀ e ∈ H', Measurable (g (θ, e))) {p : P3Vec q × P3Vec r}
    (hp : p ∈ U ×ˢ H) (v : P3Vec q × P3Vec r) : Measurable fun ξ => DfG g p ξ v := by
  have hC : Convex ℝ (U ×ˢ H') := hJ.U_convex.prod hJ.convex
  have hint : (interior (U ×ˢ H')).Nonempty := by
    rw [(hJ.U_open.prod hJ.isOpen).interior_eq]
    exact ⟨(M.ϑ0, M.η0), hJ.ϑ0_mem, hJ.H_sub hJ.η0_memH⟩
  refine measurable_apply_of_hasFDerivAt_convex (g := fun p ξ => g p ξ) hC hint ⟨hp.1, hJ.H_sub hp.2⟩
    (fun ξ => hasFDerivAt_DfG hJ ⟨hp.1, hJ.H_sub hp.2⟩ ξ) (fun p' hp' => ?_) v
  obtain ⟨θ', e'⟩ := p'
  exact hgm θ' hp'.1 e' hp'.2

section Fields

variable (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
  (hgm : ∀ θ ∈ U, ∀ e ∈ H', Measurable (g (θ, e)))
include hJ

include hHv hgm in
/-- **Joint `C¹` of `r` on `𝒰ₙ × H₀`** for `l2RepN`, (H)(i) for `g`, region `NRegionH U H`. -/
theorem l2RepN_HC1on_JHg_m (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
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
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (measurable_DfG_apply_m hJ hgm (hsubH w hw) _)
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

include hHv hgm in
/-- **Measurable derivative fields** (`RegDer`) for `l2RepN` with `Lη = LηNG`, (H)(i) for `g`. -/
theorem l2RepN_RegDer_JHg_m (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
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
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (measurable_DfG_apply_m hJ hgm hpH _) _).comp
      hof)).aestronglyMeasurable

include hHv hgm

/-- **`P3RegMatchesL2` for `l2RepN` with the nuisance atoms `nuisAtomsH U H`, (H)(i) for `g`.** -/
theorem l2RepN_regMatchesL2Hg_m (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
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
      l2RepN_HC1on_JHg_m hJ hHv hgm Cs h𝒰, l2RepN_HNmixOn_JHg hJ hCsN h𝒰, l2RepN_RegDer_JHg_m hJ hHv hgm Cs h𝒰⟩

/-- **(d3), (d1) Step 1 and Step 2 of (d) for `l2RepN`, (H)(i) for `g`**, given `P3AllMatchesL2`. -/
theorem l2RepN_lk_d_JHg_m (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N) (nobs : ℕ → ℝ)
    (hA : P3AllMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs)) :
    let P := M.toFoldCov.toCovData.toModel
      (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  p3Lk_d_of_l2 (l2RepN_repMatchesL2H hL A U H nobs) hA (l2RepN_regMatchesL2Hg_m hJ hHv hgm hB hCs hCsN A)

/-- The atoms of the `L²` route with the nuisance region `NRegionH U H`: `l2AtomsH U H`. -/
theorem l2RepN_allMatchesL2Hg_m (Cs : ℝ) (A : P3Atoms q r M.N) :
    P3AllMatchesL2 (M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => M.toFoldCov.toCovData.kl_law n u)
    (l2RepN_nuis_JHg hJ Cs _ M.toFoldCov.toCovData.SigU)

/-- **(d) for `l2RepN`, (H)(i) for `g`** (as `l2RepN_lk_d_JH_full`). -/
theorem l2RepN_lk_d_JHg_full_m (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs) (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N)
    (nobs : ℕ → ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A)
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  l2RepN_lk_d_JHg_m hJ hHv hgm hB hCs hCsN hL (A.withL2Spec (M.l2RepN Cs)) nobs
    (l2RepN_allMatchesL2Hg_m hJ hHv hgm Cs A)


end Fields

end P3FoldModelAB

end MLEJets.Bridge
