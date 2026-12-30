import MLEJets.Bridge.GridCentNuisConsU_51h
import MLEJets.Bridge.GridJointCovData50e
import MLEJets.Bridge.GridProfFar50e

/-!
# Consistency in β for REML and profile ML on a box with arbitrary β-range

REML / profile-ML counterparts of `GridCentNuisConsU_51h`: the far bounds of the true REML and profile criteria of
the unclipped model (`farBound_reml`, `farBound_prof` from the unclipped far link `centNuisFarLinkUU`), consistency of
their exact maximisers over `centU Θb × H₁` (`cons_of_farLik_51h`, general), the transfer to the clipped model's law,
and thm:jointbeta for REML / profile ML on any box with arbitrary `β`-range, no consistency input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)



open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density

/-- **Consistency in `β` from a far bound** (general): if a criterion `Lik` has the far bound on
`{|β-β₀| ≥ 1/log(1/h)} × H` over `centU Θb` and is lower tight at `(0,η₀)`, then every exact maximiser over
`centU Θb × H₁` (`η₀ ∈ H₁ ⊆ H`) lies in `centU Θ` with probability tending to one, for every `Θ ⊇ Θb ∩ {|β-β₀| ≤ δ}`. -/
theorem cons_of_farLik_51h {p r : ℕ} (M : P3Model (p + 2) r) {Lik : ℕ → P3Vec (p + 2) → P3Vec r → M.Ω → ℝ}
    {x₀ : Jet p} {Θb Θ : Set (Jet p)} {h : ℕ → ℝ} {Δ : ℕ → Fin (p + 2) → ℝ} {H H1 : Set (P3Vec r)} {η0 : P3Vec r}
    (hMΔ : ∀ n a, M.Δ n a = Δ n a) (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) (hx₀Θ : x₀ ∈ Θb)
    (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    (hfar : P3FarBoundLik M Lik (P3far M (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θb h Δ) H))
    (hcmp : P3LowerTight (M.QM M.η0) (fun n ω => Lik n 0 η0 ω))
    {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    {uh : ℕ → M.Ω → P3Vec (p + 2)} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsMax Lik (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => M.QM M.η0 {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec (p + 2)) ∈ centU x₀ Θb h Δ n := by
    refine Eventually.of_forall fun n => ?_
    show centMap x₀ (h n) (Δ n) 0 ∈ Θb
    rw [centMap_zero]
    exact hx₀Θ
  have hnear := max_in_near_lik M (Unear := fun n => {u | u ∈ centU x₀ Θb h Δ n ∧
      |M.Δ n (iBeta p) * u (iBeta p)| < 1 / Real.log (1 / h n)})
    (far := P3far M (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θb h Δ) H)
    (fun n u hu hun η hη => by
      show u ∈ centU x₀ Θb h Δ n ∧ 1 / Real.log (1 / h n) ≤ |M.Δ n (iBeta p) * u (iBeta p)| ∧ η ∈ H
      exact ⟨hu, not_lt.1 fun hlt => hun ⟨hu, hlt⟩, hH1 hη⟩) h0 hη0 hfar hcmp
    (M.isAsMax_of_max hmax)
  have hh' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have h2 : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')
  have h3 : Tendsto (fun n => 1 / Real.log (1 / h n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (by simpa only [one_div] using h2)
  have hev : ∀ᶠ n in atTop, 1 / Real.log (1 / h n) < δ := h3.eventually (gt_mem_nhds hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnear (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [hev] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hin
  apply hω
  have hb : centMap x₀ (h n) (Δ n) (uh n ω) ∈ Θb := hin.1
  show centMap x₀ (h n) (Δ n) (uh n ω) ∈ Θ
  refine hslab _ hb ?_
  rw [centMap_beta]
  have := hin.2
  rw [hMΔ] at this
  rw [add_sub_cancel_left]
  linarith

section consUR

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

set_option maxHeartbeats 1600000 in
/-- **Consistency in `β` of the joint REML estimator for the true REML criterion on any box** (unclipped model). -/
theorem centNuisU_cons_reml_51h (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    {Θ : Set (Jet p)} {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r)
    (hmax : ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).IsMax
      (centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
        (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  set M := D.remlModel A X hX Ac hspan hk with hM
  have hc := D.isCovModel_toModel (A.withReml D.toCovData Ac hAinj)
  have hpath : P3RemlPath M D.toCovData Ac hAinj := by intro n u η ω; rfl
  let LF := centNuisFarLinkUU (hH := hH) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := Δ) (noise := noise) (h := h)
    (m := m) (hΔ := hΔ) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hband hDd hDint hgrid hΘc hΘv
    hx₀Θ hΘU (A.withReml D.toCovData Ac hAinj) (trivGrid M)
  let DF : MLEJets.MeanE.MeanData M.N (p + 2) (P3Vec r) r₀ :=
    { C := LF.C
      k := k
      Mx := X
      A := Ac
      AM := fun n => contrasts_kill_regressors (X n) (Ac n) (hspan n)
      A_inj := hAinj
      M_inj := hX
      card := hk }
  have hLr : ∀ n (w : P3Vec (p + 2) × P3Vec r) (ω : M.Ω), M.Lreml n w.1 w.2 ω =
      Real.log (mvGaussianPDFReal (DF.contrastCov.Sig n (LF.φ n w).1 (LF.φ n w).2)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 (M.data n ω))) /
        mvGaussianPDFReal (DF.contrastCov.Sig n 0 DF.contrastCov.η₀)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) := by
    intro n w ω
    have h1 : D.toCovData.Sig n w.1.ofLp w.2 = LF.C.Sig n (LF.φ n w).1 (LF.φ n w).2 := LF.hφ n w
    have h2 : D.toCovData.Sig n 0 D.toCovData.η₀ = LF.C.Sig n 0 LF.C.η₀ := LF.hbase n
    show (contrCov D.toCovData Ac hAinj).logLik n w.1.ofLp w.2 _ = _
    simp only [CovData.logLik, contrCov, MLEJets.MeanE.MeanData.contrastCov, h1, h2]
    rfl
  have hfarR := LF.farBound_reml hc.toP3IsCovAt DF rfl hLr trivial trivial 1 le_rfl
  have hcmp := lowerTight_lreml hpath rfl
  exact cons_of_farLik_51h M (fun n a => rfl) hh htend hx₀Θ hH1 hη0 hfarR hcmp hδ hslab hmax

set_option maxHeartbeats 1600000 in
/-- **Consistency in `β` of the joint profile ML estimator for the true profile criterion on any box** (unclipped model). -/
theorem centNuisU_cons_prof_51h (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    {Θ : Set (Jet p)} {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r)
    (hmax : ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).IsMax
      (centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  set M := D.remlModel A X hX Ac hspan hk with hM
  have hc := D.isCovModel_toModel (A.withReml D.toCovData Ac hAinj)
  have hpath : P3RemlPath M D.toCovData Ac hAinj := by intro n u η ω; rfl
  let LF := centNuisFarLinkUU (hH := hH) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := Δ) (noise := noise) (h := h)
    (m := m) (hΔ := hΔ) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hband hDd hDint hgrid hΘc hΘv
    hx₀Θ hΘU (A.withReml D.toCovData Ac hAinj) (trivGrid M)
  let DF : MLEJets.MeanE.MeanData M.N (p + 2) (P3Vec r) r₀ :=
    { C := LF.C
      k := k
      Mx := X
      A := Ac
      AM := fun n => contrasts_kill_regressors (X n) (Ac n) (hspan n)
      A_inj := hAinj
      M_inj := hX
      card := hk }
  have hLr : ∀ n (w : P3Vec (p + 2) × P3Vec r) (ω : M.Ω), M.Lreml n w.1 w.2 ω =
      Real.log (mvGaussianPDFReal (DF.contrastCov.Sig n (LF.φ n w).1 (LF.φ n w).2)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 (M.data n ω))) /
        mvGaussianPDFReal (DF.contrastCov.Sig n 0 DF.contrastCov.η₀)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) := by
    intro n w ω
    have h1 : D.toCovData.Sig n w.1.ofLp w.2 = LF.C.Sig n (LF.φ n w).1 (LF.φ n w).2 := LF.hφ n w
    have h2 : D.toCovData.Sig n 0 D.toCovData.η₀ = LF.C.Sig n 0 LF.C.η₀ := LF.hbase n
    show (contrCov D.toCovData Ac hAinj).logLik n w.1.ofLp w.2 _ = _
    simp only [CovData.logLik, contrCov, MLEJets.MeanE.MeanData.contrastCov, h1, h2]
    rfl
  have hpath' : P3RemlPath M (meanDataOfSpan D.toCovData X hX Ac hspan hk).C
      (meanDataOfSpan D.toCovData X hX Ac hspan hk).A (meanDataOfSpan D.toCovData X hX Ac hspan hk).A_inj := by
    intro n u η ω; rfl
  have hLik : ∀ n (w : P3Vec (p + 2) × P3Vec r) (ω : M.Ω),
      p3Lpr (M := M) (meanDataOfSpan D.toCovData X hX Ac hspan hk) n w.1 w.2 ω ≤
        M.Lreml n w.1 w.2 ω + DF.Dpr n (LF.φ n w).1 (LF.φ n w).2 := by
    intro n w ω
    refine le_of_eq ((p3Lpr_eq (M := M) _ hpath' n w.1 w.2 ω).trans ?_)
    have h1 : (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.Sig n w.1.ofLp w.2 =
        DF.C.Sig n (LF.φ n w).1 (LF.φ n w).2 := LF.hφ n w
    have h2 : (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.Sig n 0
        (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.η₀ = DF.C.Sig n 0 DF.C.η₀ := LF.hbase n
    have hx : (meanDataOfSpan D.toCovData X hX Ac hspan hk).Mx = DF.Mx := rfl
    congr 1
    unfold MLEJets.MeanE.MeanData.Dpr
    rw [h1, h2, hx]
  have hfarP := LF.farBound_prof hc.toP3IsCovAt DF rfl hLr hLik trivial trivial 1 le_rfl
  have hcmp := lowerTight_p3Lpr (M := M) (meanDataOfSpan D.toCovData X hX Ac hspan hk) hpath' rfl
  exact cons_of_farLik_51h M (fun n a => rfl) hh htend hx₀Θ hH1 hη0 hfarP hcmp hδ hslab hmax

set_option maxHeartbeats 1600000 in
/-- `centNuisU_cons_reml_51h` transferred to the clipped model's law `P₀` (`centNuisU_seqLaw_apply`). -/
theorem centNuisU_cons_reml_clip_51h (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    {Θ : Set (Jet p)} {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r)
    (hmax : ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).IsMax
      (centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
        (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0
      {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  have hc := centNuisU_cons_reml_51h hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη hd htend hHc hKunifEta hband hDd hDint hgrid
    hΘc hΘv hx₀Θ hΘU A X hX Ac hspan hk hH1 hη0 hδ hslab uh eh (fun n (ω : ∀ k, Fin (N k) → ℝ) => hmax n ω)
  refine hc.congr fun n => ?_
  exact centNuisU_seqLaw_apply hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη η0 _

set_option maxHeartbeats 1600000 in
/-- `centNuisU_cons_prof_51h` transferred to the clipped model's law `P₀` (`centNuisU_seqLaw_apply`). -/
theorem centNuisU_cons_prof_clip_51h (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    {Θ : Set (Jet p)} {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r)
    (hmax : ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).IsMax
      (centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0
      {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  have hc := centNuisU_cons_prof_51h hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη hd htend hHc hKunifEta hband hDd hDint hgrid
    hΘc hΘv hx₀Θ hΘU A X hX Ac hspan hk hH1 hη0 hδ hslab uh eh (fun n (ω : ∀ k, Fin (N k) → ℝ) => hmax n ω)
  refine hc.congr fun n => ?_
  exact centNuisU_seqLaw_apply hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη η0 _

end consUR

section boxRP

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (REML, `η₀ ∈ H₁`) for the true REML criterion on a box with arbitrary `β`-range, no consistency
input**: as `centNuis_jointbeta_unclipped_box_51h`, consistency from the REML far bound
(`centNuisU_cons_reml_51h`). -/
theorem centNuis_jointbeta_reml_unclipped_box_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U)
    (hbandb : centBandK (L η0) x₀ Θb h) (hDint : (interior Dd).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_reml_unclipped_cons_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax => ?_⟩
  exact hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax
    (centNuisU_cons_reml_clip_51h hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm hKη hd htend hHc hKunifEta hbandb hDd hDint hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU _ X hX Ac hspan hk hH1 hη0H1 hδ hslab uh eh hmax)

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (profile ML, `η₀ ∈ H₁`) for the true profile criterion on a box with arbitrary `β`-range, no
consistency input**: consistency from the profile far bound (`centNuisU_cons_prof_51h`). -/
theorem centNuis_jointbeta_prof_unclipped_box_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U)
    (hbandb : centBandK (L η0) x₀ Θb h) (hDint : (interior Dd).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_unclipped_cons_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax => ?_⟩
  exact hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax
    (centNuisU_cons_prof_clip_51h hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm hKη hd htend hHc hKunifEta hbandb hDd hDint hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU _ X hX Ac hspan hk hH1 hη0H1 hδ hslab uh eh hmax)

end boxRP

end MLEJets.Bridge
