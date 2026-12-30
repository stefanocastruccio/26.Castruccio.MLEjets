import MLEJets.Bridge.GridCentNuisBoxU_51j
import MLEJets.Bridge.GridCentNuisBoxG0R_51h
import MLEJets.Bridge.GridCentNuisDprLower_51j

/-!
# REML / profile inputs of the localisation on the unclipped centred nuisance model

Native versions on `centNuisCovU` (no transfer to the clipped model's law) of: the far bounds of the true REML and
profile criteria (`centNuisU_farReml`, `centNuisU_farProf`, from `centNuisFarLinkUU`), Le Cam's first lemma for them
(`centNuisU_lowerTight_lreml`, `centNuisU_lowerTight_lpr`, the latter with `Dpr ≥ -(r₀/2)K` from
`centNuis_Sig_loewner`), and the existence of maximisers (`exists_isMax_lremlUU`, `exists_isMax_lprUU`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section remlU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `exists_isMax_lremlU` stated for the unclipped model. -/
theorem exists_isMax_lremlUU (A : P3Atoms (p + 2) r N) {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ U)
    (hx₀Θ : x₀ ∈ Θ) {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    ∃ (u0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (e0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r),
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
        (centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc) (centU x₀ Θ h Δ) H1 u0 e0 := by
  have hcontOn : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ContinuousOn
      (fun b : P3Vec (p + 2) × P3Vec r => centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc n b.1 b.2 ω)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
    intro n ω
    have hC := hH.centNuisSigC_continuousOn hx₀ hKη N hh hh1 m Δ hΘU hH1 n
    have hpd0 : ∀ b ∈ centU x₀ Θ h Δ n ×ˢ H1, (centNuisSigC L x₀ N h m Δ n b.1 b.2).PosDef := fun b hb => by
      rw [← centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
      exact (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig_pd n b.1 b.2
    have hCA : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => (Ac n)ᵀ * centNuisSigC L x₀ N h m Δ n b.1 b.2 * Ac n)
        (centU x₀ Θ h Δ n ×ˢ H1) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hC
    have hpd : ∀ b ∈ centU x₀ Θ h Δ n ×ˢ H1, ((Ac n)ᵀ * centNuisSigC L x₀ N h m Δ n b.1 b.2 * Ac n).PosDef :=
      fun b hb => posDef_AtSA (hpd0 b hb) (hAc n)
    have hlog := continuousOn_log_mvGaussianPDFReal hCA hpd (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n)))
    set C0 := (contrCov (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    refine (hlog.sub (continuousOn_const (c := Real.log (GaussianLean.Density.mvGaussianPDFReal
      (C0.Sig n 0 C0.η₀) (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n))))))).congr fun b hb => ?_
    have e1' : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n
        (WithLp.ofLp b.1) b.2 = centNuisSigC L x₀ N h m Δ n b.1 b.2 := by
      show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n
        (WithLp.toLp 2 (WithLp.ofLp b.1)) b.2 = _
      rw [WithLp.toLp_ofLp, centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
    have e1 : C0.Sig n (WithLp.ofLp b.1) b.2 = (Ac n)ᵀ * centNuisSigC L x₀ N h m Δ n b.1 b.2 * Ac n := by
      simp only [C0, contrCov]
      rw [e1']
      rfl
    show C0.logLik n (WithLp.ofLp b.1) b.2 (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n))) = _
    unfold CovData.logLik
    rw [log_mvG_div_eq (C0.Sig_pd n _ _) (C0.Sig_pd n _ _), e1]
    rfl
  have hK : ∀ n, IsCompact (centU x₀ Θ h Δ n ×ˢ H1) := fun n =>
    (isCompact_centU hΘc h hΔ n).prod (hH.H_compact.of_isClosed_subset hcl hH1)
  have hKne : ∀ n, (centU x₀ Θ h Δ n ×ˢ H1).Nonempty := fun n =>
    ⟨(0, hne.some), ⟨by rw [centU_eq, Set.mem_preimage, centMap_zero]; exact hx₀Θ, hne.some_mem⟩⟩
  have key : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ∃ b ∈ centU x₀ Θ h Δ n ×ˢ H1,
      IsMaxOn (fun b : P3Vec (p + 2) × P3Vec r =>
        centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc n b.1 b.2 ω) (centU x₀ Θ h Δ n ×ˢ H1) b :=
    fun n ω => (hK n).exists_isMaxOn (hKne n) (hcontOn n ω)
  choose B hBK hBmax using key
  refine ⟨fun n ω => (B n ω).1, fun n ω => (B n ω).2, fun n ω => ⟨(hBK n ω).1, (hBK n ω).2, fun u hu η hη => ?_⟩⟩
  exact isMaxOn_iff.1 (hBmax n ω) (u, η) ⟨hu, hη⟩

/-- `exists_isMax_lprU` stated for the unclipped model. -/
theorem exists_isMax_lprUU (A : P3Atoms (p + 2) r N) {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ U)
    (hx₀Θ : x₀ ∈ Θ) {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    ∃ (u0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (e0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r),
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
        (centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk) (centU x₀ Θ h Δ) H1 u0 e0 := by
  have hcontOn : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ContinuousOn
      (fun b : P3Vec (p + 2) × P3Vec r =>
        centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n b.1 b.2 ω)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
    intro n ω
    set K := centU x₀ Θ h Δ n ×ˢ H1
    have hC := hH.centNuisSigC_continuousOn hx₀ hKη N hh hh1 m Δ hΘU hH1 n
    set D0 := meanDataOfSpan (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac
      hspan hk
    have hS' : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => D0.C.Sig n (WithLp.ofLp b.1) b.2) K := by
      refine hC.congr fun b hb => ?_
      show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n
        (WithLp.toLp 2 (WithLp.ofLp b.1)) b.2 = _
      rw [WithLp.toLp_ofLp, centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
    -- contrast part
    have hCA : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => D0.contrastCov.Sig n (WithLp.ofLp b.1) b.2) K :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hS'
    have hlog := continuousOn_log_mvGaussianPDFReal hCA (fun b hb => D0.contrastCov.Sig_pd n _ _)
      (D0.contr n (WithLp.toLp 2 (ω n)))
    -- `Dpr` part
    have hinv : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => (D0.C.Sig n (WithLp.ofLp b.1) b.2)⁻¹) K := by
      intro b hb
      have h1 : ContinuousAt Inv.inv (D0.C.Sig n (WithLp.ofLp b.1) b.2) := continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (D0.C.Sig_pd n _ _).det_pos.ne')
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun b : P3Vec (p + 2) × P3Vec r => D0.C.Sig n (WithLp.ofLp b.1) b.2) h1 (hS' b hb)
    have hXSX : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r =>
        ((D0.Mx n)ᵀ * (D0.C.Sig n (WithLp.ofLp b.1) b.2)⁻¹ * D0.Mx n).det) K :=
      (continuous_id.matrix_det).comp_continuousOn
        (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hinv)
    have hXSXpos : ∀ b ∈ K, 0 < ((D0.Mx n)ᵀ * (D0.C.Sig n (WithLp.ofLp b.1) b.2)⁻¹ * D0.Mx n).det := fun b hb =>
      (posDef_AtSA (D0.C.Sig_pd n _ _).inv (D0.M_inj n)).det_pos
    have hD := (hXSX.log fun b hb => (hXSXpos b hb).ne').const_mul (1 / 2 : ℝ)
    refine ((hlog.sub (continuousOn_const (c := Real.log (GaussianLean.Density.mvGaussianPDFReal
      (D0.contrastCov.Sig n 0 D0.contrastCov.η₀) (D0.contr n (WithLp.toLp 2 (ω n))))))).add
      (hD.sub (continuousOn_const (c := (1 / 2 : ℝ) * Real.log ((D0.Mx n)ᵀ * (D0.C.Sig n 0 D0.C.η₀)⁻¹ *
        D0.Mx n).det)))).congr fun b hb => ?_
    show D0.Lpr n (WithLp.ofLp b.1) b.2 (WithLp.toLp 2 (ω n)) = _
    rw [MLEJets.MeanE.MeanData.Lpr_eq]
    unfold MLEJets.MeanE.MeanData.LA MLEJets.MeanE.MeanData.Dpr CovData.logLik
    rw [log_mvG_div_eq (D0.contrastCov.Sig_pd n _ _) (D0.contrastCov.Sig_pd n _ _)]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hK : ∀ n, IsCompact (centU x₀ Θ h Δ n ×ˢ H1) := fun n =>
    (isCompact_centU hΘc h hΔ n).prod (hH.H_compact.of_isClosed_subset hcl hH1)
  have hKne : ∀ n, (centU x₀ Θ h Δ n ×ˢ H1).Nonempty := fun n =>
    ⟨(0, hne.some), ⟨by rw [centU_eq, Set.mem_preimage, centMap_zero]; exact hx₀Θ, hne.some_mem⟩⟩
  have key : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ∃ b ∈ centU x₀ Θ h Δ n ×ˢ H1,
      IsMaxOn (fun b : P3Vec (p + 2) × P3Vec r =>
        centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n b.1 b.2 ω)
        (centU x₀ Θ h Δ n ×ˢ H1) b :=
    fun n ω => (hK n).exists_isMaxOn (hKne n) (hcontOn n ω)
  choose B hBK hBmax using key
  refine ⟨fun n ω => (B n ω).1, fun n ω => (B n ω).2, fun n ω => ⟨(hBK n ω).1, (hBK n ω).2, fun u hu η hη => ?_⟩⟩
  exact isMaxOn_iff.1 (hBmax n ω) (u, η) ⟨hu, hη⟩

set_option maxHeartbeats 1600000 in
/-- The REML far bound of the true REML criterion on `farB` (unclipped model). -/
theorem centNuisU_farReml (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (K : ℝ) :
    Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0
      {ω | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
        (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n w.1 w.2 ω}) atTop (𝓝 0) := by
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  set M := D.remlModel A X hX Ac hspan hk with hM
  have hc := D.isCovModel_toModel (A.withReml D.toCovData Ac hAinj)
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
  have h2 : Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω : ∀ k, Fin (N k) → ℝ | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
        Ac hAinj n w.1 w.2 ω}) atTop (𝓝 0) := hfarR K
  exact h2

set_option maxHeartbeats 1600000 in
/-- Le Cam's first lemma for the true REML criterion (unclipped model). -/
theorem centNuisU_lowerTight_lreml (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (ηs : P3Vec r)
    (hmc : P3Contig
      (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0 ηs)
      (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)) :
    P3LowerTight (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)
      (fun n ω => centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
        (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n 0 ηs ω) := by
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  set M := D.remlModel A X hX Ac hspan hk with hM
  have hc := D.isCovModel_toModel (A.withReml D.toCovData Ac hAinj)
  have hCv : P3CovLik M D.toCovData := hc.covLik
  have hpath : P3RemlPath M D.toCovData Ac hAinj := by intro n u η ω; rfl
  have hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 ηs))
      (fun n => multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 M.η0)) :=
    contig_map_of_p3Contig hmc (fun n x => AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 x)) (fun n => by fun_prop)
      (fun n => D.contrast_law Ac hAinj n ηs) (fun n => D.contrast_law Ac hAinj n D.η0)
  have hLT := lowerTight_lreml_of_contig hCv hpath hcontig
  intro ε hε
  obtain ⟨K, hK⟩ := hLT ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have e : {ω : ∀ k, Fin (N k) → ℝ | centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAinj n 0 ηs ω < -K} =
      {ω | M.Lreml n 0 ηs ω < -K} := by
    ext ω
    show centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAinj n 0 ηs ω < -K ↔ M.Lreml n 0 ηs ω < -K
    exact Iff.rfl
  show M.QM M.η0 {ω : ∀ k, Fin (N k) → ℝ |
    centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAinj n 0 ηs ω < -K} ≤ _
  exact (congrArg (fun S => M.QM M.η0 S) e).le.trans hn

/-- Lower tightness of the true profile criterion at `(ϑ₀,η*)` (unclipped model). -/
theorem centNuisU_lowerTight_lpr (hUc : Convex ℝ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hmc : P3Contig
      (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0 ηs)
      (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)) :
    P3LowerTight (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)
      (fun n ω => centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n 0 ηs ω) := by
  have hLA := centNuisU_lowerTight_lreml hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm A X hX Ac hspan hk ηs hmc
  obtain ⟨K, hK0, hS⟩ := centNuis_Sig_loewner hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  set Dm := meanDataOfSpan (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan hk
    with hDm
  have hD : ∀ n, -((r₀ : ℝ) / 2 * K) ≤ Dm.Dpr n 0 ηs := fun n => by
    have hpsd : (Real.exp K • Dm.C.Sig n 0 Dm.C.η₀ - Dm.C.Sig n 0 ηs).PosSemidef := by
      have e1 : Dm.C.Sig n 0 Dm.C.η₀ = (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n 0 η0 := by
        show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) η0 = _
        rw [WithLp.toLp_zero, centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
          (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)]
        rfl
      have e2 : Dm.C.Sig n 0 ηs = (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n 0 ηs := by
        show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) ηs = _
        rw [WithLp.toLp_zero, centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ηs
          (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ηs)]
        rfl
      rw [e1, e2]
      exact hS n 0 ηs hηs
    have := Dm.Dpr_ge_of_loewner n 0 ηs (Real.exp_pos K) hpsd
    rwa [Real.log_exp] at this
  have hlpr : ∀ n ω, centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n 0 ηs ω - (r₀ : ℝ) / 2 * K ≤
      centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n 0 ηs ω := fun n ω => by
    have e : centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n 0 ηs ω =
        Dm.Lpr n (WithLp.ofLp 0) ηs (WithLp.toLp 2 (ω n)) := rfl
    have e2 : Dm.LA n (WithLp.ofLp 0) ηs (WithLp.toLp 2 (ω n)) = centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
        Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n 0 ηs ω := rfl
    rw [e, MLEJets.MeanE.MeanData.Lpr_eq, e2]
    have := hD n
    simp only [WithLp.ofLp_zero] at *
    linarith
  intro ε hε
  obtain ⟨K', hK'⟩ := hLA ε hε
  refine ⟨K' + (r₀ : ℝ) / 2 * K, hK'.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [hlpr n ω]

set_option maxHeartbeats 1600000 in
/-- The profile far bound of the true profile criterion on `farB` (unclipped model). -/
theorem centNuisU_farProf (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (K : ℝ) :
    Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0
      {ω | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk
        n w.1 w.2 ω}) atTop (𝓝 0) := by
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  set M := D.remlModel A X hX Ac hspan hk with hM
  have hc := D.isCovModel_toModel (A.withReml D.toCovData Ac hAinj)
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
  have h2 : Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω : ∀ k, Fin (N k) → ℝ | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
        X hX Ac hspan hk n w.1 w.2 ω}) atTop (𝓝 0) := hfarP K
  exact h2

end remlU

end MLEJets.Bridge
