import MLEJets.Bridge.GridCentNuisBoxG0_51h

/-!
# thm:jointbeta (REML) on a box with arbitrary `β`-range for a closed `H₁ ∋ η*`

* `centNuisU_farReml_clip`: the REML far bound of the true contrast likelihood (unclipped far link, `farBound_reml`)
  under the clipped model's law `P₀`.
* `centNuis_lowerTight_lremlU`: lower tightness of the true REML criterion at `(ϑ₀,η*)` under `P₀` (Le Cam's first
  lemma for the contrasts, `lowerTight_lreml_of_contig`, from the contiguity of the data laws).
* **`centNuis_jointbeta_reml_box_paper_G0_51h`**: thm:jointbeta (REML) over `Θb × H₁`, `η* ∈ H₁` closed,
  Assumption G only at `η₀`, hypotheses on `Θb` only; norming `Δ_h(η*)`. Non-paper: `hKunifEta`, `hball`, `hJpos`.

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

section farClipR

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

set_option maxHeartbeats 1600000 in
/-- The REML far bound of the true REML criterion on `farB`, under the clipped model's `P₀`. -/
theorem centNuisU_farReml_clip (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d)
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
    Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0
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
  refine h2.congr fun n => ?_
  exact centNuisU_seqLaw_apply hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη η0 _

set_option maxHeartbeats 1600000 in
/-- **Le Cam's first lemma for the true REML criterion**: lower tightness of `centNuisLremlU(0,η*)` under `P₀` from
the contiguity `P_{ϑ₀,η*} ◁ P₀` of the data laws. -/
theorem centNuis_lowerTight_lremlU (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (A : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (ηs : P3Vec r)
    (hmc : P3Contig
      (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0 ηs)
      (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).Pn n 0
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)) :
    P3LowerTight (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.remlModel A X hX Ac hspan hk).η0)
      (fun n ω => centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac
        (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) n 0 ηs ω) := by
  set D := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData with hDdef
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
    rw [centNuisLremlU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A Ac hAinj n 0 ηs ω
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ηs)]
    exact Iff.rfl
  show M.QM M.η0 {ω : ∀ k, Fin (N k) → ℝ |
    centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAinj n 0 ηs ω < -K} ≤ _
  exact (congrArg (fun S => M.QM M.η0 S) e).le.trans hn

end farClipR

section boxG0R

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (REML) over `Θb × H₁`, `η* ∈ H₁` closed (`η₀ ∉ H₁` allowed), for the true REML criterion**,
hypotheses on the box `Θb` only (arbitrary `β`-range), Assumption G only at `η₀`; norming `Δ_h(η*)`.
Non-paper: `hKunifEta`, `hball`, `hJpos`. -/
theorem centNuis_jointbeta_reml_box_paper_G0_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBox_51h (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε hball
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_reml_paper_G0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hηsH1 => ?_⟩
  intro uh eh hmax
  set M := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00) X hX Ac hspan hk
    with hMdef
  have hloc : ∀ uh' eh', M.IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
      (centU x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h (centDelta Dd (L ηs) x₀ h)) H1 uh' eh' → M.Expand uh' M.η0 :=
    fun uh' eh' h' => (hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hηsH1 uh' eh'
      (isMax_clip_of_lremlU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00) Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) hΘ h')).1
  obtain ⟨u0, e0, hex⟩ := exists_isMax_lremlU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm
    ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    hΘc (fun x hx => (hΘ x hx).1.1) hx₀Θ hH1 hcl ⟨ηs, hηsH1⟩
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hHU.toAssHS hU hUc hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcmp := centNuis_lowerTight_lremlU hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm hKη (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00)
    X hX Ac hspan hk ηs (hcondH ηs hηs).1.1
  have hfar := fun K => centNuisU_farReml_clip hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm hKη hd
    htend hHc hKunifEta hbandb hDd (interior_nonempty_of_vol_51h hDd0 hDf) hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00)
    X hX Ac hspan hk K
  have hcons := cons_of_farB_51h M hh htend (hΘb hx₀Θ) hH1 hηsH1 hfar hcmp hδ hslab hmax
  have hexp := P3Model.expand_localise M (fun n u hu => hΘb hu) hloc hex hmax hcons
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hHU.toAssHS.η0_mem
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩

end boxG0R

end MLEJets.Bridge
