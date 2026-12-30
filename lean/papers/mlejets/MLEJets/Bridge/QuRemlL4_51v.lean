import MLEJets.Bridge.QuRemlNear51u
import MLEJets.Bridge.ContrD3L4_51v
import MLEJets.Bridge.RemlConvD3_51v
import MLEJets.Bridge.RemlOpCondL4_51v
import MLEJets.Bridge.ContrKL51v
import MLEJets.Bridge.DprL4_51v

/-!
# `prop:qureml` on quasi-uniform designs, (U1) for the contrasts by the `L⁴` route

The round-51u reduction `prop_qureml_qu_of_nearL2_51u` needed a representation of the contrast data with bounded
envelopes (`BddOn`, `RegEnv`), which fails with unknown smoothness (logarithmic score envelopes). Here:

* `NlBetaFamily.prop_qureml_qu_of_contrL4_51v`: REML and profile maximisers over `{u : ϑ(n,u) ∈ Θₙ} × H₁`, every
  `ξ`; far region as in 51u; near region through `MeanData.far_U_c_d3` with (d3) at `η₀` of the contrasts
  (`L2Rep.unifQuadApproxOn_contr_base_L4`) and `TailHSBody` of the contrasts (`L2Rep.tailHSBody_contr_L4`) derived
  from unbounded-envelope (`L⁴`) hypotheses of a representation of the **full** data; `lem:remlfin`
  (`remlOpCond_of_l2_L4`) and the admissibility of `Dpr` (`dAdm_Dpr_ev_L4`) derived; remaining inputs: the
  contrast nuisance remainder `ContrNuisRem` on `H₁` (trivial for `H₁ = {η₀}`), the KL bound of the **full** data
  (the contrasts' by compression, `klM_contr_lower`), `EigBdd`, the `L⁴` hypotheses themselves; contiguity at `η₁` is
  derived from the nuisance clauses of `ass:scorebounds` (`QuNuisSB`, `mutContig_p1CovC_eta`), the design in a bounded set.
* `NlBetaFamily.prop_qureml_qu_eta0_contrL4_51v`: the case `H₁ = {η₀}` (`contrNuisRem_singleton`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper MLEJets.FarBlocks MLEJets.MeanE
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`prop:qureml` on quasi-uniform designs, contrasts through the `L⁴` route** (see the module docstring): the
far region is derived (`qureml_far_data_51u`); on the near region `Uₙ^near` (any sets with
`Uₙ^near ⊆ {ϑ(n,u) ∈ Θₙ}` covering the points with `|Δₙ_βu_β| ≤ C₀/Lₙ`), (d3) at `η₀` and the Hilbert–Schmidt far
bound of the contrast data are derived from the unbounded-envelope hypotheses of a representation `R` of the
**full** data (those `prop:qumle` verifies for `repQ`) by compression; the nuisance remainder of the contrasts on
`H₁` (`ContrNuisRem`, trivial for `H₁ = {η₀}`) is an input; `lem:remlfin` (`RemlOpCond`) is derived
(`remlOpCond_of_l2_L4`). -/
theorem prop_qureml_qu_of_contrL4_51v (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs) (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (hHc : IsCompact H) {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {C0 : ℝ} (hC0 : 1 < C0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) X hX Ac hspan hk)
    {R : L2Rep q (P2Vec r) Kd Y} {V : ∀ n, Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ}
    (hW : R.WhitensCov Dm.C.Sig V) (hη : R.η₀ = Dm.C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    (hLoc : R.LocalM) (hR4 : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    (hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁)
    {Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H' : Set (P2Vec r)} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ Unear n)
    (hhull : ∀ᶠ n in atTop, cubeHull (Unear n) ⊆ 𝒰 n) (hconv : Convex ℝ H') (hcpt : IsCompact H')
    (hη₀ : Dm.C.η₀ ∈ H') (hsubH : H₁ ⊆ H') {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H' c₁ C₁)
    (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hE : R.HE 𝒰 H')
    (Gη : ℕ → (Fin q → ℝ) → P2Vec r → Y → (P2Vec r →L[ℝ] ℝ)) (Kη : ℕ → Y → ℝ)
    (hj : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H', ∀ y,
      HasFDerivAt (fun w : (Fin q → ℝ) × P2Vec r => R.r n w.1 w.2 y)
        ((R.Dr n u η y).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)) +
          (Gη n u η y).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (u, η))
    (hGm : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H', AEStronglyMeasurable (Gη n u η) (R.ν n))
    (hGb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H', ∀ y, ‖Gη n u η y‖ ≤ Kη n y)
    (hKm : ∀ n, AEStronglyMeasurable (Kη n) (R.ν n))
    (hKi : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun y => Kη n y ^ 2 * chrW (R.φ n) y) (R.ν n) ∧
      ∫ y, Kη n y ^ 2 * chrW (R.φ n) y ∂R.ν n ≤ CK)
    (hDc : ∀ᶠ n in atTop, ∀ y, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => R.Dr n w.1 w.2 y) (𝒰 n ×ˢ H'))
    (hGc : ∀ᶠ n in atTop, ∀ y, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => Gη n w.1 w.2 y) (𝒰 n ×ˢ H'))
    (hdiff : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H',
      Integrable (fun y => (R.r n u η y - R.r n u R.η₀ y) ^ 2 * chrW (R.φ n) y) (R.ν n) ∧
      ∫ y, (R.r n u η y - R.r n u R.η₀ y) ^ 2 * chrW (R.φ n) y ∂R.ν n ≤ Cd)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H',
      c * ‖u‖ ^ 2 - C₀ ≤ Dm.C.klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho w₀ γ' Cη Dη D2η Dθη) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    {Dset : Set E} (hDb : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hF2H : R.HF2 H') (hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n))
    (hnearsub : ∀ n, Unear n ⊆ {u | P.cptN L Δ n u ∈ Θn})
    (hnearcov : ∀ n u, P.cptN L Δ n u ∈ Θn → u ∉ Unear n → cutP C0 L n < |Δ n P.iβ * u P.iβ|) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L Δ n u ∈ Θn}) H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hfar := P.qureml_far_data_51u hd L Kd x hx Δ hK hK1 hK₂ hfill hcs hsep hL hN hFarB hMη hgradAll hHc hρ hΘn0 hη₁ hC0 X hX Ac hspan hk
  rw [← hDm] at hfar
  obtain ⟨κ, a, b, hD, ha, hab, heig, heig0, hκ⟩ := hfar
  have hA : ∀ n, ({u | P.cptN L Δ n u ∈ Θn} \ Unear n) ×ˢ H₁ ⊆ P.farSet L Δ Θn H₁ (cutP C0 L) n := by
    rintro n ⟨u, η⟩ ⟨⟨hu, hun⟩, hη⟩
    exact ⟨hu, hnearcov n u hu hun, hη⟩
  have hd : Dm.C.IsDeriv := by rw [hDm]; exact P.isDeriv_p1CovC L Kd x Δ hx
  have hklA := klM_contr_lower Dm.A Dm.A_inj hW hη hint Dm.card hc₁ hspec
    (hhull.mono fun n hn => (subset_cubeHull _).trans hn) hkl
  -- contiguity of the full-data laws at `η₁` (`thm:lk-main`(c3)) from the nuisance clauses of ass:scorebounds
  obtain ⟨DH, hDH⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).exists_norm_le
  have hDH' : ∀ η ∈ H, ‖η - P.η0‖ ≤ max DH 0 := fun η hη =>
    (hDH _ (Set.sub_mem_sub hη rfl)).trans (le_max_left _ _)
  have hdec := hSB.decay P hN.η0mem hDH'
  have hctg := (P.mutContig_p1CovC_eta L Kd x Δ hx Wh hSB.γ'_gt (hdec P.ϑ0 hN.mem0 η₁ (hFarB.sub1 hη₁))
    (P.nlbetaN_dens (by omega) L Kd x Δ hDb hx hxD)).2
  have hcf : Contig (Pb Dm.C.toExper η₁) (Pb Dm.C.toExper Dm.C.toExper.η₀) := by rw [hDm]; exact hctg
  have hop := remlOpCond_of_l2_L4 hW hη hd hLoc hR4
  have hbase := L2Rep.unifQuadApproxOn_contr_base_L4 Dm.A Dm.A_inj hd hW hη hint (fun n a u => hdm n a u R.η₀) hLoc hR4 hC2
  have hd3A := unifQuadApproxOn_of_base_rem hbase hrem
  have htail := L2Rep.tailHSBody_contr_L4 (U := Unear) (H₁ := H₁) Dm.A Dm.A_inj hW hη hint h𝒰c hball hhull hconv
    hcpt hη₀ hsubH hc₁ hspec h4 hMm hI hrm hE Gη Kη hj hGm hGb hKm hKi hDc hGc hdiff
  -- admissibility of the profile correction (unbounded envelopes)
  have hr0 : ∀ᶠ n in atTop, ∀ η ∈ H', Integrable (fun y => |R.r n 0 η y| * chrW (R.φ n) y) (R.ν n) := by
    obtain ⟨Cd, hCd⟩ := hdiff
    filter_upwards [hCd, hball 0] with n hn hb0 η hη'
    have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n := hb0 (Metric.mem_closedBall_self le_rfl)
    have hi := (hn 0 h0 η hη').1
    have hz : ∀ y, R.r n 0 R.η₀ y = 0 := fun y => R.r_zero n y
    refine (hi.add (integrable_chrW (R.ortho n))).mono'
      ((continuous_abs.comp_aestronglyMeasurable (hrm n 0 η)).mul
        (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    have hc := chrW_nonneg (R.φ n) y
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc), hz y, sub_zero]
    have h1 : |R.r n 0 η y| ≤ R.r n 0 η y ^ 2 + 1 := by
      rcases le_total |R.r n 0 η y| 1 with h | h
      · nlinarith [sq_nonneg (R.r n 0 η y)]
      · nlinarith [sq_abs (R.r n 0 η y)]
    nlinarith [mul_le_mul_of_nonneg_right h1 hc]
  have hdadm := Dm.dAdm_Dpr_ev_L4 hW hη hc₁ hspec hE hF2H hrm hdm hI hr0 hball
    (hhull.mono fun n hn => (subset_cubeHull _).trans hn)
  exact Dm.far_U_c_d3 hUball hsubH hd3A htail hklA hop hEig hη₁ hcf hdadm hnearsub hA hD ha hab heig heig0 hκ

/-- **`prop:qureml` on quasi-uniform designs, nuisance known (`H₁ = {η₀}`)**: `prop_qureml_qu_of_contrL4_51v` with
the contrast nuisance remainder discharged (`contrNuisRem_singleton`). -/
theorem prop_qureml_qu_eta0_contrL4_51v (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs) (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc Θn : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H ({P.η0} : Set (P2Vec r)) βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (hHc : IsCompact H) {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) {η₁ : P2Vec r} (hη₁ : η₁ ∈ ({P.η0} : Set (P2Vec r)))
    {C0 : ℝ} (hC0 : 1 < C0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) X hX Ac hspan hk)
    {R : L2Rep q (P2Vec r) Kd Y} {V : ∀ n, Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ}
    (hW : R.WhitensCov Dm.C.Sig V) (hη : R.η₀ = Dm.C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    (hLoc : R.LocalM) (hR4 : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    {Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H' : Set (P2Vec r)} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ Unear n)
    (hhull : ∀ᶠ n in atTop, cubeHull (Unear n) ⊆ 𝒰 n) (hconv : Convex ℝ H') (hcpt : IsCompact H')
    (hη₀ : Dm.C.η₀ ∈ H') (hsubH : ({P.η0} : Set (P2Vec r)) ⊆ H') {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H' c₁ C₁)
    (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hE : R.HE 𝒰 H')
    (Gη : ℕ → (Fin q → ℝ) → P2Vec r → Y → (P2Vec r →L[ℝ] ℝ)) (Kη : ℕ → Y → ℝ)
    (hj : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H', ∀ y,
      HasFDerivAt (fun w : (Fin q → ℝ) × P2Vec r => R.r n w.1 w.2 y)
        ((R.Dr n u η y).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)) +
          (Gη n u η y).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (u, η))
    (hGm : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H', AEStronglyMeasurable (Gη n u η) (R.ν n))
    (hGb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H', ∀ y, ‖Gη n u η y‖ ≤ Kη n y)
    (hKm : ∀ n, AEStronglyMeasurable (Kη n) (R.ν n))
    (hKi : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun y => Kη n y ^ 2 * chrW (R.φ n) y) (R.ν n) ∧
      ∫ y, Kη n y ^ 2 * chrW (R.φ n) y ∂R.ν n ≤ CK)
    (hDc : ∀ᶠ n in atTop, ∀ y, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => R.Dr n w.1 w.2 y) (𝒰 n ×ˢ H'))
    (hGc : ∀ᶠ n in atTop, ∀ y, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => Gη n w.1 w.2 y) (𝒰 n ×ˢ H'))
    (hdiff : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H',
      Integrable (fun y => (R.r n u η y - R.r n u R.η₀ y) ^ 2 * chrW (R.φ n) y) (R.ν n) ∧
      ∫ y, (R.r n u η y - R.r n u R.η₀ y) ^ 2 * chrW (R.φ n) y ∂R.ν n ≤ Cd)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H',
      c * ‖u‖ ^ 2 - C₀ ≤ Dm.C.klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho w₀ γ' Cη Dη D2η Dθη) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    {Dset : Set E} (hDb : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hF2H : R.HF2 H') (hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n))
    (hnearsub : ∀ n, Unear n ⊆ {u | P.cptN L Δ n u ∈ Θn})
    (hnearcov : ∀ n u, P.cptN L Δ n u ∈ Θn → u ∉ Unear n → cutP C0 L n < |Δ n P.iβ * u P.iβ|) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L Δ n u ∈ Θn}) ({P.η0} : Set (P2Vec r)) S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hrem0 : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper ({P.η0} : Set (P2Vec r)) := by
    subst hDm; exact contrNuisRem_singleton _
  exact P.prop_qureml_qu_of_contrL4_51v hd L Kd x hx Δ hK hK1 hK₂ hfill hcs hsep hL hN hFarB hMη hgradAll hHc hρ
    hΘn0 hη₁ hC0 X hX Ac hspan hk hDm hW hη hint hLoc hR4 hC2 hrem0 h𝒰c hball hUball hhull hconv hcpt hη₀ hsubH
    hc₁ hspec h4 hMm hI hrm hE Gη Kη hj hGm hGb hKm hKi hDc hGc hdiff hkl hEig hSB Wh hDb hxD hF2H hdm hnearsub
    hnearcov

end NlBetaFamily

end MLEJets.NlBeta
