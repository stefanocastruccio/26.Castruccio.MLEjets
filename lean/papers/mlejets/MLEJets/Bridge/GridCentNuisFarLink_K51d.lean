import MLEJets.Bridge.GridCentNuisJointRed_K51d
import MLEJets.Bridge.P3CentModelUFarLink

/-!
# The far link (`P3GridFarLinkN`) of the centred model with nuisance, uniform over the compact `H`

Paper: `supp/part3.tex`, proof of thm:jointbeta, (U2) (l.810–816): `𝒫' = Θ' × H''`, the nuisance being further raw
coordinates; the bounds of the far brackets hold uniformly; the band condition at `(ϑ,η)`.

Raw coordinates `(ϑ, η) ↦ joinR (rawv ϑ) η ∈ ℝ^{p+2+r}`; the far covariance data `farCovN` (`Σₙ(v,η) = Σ_h[f]` with
`f = fClipN` the density `e^{L_η(ϑ)}` clipped to `U × H`).

* `fClipN`, `farCovN`, `cnPhiN`, `centNuis_Sig_eq_farCovN`, `centNuis_Sig0_eq_farCovN`: the covariance identities.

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

/-- The jet part of raw coordinates `(ϑ, η)`. -/
def fstR (v : Fin (p + 2 + r) → ℝ) : Fin (p + 2) → ℝ := fun i => v (Fin.castAdd r i)

/-- The nuisance part of raw coordinates `(ϑ, η)`. -/
def sndR (v : Fin (p + 2 + r) → ℝ) : P3Vec r := WithLp.toLp 2 (fun j => v (Fin.natAdd (p + 2) j))

/-- Raw coordinates of `(ϑ, η)`. -/
def joinR (v : Fin (p + 2) → ℝ) (e : P3Vec r) : Fin (p + 2 + r) → ℝ := Fin.append v (WithLp.ofLp e)

@[simp] lemma fstR_joinR (v : Fin (p + 2) → ℝ) (e : P3Vec r) : fstR (joinR v e) = v := by
  funext i; simp [fstR, joinR]

@[simp] lemma sndR_joinR (v : Fin (p + 2) → ℝ) (e : P3Vec r) : sndR (joinR v e) = e := by
  simp [sndR, joinR]

/-- The density `e^{L_η(ϑ)}` in raw coordinates, clipped to `U × H` (`e^{L_{η₀}(ϑ₀)}` outside). -/
def fClipN (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (H : Set (P3Vec r))
    (η0 : P3Vec r) (v : Fin (p + 2 + r) → ℝ) (ω : Fin d → ℝ) : ℝ :=
  if jetR (fstR v) ∈ U ∧ sndR v ∈ H then Real.exp (L (sndR v) (jetR (fstR v)) ω) else Real.exp (L η0 x₀ ω)

lemma fClipN_of_mem {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {H : Set (P3Vec r)}
    {η0 : P3Vec r} {v : Fin (p + 2 + r) → ℝ} (hv : jetR (fstR v) ∈ U ∧ sndR v ∈ H) :
    fClipN L x₀ U H η0 v = fun ω => Real.exp (L (sndR v) (jetR (fstR v)) ω) := by
  funext ω; simp [fClipN, hv]

lemma fClipN_eq_some {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {H : Set (P3Vec r)}
    {η0 : P3Vec r} (hx₀ : x₀ ∈ U) (hη0 : η0 ∈ H) (v : Fin (p + 2 + r) → ℝ) :
    ∃ e ∈ H, ∃ y ∈ U, fClipN L x₀ U H η0 v = fun ω => Real.exp (L e y ω) := by
  by_cases hv : jetR (fstR v) ∈ U ∧ sndR v ∈ H
  · exact ⟨_, hv.2, _, hv.1, fClipN_of_mem hv⟩
  · exact ⟨η0, hη0, x₀, hx₀, by funext ω; simp [fClipN, hv]⟩

section farCovN

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `e^{L_e(y,·)}`, `e ∈ H`, `y ∈ U`, is a folded density (Assumption E at `e` and K(i) at `e`). -/
lemma foldDens_expN (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    {e : P3Vec r} (he : e ∈ H) {y : Jet p} (hy : y ∈ U) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    FoldDens h (fun ω => Real.exp (L e y ω)) :=
  foldDens_exp_at (hH.E e he) (hKη e he) hy hh hh1

open Microergodic.CompanionLoc in
/-- **The far covariance data with nuisance**: `Σₙ(v, η) = Σ_{hₙ}[fClipN(ϑ₀ + v, η)]` on the grid design. -/
def farCovN (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hm : ∀ n, Function.Injective (m n)) : CovData N (p + 2) (P3Vec r) where
  Sig n v e := gridSig (dotB d) (h n) (m n) (fClipN L x₀ U H η0 (joinR (rawv x₀ + v) e))
  dSig _ _ _ := 0
  η₀ := η0
  Sig_pd n v e := by
    obtain ⟨e', he', y, hy, eq⟩ := fClipN_eq_some (L := L) (U := U) (H := H) hx₀ hH.η0_mem (joinR (rawv x₀ + v) e)
    have hEy := assE_at (hH.E e' he') (hKη e' he') hy
    obtain ⟨c, C, hc, -, hb⟩ := assE_sup hEy
    rw [eq]
    exact gridSig_posDef (dotB d) hc (by linarith [hEy.decay]) (hh n) (hh1 n) dotB_apply (hm n)
      (fun η => (hb η).1) (fun η => (hb η).2) (hEy.cont y hy).measurable (fun η => hEy.even y hy η)
  dSig_symm _ _ _ := by simp

end farCovN

section farLinkN

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The raw displacement and the nuisance (read in `H`) of the parameter at `(u, η)`. -/
def cnPhiN (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) : (Fin (p + 2) → ℝ) × P3Vec r :=
  (rawv (cent x₀.2.2 (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n w.1)) - rawv x₀,
    cnH H η0 w.2)

open Microergodic.CompanionLoc in
/-- **`Σₙ(u, η) = C.Σₙ(φₙ(u, η))`** for the centred model with nuisance and `farCovN`. -/
theorem centNuis_Sig_eq_farCovN (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (A : P3Atoms (p + 2) r N) (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Sig n w.1 w.2 =
      (farCovN hH hKη hx₀ N h hh hh1 m hm).Sig n (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).1
        (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).2 := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set y := cent x₀.2.2 (h n) (S0.ptS n w.1) with hy
  have hyU : y ∈ U := (S0.ptS_mem n w.1).1.1
  have he := cnH_mem hH.η0_mem w.2
  show specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L (cnH H η0 w.2) y ω)))) =
    gridSig (dotB d) (h n) (m n) (fClipN L x₀ U H η0 (joinR (rawv x₀ + (rawv y - rawv x₀)) (cnH H η0 w.2)))
  rw [add_sub_cancel, fClipN_of_mem (by rw [fstR_joinR, sndR_joinR, jetR_rawv]; exact ⟨hyU, he⟩), fstR_joinR,
    sndR_joinR, jetR_rawv]
  exact specCov_grid_eq_covMat (dotB d) (hh n) dotB_apply (m n) (foldDens_expN hH hKη he hyU (hh n) (hh1 n))

/-- The base point: `Σₙ(0, η₀) = C.Σₙ(0, η₀)`. -/
theorem centNuis_Sig0_eq_farCovN (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (A : P3Atoms (p + 2) r N) (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Sig n 0
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0 =
      (farCovN hH hKη hx₀ N h hh hh1 m hm).Sig n 0 (farCovN hH hKη hx₀ N h hh hh1 m hm).η₀ := by
  have e := centNuis_Sig_eq_farCovN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη A n (0, η0)
  have e2 : (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (0, η0)).1 = 0 := by
    show rawv (cent x₀.2.2 (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n 0)) - rawv x₀ = 0
    rw [P3FoldModelN.ptS_zero]
    show rawv (cent x₀.2.2 (h n) (ofJet x₀)) - rawv x₀ = 0
    rw [cent_ofJet, sub_self]
  have e3 : (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (0, η0)).2 = η0 := cnH_of_mem hH.η0_mem
  rw [e2, e3] at e
  exact e

@[simp] lemma joinR_castAdd (v : Fin (p + 2) → ℝ) (e : P3Vec r) (i : Fin (p + 2)) :
    joinR v e (Fin.castAdd r i) = v i := by simp [joinR]

/-- **The far region in raw coordinates**: `(u, η)` far (`|Δ_ββu_β| ≥ C₀/L`, `u ∈ centU Θ`, `η ∈ H`) has raw
parameter `(A_h(ϑᶜ₀+Δₙu), η) ∈ Θ × H` with `|β - β₀| ≥ C₀/L` (`Θ` inside the domain of `centModel`). -/
theorem centNuisFarOf (Θ : Set (Jet p))
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (A : P3Atoms (p + 2) r N) (C0 : ℝ) (n : ℕ) (w : P3Vec (p + 2) × P3Vec r)
    (hw : w ∈ P3far ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) C0 (centU x₀ Θ h Δ) H n) :
    joinR (rawv x₀ + (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).1)
        (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).2 ∈ {v | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H} ∧
      C0 / Real.log (1 / h n) ≤
        |joinR (rawv x₀ + (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).1)
            (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).2 (Fin.castAdd r (iBeta p)) -
          joinR (rawv x₀) η0 (Fin.castAdd r (iBeta p))| := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  obtain ⟨hu, hfar, hη⟩ := hw
  have hmem : S0.pt n w.1 ∈ S0.Θ' n := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ _ hu
    exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  have hpt : S0.ptS n w.1 = S0.pt n w.1 := by unfold P3FoldModelN.ptS; rw [ite_eq_left hmem]
  have e1 : rawv x₀ + (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).1 =
      rawv (cent x₀.2.2 (h n) (S0.pt n w.1)) := by
    show rawv x₀ + (rawv (cent x₀.2.2 (h n) (S0.ptS n w.1)) - rawv x₀) = _
    rw [hpt, add_sub_cancel]
  have e2 : (cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w).2 = w.2 := cnH_of_mem hη
  rw [e1, e2]
  refine ⟨⟨by rw [fstR_joinR, jetR_rawv]; exact hu, by rw [sndR_joinR]; exact hη⟩, ?_⟩
  rw [joinR_castAdd, joinR_castAdd, rawv_beta, rawv_beta, cent_beta]
  have he0 := cnH_mem hH.η0_mem η0
  have hb := centModel_beta_sub (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m hΔ
    hh hh1 hm n (WithLp.ofLp w.1)
  rw [WithLp.toLp_ofLp] at hb
  have e3 : WithLp.ofLp (S0.pt n w.1) (iBeta p) = (jetOf (S0.pt n w.1)).2.2 := rfl
  rw [e3]
  have hb' : (jetOf (S0.pt n w.1)).2.2 - x₀.2.2 =
      Δ n (Fin.succ (Fin.last p)) * WithLp.ofLp w.1 (Fin.succ (Fin.last p)) := hb
  rw [hb']
  exact hfar

end farLinkN

section farClassN

/-- `fstR` as a continuous linear map. -/
def fstRL : (Fin (p + 2 + r) → ℝ) →L[ℝ] (Fin (p + 2) → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd r i)

/-- `sndR` as a continuous linear map. -/
def sndRL : (Fin (p + 2 + r) → ℝ) →L[ℝ] P3Vec r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd (p + 2) j))

@[simp] lemma fstRL_apply (v : Fin (p + 2 + r) → ℝ) : (fstRL : (Fin (p + 2 + r) → ℝ) →L[ℝ] _) v = fstR v := rfl
@[simp] lemma sndRL_apply (v : Fin (p + 2 + r) → ℝ) : (sndRL : (Fin (p + 2 + r) → ℝ) →L[ℝ] _) v = sndR v := rfl

lemma fstR_single_castAdd (i : Fin (p + 2)) :
    fstR (Pi.single (Fin.castAdd r i) (1 : ℝ) : Fin (p + 2 + r) → ℝ) = Pi.single i 1 := by
  funext k
  simp only [fstR, Pi.single_apply]
  by_cases hk : k = i
  · subst hk; simp
  · rw [ite_eq_right hk, ite_eq_right]; intro h; exact hk (Fin.castAdd_injective _ _ h)

lemma sndR_single_castAdd (i : Fin (p + 2)) :
    sndR (Pi.single (Fin.castAdd r i) (1 : ℝ) : Fin (p + 2 + r) → ℝ) = 0 := by
  ext j
  simp only [sndR, Pi.single_apply, PiLp.zero_apply]
  rw [ite_eq_right]
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma fstR_single_natAdd (j : Fin r) :
    fstR (Pi.single (Fin.natAdd (p + 2) j) (1 : ℝ) : Fin (p + 2 + r) → ℝ) = 0 := by
  funext k
  simp only [fstR, Pi.single_apply, Pi.zero_apply]
  rw [ite_eq_right]
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma sndR_single_natAdd (j : Fin r) :
    sndR (Pi.single (Fin.natAdd (p + 2) j) (1 : ℝ) : Fin (p + 2 + r) → ℝ) = EuclideanSpace.single j 1 := by
  show WithLp.toLp 2 _ = WithLp.toLp 2 _
  congr 1
  funext k
  simp only [Pi.single_apply]
  by_cases hk : k = j
  · subst hk; simp
  · rw [ite_eq_right hk, ite_eq_right]; intro h; exact hk (Fin.natAdd_injective _ _ h)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The linear map `v ↦ (jetR (fstR v), sndR v)`. -/
def jointRL : (Fin (p + 2 + r) → ℝ) →L[ℝ] Jet p × P3Vec r := (jetRL.comp fstRL).prod sndRL

lemma jointRL_apply (v : Fin (p + 2 + r) → ℝ) :
    (jointRL : (Fin (p + 2 + r) → ℝ) →L[ℝ] Jet p × P3Vec r) v = (jetR (fstR v), sndR v) := rfl

/-- **The bracket class of `cor:far`, uniformly over `Θ × H`** (proof of thm:jointbeta, (U2), supp/part3.tex
l.810–813): the densities `f_{ϑ,η}`, `(ϑ,η) ∈ Θ × H`, lie in one class `InFarClass c C A s` (`s = 2β`), and the
raw-coordinate gradient of `log f_{ϑ,η}(ω)` (jet and nuisance coordinates) is `≤ M(1 + log(1+|ω|))`. Inputs:
Assumption K(i) at every `η ∈ H` (`hKη`, supp/part3.tex l.775), Assumption H (`|∂_η log f| ≤ C_N w_{γ'}`, F(i)
uniformly over `H` by `AssHS.first_unif`, two-sided bounds uniform in `η` by `AssHS.exists_L_sub_le`), and
**`hKunifEta`: the `ω`-gradient bound of K(i) with one constant for all `η ∈ H`** (the paper states K(i) for each
`f_{ϑ,η}`, l.775, and uses its constants uniformly over `H` in the proof, l.811–812). -/
theorem centNuisFarClass (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hΘU : Θ ⊆ U) {R : ℝ} (hΘR : ∀ x ∈ Θ, |x.2.2| ≤ R) :
    ∃ (c Cc Acl sm sp Msc : ℝ) (sexp : (Fin (p + 2 + r) → ℝ) → ℝ)
      (F' : (Fin d → ℝ) → (Fin (p + 2 + r) → ℝ) → (Fin (p + 2 + r) → ℝ) →L[ℝ] ℝ),
    0 < c ∧ c ≤ Cc ∧ (d : ℝ) < sm ∧ 0 ≤ Acl ∧ 0 ≤ Msc ∧
    (∀ v ∈ {v : Fin (p + 2 + r) → ℝ | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H}, sm ≤ sexp v ∧ sexp v + 1 ≤ sp ∧
      InFarClass c Cc Acl (sexp v) (fClipN L x₀ U H η0 v)) ∧
    (∀ ω, ∀ v ∈ {v : Fin (p + 2 + r) → ℝ | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H},
      HasFDerivWithinAt (fun v => Real.log (fClipN L x₀ U H η0 v ω)) (F' ω v)
        {v : Fin (p + 2 + r) → ℝ | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H} v) ∧
    (∀ ω, ∀ v ∈ {v : Fin (p + 2 + r) → ℝ | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H}, ∀ a, |F' ω v (Pi.single a 1)| ≤
      Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖))) := by
  obtain ⟨⟨βm, hβm, hβ⟩, ⟨c, C, hc, hb⟩, -, -⟩ := hKη η0 hH.η0_mem
  obtain ⟨K1, hK10, hL1⟩ := hH.exists_L_sub_le
  obtain ⟨Cg, hg⟩ := hKunifEta
  obtain ⟨C1, hC10, hC1⟩ := hH.first_unif
  have hCN := hH.CN_nonneg
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set c2 := Real.exp (-K1) * c with hc2def
  set C2 := Real.exp K1 * C with hC2def
  have hc2 : 0 < c2 := by positivity
  set K := max 1 √(d : ℝ) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  set sp := 2 * max R βm + 1 with hspdef
  set c' := c2 * K ^ (-sp) with hc'def
  have hc' : 0 < c' := by positivity
  set A := √(d : ℝ) * |Cg| with hAdef
  have hA : 0 ≤ A := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨c', max C2 c', A * K, 2 * βm, sp, |C1| + 2 + CN, fun v => 2 * (jetR (fstR v)).2.2,
    fun ω v => (fderiv ℝ (jL L ω) (jointRL v)).comp jointRL, hc', le_max_right _ _, by linarith,
    by positivity, by positivity, fun v hv => ?_, fun ω v hv => ?_, fun ω v hv a => ?_⟩
  · set x := jetR (fstR v)
    set e := sndR v
    have hxU : x ∈ U := hΘU hv.1
    have he : e ∈ H := hv.2
    have hβx := hβ x hxU
    have hRx : x.2.2 ≤ max R βm := le_trans (le_abs_self _) ((hΘR x hv.1).trans (le_max_left _ _))
    refine ⟨by linarith, by linarith, ?_⟩
    rw [fClipN_of_mem ⟨hxU, he⟩]
    have hs : (d : ℝ) < 2 * x.2.2 := by linarith
    have hreg := (hKη e he).2.2.1 x hxU
    have hcl := inFarClass_of_euclid (f := fun ω => Real.exp (L e x ω)) hc2.le hA hs
      (fun η => by
        have h1 := (hb x hxU η).1
        have h2 : Real.exp (-K1) * Real.exp (L η0 x η) ≤ Real.exp (L e x η) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hL1 e he x hxU η)).1])
        rw [eNorm_eq_norm_toLp, show -2 * x.2.2 = -(2 * x.2.2) by ring] at h1
        calc c2 * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-(2 * x.2.2)) =
            Real.exp (-K1) * (c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-(2 * x.2.2))) := by
              simp only [c2]; ring
          _ ≤ Real.exp (-K1) * Real.exp (L η0 x η) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ _ := h2)
      (fun η => by
        have h1 := (hb x hxU η).2
        have h2 : Real.exp (L e x η) ≤ Real.exp K1 * Real.exp (L η0 x η) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hL1 e he x hxU η)).2])
        rw [eNorm_eq_norm_toLp, show -2 * x.2.2 = -(2 * x.2.2) by ring] at h1
        calc Real.exp (L e x η) ≤ Real.exp K1 * Real.exp (L η0 x η) := h2
          _ ≤ Real.exp K1 * (C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-(2 * x.2.2))) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = C2 * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-(2 * x.2.2)) := by simp only [C2]; ring)
      hreg.1.continuous.rexp.measurable (fun η => (hH.E e he).even x hxU η)
      (fun y => (Real.exp (L e x (WithLp.ofLp y)) • fderiv ℝ (L e x) (WithLp.ofLp y)).comp ofLpCLM)
      (fun y _ => (((hreg.1.differentiable one_ne_zero (WithLp.ofLp y)).hasFDerivAt).exp).comp y
        ofLpCLM.hasFDerivAt)
      (fun y _ => by
        set η := WithLp.ofLp y
        have hdx : DifferentiableAt ℝ (L e x) η := hreg.1.differentiable one_ne_zero η
        have h1 : ‖fderiv ℝ (L e x) η‖ ≤ A * (1 + ‖y‖)⁻¹ := by
          calc ‖fderiv ℝ (L e x) η‖ ≤ √(d : ℝ) * gradNorm (L e x) η := norm_fderiv_le_sqrt_mul_gradNorm hdx
            _ ≤ √(d : ℝ) * (|Cg| * Partials19b.wEnv 1 η) := mul_le_mul_of_nonneg_left
                ((hg e he x hxU η).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (wEnv_nonneg 1 η)))
                (Real.sqrt_nonneg _)
            _ = A * (1 + ‖y‖)⁻¹ := by
                rw [wEnv_one, eNorm_eq_norm_toLp, WithLp.toLp_ofLp]; ring
        calc ‖(Real.exp (L e x η) • fderiv ℝ (L e x) η).comp ofLpCLM‖
            ≤ ‖Real.exp (L e x η) • fderiv ℝ (L e x) η‖ *
                ‖(ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Real.exp (L e x η) • fderiv ℝ (L e x) η‖ * 1 :=
              mul_le_mul_of_nonneg_left norm_ofLpCLM_le (norm_nonneg _)
          _ = Real.exp (L e x η) * ‖fderiv ℝ (L e x) η‖ := by
              rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (L e x η) * (A * (1 + ‖y‖)⁻¹) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = A * (1 + ‖y‖)⁻¹ * Real.exp (L e x η) := by ring)
    refine InFarClass.mono hcl ?_ (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)) hc2.le
  · have hz : jointRL v ∈ U ×ˢ H' := by rw [jointRL_apply]; exact ⟨hΘU hv.1, hH.H_sub hv.2⟩
    have hd : HasFDerivAt (fun w => jL L ω (jointRL w))
        ((fderiv ℝ (jL L ω) (jointRL v)).comp jointRL) v :=
      HasFDerivAt.comp (g := jL L ω) v (hH.jL_hasFDerivAt hU hz ω) jointRL.hasFDerivAt
    refine hd.hasFDerivWithinAt.congr (fun w hw => ?_) ?_
    · rw [fClipN_of_mem ⟨hΘU hw.1, hw.2⟩, Real.log_exp]; rfl
    · rw [fClipN_of_mem ⟨hΘU hv.1, hv.2⟩, Real.log_exp]; rfl
  · set x := jetR (fstR v)
    set e := sndR v
    have hxU : x ∈ U := hΘU hv.1
    have he : e ∈ H := hv.2
    have hz : (x, e) ∈ U ×ˢ H' := ⟨hxU, hH.H_sub he⟩
    have hlog0 : 0 ≤ Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) :=
      Real.log_nonneg (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))])
    have hC0 : 0 ≤ |C1| := abs_nonneg _
    rw [ContinuousLinearMap.comp_apply, jointRL_apply]
    induction a using Fin.addCases with
    | left i =>
      have hT : jointRL (Pi.single (Fin.castAdd r i) (1 : ℝ) : Fin (p + 2 + r) → ℝ) =
          ContinuousLinearMap.inl ℝ (Jet p) (P3Vec r) (jetR (Pi.single i 1)) := by
        rw [jointRL_apply, fstR_single_castAdd, sndR_single_castAdd]; rfl
      rw [hT, ← ContinuousLinearMap.comp_apply, hH.jL_inl_apply hU hz ω]
      induction i using Fin.cases with
      | zero =>
        rw [jetR_single_tau, hH.pd_tau_eq_one he, abs_one]
        nlinarith
      | succ b =>
        induction b using Fin.lastCases with
        | last =>
          rw [show (Fin.succ (Fin.last p) : Fin (p + 2)) = iBeta p from rfl, jetR_single_beta]
          have h1 := (hC1 e he x hxU ω).2
          have hn : nsq ω = ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
            rw [← eNorm_eq_norm_toLp, Partials19b.eNorm, Real.sq_sqrt (nsq_nonneg ω)]
          have h2 := log_one_add_sq_le _ (norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d)))
          have h3 : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
          rw [hn] at h1 h3
          have h4 : |pd (L e) x eBe ω| ≤ |C1| + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
            have e5 : pd (L e) x eBe ω = (pd (L e) x eBe ω + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2)) +
                (-Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by ring
            rw [e5]
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg, abs_of_nonneg h3]
            linarith [le_abs_self C1]
          nlinarith
        | cast j =>
          rw [jetR_single_theta]
          have h1 := (hC1 e he x hxU ω).1 j
          have hw := Partials19b.wEnv_le_one (d := d) ((hH.F η0 hH.η0_mem).order j).1 ω
          have hw0 := Partials19b.wEnv_nonneg (d := d) (γ j) ω
          have h2 : |pd (L e) x (eTh j) ω| ≤ |C1| := by
            refine h1.trans ?_
            calc C1 * Partials19b.wEnv (γ j) ω ≤ |C1| * Partials19b.wEnv (γ j) ω :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hw0
              _ ≤ |C1| * 1 := mul_le_mul_of_nonneg_left hw hC0
              _ = |C1| := mul_one _
          nlinarith
    | right j =>
      have hT : jointRL (Pi.single (Fin.natAdd (p + 2) j) (1 : ℝ) : Fin (p + 2 + r) → ℝ) =
          ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r) (EuclideanSpace.single j 1) := by
        rw [jointRL_apply, fstR_single_natAdd, sndR_single_natAdd]
        show (jetR 0, _) = ((0 : Jet p), _)
        congr 1
      rw [hT, ← ContinuousLinearMap.comp_apply, hH.jL_inr hU hz ω]
      have h1 : |dηL e x ω (EuclideanSpace.single j 1)| ≤ CN := by
        rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [show ‖(EuclideanSpace.single j (1 : ℝ) : P3Vec r)‖ = ‖(1 : ℝ)‖ from PiLp.norm_single _ _ _ _, norm_one, mul_one]
        exact (hH.bd_L x hxU e (hH.H_sub he) ω).trans
          (mul_le_of_le_one_right hCN (Partials19b.wEnv_le_one hγ' ω))
      nlinarith

end farClassN

section farBandN

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `|min(a²,1) - min(b²,1)| ≤ 2|a - b|`. -/
lemma min_sq_one_sub_le (a b : ℝ) : min (b ^ 2) 1 - 2 * |a - b| ≤ min (a ^ 2) 1 := by
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → min (t ^ 2) 1 ≤ min (s ^ 2) 1 + 2 * |t - s| := by
    intro s t hs ht
    rcases le_or_gt 1 s with h1 | h1
    · have : min (s ^ 2) 1 = 1 := min_eq_right (by nlinarith)
      rw [this]; linarith [min_le_right (t ^ 2) 1, abs_nonneg (t - s)]
    · rw [min_eq_left (by nlinarith : s ^ 2 ≤ 1)]
      rcases le_or_gt t 1 with h2 | h2
      · rw [min_eq_left (by nlinarith : t ^ 2 ≤ 1)]; nlinarith [le_abs_self (t - s), neg_abs_le (t - s)]
      · rw [min_eq_right (by nlinarith : 1 ≤ t ^ 2)]; nlinarith [le_abs_self (t - s)]
  have h := key |a| |b| (abs_nonneg _) (abs_nonneg _)
  rw [sq_abs, sq_abs] at h
  have h2 : |(|b| - |a|)| ≤ |a - b| := by rw [abs_sub_comm a b]; exact abs_abs_sub_abs_le_abs_sub b a
  linarith

/-- All aliases of a frequency of the band `π/(4h) ≤ |ω| ≤ π/(2h)` have norm `≥ π/(4h)`. -/
lemma alias_norm_ge_band {hb : ℝ} (hhb : 0 < hb) {ω : E}
    (hω : ω ∈ (GaussianLean.closedAnnulus (π / (4 * hb)) (π / (2 * hb)) : Set E)) (q : Fin d → ℤ) :
    π / (4 * hb) ≤ Partials19b.eNorm (WithLp.ofLp ω + (2 * π / hb) • intVec q) := by
  rw [eNorm_eq_norm_toLp]
  obtain ⟨h1, h2⟩ := hω
  have e : (WithLp.toLp 2 (WithLp.ofLp ω + (2 * π / hb) • intVec q) : E) =
      ω + (2 * π / hb) • (WithLp.toLp 2 (intVec q) : E) := by
    rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rw [e]
  by_cases hq : q = 0
  · subst hq
    have : intVec (0 : Fin d → ℤ) = 0 := by funext i; simp [intVec]
    rw [this]; simp only [WithLp.toLp_zero, smul_zero, add_zero]; exact h1
  · have hsup : (1 : ℝ) ≤ ‖(WithLp.toLp 2 (intVec q) : E)‖ := by
      refine (one_le_norm_intVec hq).trans ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      exact PiLp.norm_apply_le (WithLp.toLp 2 (intVec q) : E) i
    have hc : 0 < 2 * π / hb := by positivity
    have h3 : 2 * π / hb ≤ ‖(2 * π / hb) • (WithLp.toLp 2 (intVec q) : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]; nlinarith
    have h4 := norm_sub_norm_le ((2 * π / hb) • (WithLp.toLp 2 (intVec q) : E)) (-ω)
    rw [sub_neg_eq_add, norm_neg, add_comm] at h4
    have h5 : π / (4 * hb) + π / (2 * hb) ≤ 2 * π / hb := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hhb]
      nlinarith [mul_pos Real.pi_pos (mul_pos hhb hhb)]
    have h6 : ‖ω‖ ≤ π / (2 * hb) := h2
    linarith

/-- **The nuisance moves the folded log-density by `O(h^{γ'})` on the band** (proof of thm:jointbeta, (U2),
supp/part3.tex l.813–814): for `η ∈ H`, `‖η-η₀‖ ≤ D`, `y ∈ U` and `ω` in the band `B_h`,
`|log(f_{y,η,h}/f_{y,η₀,h})(ω)| ≤ C_N D (π/(4h))^{-γ'}` (all aliases of `ω` have norm `≥ π/(4h)`, and
`|L_η - L_{η₀}| ≤ C_N‖η-η₀‖w_{γ'}` by Assumption H(i)). -/
theorem AssHS.abs_logFold_eta_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) {y : Jet p} (hy : y ∈ U) {e : P3Vec r} (he : e ∈ H) {D : ℝ}
    (hD : ‖e - η0‖ ≤ D) {hb : ℝ} (hhb : 0 < hb) {ω : E}
    (hω : ω ∈ (GaussianLean.closedAnnulus (π / (4 * hb)) (π / (2 * hb)) : Set E)) :
    |Real.log (GaussianLean.foldE hb (fun ξ => Real.exp (L e y ξ)) ω /
        GaussianLean.foldE hb (fun ξ => Real.exp (L η0 y ξ)) ω)| ≤ CN * D * (π / (4 * hb)) ^ (-γ') := by
  have hCN := hH.CN_nonneg
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  set δ := CN * D * (π / (4 * hb)) ^ (-γ') with hδ
  have hpi : 0 < π / (4 * hb) := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  -- termwise comparison on the aliases
  have hterm : ∀ q : Fin d → ℤ, |L e y (WithLp.ofLp ω + (2 * π / hb) • intVec q) -
      L η0 y (WithLp.ofLp ω + (2 * π / hb) • intVec q)| ≤ δ := fun q => by
    set ξ := WithLp.ofLp ω + (2 * π / hb) • intVec q
    have hmvt := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e' => L e' y ξ)
      (f' := fun e' => dηL e' y ξ) (C := CN * Partials19b.wEnv γ' ξ)
      (fun e' he' => (hH.hasDeriv_L y hy e' he' ξ).hasFDerivWithinAt)
      (fun e' he' => hH.bd_L y hy e' he' ξ) (hH.H_sub hH.η0_mem) (hH.H_sub he)
    have hw : Partials19b.wEnv γ' ξ ≤ (π / (4 * hb)) ^ (-γ') := by
      unfold Partials19b.wEnv
      have h1 := alias_norm_ge_band hhb hω q
      exact Real.rpow_le_rpow_of_nonpos hpi (by linarith) (by linarith)
    have hw0 := Partials19b.wEnv_nonneg (d := d) γ' ξ
    rw [Real.norm_eq_abs] at hmvt
    calc _ ≤ CN * Partials19b.wEnv γ' ξ * ‖e - η0‖ := hmvt
      _ ≤ CN * (π / (4 * hb)) ^ (-γ') * D :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw hCN) hD (norm_nonneg _) (by positivity)
      _ = δ := by simp only [hδ]; ring
  -- summability of the folds at `η₀`
  have hEy := assE_at (hH.E η0 hH.η0_mem) (hKη η0 hH.η0_mem) hy
  obtain ⟨c, C, hc, -, hbd⟩ := assE_sup hEy
  have hfs : ∀ ω', Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω' + (2 * π / hb) • intVec q)) :=
    fun ω' => summable_fold_of_le hhb (by linarith [hEy.decay]) (fun v => (Real.exp_pos _).le)
      (fun v => (hbd v).2) ω'
  set ξ : (Fin d → ℤ) → Fin d → ℝ := fun q => WithLp.ofLp ω + (2 * π / hb) • intVec q
  have hs0 : Summable fun q => Real.exp (L η0 y (ξ q)) := hfs (WithLp.ofLp ω)
  have hup : ∀ q, Real.exp (L e y (ξ q)) ≤ Real.exp δ * Real.exp (L η0 y (ξ q)) := fun q => by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hterm q)).2])
  have hlo : ∀ q, Real.exp (-δ) * Real.exp (L η0 y (ξ q)) ≤ Real.exp (L e y (ξ q)) := fun q => by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hterm q)).1])
  have hse : Summable fun q => Real.exp (L e y (ξ q)) :=
    Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) hup (hs0.mul_left _)
  have hF0 : 0 < ∑' q, Real.exp (L η0 y (ξ q)) := hs0.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hFe : 0 < ∑' q, Real.exp (L e y (ξ q)) := hse.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have h1 : ∑' q, Real.exp (L e y (ξ q)) ≤ Real.exp δ * ∑' q, Real.exp (L η0 y (ξ q)) := by
    rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hup hse (hs0.mul_left _)
  have h2 : Real.exp (-δ) * ∑' q, Real.exp (L η0 y (ξ q)) ≤ ∑' q, Real.exp (L e y (ξ q)) := by
    rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hlo (hs0.mul_left _) hse
  have e1 : GaussianLean.foldE hb (fun ξ => Real.exp (L e y ξ)) ω = ∑' q, Real.exp (L e y (ξ q)) := rfl
  have e0 : GaussianLean.foldE hb (fun ξ => Real.exp (L η0 y ξ)) ω = ∑' q, Real.exp (L η0 y (ξ q)) := rfl
  rw [e1, e0, abs_le]
  have hq : 0 < (∑' q, Real.exp (L e y (ξ q))) / ∑' q, Real.exp (L η0 y (ξ q)) := div_pos hFe hF0
  constructor
  · rw [neg_le, ← Real.log_inv, inv_div]
    rw [Real.log_le_iff_le_exp (div_pos hF0 hFe), div_le_iff₀ hFe]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos δ).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  · rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hF0]
    linarith

/-- `h^g log(1/h)² → 0` as `h → 0⁺` (`g > 0`). -/
lemma tendsto_rpow_mul_log_sq {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) {g : ℝ}
    (hg : 0 < g) : Tendsto (fun n => h n ^ g * Real.log (1 / h n) ^ 2) atTop (𝓝 0) := by
  have hw : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
  have ht : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hw)
    refine this.congr fun n => ?_
    simp [Function.comp, one_div]
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (ht.const_mul_atTop hg)
  have h2 := h1.const_mul (1 / g ^ 2)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp]
  have hpos := hh n
  rw [Real.rpow_def_of_pos hpos]
  have e : Real.log (h n) = -Real.log (1 / h n) := by rw [one_div, Real.log_inv, neg_neg]
  rw [e]
  field_simp

/-- `foldE` of `e^{L_e(y,·)}`, `e ∈ H`, `y ∈ U`, is positive. -/
lemma AssHS.foldE_exp_pos (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) {y : Jet p} (hy : y ∈ U) {e : P3Vec r} (he : e ∈ H) {hb : ℝ}
    (hhb : 0 < hb) (ω : E) : 0 < GaussianLean.foldE hb (fun ξ => Real.exp (L e y ξ)) ω := by
  have hEy := assE_at (hH.E e he) (hKη e he) hy
  obtain ⟨c, C, hc, -, hbd⟩ := assE_sup hEy
  have hs := summable_fold_of_le hhb (by linarith [hEy.decay]) (fun v => (Real.exp_pos _).le)
    (fun v => (hbd v).2) (WithLp.ofLp ω)
  exact hs.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Measurability of `ω ↦ min(logRatioFold_h(f,g)(ω)², 1)`. -/
lemma measurable_min_logRatioFold {f g : (Fin d → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) (hb : ℝ) :
    Measurable fun ω : E => min (logRatioFold hb f g ω ^ 2) 1 := by
  unfold logRatioFold
  exact ((Real.measurable_log.comp ((GaussianLean.Christoffel.measurable_foldE hf hb).div
    (GaussianLean.Christoffel.measurable_foldE hg hb))).pow_const 2).min measurable_const

/-- **The band condition at `(ϑ,η)`** (`eq:far-bandgrid` with the nuisance as raw coordinates, proof of
thm:jointbeta, (U2), supp/part3.tex l.813–815): from Assumption K(ii) at `η₀` (`centBandK`), Assumption H(i) and
the decay of the aliases on the band (`AssHS.abs_logFold_eta_le`: the nuisance moves `log f_h` by
`O(h^{γ'})` there), for `|β-β₀| ≥ 1/log(1/h)` and all `η ∈ H`. -/
theorem centNuisFarBand (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    {Θ : Set (Jet p)} (hΘU : Θ ⊆ U) (hx₀ : x₀ ∈ U) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (htend : Tendsto h atTop (𝓝 0)) (hband : centBandK (L η0) x₀ Θ h) :
    ∃ cb : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ v ∈ {v : Fin (p + 2 + r) → ℝ | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H},
      1 / Real.log (1 / h n) ≤ |v (Fin.castAdd r (iBeta p)) - joinR (rawv x₀) η0 (Fin.castAdd r (iBeta p))| →
      cb * min ((v (Fin.castAdd r (iBeta p)) - joinR (rawv x₀) η0 (Fin.castAdd r (iBeta p))) ^ 2) 1 ≤
        h n ^ d * ∫ ω in (GaussianLean.closedAnnulus (π / (4 * h n)) (π / (2 * h n)) : Set E),
          min (logRatioFold (h n) (fClipN L x₀ U H η0 v) (fClipN L x₀ U H η0 (joinR (rawv x₀) η0)) ω ^ 2) 1 := by
  obtain ⟨cb, hcb, hb⟩ := centFarBand (L := L η0) hΘU hx₀ hh hband
  obtain ⟨D0, hD0⟩ := hH.H_compact.isBounded.subset_closedBall η0
  set D := max D0 0
  have hD : ∀ e ∈ H, ‖e - η0‖ ≤ D := fun e he => by
    rw [← dist_eq_norm]; exact (Metric.mem_closedBall.1 (hD0 he)).trans (le_max_left _ _)
  have hCN := hH.CN_nonneg
  have hγ'pos : 0 < γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set V1 := (volume (Metric.closedBall (0 : E) 1)).toReal
  have hV1 : 0 ≤ V1 := ENNReal.toReal_nonneg
  set Kc := 2 * (CN * D * (4 / π) ^ γ') * ((π / 2) ^ d * V1)
  have hKc : 0 ≤ Kc := by positivity
  have hasym : ∀ᶠ n in atTop, Kc * (h n ^ γ' * Real.log (1 / h n) ^ 2) ≤ cb / 2 := by
    have := (tendsto_rpow_mul_log_sq hh htend hγ'pos).const_mul Kc
    rw [mul_zero] at this
    exact this.eventually (eventually_le_nhds (by linarith))
  have hlog1 : ∀ᶠ n in atTop, 1 ≤ Real.log (1 / h n) := by
    have hw : Tendsto h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
    have ht : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
      have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hw)
      refine this.congr fun n => ?_
      simp [Function.comp, one_div]
    exact ht.eventually_ge_atTop 1
  refine ⟨cb / 2, by positivity, ?_⟩
  filter_upwards [hb, hasym, hlog1] with n hbn hsn hln v hv hβ
  set y := jetR (fstR v)
  set e := sndR v
  have hyU : y ∈ U := hΘU hv.1
  have he : e ∈ H := hv.2
  have hhn := hh n
  set δ := CN * D * (π / (4 * h n)) ^ (-γ')
  have hcast : ∀ i, v (Fin.castAdd r i) = fstR v i := fun i => rfl
  rw [hcast, joinR_castAdd] at hβ ⊢
  have h1 := hbn (fstR v) hv.1 hβ
  rw [fClip_of_mem (hΘU hv.1), fClip_rawv hx₀] at h1
  have hp0 : jetR (fstR (joinR (rawv x₀) η0)) ∈ U ∧ sndR (joinR (rawv x₀) η0) ∈ H := by
    rw [fstR_joinR, sndR_joinR, jetR_rawv]; exact ⟨hx₀, hH.η0_mem⟩
  rw [fClipN_of_mem ⟨hyU, he⟩, fClipN_of_mem hp0, fstR_joinR, sndR_joinR, jetR_rawv]
  set A : Set E := GaussianLean.closedAnnulus (π / (4 * h n)) (π / (2 * h n))
  have hAm : MeasurableSet A := GaussianLean.closedAnnulus_measurableSet _ _
  have hAsub : A ⊆ Metric.closedBall 0 (π / (2 * h n)) := fun ω hω => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2
  have hAfin : volume A < ⊤ :=
    (measure_mono hAsub).trans_lt measure_closedBall_lt_top
  -- pointwise comparison on the band
  have hpt : ∀ ω ∈ A, min (logRatioFold (h n) (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω ^ 2) 1
      - 2 * δ ≤ min (logRatioFold (h n) (fun ξ => Real.exp (L e y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω ^ 2) 1 := by
    intro ω hω
    have hE := hH.abs_logFold_eta_le hKη hyU he (hD e he) hhn hω
    have pe := hH.foldE_exp_pos hKη hyU he hhn ω
    have p0 := hH.foldE_exp_pos hKη hyU hH.η0_mem hhn ω
    have px := hH.foldE_exp_pos hKη hx₀ hH.η0_mem hhn ω
    have hdiff : logRatioFold (h n) (fun ξ => Real.exp (L e y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω -
        logRatioFold (h n) (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω =
        Real.log (GaussianLean.foldE (h n) (fun ξ => Real.exp (L e y ξ)) ω /
          GaussianLean.foldE (h n) (fun ξ => Real.exp (L η0 y ξ)) ω) := by
      unfold logRatioFold
      rw [Real.log_div pe.ne' px.ne', Real.log_div p0.ne' px.ne', Real.log_div pe.ne' p0.ne']
      ring
    have := min_sq_one_sub_le (logRatioFold (h n) (fun ξ => Real.exp (L e y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω)
      (logRatioFold (h n) (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω)
    rw [hdiff] at this
    linarith
  set fX : E → ℝ := fun ω =>
    min (logRatioFold (h n) (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω ^ 2) 1
  set fY : E → ℝ := fun ω =>
    min (logRatioFold (h n) (fun ξ => Real.exp (L e y ξ)) (fun ξ => Real.exp (L η0 x₀ ξ)) ω ^ 2) 1
  have hmX : Measurable fX := measurable_min_logRatioFold ((hH.E η0 hH.η0_mem).cont y hyU).measurable
    ((hH.E η0 hH.η0_mem).cont x₀ hx₀).measurable (h n)
  have hmY : Measurable fY := measurable_min_logRatioFold ((hH.E e he).cont y hyU).measurable
    ((hH.E η0 hH.η0_mem).cont x₀ hx₀).measurable (h n)
  have hb1 : ∀ (f : E → ℝ), (∀ ω, f ω = min (f ω) 1 ∧ 0 ≤ f ω) → ∀ ω, ‖f ω‖ ≤ 1 := fun f hf ω => by
    obtain ⟨h1, h2⟩ := hf ω
    rw [Real.norm_eq_abs, abs_of_nonneg h2, h1]; exact min_le_right _ _
  have hIX : IntegrableOn fX A := IntegrableOn.of_bound hAfin hmX.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _)
  have hIY : IntegrableOn fY A := IntegrableOn.of_bound hAfin hmY.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _)
  have hint : (∫ ω in A, fX ω) - volume.real A * (2 * δ) ≤ ∫ ω in A, fY ω := by
    have := setIntegral_mono_on (f := fun ω => fX ω - 2 * δ) (hIX.sub (integrableOn_const hAfin.ne)) hIY hAm hpt
    rw [integral_sub hIX (integrableOn_const hAfin.ne), setIntegral_const, smul_eq_mul] at this
    exact this
  -- the volume of the band
  have hvol : h n ^ d * volume.real A ≤ (π / 2) ^ d * V1 := by
    have h2 : volume.real A ≤ (π / (2 * h n)) ^ d * V1 := by
      have := measureReal_mono hAsub (measure_closedBall_lt_top (μ := (volume : Measure E))).ne
      refine this.trans (le_of_eq ?_)
      rw [Measure.real, Measure.addHaar_closedBall' volume (0 : E) (by positivity), finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    calc h n ^ d * volume.real A ≤ h n ^ d * ((π / (2 * h n)) ^ d * V1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (h n * (π / (2 * h n))) ^ d * V1 := by rw [mul_pow]; ring
      _ = (π / 2) ^ d * V1 := by congr 2; field_simp
  have hδe : δ = CN * D * (4 / π) ^ γ' * h n ^ γ' := by
    simp only [δ]
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      show 4 * h n / π = 4 / π * h n by ring, Real.mul_rpow (by positivity) hhn.le]
    ring
  have hL := hln
  have hLpos : 0 < Real.log (1 / h n) := by linarith
  set m := min ((fstR v (iBeta p) - rawv x₀ (iBeta p)) ^ 2) 1
  have hm : 1 / Real.log (1 / h n) ^ 2 ≤ m := by
    refine le_min ?_ ?_
    · have h0 : 0 ≤ 1 / Real.log (1 / h n) := by positivity
      have := pow_le_pow_left₀ h0 hβ 2
      rw [sq_abs, div_pow, one_pow] at this
      exact this
    · rw [div_le_one (by positivity)]; nlinarith
  have hsn' : Kc * h n ^ γ' ≤ cb / 2 * (1 / Real.log (1 / h n) ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc Kc * h n ^ γ' * Real.log (1 / h n) ^ 2 = Kc * (h n ^ γ' * Real.log (1 / h n) ^ 2) := by ring
      _ ≤ cb / 2 := hsn
  have hKe : 2 * δ * (h n ^ d * volume.real A) ≤ Kc * h n ^ γ' := by
    have hδ0 : 0 ≤ δ := by rw [hδe]; positivity
    calc 2 * δ * (h n ^ d * volume.real A) ≤ 2 * δ * ((π / 2) ^ d * V1) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = Kc * h n ^ γ' := by rw [hδe]; simp only [Kc]; ring
  have hhd : 0 ≤ h n ^ d := by positivity
  have h3 : h n ^ d * (∫ ω in A, fX ω) - 2 * δ * (h n ^ d * volume.real A) ≤ h n ^ d * ∫ ω in A, fY ω := by
    have := mul_le_mul_of_nonneg_left hint hhd
    have e : h n ^ d * ((∫ ω in A, fX ω) - volume.real A * (2 * δ)) =
        h n ^ d * (∫ ω in A, fX ω) - 2 * δ * (h n ^ d * volume.real A) := by ring
    rw [e] at this
    exact this
  have h4 : cb * m ≤ h n ^ d * ∫ ω in A, fX ω := h1
  have h5 : cb / 2 * (1 / Real.log (1 / h n) ^ 2) ≤ cb / 2 * m := mul_le_mul_of_nonneg_left hm (by positivity)
  show cb / 2 * m ≤ h n ^ d * ∫ ω in A, fY ω
  linarith

end farBandN

section farLinkAssemble

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

lemma fstR_add_smul (v w : Fin (p + 2 + r) → ℝ) (a b : ℝ) : fstR (a • v + b • w) = a • fstR v + b • fstR w := by
  funext i; simp [fstR]

lemma sndR_add_smul (v w : Fin (p + 2 + r) → ℝ) (a b : ℝ) : sndR (a • v + b • w) = a • sndR v + b • sndR w := by
  ext j; simp [sndR]

open Microergodic.CompanionLoc in
/-- **The far link of the centred model with nuisance, uniform over the compact `H`** (`P3GridFarLinkN` with
nuisance type `P3Vec r`, raw coordinates `(ϑ,η) ∈ ℝ^{p+2+r}`, `P = U' = Θ × H`, `p₀ = (ϑ₀,η₀)`, `f = fClipN`), for
every grid structure `G` of the model with atoms `A`. Inputs: Assumption H (`AssHS`), `H` convex, Assumption K(i) at
every `η ∈ H` (`hKη`, l.775), **`hKunifEta`** (the `ω`-gradient bound of K(i) with one constant over `η ∈ H`;
supp/part3.tex l.775 states K(i) per `η`, the proof l.811–812 uses it uniformly), Assumption K(ii) at `η₀`
(`centBandK`; the band condition at `(ϑ,η)` is derived, `centNuisFarBand`), the grid design (`D` bounded with
nonempty interior), and the box `Θ` compact convex, `ϑ₀ ∈ Θ`, inside the domain of `centModel` (as for `cgFarLink`). -/
def centNuisFarLinkU (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hband : centBandK (L η0) x₀ Θ h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (A : P3Atoms (p + 2) r N)
    (G : P3Grid ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)) :
    P3GridFarLinkN G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h Δ) H (P3Vec r) where
  C := farCovN hH hKη hx₀ N h hh hh1 m hm
  φ := cnPhiN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  hφ := centNuis_Sig_eq_farCovN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη A
  hbase := centNuis_Sig0_eq_farCovN hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη A
  d := d
  hd := hd
  B := dotB d
  hBdot := dotB_apply
  h := h
  hh := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
  hLh := fun _ => rfl
  mdes := m
  hinj := hm
  Do := interior Dd
  hDo := isOpen_interior
  hDne := hDint
  hdesign := fun n z hz => (hgrid n z).1 (interior_subset hz)
  RD := max hDd.exists_norm_le.choose 0
  hRD := le_max_right _ _
  hDb := fun n i => (hDd.exists_norm_le.choose_spec _ ((hgrid n _).2 ⟨i, rfl⟩)).trans (le_max_left _ _)
  q' := p + 2 + r
  e := fun θ => joinR (rawv x₀ + θ.1) θ.2
  f := fClipN L x₀ U H η0
  hSigGrid := fun _ _ => rfl
  hFD := fun n θ => by
    obtain ⟨e', he', y, hy, eq⟩ := fClipN_eq_some (L := L) (U := U) (H := H) hx₀ hH.η0_mem
      (joinR (rawv x₀ + θ.1) θ.2)
    rw [eq]
    exact foldDens_expN hH hKη he' hy (hh n) (hh1 n)
  P := {v | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H}
  U' := {v | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H}
  hPU := subset_rfl
  hUc := fun v hv w hw a b ha hb hab => by
    refine ⟨?_, ?_⟩
    · show jetR (fstR (a • v + b • w)) ∈ Θ
      rw [fstR_add_smul, jetR_add_smul]; exact hΘv hv.1 hw.1 ha hb hab
    · show sndR (a • v + b • w) ∈ H
      rw [sndR_add_smul]; exact hHc hv.2 hw.2 ha hb hab
  RP := max (max hΘc.isBounded.exists_norm_le.choose 0) (max hH.H_compact.isBounded.exists_norm_le.choose 0)
  hRP := le_max_of_le_left (le_max_right _ _)
  hPb := fun v hv => by
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (le_max_right _ _))).2 fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      have h1 : ‖fstR v‖ ≤ max hΘc.isBounded.exists_norm_le.choose 0 := by
        rw [← rawv_jetR (fstR v)]
        exact (norm_rawv_le _).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hv.1).trans (le_max_left _ _))
      exact ((norm_le_pi_norm (fstR v) i).trans h1).trans (le_max_left _ _)
    | right j =>
      have h1 : ‖sndR v‖ ≤ max hH.H_compact.isBounded.exists_norm_le.choose 0 :=
        (hH.H_compact.isBounded.exists_norm_le.choose_spec _ hv.2).trans (le_max_left _ _)
      have h2 : ‖v (Fin.natAdd (p + 2) j)‖ ≤ ‖sndR v‖ := PiLp.norm_apply_le (sndR v) j
      exact (h2.trans h1).trans (le_max_right _ _)
  p₀ := joinR (rawv x₀) η0
  hp₀ := by
    show jetR (fstR (joinR (rawv x₀) η0)) ∈ Θ ∧ sndR (joinR (rawv x₀) η0) ∈ H
    rw [fstR_joinR, sndR_joinR, jetR_rawv]; exact ⟨hx₀Θ, hH.η0_mem⟩
  he₀ := by show joinR (rawv x₀ + 0) η0 = joinR (rawv x₀) η0; rw [add_zero]
  hfpos := fun v ω => by unfold fClipN; split_ifs <;> exact Real.exp_pos _
  iβ' := Fin.castAdd r (iBeta p)
  class_of := fun _ => centNuisFarClass hH hU hKη hKunifEta (fun x hx => (hΘ x hx).1.1)
    (R := max hΘc.isBounded.exists_norm_le.choose 0) (fun x hx =>
      (abs_beta_le_norm x).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hx).trans (le_max_left _ _)))
  band_of := fun _ => centNuisFarBand hH hKη (fun x hx => (hΘ x hx).1.1) hx₀ hh htend hband
  far_of := fun C0 _ n w hw => centNuisFarOf hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Θ hΘ A C0 n w hw

end farLinkAssemble

end MLEJets.Bridge
