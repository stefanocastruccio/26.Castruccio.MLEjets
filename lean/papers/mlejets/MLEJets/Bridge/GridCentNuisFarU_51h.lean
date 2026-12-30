import MLEJets.Bridge.GridCentNuisExists_51h

/-!
# The far link for the unclipped nuisance model

`centNuisFarLinkUU`: the far link `P3GridFarLinkN` of the unclipped model `centNuisCovU` (true densities on
`A_h⁻¹U × H`) over the image `centU Θ` of any compact convex `Θ ⊆ U` (the paper's box), with the same far
covariance data `farCovN` and bracket class / band condition as `centNuisFarLinkU` (51d), which only use `Θ ⊆ U`;
the link map `cnPhiNU` is `cnPhiN` without clipping. `centNuisU_farBound`: the far bound `P3FarBound` (`cor:far`(a)
over `Θ × H`) for the unclipped model.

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

section farLinkUU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The link map of the unclipped model to raw coordinates: `(u,η) ↦ (A_h(ϑ₀^c+Δₙu) - ϑ₀, cnH η)`, the centred
point used by `centModelU` (`A_h⁻¹U`-clipping only). -/
def cnPhiNU (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) :
    (Fin (p + 2) → ℝ) × P3Vec r :=
  (rawv (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n w.1)) - rawv x₀,
    cnH H η0 w.2)

open Microergodic.CompanionLoc in
/-- **`Σₙ(u, η) = C.Σₙ(φₙ(u, η))`** for the unclipped model and `farCovN`. -/
theorem centNuisU_Sig_eq_farCovN (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (A : P3Atoms (p + 2) r N) (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Sig n w.1 w.2 =
      (farCovN hH hKη hx₀ N h hh hh1 m hm).Sig n (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).1
        (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).2 := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set y := cent x₀.2.2 (h n) (S0.ptS n w.1) with hy
  have hyU : y ∈ U := S0.ptS_mem n w.1
  have he := cnH_mem hH.η0_mem w.2
  show specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L (cnH H η0 w.2) y ω)))) =
    gridSig (dotB d) (h n) (m n) (fClipN L x₀ U H η0 (joinR (rawv x₀ + (rawv y - rawv x₀)) (cnH H η0 w.2)))
  rw [add_sub_cancel, fClipN_of_mem (by rw [fstR_joinR, sndR_joinR, jetR_rawv]; exact ⟨hyU, he⟩), fstR_joinR,
    sndR_joinR, jetR_rawv]
  exact specCov_grid_eq_covMat (dotB d) (hh n) dotB_apply (m n) (foldDens_expN hH hKη he hyU (hh n) (hh1 n))

/-- The base point: `Σₙ(0, η₀) = C.Σₙ(0, η₀)` for the unclipped model. -/
theorem centNuisU_Sig0_eq_farCovN (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (A : P3Atoms (p + 2) r N) (n : ℕ) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Sig n 0
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0 =
      (farCovN hH hKη hx₀ N h hh hh1 m hm).Sig n 0 (farCovN hH hKη hx₀ N h hh hh1 m hm).η₀ := by
  have e := centNuisU_Sig_eq_farCovN hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη A n (0, η0)
  have e2 : (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n (0, η0)).1 = 0 := by
    show rawv (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n 0)) - rawv x₀ = 0
    rw [P3FoldModelN.ptS_zero]
    show rawv (cent x₀.2.2 (h n) (ofJet x₀)) - rawv x₀ = 0
    rw [cent_ofJet, sub_self]
  have e3 : (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n (0, η0)).2 = η0 := cnH_of_mem hH.η0_mem
  rw [e2, e3] at e
  exact e

/-- **The far region in raw coordinates** for the unclipped model and any `Θ ⊆ U`. -/
theorem centNuisFarOfU (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (Θ : Set (Jet p)) (hΘU : Θ ⊆ U)
    (A : P3Atoms (p + 2) r N) (C0 : ℝ) (n : ℕ) (w : P3Vec (p + 2) × P3Vec r)
    (hw : w ∈ P3far ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) C0 (centU x₀ Θ h Δ) H n) :
    joinR (rawv x₀ + (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).1)
        (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).2 ∈ {v | jetR (fstR v) ∈ Θ ∧ sndR v ∈ H} ∧
      C0 / Real.log (1 / h n) ≤
        |joinR (rawv x₀ + (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).1)
            (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).2 (Fin.castAdd r (iBeta p)) -
          joinR (rawv x₀) η0 (Fin.castAdd r (iBeta p))| := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  obtain ⟨hu, hfar, hη⟩ := hw
  have hmem : S0.pt n w.1 ∈ S0.Θ' n := hΘU hu
  have hpt : S0.ptS n w.1 = S0.pt n w.1 := by unfold P3FoldModelN.ptS; rw [ite_eq_left hmem]
  have e1 : rawv x₀ + (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).1 =
      rawv (cent x₀.2.2 (h n) (S0.pt n w.1)) := by
    show rawv x₀ + (rawv (cent x₀.2.2 (h n) (S0.ptS n w.1)) - rawv x₀) = _
    rw [hpt, add_sub_cancel]
  have e2 : (cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη n w).2 = w.2 := cnH_of_mem hη
  rw [e1, e2]
  refine ⟨⟨by rw [fstR_joinR, jetR_rawv]; exact hu, by rw [sndR_joinR]; exact hη⟩, ?_⟩
  rw [joinR_castAdd, joinR_castAdd, rawv_beta, rawv_beta, cent_beta]
  have hb : WithLp.ofLp (S0.pt n w.1) (iBeta p) - x₀.2.2 = Δ n (iBeta p) * WithLp.ofLp w.1 (iBeta p) := by
    show (ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp w.1 b) : P3Vec (p + 2)) (iBeta p) - x₀.2.2 = _
    rw [centMap_apply_coord x₀ (h n) (Δ n), ofJet_beta]; ring
  have e3 : (S0.pt n w.1) (iBeta p) = WithLp.ofLp (S0.pt n w.1) (iBeta p) := rfl
  rw [e3, hb]
  exact hfar

open Microergodic.CompanionLoc in
/-- **The far link of the unclipped centred model with nuisance over any box `Θ ⊆ U`.** -/
def centNuisFarLinkUU (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hband : centBandK (L η0) x₀ Θ h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘU : Θ ⊆ U)
    (A : P3Atoms (p + 2) r N)
    (G : P3Grid ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)) :
    P3GridFarLinkN G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h Δ) H (P3Vec r) where
  C := farCovN hH hKη hx₀ N h hh hh1 m hm
  φ := cnPhiNU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη
  hφ := centNuisU_Sig_eq_farCovN hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη A
  hbase := centNuisU_Sig0_eq_farCovN hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη A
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
  class_of := fun _ => centNuisFarClass hH hU hKη hKunifEta hΘU
    (R := max hΘc.isBounded.exists_norm_le.choose 0) (fun x hx =>
      (abs_beta_le_norm x).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hx).trans (le_max_left _ _)))
  band_of := fun _ => centNuisFarBand hH hKη hΘU hx₀ hh htend hband
  far_of := fun C0 _ n w hw => centNuisFarOfU hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη Θ hΘU A C0 n w hw

/-- A grid structure with trivial atoms (the far link of the unclipped model does not use them). -/
def trivGrid {q r' : ℕ} (M : P3Model q r') : P3Grid M where
  Jw _ _ _ := 0
  AssAB _ := True
  AssABunif := True
  AssC1 := True
  envSys := True
  symb := True
  idInt _ _ := 0
  AssH _ := True
  AssH2 := True
  bandK := True
  AssKiii := True

/-- **`cor:far`(a) over `Θ × H` for the unclipped model** (any compact convex `Θ ⊆ U` with `ϑ₀ ∈ Θ`, K(ii) at `η₀`
on `Θ`, `hKunifEta`): the far bound `P3FarBound` on `{|β-β₀| ≥ 1/log(1/h)}`. -/
theorem centNuisU_farBound (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hband : centBandK (L η0) x₀ Θ h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ) (hΘU : Θ ⊆ U) (A : P3Atoms (p + 2) r N) :
    P3FarBound ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (P3far ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A) (iBeta p)
        (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h Δ) H) :=
  (centNuisFarLinkUU (hH := hH) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := Δ) (noise := noise) (h := h) (m := m)
    (hΔ := hΔ) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hband hDd hDint hgrid hΘc hΘv hx₀Θ hΘU
    A (trivGrid _)).hypCorFarGrid
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).toP3IsCovAt
    trivial trivial 1 le_rfl

/-- The laws of the `n`-th data vector at `ϑ₀` agree for the clipped and the unclipped models. -/
lemma centNuisU_law_eq (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (n : ℕ) (η : P3Vec r) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η := by
  unfold P3CovData.law
  rw [centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η
    (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η)]
  rfl

/-- The laws `P_{ϑ₀,η}` of the data sequence are the same for the clipped and the unclipped models. -/
lemma centNuisU_seqLaw_apply (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (η : P3Vec r)
    (S : Set (∀ k, Fin (N k) → ℝ)) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η).1 S =
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η).1 S := by
  have hf : (fun n => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η) =
      (fun n => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η) :=
    funext fun n => centNuisU_law_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη n η
  unfold P3CovData.seqLaw
  exact congrArg (fun F => (Measure.infinitePi F) S) hf

end farLinkUU

end MLEJets.Bridge
