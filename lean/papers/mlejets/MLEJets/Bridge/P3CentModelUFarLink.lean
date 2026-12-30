import MLEJets.Bridge.P3CentModelUGrid
import MLEJets.Bridge.GridCentFarLink

/-!
# The far link (`P3GridFarLinkN`) for the unclipped centred grid

Paper: `supp/part3.tex`, `lem:pc-far`, `ass:K`(i)–(ii).

Re-run on `cgMU` of the `Cent` section of `GridCentFarLink.lean` (`farCov`, `fClip`, `centFarClass`, `centFarBand` are
reused): `cgPhiU`, `cgMU_Sig_eq_farCov`, `cgMU_Sig0_eq_farCov`, `centFarOfU`, `cgFarLinkU`; the parameter box only
needs `Θ ⊆ U`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section CentU

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- The raw displacement `A_h(ϑᶜ₀ + Δₙu) - ϑ₀` of the parameter used by `centModel` at `u` (clipped). -/
def cgPhiU (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) : (Fin (p + 2) → ℝ) × Unit :=
  (rawv (cent x₀.2.2 (h n) ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).ptS n w.1)) - rawv x₀, ())

open Microergodic.CompanionLoc in
/-- **`Σₙ(u, η) = C.Σₙ(φₙ(u, η))`** for the centred grid and the far covariance data. -/
theorem cgMU_Sig_eq_farCov
    (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) :
    ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).Sig n w.1 w.2 =
      (farCov hE hK hx₀ N h hh hh1 m hm).Sig n
        (cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n w).1
        (cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n w).2 := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  set y := cent x₀.2.2 (h n) (M.ptS n w.1) with hy
  have hyU : y ∈ U := M.ptS_mem n w.1
  show specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L y ω)))) =
    gridSig (dotB d) (h n) (m n) (fClip L x₀ U (rawv x₀ + (rawv y - rawv x₀)))
  rw [add_sub_cancel, fClip_rawv hyU]
  exact specCov_grid_eq_covMat (dotB d) (hh n) dotB_apply (m n) (foldDens_exp_at hE hK hyU (hh n) (hh1 n))

/-- The base point: `Σₙ(0, η₀) = C.Σₙ(0, ())`. -/
theorem cgMU_Sig0_eq_farCov
    (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (n : ℕ) :
    ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).Sig n 0
        ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).η0 =
      (farCov hE hK hx₀ N h hh hh1 m hm).Sig n 0 (farCov hE hK hx₀ N h hh hh1 m hm).η₀ := by
  have e := cgMU_Sig_eq_farCov hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A n (0, η0)
  have e2 : (cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n (0, η0)).1 = 0 := by
    show rawv (cent x₀.2.2 (h n) ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).ptS n 0)) - rawv x₀ = 0
    rw [P3FoldModelN.ptS_zero]
    show rawv (cent x₀.2.2 (h n) (ofJet x₀)) - rawv x₀ = 0
    rw [cent_ofJet, sub_self]
  rw [e2] at e
  exact e


/-- **The far region in raw coordinates**: `(u, η)` far (`|Δ_ββu_β| ≥ C₀/L`, `u ∈ centU Θ`) has raw parameter
`A_h(ϑᶜ₀+Δₙu) ∈ Θ` with `|β - β₀| ≥ C₀/L` (`Θ ⊆ U`, the domain of `centModelU`). -/
theorem centFarOfU (Θ : Set (Jet p))
    (hΘ : Θ ⊆ U)
    (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (C0 : ℝ) (n : ℕ)
    (w : P3Vec (p + 2) × P3Vec r)
    (hw : w ∈ P3far ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) C0 (centU x₀ Θ h (centDelta Dd L x₀ h)) {η0} n) :
    rawv x₀ + (cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n w).1 ∈ {v | jetR v ∈ Θ} ∧
      C0 / Real.log (1 / h n) ≤
        |(rawv x₀ + (cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n w).1) (iBeta p) -
          rawv x₀ (iBeta p)| := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  obtain ⟨hu, hfar, -⟩ := hw
  have hmem : M.pt n w.1 ∈ M.Θ' n := hΘ hu
  have hpt : M.ptS n w.1 = M.pt n w.1 := by unfold P3FoldModelN.ptS; rw [ite_eq_left hmem]
  have e1 : rawv x₀ + (cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n w).1 =
      rawv (cent x₀.2.2 (h n) (M.pt n w.1)) := by
    show rawv x₀ + (rawv (cent x₀.2.2 (h n) (M.ptS n w.1)) - rawv x₀) = _
    rw [hpt, add_sub_cancel]
  rw [e1]
  refine ⟨by show jetR (rawv _) ∈ Θ; rw [jetR_rawv]; exact hu, ?_⟩
  rw [rawv_beta, rawv_beta, cent_beta]
  have hb := centModelU_beta_sub hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n
    (WithLp.ofLp w.1)
  rw [WithLp.toLp_ofLp] at hb
  have e2 : WithLp.ofLp (M.pt n w.1) (iBeta p) = (jetOf (M.pt n w.1)).2.2 := rfl
  rw [e2, hb]
  exact hfar

open Microergodic.CompanionLoc in
/-- **The far link of the centred grid** (`P3GridFarLinkN` with nuisance type `Unit`): the covariance data `farCov`,
the map `cgPhi`, the grid design `G_h = hℤ^d ∩ D` (`D°` nonempty), raw coordinates `P = U' = {v : jetR v ∈ Θ}`,
`p₀ = ϑ₀`, `f = fClip`. Here for `cgMU`: `Θ ⊆ U` only. -/
def cgFarLinkU (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (Θ : Set (Jet p)) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : Θ ⊆ U)
    (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3GridFarLinkN (centGridU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A) (iBeta p)
      (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd L x₀ h)) {η0} Unit where
  C := farCov hE hK hx₀ N h hh hh1 m hm
  φ := cgPhiU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  hφ := cgMU_Sig_eq_farCov hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A
  hbase := cgMU_Sig0_eq_farCov hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A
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
  q' := p + 2
  e := fun θ => rawv x₀ + θ.1
  f := fClip L x₀ U
  hSigGrid := fun _ _ => rfl
  hFD := fun n _ => fClip_foldDens hE hK hx₀ _ (hh n) (hh1 n)
  P := {v | jetR v ∈ Θ}
  U' := {v | jetR v ∈ Θ}
  hPU := subset_rfl
  hUc := fun v hv w hw a b ha hb hab => by
    show jetR (a • v + b • w) ∈ Θ
    rw [jetR_add_smul]; exact hΘv hv hw ha hb hab
  RP := max hΘc.isBounded.exists_norm_le.choose 0
  hRP := le_max_right _ _
  hPb := fun v hv => by
    rw [← rawv_jetR v]
    exact (norm_rawv_le _).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hv).trans (le_max_left _ _))
  p₀ := rawv x₀
  hp₀ := by show jetR (rawv x₀) ∈ Θ; rw [jetR_rawv]; exact hx₀Θ
  he₀ := add_zero _
  hfpos := fun v ω => by unfold fClip; split_ifs <;> exact Real.exp_pos _
  iβ' := iBeta p
  class_of := fun _ => centFarClass hE hF hU hLS hK (fun x hx => hΘ hx)
    (R := max hΘc.isBounded.exists_norm_le.choose 0) (fun x hx =>
      (abs_beta_le_norm x).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hx).trans (le_max_left _ _)))
  band_of := fun hb => centFarBand (fun x hx => hΘ hx) hx₀ hh hb
  far_of := fun C0 _ n w hw => centFarOfU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ hΘ A C0 n w hw

end CentU

end MLEJets.Bridge
