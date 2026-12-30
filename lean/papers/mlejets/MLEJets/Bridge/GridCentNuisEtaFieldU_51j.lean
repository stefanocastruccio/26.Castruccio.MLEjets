import MLEJets.Bridge.GridCentNuisAllHypU_51j
import MLEJets.Bridge.P3JointMlePaperH

/-!
# G4: the `η̂` clause of thm:jointbeta (thm:jointmle(b) for the nuisance), unknown smoothness

Paper (supp/part3.tex l.751, l.795–797): "for `H₁ = H`, the conclusion of Theorem jointmle(b) holds for `η̂`" —
`sup_{η∈H}|Lₙ(η) - L(η)| → 0` in probability (`L` the log-likelihood ratio of the whole field on `D`),
`L(η̂) ≥ sup_{H₁} L - o_P(1)`, `dist(η̂, argmax_{H₁} L) → 0`, and `η̂ → η̂_∞` if the argmax is a.s. unique. Proof as in
the paper: lk-field(iv) with (d1), (d3) at the maximisers from the near region (where every maximiser lies with
probability → 1) and the equivalence of the laws of the field.

* `fieldDesignDense_grid_gen`: the grid design `hₙℤ^d ∩ D` is dense in `D` (general form of `fieldDesignDense_grid`);
* `centNuisFarLinkUF`: the far link of `centNuisCovU` on its field realization;
* **`centNuis_jointbeta_eta_field_U_51j`**: thm:jointbeta's `η̂` clause (for every closed nonempty `H₁ ⊆ H`, in
  particular `H₁ = H`), for the maximisers of the likelihood of the grid data over `centU Θb × H₁`, on the field
  realization of the unclipped centred nuisance model normed by `Δ_h(η₀)`. Inputs: those of
  `centNuis_jointbeta_box_paper_U_51j` (G2 the only non-paper one) and `D ⊆ closure(int D)` (as in the known-smoothness
  `P3_thm_jointmle_paper_H`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section designGen

theorem fieldDesignDense_grid_gen {N : ℕ → ℕ} (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hN : ∀ n, 0 < N n) (hhp : ∀ n, 0 < h n) {Dd : Set E} (hDint : Dd ⊆ closure (interior Dd))
    (hh0 : Tendsto h atTop (𝓝 0)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) :
    FieldDesignDense Dd (fun n (j : Fin (N n)) => h n • zE (m n j)) := by
  refine ⟨fun n i => (hgrid n _).2 ⟨i, rfl⟩, fun s hs => ?_⟩
  -- every `ε`-neighbourhood of `s` eventually contains a design point
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ fieldDesign ((fun j : Fin (N n) => h n • zE (m n j))), dist y s < ε := by
    intro ε hε
    obtain ⟨s', hs'i, hs's⟩ := Metric.mem_closure_iff.1 (hDint hs) (ε / 2) (half_pos hε)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior s' hs'i
    set δ := min ρ (ε / 2) with hδ
    have hδ0 : 0 < δ := lt_min hρ (half_pos hε)
    have hev := (tendsto_order.1 hh0).2 (δ / (d + 1)) (by positivity)
    filter_upwards [hev] with n hnlt
    set hn := h n with hndef
    have hh : 0 < hn := hhp n
    set k : Fin d → ℤ := fun i => round (WithLp.ofLp s' i / hn)
    set y : E := hn • zE k
    have hyd : dist y s' < δ := by
      rw [dist_eq_norm]
      refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans_lt ?_
      have hi : ∀ i, |(y - s') i| ≤ hn / 2 := by
        intro i
        have e : (y - s') i = hn * ((round (WithLp.ofLp s' i / hn) : ℝ) - WithLp.ofLp s' i / hn) := by
          simp only [y, k, zE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zvec_apply]
          field_simp
        rw [e, abs_mul, abs_of_pos hh, abs_sub_comm]
        have := abs_sub_round (WithLp.ofLp s' i / hn)
        nlinarith
      calc ∑ i, |(y - s') i| ≤ ∑ _i : Fin d, hn / 2 := Finset.sum_le_sum fun i _ => hi i
        _ = d * (hn / 2) := by simp
        _ < δ := by
          have h1 : hn * (d + 1) < δ := (lt_div_iff₀ (by positivity)).1 hnlt
          nlinarith [hh]
    have hyD : y ∈ Dd := interior_subset (hball (lt_of_lt_of_le hyd (min_le_left _ _)))
    obtain ⟨j, hj⟩ := (hgrid n k).1 hyD
    refine ⟨y, ?_, ?_⟩
    · have : (fun j : Fin (N n) => h n • zE (m n j)) j = y := by
        show h n • zE (m n j) = y
        rw [hj]
      rw [← this]; exact mem_fieldDesign _ j
    · calc dist y s ≤ dist y s' + dist s' s := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_lt_of_le hyd (min_le_right _ _)) (by rwa [dist_comm])
        _ = ε := add_halves ε
  have hne : ∀ n, (fieldDesign ((fun j : Fin (N n) => h n • zE (m n j)))).Nonempty := fun n =>
    ⟨_, mem_fieldDesign _ ⟨0, hN n⟩⟩
  choose tn htn hmin using fun n => Finset.exists_min_image (fieldDesign ((fun j : Fin (N n) => h n • zE (m n j)))) (fun y => dist y s) (hne n)
  refine ⟨tn, Eventually.of_forall htn, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (key ε hε)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨y, hy, hys⟩ := hN0 n hn
  exact lt_of_le_of_lt (hmin n y hy) hys


end designGen

section farUF

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

open Microergodic.CompanionLoc in
/-- **The far link of the unclipped centred model with nuisance on its field realization** (as `centNuisFarLinkUU`; the
far link reads the model only through `Σₙ`, which is that of the data model). -/
def centNuisFarLinkUF (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hband : centBandK (L η0) x₀ Θ h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘU : Θ ⊆ U)
    (A : P3Atoms (p + 2) r N)
    [hfin : ∀ η, IsFiniteMeasure (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η : Measure E)]
    (G : P3Grid (P3FoldCov.fieldModelOf (centNuisU_fieldDensOf hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) A)) :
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


end farUF

section etaU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 12800000 in
/-- **thm:jointbeta, the `η̂` clause (thm:jointmle(b) for `η̂`), unknown smoothness.** For the maximisers of the
likelihood of the grid data over `centU Θb × H₁` (`H₁ ⊆ H` closed nonempty), on the field realization: there is a
version `L` of the field log-likelihood ratio on `D` with measurable marginals and continuous paths on `H`, its argmax
set on `H₁` is nonempty and compact, `sup_H|Lₙ(0,·) - L| → 0` in probability, `L(η̂) ≥ sup_{H₁}L - o_P(1)`,
`dist(η̂, argmax_{H₁}L) → 0` in probability, and `η̂ → η̂_∞` in probability when the argmax is a.s. `{η̂_∞}`. -/
theorem centNuis_jointbeta_eta_field_U_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) (hDint : Dd ⊆ closure (interior Dd))
    [hfin : ∀ η, IsFiniteMeasure (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η : Measure E)] :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let PF := P3FoldCov.fieldModelOf (centNuisU_fieldDensOf hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm) (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    ∃ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) PF (fun ω => ω) Dd Lc ∧
      FieldRegular Lc H ∧
      (∀ ω, {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}.Nonempty ∧
        IsCompact {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) ∧
      ∀ (uh : ℕ → PF.Ω → P3Vec (p + 2)) (eh : ℕ → PF.Ω → P3Vec r),
        PF.IsMax PF.L (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
        (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
        (∀ δ' > 0, Tendsto (fun n => PF.QM PF.η0
          {ω | Lc (eh n ω) ω + δ' ≤ sSup ((fun η => Lc η ω) '' H1)}) atTop (𝓝 0)) ∧
        TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
          {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 ∧
        (∀ einf : PF.Ω → P3Vec r, (∀ᵐ ω ∂(PF.QM PF.η0), {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω} = {einf ω}) →
          TendstoInMeasure (PF.QM PF.η0) eh atTop einf) := by
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBoxU_51j (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε
  obtain ⟨C₀a, Cn, hAllP⟩ := centNuis_allHyp_paperU_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hG0 hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F η0 hH.η0_mem) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG0.choose_spec
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2U hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hDd hDd0 hgrid' hES
  refine ⟨max C₀a (max C₂ 1), Cn, fun Cr hCr A0 nobs H1 hH1 hcl hne => ?_⟩
  intro PF
  obtain ⟨η₁, hη₁⟩ := hne
  have hg := centNuisU_fieldDensOf hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm
  set P := (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0).toModel (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0) with hPdef
  have hAll := hAllP Cr ((le_max_left _ _).trans hCr) A0 nobs H1 hH1 hcl ⟨η₁, hη₁⟩
  have hcF := P3CovData.isCovModel_toModelOn (P3FoldCov.fieldRealizationOf hg) (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
  have tr : ∀ {calU U' : ℕ → Set (P3Vec (p + 2))} {H₀ H₁ : Set (P3Vec r)}, PF.AllHyp nobs calU U' H₀ H₁ →
      P.AllHyp nobs calU U' H₀ H₁ := fun h' => (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).1 h'
  have hAllF := (P3CovData.allHyp_toModelOn_iff (P3FoldCov.fieldRealizationOf hg) (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0) _ _ _ _ _).2 hAll
  -- the `L²` links (as in `centNuis_jointbeta_reduce_51d_c51jU`)
  have c2 : max C₂ 1 ≤ Cr := (le_max_right _ _).trans hCr
  have hC1 := cnRepJ_HC1on_KU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc hHi 2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_KU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc hHi 2 (by norm_num) Cr
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0) nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_KU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ) hDd hDd0 hgrid' Cr Cn A0 d hSig
  have hR := cnRepJ_regMatchesL2_of_KU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ) hDd hDd0 hgrid' Cr Cn A0 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  have hkl := cnRepJ_lkKLMat_KU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ) hDd hDd0 hgrid' Cr Cn A0 d hSig nobs
  have hsup := p3LkSupMatWithin_of_l2 hM hA hR
  have htail := p3LkTailHS_of_l2 hM hA hR
  have hetaP := p3EtaC1_of_l2 hM hA hR
  have hsupF : P3LkSupMatWithin PF nobs hcF.cov := fun _ _ _ _ h' => hsup _ _ _ _ (tr h')
  have hklF : P3LkKLMat PF nobs hcF.cov := fun _ _ _ _ h' => hkl _ _ _ _ (tr h')
  have htailF : P3LkTailHS PF nobs hcF.cov := fun _ _ _ _ h' => htail _ _ _ _ (tr h')
  have hetaF : P3EtaC1 PF nobs hcF.cov := fun _ _ _ _ h' hi => hetaP _ _ _ _ (tr h') hi
  -- equicontinuity, the field, the design, the equivalence of the field laws
  have hEq := p3_asymEquicont_L_of_etaC1 hcF.covLik hcF.likPath hetaF hAllF hHi
  have hF := centNuisU_isFieldModel hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
  have hD : FieldDesignDense Dd (fun n => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm).x n) :=
    fieldDesignDense_grid_gen h m hN hh hDint htend hgrid
  have hequiv := centNuisU_fieldEquiv hH hx₀ hDd
  have hequiv' : ∀ η ∈ H, AsymptoticStats.FieldEquiv (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) Dd
      (p3FieldLaw PF (fun ω => ω) η) := fun η hη => by
    convert hequiv η hη using 1
    exact P3FoldCov.p3FieldLaw_fieldModelOf hg _ η
  -- the version `Lc` of the field log-likelihood with continuous paths on `H`
  set Lraw : P3Vec r → PF.Ω → ℝ := fun η ω =>
    AsymptoticStats.fieldLogLik (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) Dd (p3FieldLaw PF (fun ω => ω) η) ω
    with hLraw
  have hverRaw : P3FieldVersion (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) PF (fun ω => ω) Dd Lraw :=
    fun η => EventuallyEq.rfl
  have hpt : ∀ η ∈ H, TendstoInMeasure (PF.QM PF.η0) (fun n => PF.L n 0 η) atTop (Lraw η) := fun η hη => by
    have h' := p3LkField_i_of_field hF hD hverRaw η (hequiv' η hη)
    rw [tendstoInMeasure_iff_dist] at h' ⊢
    intro ε hε
    refine (h' ε hε).congr fun n => ?_
    congr 1; ext ω; simp [Real.dist_eq]; exact Iff.rfl
  have hmeas : ∀ η ∈ H, Measurable (Lraw η) := fun η _ => AsymptoticStats.measurable_fieldLogLik _ _ _
  obtain ⟨Lc, hae, hmLc, hcLc⟩ := hEq.exists_continuous_version hpt hmeas
  have hver : P3FieldVersion (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) PF (fun ω => ω) Dd Lc :=
    fun η => (hae η).trans (hverRaw η)
  have hK1 : IsCompact H1 := hH.H_compact.of_isClosed_subset hcl hH1
  have hc1 : ∀ ω, ContinuousOn (fun η => Lc η ω) H1 := fun ω => (hcLc ω).mono hH1
  refine ⟨Lc, hver, ⟨hmLc, hcLc⟩, fun ω => ⟨AsymptoticStats.argmaxSet_nonempty hK1 ⟨η₁, hη₁⟩ (hc1 ω),
    AsymptoticStats.isCompact_argmaxSet hK1 hcl (hc1 ω)⟩, fun uh eh hmax => ?_⟩
  -- contiguity at every `η ∈ H₁`
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hH.η0_mem hG0 hG2 hΓ (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
  have hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 hcF.cov.η₀)).map WithLp.ofLp) := fun η hη =>
    (hcondH η (hH1 hη)).1.1
  -- the maximisers lie in the near region of the slab with probability tending to one
  have hfar : P3FarBound PF (P3far PF (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H) :=
    (centNuisFarLinkUF hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm hd htend hHc hKunifEta hbandb hDd (interior_nonempty_of_vol_51h hDd0 hDf) hgrid
      hΘbc hΘbv (hΘb hx₀Θ) hΘbU (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0) (trivGrid _)).hypCorFarGrid hcF.toP3IsCovAt trivial trivial 1 le_rfl
  have hcmp : P3LowerTight (PF.QM PF.η0) (fun n ω => PF.L n 0 η₁ ω) :=
    p3HypLeCam1_of_covModel hcF η₁ (hcondH η₁ (hH1 hη₁)).1
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec (p + 2)) ∈ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n := by
    refine Eventually.of_forall fun n => ?_
    show centMap x₀ (h n) (centDelta Dd (L η0) x₀ h n) 0 ∈ Θb
    rw [centMap_zero]
    exact hΘb hx₀Θ
  have hnear0 := max_in_near_lik PF (Unear := P3near PF (iBeta p) (fun n => Real.log (1 / h n)) 1
      (centU x₀ Θb h (centDelta Dd (L η0) x₀ h))) (far := P3far PF (iBeta p) (fun n => Real.log (1 / h n)) 1
      (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H)
    (fun n u hu hun η hη => ⟨hu, not_lt.1 fun hlt => hun ⟨hu, hlt⟩, hH1 hη⟩) h0 hη₁ hfar hcmp
    (PF.isAsMax_of_max hmax)
  have hh' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have hL2 : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')
  have hL3 : Tendsto (fun n => 1 / Real.log (1 / h n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (by simpa only [one_div] using hL2)
  have hev : ∀ᶠ n in atTop, 1 / Real.log (1 / h n) < δ := hL3.eventually (gt_mem_nhds hδ)
  have hin : Tendsto (fun n => PF.QM PF.η0 {ω | uh n ω ∉ P3near P (iBeta p) (fun n => Real.log (1 / h n)) 1
      (centU x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h (centDelta Dd (L η0) x₀ h)) n}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnear0 (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [hev] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hin
    apply hω
    refine ⟨?_, hin.2⟩
    have hb : centMap x₀ (h n) (centDelta Dd (L η0) x₀ h n) (uh n ω) ∈ Θb := hin.1
    show centMap x₀ (h n) (centDelta Dd (L η0) x₀ h n) (uh n ω) ∈ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ}
    refine hslab _ hb ?_
    rw [centMap_beta, add_sub_cancel_left]
    have h2 : |centDelta Dd (L η0) x₀ h n (iBeta p) * uh n ω (iBeta p)| < 1 / Real.log (1 / h n) := hin.2
    linarith
  have hsubn : ∀ n, P3near P (iBeta p) (fun n => Real.log (1 / h n)) 1
      (centU x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h (centDelta Dd (L η0) x₀ h)) n ⊆ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n :=
    fun n u hu => hΘb hu.1
  have hmaxF := PF.isAsMax_near hsubn (PF.isAsMax_of_max hmax) hin
  obtain ⟨hb1, hb2, hb3⟩ := p3LkField_iv_of_inputs_equicont_sup hcF.covLik hcF.likPath hAllF hcontig hsupF hklF
    htailF hF hD hver hEq ⟨hmLc, hcLc⟩ hequiv' hmaxF
  refine ⟨hb1, AsymptoticStats.nearMaxSup_of_nearMax hK1 hc1 hb2, hb3, fun einf huniq => ?_⟩
  refine AsymptoticStats.tendstoInMeasure_of_argmaxSet_eq_singleton (L := Lc) (H₁ := H1) huniq fun ε hε => ?_
  rw [tendstoInMeasure_iff_norm] at hb3
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg,
    AsymptoticStats.argmaxSet] using hb3 ε hε

set_option maxHeartbeats 6400000 in
/-- **`centNuis_jointbeta_eta_field_U_51j` with the finiteness of the spectral measures discharged**
(`centNuisU_isFiniteMeasure`, from Assumption E): the `η̂` clause of thm:jointbeta. -/
theorem centNuis_jointbeta_eta_field_U_51j' (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) (hDint : Dd ⊆ closure (interior Dd)) :
    haveI := centNuisU_isFiniteMeasure hHU.toAssHS hx₀
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let PF := P3FoldCov.fieldModelOf (centNuisU_fieldDensOf hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm) (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    ∃ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) PF (fun ω => ω) Dd Lc ∧
      FieldRegular Lc H ∧
      (∀ ω, {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}.Nonempty ∧
        IsCompact {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) ∧
      ∀ (uh : ℕ → PF.Ω → P3Vec (p + 2)) (eh : ℕ → PF.Ω → P3Vec r),
        PF.IsMax PF.L (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
        (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
        (∀ δ' > 0, Tendsto (fun n => PF.QM PF.η0
          {ω | Lc (eh n ω) ω + δ' ≤ sSup ((fun η => Lc η ω) '' H1)}) atTop (𝓝 0)) ∧
        TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
          {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 ∧
        (∀ einf : PF.Ω → P3Vec r, (∀ᵐ ω ∂(PF.QM PF.η0), {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω} = {einf ω}) →
          TendstoInMeasure (PF.QM PF.η0) eh atTop einf)  := by
  haveI := centNuisU_isFiniteMeasure hHU.toAssHS hx₀
  exact centNuis_jointbeta_eta_field_U_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG2 hΓ hKη hKunifEta hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε hDint

end etaU

end MLEJets.Bridge
