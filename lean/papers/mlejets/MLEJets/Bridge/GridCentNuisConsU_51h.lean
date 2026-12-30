import MLEJets.Bridge.GridCentNuisFarU_51h

/-!
# Consistency in β for the true likelihood on a box with arbitrary β-range

`centNuisU_cons_51h`: for the unclipped model (true Gaussian likelihood `centNuisLikU` on the image `centU Θb` of
any compact convex parameter box `Θb ⊆ U` containing `ϑ₀`, with K(ii) on `Θb`), every exact joint maximiser over
`centU Θb × H₁` (`η₀ ∈ H₁ ⊆ H`) has its `β`-coordinate within any fixed `δ > 0` of `β₀` with probability tending
to one: `P₀(ϑ̂ ∉ Θ) → 0` for every `Θ` containing the slab `Θb ∩ {|β-β₀| ≤ δ}`.  Proof: `max_in_near_lik` with the
far bound `centNuisU_farBound` (`cor:far`(a) over `{|β-β₀| ≥ 1/log(1/h)}`) and the comparison point `(ϑ₀,η₀)`
(log-likelihood ratio `0`).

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


section consU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The `β`-coordinate of the centred point: `β(centMap u) = β₀ + Δ_β u_β`. -/
lemma centMap_beta (x₀ : Jet p) (hn : ℝ) (Δn : Fin (p + 2) → ℝ) (u : P3Vec (p + 2)) :
    (centMap x₀ hn Δn u).2.2 = x₀.2.2 + Δn (iBeta p) * u (iBeta p) := by
  unfold centMap
  rw [cent_beta, centMap_apply_coord x₀ hn Δn, ofJet_beta]

/-- **Consistency in `β` of the joint MLE for the true likelihood on any box** (unclipped model): `P₀(ϑ̂ ∉ Θ) → 0`
for every `Θ ⊇ Θb ∩ {|β-β₀| ≤ δ}`, `δ > 0`. -/
theorem centNuisU_cons_51h (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    {Θ : Set (Jet p)} {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r)
    (hmax : ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
      (centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  set M := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A with hM
  have hfarB := centNuisU_farBound hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη hd htend hHc hKunifEta hband hDd hDint
    hgrid hΘc hΘv hx₀Θ hΘU A
  have hfar : P3FarBoundLik M (centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
      (P3far M (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θb h Δ) H) := hfarB
  have hzero : ∀ n ω, centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0 ω = 0 := by
    intro n ω
    unfold centNuisLikU P3CovData.logLikY
    have e0 : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.η0 = η0 := rfl
    rw [e0, sub_self]
  have hcmp : P3LowerTight (M.QM M.η0)
      (fun n ω => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0 ω) := by
    intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    refine le_of_eq_of_le (measure_mono_null (fun ω hω => ?_) measure_empty) bot_le
    have h1 : centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0 ω < -1 := hω
    rw [hzero n ω] at h1
    norm_num at h1
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec (p + 2)) ∈ centU x₀ Θb h Δ n := by
    refine Eventually.of_forall fun n => ?_
    show centMap x₀ (h n) (Δ n) 0 ∈ Θb
    rw [centMap_zero]
    exact hx₀Θ
  have hnear := max_in_near_lik M (Unear := fun n => {u | u ∈ centU x₀ Θb h Δ n ∧
      |Δ n (iBeta p) * u (iBeta p)| < 1 / Real.log (1 / h n)})
    (far := P3far M (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θb h Δ) H)
    (fun n u hu hun η hη => by
      show u ∈ centU x₀ Θb h Δ n ∧ 1 / Real.log (1 / h n) ≤ |Δ n (iBeta p) * u (iBeta p)| ∧ η ∈ H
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
  rw [add_sub_cancel_left]
  linarith

/-- `centNuisU_cons_51h` transferred to the clipped model's law `P₀` (the same law: `centNuisU_seqLaw_apply`). -/
theorem centNuisU_cons_clip_51h (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hη0 : η0 ∈ H1)
    {Θ : Set (Jet p)} {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r)
    (hmax : ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
      (centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0
      {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  have hc := centNuisU_cons_51h hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη hd htend hHc hKunifEta hband hDd hDint hgrid
    hΘc hΘv hx₀Θ hΘU A hH1 hη0 hδ hslab uh eh (fun n (ω : ∀ k, Fin (N k) → ℝ) => hmax n ω)
  refine hc.congr fun n => ?_
  exact centNuisU_seqLaw_apply hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη η0 _

end consU

section boxML

open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML, `η₀ ∈ H₁`) for the true likelihood on a box with arbitrary `β`-range, no consistency
input**: every exact joint maximiser of the true Gaussian likelihood over `centU Θb × H₁` is
`Δ`-consistent and asymptotically `N(0,Γ⁻¹)`.  `Θb` is any compact convex box in `U` with K(ii) on `Θb`; its
`β`-range is arbitrary; the auxiliary box `Θ` (with the 51d restrictions: `(τ,θ,β)`-distance `< 1`, `|β-β₀| < ε₀/2`)
must contain the slab `Θb ∩ {|β-β₀| ≤ δ}` for some `δ > 0`.  Consistency is proved (`centNuisU_cons_51h`, from
`cor:far`(a) on `Θb × H` and the comparison point `(ϑ₀,η₀)`). -/
theorem centNuis_jointbeta_unclipped_box_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh,
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_unclipped_cons_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hη0H1 uh eh hmax => ?_⟩
  exact hT Cr hCr A0 nobs H1 hH1 hcl hη0H1 uh eh hmax
    (centNuisU_cons_clip_51h hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm hKη hd htend hHc hKunifEta hbandb hDd hDint hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU _ hH1 hη0H1 hδ hslab uh eh hmax)
end boxML

end MLEJets.Bridge
