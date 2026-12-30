import MLEJets.Bridge.GridCentNuisConsUR_51h

/-!
# thm:jointbeta on a box with arbitrary `β`-range, in terms of the box only

`auxBox_51h`: from a compact convex box `Θb ⊆ U` (a neighbourhood of `ϑ₀`, K(ii) and K(iii) on `Θb`) and `δ > 0`
with `δ < ε₀/2` such that the slab `Θb ∩ {|β-β₀| ≤ δ}` lies in `B(ϑ₀,1)`, the auxiliary small box
`Θ := Θb ∩ {|β-β₀| ≤ δ}` and the open set `Θ' := U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` satisfy every hypothesis of
`centNuis_jointbeta{,_reml,_prof}_unclipped_box_51h` on `Θ`, `Θ'`.  Hence
**`centNuis_jointbeta{,_reml,_prof}_box_paper_51h`**: thm:jointbeta (`η₀ ∈ H₁`) for the true criterion over `Θb × H₁`
with hypotheses on `Θb` only; the one condition not in the paper (besides `hKunifEta`) is
`hball`: points of `Θb` with `|β-β₀| ≤ δ` are within distance `1` of `ϑ₀`.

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




/-- The auxiliary boxes of the slab construction. -/
lemma auxBox_51h {L0 : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U Θb : Set (Jet p)} {h : ℕ → ℝ}
    {Δ : ℕ → Fin (p + 2) → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U) (hband : centBandK L0 x₀ Θb h)
    (hKiii : centKiii L0 x₀ Θb h Δ) (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U)
    (hΘbn : Θb ∈ 𝓝 x₀) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    centBandK L0 x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h ∧
    IsCompact {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∧ Convex ℝ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∧
    x₀ ∈ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∧
    (∀ x ∈ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ}, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < ε) ∧
    centKiii L0 x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h Δ ∧
    (∀ x ∈ {x : Jet p | (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < ε},
      (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < ε) ∧
    IsOpen {x : Jet p | (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < ε} ∧
    Convex ℝ {x : Jet p | (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < ε} ∧
    {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ⊆ {x : Jet p | (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < ε} ∧
    {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∈ 𝓝 x₀ ∧
    {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ⊆ Θb ∧
    (∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ}) := by
  have hx₀b : x₀ ∈ Θb := mem_of_mem_nhds hΘbn
  have hcβ : Continuous fun x : Jet p => x.2.2 := continuous_snd.comp continuous_snd
  let ℓ : Jet p →ₗ[ℝ] ℝ := (LinearMap.snd ℝ (Fin p → ℝ) ℝ).comp (LinearMap.snd ℝ ℝ ((Fin p → ℝ) × ℝ))
  have hℓ : ∀ x : Jet p, ℓ x = x.2.2 := fun x => rfl
  have hcl : IsClosed {x : Jet p | |x.2.2 - x₀.2.2| ≤ δ} :=
    isClosed_le (continuous_abs.comp (hcβ.sub continuous_const)) continuous_const
  have hop : ∀ t : ℝ, IsOpen {x : Jet p | |x.2.2 - x₀.2.2| < t} := fun t =>
    isOpen_lt (continuous_abs.comp (hcβ.sub continuous_const)) continuous_const
  have hcv : Convex ℝ {x : Jet p | |x.2.2 - x₀.2.2| ≤ δ} := by
    have e : {x : Jet p | |x.2.2 - x₀.2.2| ≤ δ} = ℓ ⁻¹' Set.Icc (x₀.2.2 - δ) (x₀.2.2 + δ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, hℓ, abs_le]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rw [e]
    exact (convex_Icc _ _).linear_preimage ℓ
  have hcvo : Convex ℝ {x : Jet p | |x.2.2 - x₀.2.2| < ε} := by
    have e : {x : Jet p | |x.2.2 - x₀.2.2| < ε} = ℓ ⁻¹' Set.Ioo (x₀.2.2 - ε) (x₀.2.2 + ε) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, hℓ, abs_lt]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rw [e]
    exact (convex_Ioo _ _).linear_preimage ℓ
  have hsub : {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ⊆ Θb := fun x hx => hx.1
  refine ⟨?_, hΘbc.inter_right hcl, hΘbv.inter hcv, ⟨hx₀b, by simp [hδ.le]⟩,
    fun x hx => ⟨⟨hΘbU hx.1, hball x hx.1 hx.2⟩, lt_of_le_of_lt hx.2 hδε⟩, ?_, fun x hx => hx,
    (hU.inter Metric.isOpen_ball).inter (hop ε), (hUc.inter (convex_ball x₀ 1)).inter hcvo,
    fun x hx => ⟨⟨hΘbU hx.1, hball x hx.1 hx.2⟩, lt_of_le_of_lt hx.2 hδε⟩,
    (Filter.inter_mem hΘbn (Filter.mem_of_superset ((hop δ).mem_nhds (by simp [hδ]))
      fun x (hx : |x.2.2 - x₀.2.2| < δ) => (le_of_lt hx : |x.2.2 - x₀.2.2| ≤ δ)) :
      Θb ∩ {x : Jet p | |x.2.2 - x₀.2.2| ≤ δ} ∈ 𝓝 x₀),
    hsub, fun x hx hβ => ⟨hx, hβ⟩⟩
  · obtain ⟨c, hc, hev⟩ := hband
    exact ⟨c, hc, hev.mono fun n hn x hx => hn x hx.1⟩
  · intro C0 hC0
    obtain ⟨c, C1, hc, hev⟩ := hKiii C0 hC0
    exact ⟨c, C1, hc, hev.mono fun n hn v hv => hn v hv.1⟩

/-- A set whose closure has positive volume and whose frontier is null has nonempty interior
(`closure D ⊆ interior D ∪ frontier D`). -/
lemma interior_nonempty_of_vol_51h {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) : (interior Dd).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : closure Dd ⊆ interior Dd ∪ frontier Dd := fun x hx => by
    by_cases hi : x ∈ interior Dd
    · exact Or.inl hi
    · exact Or.inr ⟨hx, hi⟩
  have h0 : volume (closure Dd) = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume (closure Dd) ≤ volume (interior Dd ∪ frontier Dd) := measure_mono hsub
      _ ≤ volume (interior Dd) + volume (frontier Dd) := measure_union_le _ _
      _ = 0 := by rw [hne, hDf, measure_empty, add_zero]
  rw [h0, ENNReal.toReal_zero] at hDd0
  exact lt_irrefl _ hDd0

section boxPaper

open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML, `η₀ ∈ H₁`) for the true likelihood over `Θb × H₁`, hypotheses on the box `Θb` only**:
`Θb ⊆ U` compact convex neighbourhood of `ϑ₀`, K(ii), K(iii) on `Θb`, any `β`-range; `hball` (the slab
`Θb ∩ {|β-β₀| ≤ δ}`, `0 < δ < ε₀/2`, lies in `B(ϑ₀,1)`) is the one condition not in the paper besides
`hKunifEta` (`(interior D).Nonempty` follows from `vol(closure D) > 0`, `vol(∂D) = 0`). -/
theorem centNuis_jointbeta_box_paper_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh,
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBox_51h (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε hball
  exact centNuis_jointbeta_unclipped_box_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη
    hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb hΘbc hΘbv hΘbU hbandb (interior_nonempty_of_vol_51h hDd0 hDf) hδ hslab

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (REML)** over `Θb × H₁`, hypotheses on `Θb` only (as `centNuis_jointbeta_box_paper_51h`). -/
theorem centNuis_jointbeta_reml_box_paper_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBox_51h (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε hball
  exact centNuis_jointbeta_reml_unclipped_box_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη
    hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb hΘbc hΘbv hΘbU hbandb (interior_nonempty_of_vol_51h hDd0 hDf) hδ hslab

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (profile ML)** over `Θb × H₁`, hypotheses on `Θb` only (as `centNuis_jointbeta_box_paper_51h`). -/
theorem centNuis_jointbeta_prof_box_paper_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBox_51h (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε hball
  exact centNuis_jointbeta_prof_unclipped_box_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη
    hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb hΘbc hΘbv hΘbU hbandb (interior_nonempty_of_vol_51h hDd0 hDf) hδ hslab

end boxPaper

end MLEJets.Bridge
