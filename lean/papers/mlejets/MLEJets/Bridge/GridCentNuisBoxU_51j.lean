import MLEJets.Bridge.GridCentNuisKLowerU_51j
import MLEJets.Bridge.GridCentNuisBoxCmp_51j

/-!
# thm:jointbeta (ML) on the paper's box WITHOUT `hball`

The model is the unclipped centred nuisance model `centNuisCovU` (parameter set `A_h⁻¹U`, K(i) at every `η ∈ H`),
normed by the paper's `Δ_h = Δ_h(η₀)`, with the atoms `cnJAtoms_KU` of its joint `L²` representation. Its likelihood
is the true one (`centNuisLikU`).

* `auxBoxU_51j`: the slab `Θ = Θb ∩ {|β-β₀| ≤ δ}` (`δ < ε₀/2`) and the open convex `Θ' = U ∩ {|β-β₀| < ε₀/2}` —
  no ball;
* `centNuis_jointbeta_paperU_51j`: every joint maximiser over `centU Θ × H₁` (`Θ ⊆ U` with the `β`-clip, any
  closed `H₁ ⊆ H`, comparison point `η₁ ∈ H₁`) is efficient (`P3JointMLTarget`), all inputs discharged
  (`centNuis_jointbeta_reduce_loc_51d_c51jU`, `cnHypPU`, `cnGrid_pcKLowerFromU`);
* **`centNuis_jointbeta_box_paper_U_51j`**: thm:jointbeta (ML) over `Θb × H₁` for every closed nonempty `H₁ ⊆ H`,
  the true likelihood, the paper's norming, hypotheses on the box `Θb` only: localisation to the slab
  (`cons_of_farB_51h` with the far bound `centNuisU_farBound` and Le Cam's first lemma at `(ϑ₀,η₁)`) and
  `P3Model.expand_localise`. **No `hball`.** Non-paper input: G2 (`hKunifEta`) only.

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

/-- The slab of the box and the open convex domain `U ∩ {|β-β₀| < ε}` (no distance condition). -/
lemma auxBoxU_51j {L0 : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U Θb : Set (Jet p)} {h : ℕ → ℝ}
    {Δ : ℕ → Fin (p + 2) → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U) (hband : centBandK L0 x₀ Θb h)
    (hKiii : centKiii L0 x₀ Θb h Δ) (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U)
    (hΘbn : Θb ∈ 𝓝 x₀) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    centBandK L0 x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h ∧
    IsCompact {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∧ Convex ℝ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∧
    x₀ ∈ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ∧
    (∀ x ∈ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ}, x ∈ U ∧ |x.2.2 - x₀.2.2| < ε) ∧
    centKiii L0 x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h Δ ∧
    (∀ x ∈ {x : Jet p | x ∈ U ∧ |x.2.2 - x₀.2.2| < ε}, x ∈ U ∧ |x.2.2 - x₀.2.2| < ε) ∧
    IsOpen {x : Jet p | x ∈ U ∧ |x.2.2 - x₀.2.2| < ε} ∧
    Convex ℝ {x : Jet p | x ∈ U ∧ |x.2.2 - x₀.2.2| < ε} ∧
    {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} ⊆ {x : Jet p | x ∈ U ∧ |x.2.2 - x₀.2.2| < ε} ∧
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
    fun x hx => ⟨hΘbU hx.1, lt_of_le_of_lt hx.2 hδε⟩, ?_, fun x hx => hx,
    hU.inter (hop ε), hUc.inter hcvo,
    fun x hx => ⟨hΘbU hx.1, lt_of_le_of_lt hx.2 hδε⟩,
    (Filter.inter_mem hΘbn (Filter.mem_of_superset ((hop δ).mem_nhds (by simp [hδ]))
      fun x (hx : |x.2.2 - x₀.2.2| < δ) => (le_of_lt hx : |x.2.2 - x₀.2.2| ≤ δ)) :
      Θb ∩ {x : Jet p | |x.2.2 - x₀.2.2| ≤ δ} ∈ 𝓝 x₀),
    hsub, fun x hx hβ => ⟨hx, hβ⟩⟩
  · obtain ⟨c, hc, hev⟩ := hband
    exact ⟨c, hc, hev.mono fun n hn x hx => hn x hx.1⟩
  · intro C0 hC0
    obtain ⟨c, C1, hc, hev⟩ := hKiii C0 hC0
    exact ⟨c, C1, hc, hev.mono fun n hn v hv => hn v hv.1⟩

section boxU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML) for the unclipped model normed by `Δ_h(η₀)`, all inputs discharged**, boxes `Θ ⊆ Θ'`
inside `U ∩ {|β-β₀| < ε₀/2}` (no ball), any closed `H₁ ⊆ H` with comparison point `η₁ ∈ H₁`. -/
theorem centNuis_jointbeta_paperU_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    P3JointMLTarget ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0))
      (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 Γ := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  obtain ⟨Cs₀, hloc⟩ := centNuis_jointbeta_reduce_loc_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hH.η0_mem hG0 hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hKiii0 hΘ'
  have hCs1 : (0 : ℝ) < max Cs₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C₀, Cn, hred⟩ := hloc (max Cs₀ 1) (le_max_left _ _)
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A0 nobs H1
    (cnHypPU hHU hHc hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDd0 hH.η0_mem hG0 hΘc hΘ'o hΘ'v hsub hΘn _)
    (cnGrid_pcKLowerFromU hH hKη hU hx₀ N h m hh hh1 hm hUc (L0 := L η0) (by rw [cnH_of_mem hH.η0_mem]) hd htend
      hDm hDd hDd0 hDf hgrid hG0 hΔ Θ (fun x hx => (hΘ x hx).1) hCs1 _ _)
    hH1 hcl η₁ hη₁


/-- **Le Cam's first lemma for the unclipped model**: lower tightness of `Lₙ(0,η₁)` under `P₀` from the mutual
contiguity of `P_{ϑ₀,η₁}` and `P₀`. -/
theorem centNuisU_lowerTight (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) (A : P3Atoms (p + 2) r N) (η₁ : P3Vec r)
    (hmc : P3MutContig
      (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Pn n 0 η₁)
      (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Pn n 0
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)) :
    P3LowerTight (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)
      (fun n ω => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η₁ ω) :=
  p3HypLeCam1_of_covModel
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A) η₁ hmc


/-- The model likelihood of `centNuisCovU` is the true likelihood `centNuisLikU`. -/
lemma centNuisU_L_eq (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) (A : P3Atoms (p + 2) r N) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).L =
      centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm := by
  funext n u η ω
  unfold centNuisLikU P3CovData.logLikY P3Model.L P3Model.logLikY
  rfl

/-- Existence of a maximiser of the true likelihood (`exists_isMax_likU`) stated for the unclipped model. -/
theorem exists_isMax_likUU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ)
    (noise : Option (Fin (p + 2))) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) (A : P3Atoms (p + 2) r N) {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ U)
    (hx₀Θ : x₀ ∈ Θ) {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    ∃ (u0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (e0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r),
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
        (centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (centU x₀ Θ h Δ) H1 u0 e0 := by
  have hcontOn : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ContinuousOn
      (fun b : P3Vec (p + 2) × P3Vec r => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n b.1 b.2 ω)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
    intro n ω
    have hC := hH.centNuisSigC_continuousOn hx₀ hKη N hh hh1 m Δ hΘU hH1 n
    have hpd : ∀ b ∈ centU x₀ Θ h Δ n ×ˢ H1, (centNuisSigC L x₀ N h m Δ n b.1 b.2).PosDef := fun b hb => by
      rw [← centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
      exact (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig_pd n b.1 b.2
    have hlog := continuousOn_log_mvGaussianPDFReal hC hpd (WithLp.toLp 2 (ω n))
    refine (hlog.sub (continuousOn_const (c := Real.log (GaussianLean.Density.mvGaussianPDFReal
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n 0 η0)
      (WithLp.toLp 2 (ω n)))))).congr fun b hb => ?_
    unfold centNuisLikU P3CovData.logLikY
    rw [centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
    rfl
  have hK : ∀ n, IsCompact (centU x₀ Θ h Δ n ×ˢ H1) := fun n =>
    (isCompact_centU hΘc h hΔ n).prod (hH.H_compact.of_isClosed_subset hcl hH1)
  have hKne : ∀ n, (centU x₀ Θ h Δ n ×ˢ H1).Nonempty := fun n =>
    ⟨(0, hne.some), ⟨by rw [centU_eq, Set.mem_preimage, centMap_zero]; exact hx₀Θ, hne.some_mem⟩⟩
  have key : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ∃ b ∈ centU x₀ Θ h Δ n ×ˢ H1,
      IsMaxOn (fun b : P3Vec (p + 2) × P3Vec r => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n b.1 b.2 ω)
        (centU x₀ Θ h Δ n ×ˢ H1) b :=
    fun n ω => (hK n).exists_isMaxOn (hKne n) (hcontOn n ω)
  choose B hBK hBmax using key
  refine ⟨fun n ω => (B n ω).1, fun n ω => (B n ω).2, fun n ω => ⟨(hBK n ω).1, (hBK n ω).2, fun u hu η hη => ?_⟩⟩
  exact isMaxOn_iff.1 (hBmax n ω) (u, η) ⟨hu, hη⟩


set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML) over `Θb × H₁` for every closed nonempty `H₁ ⊆ H`, the true likelihood, the paper's
norming `Δ_h(η₀)`, WITHOUT `hball`** (G1' closed). Hypotheses on the box `Θb` only (compact convex neighbourhood of
`ϑ₀` in `U`, K(ii)/K(iii) at `η₀` on `Θb`), a slab half-width `δ < ε₀/2`, Assumption G at `η₀`. Every maximiser of
the true likelihood over `centU Θb × H₁` satisfies `Δ_h⁻¹(ϑ̂ᶜ-ϑ₀ᶜ) = Γ⁻¹Zₙ(η₀) + o_P(1)` and is asymptotically
`N(0,Γ⁻¹)` under `P₀`. Non-paper input: `hKunifEta` (G2) only. -/
theorem centNuis_jointbeta_box_paper_U_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
      (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBoxU_51j (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_paperU_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hG0 hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hne => ?_⟩
  obtain ⟨η₁, hη₁⟩ := hne
  intro M Lik uh eh hmax
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  have hLe : M.L = Lik := centNuisU_L_eq hH hKη hU hx₀ N _ none h m hΔ hh hh1 hm
    (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
  have hloc : ∀ uh' eh', M.IsMax Lik (centU x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h (centDelta Dd (L η0) x₀ h))
      H1 uh' eh' → M.Expand uh' M.η0 := fun uh' eh' h' =>
    (hT Cr hCr A0 nobs H1 hH1 hcl η₁ hη₁ uh' eh' (by rw [hLe]; exact h')).1
  obtain ⟨u0, e0, hex⟩ := exists_isMax_likUU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm
    (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
    hΘc (fun x hx => (hΘ x hx).1) hx₀Θ hH1 hcl ⟨η₁, hη₁⟩
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hH.η0_mem hG0 hG2 hΓ (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)
  have hcmp := centNuisU_lowerTight hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm
    (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0) η₁ (hcondH η₁ (hH1 hη₁)).1
  have hfar : ∀ K : ℝ, Tendsto (fun n => M.QM M.η0 {ω | ∃ w ∈ farB x₀ Θb h (centDelta Dd (L η0) x₀ h) H n,
      -K ≤ Lik n w.1 w.2 ω}) atTop (𝓝 0) := fun K =>
    centNuisU_farBound hH hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm hKη hd htend hHc hKunifEta
      hbandb hDd (interior_nonempty_of_vol_51h hDd0 hDf) hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU
      (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0) K
  have hcons := cons_of_farB_51h M hh htend (hΘb hx₀Θ) hH1 hη₁ hfar hcmp hδ hslab hmax
  have hexp := P3Model.expand_localise M (fun n u hu => hΘb hu) hloc hex hmax hcons
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hH.η0_mem
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩

end boxU

end MLEJets.Bridge
