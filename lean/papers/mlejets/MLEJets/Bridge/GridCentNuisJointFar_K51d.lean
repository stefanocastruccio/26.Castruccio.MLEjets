import MLEJets.Bridge.GridCentNuisFarLink_K51d

/-!
# `thm:jointbeta`, centred model with nuisance: reductions with the far link uniform over `H`

* `centNuisRawNear`: `P3RawNear` (`hraw`) for the centred model with nuisance on `centU Θ`.
* **`centNuis_jointbeta_reduce_far_51d`** (ML), **`centNuis_jointbeta_reml_reduce_far_51d`** (REML),
  **`centNuis_jointbeta_prof_reduce_far_51d`** (profile ML): the 51d reductions (`hnear`, `HC1on`, `RegDer`,
  `HypGlobalVerif`, the `L²` links discharged) with in addition the far link `LF` (`centNuisFarLinkU`, uniform over
  the compact `H`, named input `hKunifEta`), `henv` (`centEnvNear`) and `hraw` discharged; `Uq = centU Θ` for the
  paper's box `Θ`, `iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`.

Remaining inputs: the grid structure `G` with `LN`, `LK`, `hL`, `hF5`, `hP`, `hsymb`, `hlow`, `hspec`, `hAu`,
`hband`, `hKiii`, `hHb` (and `hcalU`, `hMenv` for the profile criterion).

No `sorry`, no `axiom`.
-/

noncomputable section

universe u
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section rawN

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **`P3RawNear` for the centred model with nuisance** on `centU Θ` (`Θ` inside `U ∩ B(ϑ₀,1)`): the raw
coordinates `τ`, `θ` stay bounded on the near region (`|τᶜ-τᶜ₀| ≤ |τ-τ₀| + 2|β-β₀|log(1/h)`). -/
theorem centNuisRawNear (Θ : Set (Jet p))
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) (A : P3Atoms (p + 2) r N) :
    P3RawNear ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h Δ) := by
  intro C0 hC0
  refine ⟨1 + 2 * C0, Eventually.of_forall fun n u hu a ha => ?_⟩
  obtain ⟨hu, hβ⟩ := hu
  set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b) with hv
  have hvb : ∀ b, Δ n b * u b = v b - ofJet x₀ b := fun b => by simp [hv]
  have hd1 := abs_sub_lt_of_dist (hΘ _ hu).1.2
  obtain ⟨h1, h2, -⟩ := hd1
  show |Δ n a * u a| ≤ _
  rw [hvb]
  have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  have hβL : |v (iBeta p) - x₀.2.2| * Real.log (1 / h n) ≤ C0 := by
    have e : v (iBeta p) - x₀.2.2 = Δ n (iBeta p) * u (iBeta p) := by
      rw [hvb, ofJet_beta]
    rw [e]
    rcases hL.lt_or_eq with hLp | hL0
    · have hβ0 : |Δ n (iBeta p) * u (iBeta p)| < C0 / Real.log (1 / h n) := hβ
      exact ((lt_div_iff₀ hLp).1 hβ0).le
    · rw [← hL0, mul_zero]; linarith
  revert ha
  refine Fin.cases ?_ (fun b => ?_) a
  · intro _
    rw [ofJet_tau]
    have e := cent_tau x₀.2.2 (h n) v
    have hτ : v 0 - x₀.1 = ((cent x₀.2.2 (h n) v).1 - x₀.1) - 2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n) := by
      rw [e]; ring
    rw [hτ]
    have ht : |2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n)| ≤ 2 * C0 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hL]; linarith
    calc _ ≤ |(cent x₀.2.2 (h n) v).1 - x₀.1| + |2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n)| := abs_sub _ _
      _ ≤ 1 + 2 * C0 := by linarith
  · refine Fin.lastCases (motive := fun b => Fin.succ b ≠ iBeta p →
      |v (Fin.succ b) - ofJet x₀ (Fin.succ b)| ≤ 1 + 2 * C0) (fun hne => absurd rfl hne) (fun j _ => ?_) b
    rw [ofJet_theta]
    have e := cent_theta x₀.2.2 (h n) v j
    rw [← e]
    linarith [h2 j, show (0 : ℝ) ≤ C0 by linarith]

end rawN

section redFar

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {fu : ℕ → P3Vec (p + 2) → (Fin d → ℝ) → ℝ}
    {Dr : ℕ → (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)} {Cs : ℝ}

set_option maxHeartbeats 3200000 in
/-- **centNuis_jointbeta_reduce_far_51d**: `centNuis_jointbeta_reduce_51d` with the far link (`centNuisFarLinkU`), the envelope input `henv`
(`centEnvNear`), the raw bound `hraw` (`centNuisRawNear`) discharged, for the paper's box `Θ`, `Uq = centU Θ`,
`iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`. New inputs: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀`
(`hbandK0`), `Θ` compact convex with `ϑ₀ ∈ Θ` inside the domain of `centModel`. -/
theorem centNuis_jointbeta_reduce_far_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)))
    (calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP calU (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n)
    (hsymb : P3PcSymbNear G h fu Dr (fun n a ω => centEnv γ (h n) a ω) Cs
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) calU))
    (hCs : 0 ≤ Cs)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    P3JointMLTarget ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 Γ := by
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reduce_51d hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ (iβ := iBeta p) (Lh := fun n => Real.log (1 / h n)) (Mh := fun n a ω => centEnv γ (h n) a ω)
    (fu := fu) (Dr := Dr) (Cs := Cs)
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs G calU LN LK hL hF5 H1 hP hcalU hsymb hCs hlow hspec hAu hband hKiii hHb hH1 hcl hηsH1 => ?_⟩
  exact hred Cr hCr A0 nobs G (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) calU LN LK hL hF5 H1 hP rfl (fun _ => rfl) hcalU hsymb hCs (centEnvNear (fun j => ((hHU.toAssHS.F ηs hηs).order j).1) hh hh1 htend) (centNuisRawNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ _) hlow hspec (centNuisFarLinkU hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm hd htend hHc hKη hKunifEta hbandK0 hDd (interior_nonempty_of_volume hDd0 hDf) hgrid hΘc hΘv hx₀Θ hΘ _ G) hAu hband hKiii hHb hH1 hcl hηsH1

set_option maxHeartbeats 3200000 in
/-- **centNuis_jointbeta_reml_reduce_far_51d**: `centNuis_jointbeta_reml_reduce_51d` with the far link (`centNuisFarLinkU`), the envelope input `henv`
(`centEnvNear`), the raw bound `hraw` (`centNuisRawNear`) discharged, for the paper's box `Θ`, `Uq = centU Θ`,
`iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`. New inputs: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀`
(`hbandK0`), `Θ` compact convex with `ϑ₀ ∈ Θ` inside the domain of `centModel`. -/
theorem centNuis_jointbeta_reml_reduce_far_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n)
    (hsymb : P3PcSymbNear G h fu Dr (fun n a ω => centEnv γ (h n) a ω) Cs (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) calU))
    (hCs : 0 ≤ Cs)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hspec : P3PcKSpec G (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reml_reduce_51d hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ (iβ := iBeta p) (Lh := fun n => Real.log (1 / h n)) (Mh := fun n a ω => centEnv γ (h n) a ω)
    (fu := fu) (Dr := Dr) (Cs := Cs)
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs G calU LN LK hL hF5 H1 hP hcalU hsymb hCs hlow hspec hAu hband hKiii hHb hH1 hcl hηsH1 => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs G (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) calU LN LK hL hF5 H1 hP rfl (fun _ => rfl) hcalU hsymb hCs (centEnvNear (fun j => ((hHU.toAssHS.F ηs hηs).order j).1) hh hh1 htend) (centNuisRawNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ _) hlow hspec (centNuisFarLinkU hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm hd htend hHc hKη hKunifEta hbandK0 hDd (interior_nonempty_of_volume hDd0 hDf) hgrid hΘc hΘv hx₀Θ hΘ _ G) hAu hband hKiii hHb hH1 hcl hηsH1

set_option maxHeartbeats 3200000 in
/-- **centNuis_jointbeta_prof_reduce_far_51d**: `centNuis_jointbeta_prof_reduce_51d` with the far link (`centNuisFarLinkU`), the envelope input `henv`
(`centEnvNear`), the raw bound `hraw` (`centNuisRawNear`) discharged, for the paper's box `Θ`, `Uq = centU Θ`,
`iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`. New inputs: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀`
(`hbandK0`), `Θ` compact convex with `ϑ₀ ∈ Θ` inside the domain of `centModel`. -/
theorem centNuis_jointbeta_prof_reduce_far_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n)
    (hsymb : P3PcSymbNear G h fu Dr (fun n a ω => centEnv γ (h n) a ω) Cs (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) calU))
    (hCs : 0 ≤ Cs)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hspec : P3PcKSpec G (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_prof_reduce_51d hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ (iβ := iBeta p) (Lh := fun n => Real.log (1 / h n)) (Mh := fun n a ω => centEnv γ (h n) a ω)
    (fu := fu) (Dr := Dr) (Cs := Cs)
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv G calU LN LK hL hF5 H1 hP hcalU hsymb hCs hlow hspec hAu hband hKiii hHb hH1 hcl hηsH1 => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs hMenv G (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) calU LN LK hL hF5 H1 hP rfl (fun _ => rfl) hcalU hsymb hCs (centEnvNear (fun j => ((hHU.toAssHS.F ηs hηs).order j).1) hh hh1 htend) (centNuisRawNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ _) hlow hspec (centNuisFarLinkU hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm hd htend hHc hKη hKunifEta hbandK0 hDd (interior_nonempty_of_volume hDd0 hDf) hgrid hΘc hΘv hx₀Θ hΘ _ G) hAu hband hKiii hHb hH1 hcl hηsH1

end redFar

end MLEJets.Bridge
