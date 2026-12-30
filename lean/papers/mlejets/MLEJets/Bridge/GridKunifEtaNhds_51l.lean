import MLEJets.Bridge.GridKunifEtaPaper_51l
import MLEJets.Bridge.GridMaternGlobalBox
import MLEJets.Bridge.GridCentNuisN2_50m

/-!
# `ass:globalbeta` on a neighbourhood of `Θ × H`: choice of `Θ'`

`ass:globalbeta` (supp/part3.tex l.18–24) states its gradient clause "on a neighbourhood of `Θ × H`". The joint
theorems take an open convex `U = Θ'` with the paper's other hypotheses on `U` (Assumption H on `Θ' × H'`, K(i) on
`Θ'`); the paper (l.956–960) takes `Θ'` inside that neighbourhood. This file proves that this choice is always
possible and costs nothing:

* `exists_thetaPrime_51l`: for compact convex `Θb ⊆ U₀` (open convex), compact `H` and a neighbourhood `N` of
  `Θb × H`, there is an open convex `U` with `Θb ⊆ U ⊆ U₀` and `U × H ⊆ N` (tube lemma + thickening);
* monotonicity in `U` of the hypotheses: `AssHS.mono_U`, `AssHSU.mono_U`, `AssH2S.mono_U`, `centAssKi_mono_U`;
* `AssGlobalBetaGradNhds L Θb H`: the clause "`|∇_ω log f| ≤ C w₁` at every point of a neighbourhood of `Θ × H`";
* **`paper_thetaPrime_51l`**: from the hypotheses on `U₀` and `AssGlobalBetaGradNhds`, an open convex
  `Θb ⊆ U ⊆ U₀` with all hypotheses on `U` and `AssGlobalBetaGradLog L U H` (hence G2 on `U`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology Metric GaussianLean.Skeleton MLEJets.Partials19b

variable {r p d : ℕ}

/-- **`ass:globalbeta`, gradient clause, as stated**: `|∇_ω log f_{ϑ,η}| ≤ C w₁` at every point of a neighbourhood of
`Θ × H`. -/
def AssGlobalBetaGradNhds (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (Θb : Set (Jet p)) (H : Set (P3Vec r)) : Prop :=
  ∃ N ∈ 𝓝ˢ (Θb ×ˢ H), ∃ C : ℝ, ∀ z ∈ N, ∀ ω, gradNorm (L z.2 z.1) ω ≤ C * wEnv 1 ω

/-- A `Θ'` inside a given neighbourhood of `Θ × H`. -/
theorem exists_thetaPrime_51l {Θb U₀ : Set (Jet p)} {H : Set (P3Vec r)} {N : Set (Jet p × P3Vec r)}
    (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hHc : IsCompact H) (hU₀ : IsOpen U₀) (hΘbU₀ : Θb ⊆ U₀)
    (hN : N ∈ 𝓝ˢ (Θb ×ˢ H)) :
    ∃ U : Set (Jet p), IsOpen U ∧ Convex ℝ U ∧ Θb ⊆ U ∧ U ⊆ U₀ ∧ U ×ˢ H ⊆ N := by
  obtain ⟨N', hN'o, hsub, hN'N⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨u, v, huo, -, hΘu, hHv, huv⟩ := generalized_tube_lemma hΘbc hHc hN'o hsub
  obtain ⟨δ, hδ, hth⟩ := hΘbc.exists_thickening_subset_open (huo.inter hU₀) (subset_inter hΘu hΘbU₀)
  refine ⟨thickening δ Θb, isOpen_thickening, hΘbv.thickening δ, self_subset_thickening hδ Θb,
    fun x hx => (hth hx).2, fun z hz => hN'N (huv ⟨(hth hz.1).1, hHv hz.2⟩)⟩

section mono

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U V : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

theorem AssHS.mono_U (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hV : V ⊆ U) :
    AssHS L x₀ V γ H H' η0 γ' CN dηL dηpd where
  isOpen := hH.isOpen
  convex := hH.convex
  H_compact := hH.H_compact
  H_sub := hH.H_sub
  η0_mem := hH.η0_mem
  γ'_gt := hH.γ'_gt
  CN_nonneg := hH.CN_nonneg
  C2 := fun ω => (hH.C2 ω).mono (prod_mono hV subset_rfl)
  hasDeriv_L := fun x hx => hH.hasDeriv_L x (hV hx)
  hasDeriv_pd := fun x hx => hH.hasDeriv_pd x (hV hx)
  bd_L := fun x hx => hH.bd_L x (hV hx)
  bd_tau := fun x hx => hH.bd_tau x (hV hx)
  bd_th := fun x hx => hH.bd_th x (hV hx)
  bd_be := fun x hx => hH.bd_be x (hV hx)
  E := fun e he => (hH.E e he).mono hV
  F := fun e he => (hH.F e he).mono hV
  logScale := hH.logScale

theorem AssHSU.mono_U (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hV : V ⊆ U) :
    AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd where
  toAssHS := hH.toAssHS.mono_U hV
  second_unif := by
    obtain ⟨C, hC⟩ := hH.second_unif
    exact ⟨C, fun e he x hx => hC e he x (hV hx)⟩
  grad_unif := hH.grad_unif

theorem AssH2S.mono_U (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hV : V ⊆ U) : AssH2S L V H' γ' C2 dηL d2ηL where
  hasDeriv := fun x hx => h2.hasDeriv x (hV hx)
  C2_nonneg := h2.C2_nonneg
  bd := fun x hx => h2.bd x (hV hx)

theorem centAssKi_mono_U {L0 : Jet p → (Fin d → ℝ) → ℝ} (hK : centAssKi L0 U γ) (hV : V ⊆ U) :
    centAssKi L0 V γ := by
  obtain ⟨⟨βm, hβm, hβ⟩, ⟨c, C, hc, hb⟩, hreg, ⟨Cg, hg⟩⟩ := hK
  exact ⟨⟨βm, hβm, fun x hx => hβ x (hV hx)⟩, ⟨c, C, hc, fun x hx => hb x (hV hx)⟩,
    fun x hx => hreg x (hV hx), ⟨Cg, fun x hx => hg x (hV hx)⟩⟩

/-- **The paper's choice of `Θ'`** (supp/part3.tex l.956–960): from the hypotheses on an open convex `U₀ ⊇ Θb` and
`ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H`, an open convex `U` with `Θb ⊆ U ⊆ U₀`, all the
hypotheses on `U`, and the gradient clause on `U × H` (`AssGlobalBetaGradLog L U H`, i.e. G2 on `U`). -/
theorem paper_thetaPrime_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    (hU : IsOpen U) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) {Θb : Set (Jet p)} (hΘbc : IsCompact Θb)
    (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), IsOpen V ∧ Convex ℝ V ∧ Θb ⊆ V ∧ V ⊆ U ∧ AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd ∧
      AssH2S L V H' γ' C2 dηL d2ηL ∧ (∀ e ∈ H, centAssKi (L e) V γ) ∧ AssGlobalBetaGradLog L V H := by
  obtain ⟨N, hN, C, hC⟩ := hGBN
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hVN⟩ :=
    exists_thetaPrime_51l hΘbc hΘbv hHU.toAssHS.H_compact hU hΘbU hN
  exact ⟨V, hVo, hVc, hΘbV, hVU, hHU.mono_U hVU, h2.mono_U hVU, fun e he => centAssKi_mono_U (hKη e he) hVU,
    C, fun e he x hx ω => hC (x, e) (hVN ⟨hx, he⟩) ω⟩

end mono

end MLEJets.Bridge
