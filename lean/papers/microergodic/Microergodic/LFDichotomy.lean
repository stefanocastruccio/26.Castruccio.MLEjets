import Mathlib
import Microergodic.LFBessel
import GaussianLean.Fourier.HilbertSchmidt
/-!
# Theorem `thm:dichotomy` with the hypothesis H5 (`tapered_cosines`) replaced by a concrete model
(paper: `setting.tex` Theorem `thm:dichotomy`; `identifiability.tex`, singularity half, *Bessel bound* and
*The diagonal entries*)

`DichotomyProof.lean` proves `jet_dichotomy` from the structure `ClassicalFacts`, whose field `tapered_cosines`
(hypothesis H5) is a paper lemma stated on the abstract numbers `hsSq θ θ' U = ‖𝒯 - I‖²_HS`. Here we replace this
field by the existence of a **tapered-cosine model** (`TaperedModel`): a real Hilbert space with a Hilbert basis in
which `‖𝒯 - I‖²_HS` is computed, unit vectors `𝐞_k` with the Gram matrix of the cosine form
`Q_f(ψ_k,ψ_ℓ) = ∫ f ψ̂_k conj ψ̂_ℓ`, the identity `⟨(𝒯-I)𝐞_k,𝐞_k⟩ = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1`, and the expansions of
the localized variances given by Lemma `lem:smooth`. Everything the paper derives from these — Lemma `lem:loc`
for the tapered cosines, the Schur test, the Bessel/Hilbert–Schmidt step, the reduction `t_k = δ_k + O(|k|^{-M})`,
and the asymptotics of `δ_k` — is proved (`tapered_cosines_of_model_expansions`). The result `jet_dichotomy_of_models`
is Theorem `thm:dichotomy` under the remaining fields of `ClassicalFacts` (Feldman–Hájek, H4) and the models.
-/

open Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Microergodic

open GaussianLean

variable {d : ℕ}

/-- A concrete model of the tapered cosines for the pair `(θ, θ')`, in which `‖𝒯 - I‖²_HS = hs`. -/
structure TaperedModel {Θ : Type*} (F : JetFamily Θ d) (θ θ' : Θ) (hs : ℝ≥0∞) where
  /-- the Hilbert space (`L²(U)` in the paper) -/
  H : Type
  [instN : NormedAddCommGroup H]
  [instI : InnerProductSpace ℝ H]
  [instC : CompleteSpace H]
  /-- index set of a Hilbert basis -/
  ι : Type
  /-- a Hilbert basis, used to compute Hilbert–Schmidt norms -/
  b : HilbertBasis ι ℝ H
  /-- the operator `𝒯 - I` -/
  op : H →L[ℝ] H
  hs_eq : hs = hsSqWith b op
  /-- the window `χ̂` -/
  A : Freq d → ℂ
  hA : GaussianLean.RapidDecay A
  hAc : Continuous A
  hA0 : ∃ η, A η ≠ 0
  /-- lattice scale `2π/L` -/
  a : ℝ
  ha : 0 < a
  /-- the normalized tapered cosines `𝐞_k`, `k = a m` -/
  e : (Fin d → ℤ) → H
  he : ∀ m, ‖e m‖ = 1
  hfm : MeasureTheory.AEStronglyMeasurable (F.f θ)
  hfm' : MeasureTheory.AEStronglyMeasurable (F.f θ')
  hfe : ∀ ω, F.f θ (-ω) = F.f θ ω
  hfe' : ∀ ω, F.f θ' (-ω) = F.f θ' ω
  /-- the Gram matrix of the `𝐞_k` is the normalized cosine form -/
  gram : ∀ m m', |⟪e m, e m'⟫| ≤
    ‖GaussianLean.cosForm (F.f θ) A (latticePt d a m) (latticePt d a m')‖ /
      √(GaussianLean.cosDiag (F.f θ) A (latticePt d a m) *
        GaussianLean.cosDiag (F.f θ) A (latticePt d a m'))
  /-- `⟨(𝒯 - I)𝐞_k, 𝐞_k⟩ = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1` -/
  diag : ∀ m, ⟪op (e m), e m⟫ = GaussianLean.cosDiag (F.f θ') A (latticePt d a m) /
      GaussianLean.cosDiag (F.f θ) A (latticePt d a m) - 1
  /-- the expansions of the localized variances (Lemma `lem:smooth` applied to the jet) -/
  expansions : ∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
      (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
      ∃ P m cbar D δ E₁ E₂ K₁ : ℝ, 0 < P ∧ 0 < m ∧ 0 < δ ∧ 0 ≤ F.γ j + δ ∧
        (∀ k, m ≤ F.c θ 0 (dir k)) ∧ (∀ k, F.c θ 0 (dir k) ≤ cbar) ∧
        (∀ k, |F.c θ' j (dir k) - F.c θ j (dir k)| ≤ D) ∧
        (∀ k, K₁ ≤ ‖k‖ → |GaussianLean.locVar (F.f θ) A k - P * F.c θ 0 (dir k) * ‖k‖ ^ (-(2 * F.β))| ≤
          E₂ * ‖k‖ ^ (-(2 * F.β) - δ)) ∧
        (∀ k, K₁ ≤ ‖k‖ → |(GaussianLean.locVar (F.f θ') A k - GaussianLean.locVar (F.f θ) A k) -
          P * (F.c θ' j (dir k) - F.c θ j (dir k)) * ‖k‖ ^ (-(2 * F.β) - F.γ j)| ≤
          E₁ * ‖k‖ ^ (-(2 * F.β) - F.γ j - δ))

attribute [instance] TaperedModel.instN TaperedModel.instI TaperedModel.instC

/-- A tapered-cosine model yields the conclusion of the field `ClassicalFacts.tapered_cosines`. -/
theorem TaperedModel.tapered_cosines {Θ : Type*} {F : JetFamily Θ d} (hA : F.AssumptionA) {θ θ' : Θ}
    {hs : ℝ≥0∞} (T : TaperedModel F θ θ' hs) :
    ∃ a : ℝ, 0 < a ∧ ∃ K₀ : ℝ, ∃ B : ℝ≥0, ∃ t : (Fin d → ℤ) → ℝ,
      (∀ s : Finset (Fin d → ℤ), (∀ m ∈ s, LexPos m ∧ K₀ ≤ ‖latticePt d a m‖) →
        ∑ m ∈ s, ENNReal.ofReal (t m ^ 2) ≤ B * hs) ∧
      (∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
        (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
        ∃ C δ' K₁ : ℝ, 0 < δ' ∧ ∀ m : Fin d → ℤ, LexPos m → K₁ ≤ ‖latticePt d a m‖ →
          |t m - (F.c θ' j (dir (latticePt d a m)) - F.c θ j (dir (latticePt d a m))) /
              F.c θ 0 (dir (latticePt d a m)) * ‖latticePt d a m‖ ^ (-F.γ j)|
            ≤ C * ‖latticePt d a m‖ ^ (-F.γ j - δ')) :=
  tapered_cosines_of_model_expansions F hA θ θ' T.hfm T.hfm' T.hfe T.hfe' T.b T.op T.hs_eq T.hA T.hAc
    T.hA0 T.ha T.e T.he T.gram T.diag T.expansions

/-- **Theorem `thm:dichotomy` with H5 replaced by tapered-cosine models.** The hypotheses are the Feldman–Hájek
fields and H4 of `ClassicalFacts`, and, for every bounded open nonempty `U` and every pair `θ, θ'`, a
`TaperedModel` computing `‖𝒯 - I‖²_HS` on `L²(U)`. -/
theorem jet_dichotomy_of_models {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA)
    (hB : F.AssumptionB1) (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω)
    {P : Θ → MeasureTheory.Measure (Path d)} {ft : Set (Freq d) → Set (Freq d → ℂ)}
    {hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞}
    (fh_dichotomy : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U →
      LawEquiv P θ θ' U ∨ LawSingular P θ θ' U)
    (fh_equiv : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → NormEquiv (F.f θ) (F.f θ') (ft U) →
      hsSq θ θ' U < ⊤ → LawEquiv P θ θ' U)
    (fh_hs : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → LawEquiv P θ θ' U → hsSq θ θ' U < ⊤)
    (hs_le : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U →
      ∃ C : ℝ≥0, hsSq θ θ' U ≤ C * ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2))
    (models : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → U.Nonempty →
      Nonempty (TaperedModel F θ θ' (hsSq θ θ' U)))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : Bornology.IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv P θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty → LawSingular P θ θ' D) := by
  have H : ClassicalFacts F P ft hsSq :=
    { fh_dichotomy := fh_dichotomy
      fh_equiv := fh_equiv
      fh_hs := fh_hs
      hs_le := hs_le
      tapered_cosines := fun θ θ' U hU hb hne =>
        (Classical.choice (models θ θ' U hU hb hne)).tapered_cosines hA }
  exact jet_dichotomy F hA hB heven H θ θ' hD

/-- A concrete model for H4 (`ClassicalFacts.hs_le`) for the pair `(θ, θ')`: a complex inner product space `E`
realizing `𝒲 ⊆ L²(f_θ dω)` through `j` (with `‖x‖² = ∫ f |j x|²` and the reproducing identity `j x = (j x) ⋆ Z`
for a rapidly decreasing `Z`, i.e. `ψ̂ = (2π)^{-d} ψ̂ ⋆ ζ̂`), an orthonormal family `(g_k)` of `E`, and the
operator-theoretic reduction `‖𝒯 - I‖²_HS ≤ ∑_k ∫ r² f |g_k|²`, `r = f_θ'/f_θ - 1`. -/
structure HSModel {Θ : Type*} (F : JetFamily Θ d) (θ θ' : Θ) (hs : ℝ≥0∞) where
  E : Type
  [instN : NormedAddCommGroup E]
  [instI : InnerProductSpace ℂ E]
  j : E →ₗ[ℂ] (Freq d → ℂ)
  Z : Freq d → ℂ
  hZ : GaussianLean.RapidDecay Z
  hZc : Continuous Z
  hm : ∀ x, MeasureTheory.AEStronglyMeasurable (j x)
  hint : ∀ x, MeasureTheory.Integrable (fun ξ => F.f θ ξ * ‖j x ξ‖ ^ 2)
  hnorm : ∀ x, ‖x‖ ^ 2 = ∫ ξ, F.f θ ξ * ‖j x ξ‖ ^ 2
  hrep : ∀ x ω, j x ω = ∫ ξ, j x ξ * Z (ω - ξ)
  g : ℕ → E
  hg : Orthonormal ℂ g
  hgm : ∀ k, AEMeasurable (fun ω =>
    ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2 * F.f θ ω * ‖j (g k) ω‖ ^ 2))
  reduction : hs ≤ ∑' k, ∫⁻ ω,
    ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2 * F.f θ ω * ‖j (g k) ω‖ ^ 2)

attribute [instance] HSModel.instN HSModel.instI

/-- An `HSModel` yields the conclusion of the field `ClassicalFacts.hs_le` (H4). -/
theorem HSModel.hs_le {Θ : Type*} {F : JetFamily Θ d} (hA : F.AssumptionA) {θ θ' : Θ}
    {hs : ℝ≥0∞} (T : HSModel F θ θ' hs) :
    ∃ C : ℝ≥0, hs ≤ C * ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2) := by
  obtain ⟨c, C, hc, hC, hb⟩ := hA.bounds θ
  have hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ F.f θ ω := fun ω => by
    simpa [neg_mul] using (hb ω).1
  have hup : ∀ ω, F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * F.β)) := fun ω => by
    simpa [neg_mul] using (hb ω).2
  have hfpos : ∀ ω, 0 < F.f θ ω := fun ω =>
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hlow ω)
  obtain ⟨CD, hCD, hmod⟩ := GaussianLean.sum_sq_le_of_model hc hlow hup T.hZ T.hZc
  have hpt := hmod T.E T.j T.hm T.hint T.hnorm T.hrep T.g T.hg
  exact GaussianLean.hs_le_of_reduction hfpos (fun k => T.j (T.g k)) T.hgm hCD
    (fun ω s => hpt ω s) T.reduction

/-- **Theorem `thm:dichotomy` with both paper lemmas H4 and H5 replaced by concrete models.** The only remaining
hypotheses are the three Feldman–Hájek fields (cited results) and the models: an `HSModel` (H4) for every bounded
open `U`, and a `TaperedModel` (H5) for every bounded open nonempty `U`. -/
theorem jet_dichotomy_of_models' {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA)
    (hB : F.AssumptionB1) (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω)
    {P : Θ → MeasureTheory.Measure (Path d)} {ft : Set (Freq d) → Set (Freq d → ℂ)}
    {hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞}
    (fh_dichotomy : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U →
      LawEquiv P θ θ' U ∨ LawSingular P θ θ' U)
    (fh_equiv : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → NormEquiv (F.f θ) (F.f θ') (ft U) →
      hsSq θ θ' U < ⊤ → LawEquiv P θ θ' U)
    (fh_hs : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → LawEquiv P θ θ' U → hsSq θ θ' U < ⊤)
    (hsModels : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → Nonempty (HSModel F θ θ' (hsSq θ θ' U)))
    (models : ∀ θ θ' U, IsOpen U → Bornology.IsBounded U → U.Nonempty →
      Nonempty (TaperedModel F θ θ' (hsSq θ θ' U)))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : Bornology.IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv P θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty → LawSingular P θ θ' D) :=
  jet_dichotomy_of_models F hA hB heven fh_dichotomy fh_equiv fh_hs
    (fun θ θ' U hU hb => (Classical.choice (hsModels θ θ' U hU hb)).hs_le hA) models θ θ' hD

end Microergodic
