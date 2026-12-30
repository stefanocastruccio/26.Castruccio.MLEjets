import MLEJets.Part3Limits
import Microergodic.SBFisher

/-!
# `prop:infolimit` in full: Theorem 2 of Castruccio (2026) imported

`P3_prop_infolimit_dichotomy` (`MLEJets/Part3Limits.lean`) took Theorem 2 of Castruccio (2026) as a named input
`hThm2`. That theorem is proved in the companion library as `Microergodic.thm_fisher_paper`, for the operator
`𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}` of a jet family, and its information `fisherInfoJet` is the same object as the
`fisherInfo` of `prop:infolimit` (`Microergodic.fisherInfoJet_eq_fisherInfo`: both are `½‖𝒜‖²_HS` on the Gaussian
space of the field on `D`, with spectral measure `μ = f_θ dω` and symbol `s = ∂_Δ f_θ / f_θ`).

* `P3_prop_infolimit_paper`: for a jet family under Assumption `ass:A` and the paper's Assumption `ass:B` of
  Castruccio (2026), a direction `Δ` given by `g = ∂_Δ f_θ` (measurable, even, `|g| ≤ K f_θ`, with its expansion and
  `C²` coefficients `dc_j = ∂_Δ c_j(θ,·)`), `D` bounded, open and nonempty, and finite designs `T_n ⊆ D` such that
  every `t ∈ D` is a limit of points of `T_n`: the informations `I_{T_n}` converge to `𝓘_∞(θ)[Δ]`; they tend to `∞`
  exactly when `Δ` moves the `d`-jet (some `dc_j ≠ 0` on the sphere, `j ≤ J`), and otherwise to the finite limit
  `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ²`.
-/

namespace MLEJets

open MeasureTheory Filter Topology GaussianLean Microergodic
open scoped ENNReal NNReal

variable {d : ℕ} {Θ : Type*}

open Classical in
/-- **`prop:infolimit`, complete** (no named input): convergence of the informations of finite designs to
`𝓘_∞(θ)[Δ]`, which is `∞` exactly along the directions that move the jet. -/
theorem P3_prop_infolimit_paper {F : JetFamily Θ d} (hA : F.AssumptionA) (hB : F.AssumptionB_paper) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : CoeffFamilyC2 F.J dc)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) (hne : D.Nonempty)
    (T : ℕ → Finset (Freq d)) (hTD : ∀ n, (T n : Set (Freq d)) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → Freq d, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t)) :
    let hreg := JetFamily.fisherRegular_of hA hfm hgm hg
    letI := hreg.isFiniteMeasure
    Tendsto (fun n => designInfo (spectralMeasure volume (F.f θ)) hreg.aesm hreg.bound D (T n)) atTop
        (𝓝 (fisherInfoJet F θ g D)) ∧
      ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) →
        Tendsto (fun n => designInfo (spectralMeasure volume (F.f θ)) hreg.aesm hreg.bound D (T n)) atTop
          (𝓝 ⊤)) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        (∃ CD : ℝ≥0, fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) ∧ fisherInfoJet F θ g D < ⊤) := by
  intro hreg
  letI := hreg.isFiniteMeasure
  have hfi : fisherInfoJet F θ g D = fisherInfo (spectralMeasure volume (F.f θ)) hreg.aesm hreg.bound D :=
    fisherInfoJet_eq_fisherInfo F hreg D
  have hlim := P3_prop_infolimit (spectralMeasure volume (F.f θ)) hreg.aesm hreg.bound D T hTD hT
  rw [← hfi] at hlim
  have h2 := thm_fisher_paper hA hB hfe hfm hgm hge hg hexp hdc hD hDo
  refine ⟨hlim, fun hm => (h2.1 hm hne) ▸ hlim, fun hm => ?_⟩
  obtain ⟨CD, hle, hlt⟩ := h2.2 hm
  exact ⟨⟨CD, hle, hlt⟩, lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top hlt)⟩

end MLEJets
