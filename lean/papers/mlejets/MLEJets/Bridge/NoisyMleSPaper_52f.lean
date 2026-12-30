import MLEJets.Bridge.NoisyMleS_52f
import MLEJets.Bridge.NoisyRemlSPaper_52b

/-!
# `thm:part2`(b), maximum likelihood with `σ_ε²` over an arbitrary set `S` (paper form)

The paper (supp/part2.tex l.168, l.538) maximises over `Θ × H₁ × S`, `S` a compact subset of `(0,∞)` with `σ₀²` in
its interior. The 51m paper-level ML statements (`part2_b_infoeps_paper_51m`) used `noisyLocSet Θ`
(`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`). Here the parameter set is `noisyLocSetS Θ S` (52b, the local image of `Θ × S`),
for every `S ⊆ [a,b]`, `a > 0`, with `S ∈ 𝓝σ₀²` (`_S_` names) and for the paper's compact `S` (`_Sc_` names).

Each statement concludes the expansion `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ + o_P(1)`, attainment of the bound (`AttainsAt`),
and the limit law `N(0,Γ⁻¹)` along every subsequence with `Γ_{φk} → Γ` for a measurable `ϑ̂^ε` (`law_of_attainsAt_52f`).

* data from the truth `P_{ϑ₀,η₀}`: nuisance fixed at `η₀` (`noisy_mle_fixed_S_paper_52f`), or ranging over any
  `H₁ ⊆ H` (`noisy_mle_sub_S_paper_52f`; `H₁ = {η*}`: `noisy_mle_star_Sc_paper_52f`; `H₁ = H`:
  `noisy_mle_joint_Sc_paper_52f`), `ass:identeps` at `η₀` only;
* data from `P_{ϑ₀,η}`, any `η ∈ H'` ("whatever the value of the nuisance"): `noisy_mle_fixed_eta_S_paper_52f`,
  `noisy_mle_sub_eta_S_paper_52f` (truth `η ∈ H`, nuisance over `H₁ ⊆ H`), with `ass:infoeps` (`JetInfoLower`) at
  the truth `η₀` (for the norming) and at that `η`, `ass:identeps` at that `η` only.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- The laws `P_{ϑ₀,η}` of covariance data are probability measures (Gaussian). -/
instance CovData.pb_isProbabilityMeasure_52f {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (η : N) (n : ℕ) :
    IsProbabilityMeasure (Pb C.toExper η n) :=
  (CovData.isCovExper_toExper C).isProbabilityMeasure_all n 0 η

/-- **The limit law from attainment** (zero mean, at the reference point): if `T` attains the bound at `η₀`
(`AttainsAt`), `Γₙ(η₀)` satisfies `EigBdd` and `T` is measurable, then `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η₀}` along
every subsequence with `Γ_{φk}(η₀) → Γ` (`Γ ≻ 0` derived). -/
theorem law_of_attainsAt_base_52f {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hatt : AttainsAt C.toExper T C.toExper.η₀)
    (hEig : EigBdd fun n => C.toExper.Γ n C.toExper.η₀) (hTm : ∀ n, Measurable (T n)) :
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => C.toExper.Γ (φ k) C.toExper.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id
        (fun k => Pb C.toExper C.toExper.η₀ (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro φ Γ hφ hΓ
  have hΓpd : Γ.PosDef := by
    refine posDef_of_tendsto_coercive (A := fun k => C.toExper.Γ (φ k) C.toExper.η₀)
      (Eventually.of_forall fun k => ?_) hΓ ?_
    · rw [show C.toExper.Γ (φ k) C.toExper.η₀ = _ from
        (CovData.isCovExper_toExper _).isGaussianExper.Γ_eq (φ k)]
      exact AsymptoticStats.gInfo_transpose _ (φ k)
    · obtain ⟨c, C', hc, hev⟩ := hEig
      exact ⟨c, hc, hφ.tendsto_atTop.eventually (hev.mono fun n hn x => (hn x).1)⟩
  have hb := hatt (fun n u => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u _)
    (fun n => (hTm n).aemeasurable) φ Γ hφ hΓ hΓpd 0
  simpa [Pb] using hb

/-- **The limit law from attainment** (zero mean), at any nuisance value `η`: if `T` attains the bound at `η`,
`Γₙ(η)` satisfies `EigBdd` and `T` is measurable, then `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` along every subsequence with
`Γ_{φk}(η) → Γ`. (`law_of_attainsAt_base_52f` for the bridge with reference point `η`.) -/
theorem law_of_attainsAt_52f {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) {η : N}
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hatt : AttainsAt C.toExper T η)
    (hEig : EigBdd fun n => C.toExper.Γ n η) (hTm : ∀ n, Measurable (T n)) :
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => C.toExper.Γ (φ k) η) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id
        (fun k => Pb C.toExper η (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) :=
  law_of_attainsAt_base_52f ({ C with η₀ := η } : CovData m q N) hatt hEig hTm

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The laws of the noisy data are probability measures (Gaussian). -/
instance noisyCov_pb_isProbabilityMeasure_52f (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (η : P2Vec r)
    (n : ℕ) : IsProbabilityMeasure (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η n) :=
  CovData.pb_isProbabilityMeasure_52f _ η n

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at the truth, `σ_ε² ∈ S`**: `ass:infoeps` at the
truth (`JetInfoLower`), the natural norming, locations in a bounded `D`, `Kₙ → ∞`, `Θ ∈ 𝓝ϑ₀` at positive distance
from `Uᶜ`, `Sσ ⊆ [a,b]` (`a > 0`) with `Sσ ∈ 𝓝σ₀²`, and `ass:identeps` at `η₀` on the local image of `Θ × Sσ`.
Every maximiser selection of the likelihood over `Θ × {η₀} × Sσ` satisfies the expansion, attains the bound, and has
the limit law `N(0,Γ⁻¹)` (measurable `ϑ̂^ε`). -/
theorem noisy_mle_fixed_S_paper_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) P.η0 ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hexp := P.noisy_mle_fixed_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hU hd hD hxD hK1
    hΔ0 hnJ hnE (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull hkl hEig hS
  have hatt := P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD hK1
    hΔ0 hnJ hnE P.η0_mem hexp
  exact ⟨hexp, hatt, fun hSm => law_of_attainsAt_52f _ hatt hEig hSm⟩

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance ranging over any `H₁ ⊆ H`, `σ_ε² ∈ S`**, data from the
truth: the hypotheses of `noisy_mle_fixed_S_paper_52f`, plus `ass:score`(a) (`JointC2`) and `H ⊆ H'` compact convex
with `η₀ ∈ H`, `H₁ ⊆ H` nonempty. `ass:identeps` is asked at `η₀` only. -/
theorem noisy_mle_sub_S_paper_52f {H H₁ : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) P.η0 ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  obtain ⟨η₁, hη₁⟩ := hne
  have hexp := P.noisy_mle_sub_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH hH₁
    hη₁ hU hd hD hxD hK1 hΔ0 hnJ hnE (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull hkl hEig hS
  have hatt := P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD hK1
    hΔ0 hnJ hnE P.η0_mem hexp
  exact ⟨hexp, hatt, fun hSm => law_of_attainsAt_52f _ hatt hEig hSm⟩

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed, "whatever the value of the nuisance", `σ_ε² ∈ S`**:
data from `P_{ϑ₀,η}`, any `η ∈ H'`, natural norming of the truth `(ϑ₀,η₀)`; `ass:infoeps` (`JetInfoLower`) at the truth
and at `η`, and `ass:identeps` at `η` on the local image of `Θ × Sσ`. Every maximiser selection over `Θ × {η} × Sσ`
satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`, attains the bound at `η`, and has the limit
law `N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (measurable `ϑ̂^ε`). -/
theorem noisy_mle_fixed_eta_S_paper_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hjetη : (P.rebase hη).JetInfoLower K x σ0sq)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {η} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hC := P.covData_rebase_eq K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have hS' : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {η} S :=
    (CovData.maxSel_of_eq hC η _ _ S).2 hS
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD hη hjetη
  have hEig' : EigBdd fun n => ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq
      hσ).covData.info n (P.rebase hη).η0 := by
    simpa only [P.covData_rebase_info K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη, rebase_η0] using hEig
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hexp := (P.rebase hη).noisy_mle_fixed_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hU hd hD
    hxD hK1 hΔ0 hnJ hnE (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull hkl hEig' hS'
  have h1 := (CovData.convP_withη hC (fun n ω => (S n ω).1) η).1 hexp
  have hatt := P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD hK1
    hΔ0 hnJ hnE hη h1
  exact ⟨h1, hatt, fun hSm => law_of_attainsAt_52f _ hatt hEig hSm⟩

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance over any `H₁ ⊆ H`, "whatever the value of the nuisance",
`σ_ε² ∈ S`**: data from `P_{ϑ₀,η}` with `η ∈ H`, `H ⊆ H'` compact convex, `H₁ ⊆ H` nonempty (`H₁ = H`: the joint
maximiser; `H₁ = {η'}`: the nuisance fixed at any `η' ∈ H`), `ass:score`(a) (`JointC2`), `ass:infoeps` at the truth
and at `η`, `ass:identeps` at `η` only. Conclusions as in `noisy_mle_fixed_eta_S_paper_52f`. -/
theorem noisy_mle_sub_eta_S_paper_52f {H H₁ : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hηH : η ∈ H)
    (hjetη : (P.rebase (hH hηH)).JetInfoLower K x σ0sq)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hη := hH hηH
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hC := P.covData_rebase_eq K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have hS' : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S :=
    (CovData.maxSel_of_eq hC η _ _ S).2 hS
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD hη hjetη
  have hEig' : EigBdd fun n => ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq
      hσ).covData.info n (P.rebase hη).η0 := by
    simpa only [P.covData_rebase_info K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη, rebase_η0] using hEig
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  obtain ⟨η₁, hη₁⟩ := hne
  have hexp := (P.rebase hη).noisy_mle_sub_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ
    (P.jointC2_rebase hη hJ) hHc hHv hηH hH hH₁ hη₁ hU hd hD hxD hK1 hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull hkl hEig' hS'
  have h1 := (CovData.convP_withη hC (fun n ω => (S n ω).1) η).1 hexp
  have hatt := P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD hK1
    hΔ0 hnJ hnE hη h1
  exact ⟨h1, hatt, fun hSm => law_of_attainsAt_52f _ hatt hEig hSm⟩

include hσ in
/-- **`thm:part2`(b), maximum likelihood, nuisance fixed at the truth, the paper's parameter set `Θ × S`** with `S` a compact
subset of `(0,∞)` with `σ₀²` in its interior (supp/part2.tex l.168, l.538): `noisy_mle_fixed_S_paper_52f` with
`exists_Icc_of_isCompact`. -/
theorem noisy_mle_fixed_Sc_paper_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) P.η0 ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_fixed_S_paper_52f K x σ0sq hσ hU hd hγd hK hjet hD hxD hΘ hΘU (exists_Icc_of_isCompact hSc hSpos) hS0 hkl hS

include hσ in
/-- **`thm:part2`(b), maximum likelihood, nuisance over any `H₁ ⊆ H`, data from the truth, the paper's parameter set `Θ × S`** with `S` a compact
subset of `(0,∞)` with `σ₀²` in its interior (supp/part2.tex l.168, l.538): `noisy_mle_sub_S_paper_52f` with
`exists_Icc_of_isCompact`. -/
theorem noisy_mle_sub_Sc_paper_52f {H H₁ : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) P.η0 ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_sub_S_paper_52f K x σ0sq hσ hJ hHc hHv hη₀ hH hH₁ hne hU hd hγd hK hjet hD hxD hΘ hΘU (exists_Icc_of_isCompact hSc hSpos) hS0 hkl hS

include hσ in
/-- **`thm:part2`(b), joint maximum likelihood over `Θ × H × S`** (`S` compact in `(0,∞)`, `σ₀²` interior),
data from the truth, `ass:identeps` at `η₀` only: `noisy_mle_sub_Sc_paper_52f` with `H₁ = H`. -/
theorem noisy_mle_joint_Sc_paper_52f {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) P.η0 ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_sub_Sc_paper_52f K x σ0sq hσ hJ hHc hHv hη₀ hH subset_rfl ⟨P.η0, hη₀⟩ hU hd hγd hK hjet hD hxD hΘ hΘU hSc hSpos hS0 hkl hS

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at any `η* ∈ H`, over `Θ × {η*} × S`** (`S` compact
in `(0,∞)`, `σ₀²` interior), data from the truth, `ass:identeps` at `η₀` only: `noisy_mle_sub_Sc_paper_52f` with
`H₁ = {η*}`. -/
theorem noisy_mle_star_Sc_paper_52f {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {ηs} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) P.η0 ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_sub_Sc_paper_52f K x σ0sq hσ hJ hHc hHv hη₀ hH (singleton_subset_iff.2 hηs) (singleton_nonempty _) hU hd hγd hK hjet hD hxD hΘ hΘU hSc hSpos hS0 hkl hS

include hσ in
/-- **`thm:part2`(b), maximum likelihood, nuisance fixed at `η`, data from `P_{ϑ₀,η}` ("whatever the value of the nuisance"), the paper's parameter set `Θ × S`** with `S` a compact
subset of `(0,∞)` with `σ₀²` in its interior (supp/part2.tex l.168, l.538): `noisy_mle_fixed_eta_S_paper_52f` with
`exists_Icc_of_isCompact`. -/
theorem noisy_mle_fixed_eta_Sc_paper_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hjetη : (P.rebase hη).JetInfoLower K x σ0sq)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {η} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_fixed_eta_S_paper_52f K x σ0sq hσ hU hd hγd hK hjet hD hxD hη hjetη hΘ hΘU (exists_Icc_of_isCompact hSc hSpos) hS0 hkl hS

include hσ in
/-- **`thm:part2`(b), maximum likelihood, nuisance over any `H₁ ⊆ H`, data from `P_{ϑ₀,η}`, `η ∈ H` ("whatever the value of the nuisance"), the paper's parameter set `Θ × S`** with `S` a compact
subset of `(0,∞)` with `σ₀²` in its interior (supp/part2.tex l.168, l.538): `noisy_mle_sub_eta_S_paper_52f` with
`exists_Icc_of_isCompact`. -/
theorem noisy_mle_sub_eta_Sc_paper_52f {H H₁ : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hηH : η ∈ H)
    (hjetη : (P.rebase (hH hηH)).JetInfoLower K x σ0sq)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_sub_eta_S_paper_52f K x σ0sq hσ hJ hHc hHv hH hH₁ hne hU hd hγd hK hjet hD hxD hηH hjetη hΘ hΘU (exists_Icc_of_isCompact hSc hSpos) hS0 hkl hS

include hσ in
/-- **`thm:part2`(b), joint maximum likelihood over `Θ × H × S`, "whatever the value of the nuisance"** (`S`
compact in `(0,∞)`, `σ₀²` interior; data from `P_{ϑ₀,η}`, `η ∈ H`): `noisy_mle_sub_eta_Sc_paper_52f` with `H₁ = H`. -/
theorem noisy_mle_joint_eta_Sc_paper_52f {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hH : H ⊆ P.H')
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hηH : η ∈ H)
    (hjetη : (P.rebase (hH hηH)).JetInfoLower K x σ0sq)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
      (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P.noisy_mle_sub_eta_Sc_paper_52f K x σ0sq hσ hJ hHc hHv hH subset_rfl ⟨η, hηH⟩ hU hd hγd hK hjet hD hxD hηH hjetη hΘ hΘU hSc hSpos hS0 hkl hS

end P1ScoreFamily

end

end MLEJets.Bridge
