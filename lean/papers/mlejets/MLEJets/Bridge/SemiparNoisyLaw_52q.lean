import MLEJets.Bridge.SemiparNoisyKL_52l
import MLEJets.Bridge.SemiparNoisyNorming_52f

/-!
# `thm:semipar`(c), measurement error: the limit law on the working scale, `ass:identeps` in the paper's form

`semipar_noisy_law_working_52f` gives, for the working ML of branches (ii), (iii), `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` under
`P⋆` along every subsequence on which the working family's `Γₙ → Γ` (the paper's "For example" in (c)), but takes
`ass:identeps` for the `h*`-model as a `klM` bound (`KL(P⋆ ‖ P_u)`, log-coordinate set). Here the same conclusion with
`ass:identeps` in the paper's direction `KL(P_ϑ ‖ P⋆)` and the paper's local parameter (`σ_ε²` linear), converted by
`hkl_locS_of_klFwd_lin_52l`, for branch (ii) (`InfoEpsJet` of the working family) and branch (iii)
(`ass:nlnondeg` at the truth, designs without large gaps).

* **`semipar_noisy_law_working_ii_52q`**, **`semipar_noisy_law_working_iii_52q`**.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

set_option maxHeartbeats 800000 in
include hσ in
/-- Generic: the conclusion of `semipar_noisy_law_working_52f` with `ass:identeps` for the `h*`-model in the paper's
form, from `ass:infoeps` of both models at the truth. -/
theorem semipar_noisy_law_working_klfwd_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.JetInfoLower K x σ0sq)
    (hjetA : (PA).JetInfoLower K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let XP := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      (∀ n, Measurable fun ω => (S n ω).1) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
        Tendsto (fun k => XP.Γ (φ k) P.η0) atTop (𝓝 Γ) →
        TendstoInDistribution (fun k ω => WithLp.toLp 2 (fun a => (ΔA) (φ k) a /
            P.natΔ K x σ0sq (φ k) a * (S (φ k) ω).1 a)) atTop id
          (fun k => Pb X (PA).η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := (PA).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((PA).hinfo_of_jetInfoLower K x σ0sq hjetA)
  exact P.semipar_noisy_law_working_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hjetA hJ hHc hHv hη₀ hH hηs hΘ
    hΘU hSc hSpos hS0 ((PA).hkl_locS_of_klFwd_lin_52l K x σ0sq hσ (ΔA) ((PA).natΔ_pos K x σ0sq) hΔ0 hΘU hSc hSpos
      hkl)

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii): limit law of the working ML on the working scale**, `ass:identeps` for the
`h*`-model in the paper's form; `ass:infoeps` of the working family in the paper's form (`InfoEpsJet`). -/
theorem semipar_noisy_law_working_ii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let XP := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      (∀ n, Measurable fun ω => (S n ω).1) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
        Tendsto (fun k => XP.Γ (φ k) P.η0) atTop (𝓝 Γ) →
        TendstoInDistribution (fun k ω => WithLp.toLp 2 (fun a => (ΔA) (φ k) a /
            P.natΔ K x σ0sq (φ k) a * (S (φ k) ω).1 a)) atTop id
          (fun k => Pb X (PA).η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  exact P.semipar_noisy_law_working_klfwd_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet'
    (P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet') hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc
    hSpos hS0 hkl

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii): limit law of the working ML on the working scale** (designs without large gaps,
`ass:nlnondeg` at the truth), `ass:identeps` for the `h*`-model in the paper's form. -/
theorem semipar_noisy_law_working_iii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let XP := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      (∀ n, Measurable fun ω => (S n ω).1) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
        Tendsto (fun k => XP.Γ (φ k) P.η0) atTop (𝓝 Γ) →
        TendstoInDistribution (fun k ω => WithLp.toLp 2 (fun a => (ΔA) (φ k) a /
            P.natΔ K x σ0sq (φ k) a * (S (φ k) ω).1 a)) atTop id
          (fun k => Pb X (PA).η0 (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  exact P.semipar_noisy_law_working_klfwd_52q K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet'
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc hSpos hS0 hkl

end P1ScoreFamily

end

end MLEJets.Bridge
