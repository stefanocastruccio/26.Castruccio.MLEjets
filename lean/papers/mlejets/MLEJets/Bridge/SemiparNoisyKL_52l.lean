import MLEJets.Bridge.SemiparNoisyII_52f
import MLEJets.Bridge.NoisyBvmProper_52h
import MLEJets.Bridge.NoisyLinCoord_52g

/-!
# `thm:semipar`, branches (ii), (iii): `ass:identeps` for the `h*`-model in the paper's form

The 52f statements `semipar_noisy_ii_paper_52f`, `semipar_noisy_iii_paper_52f` took `ass:identeps` for the model
`ϑ ↦ f_{ϑ,η₀}(1+h*)` as a bound on `covData.klM` (that is `KL(P⋆ ‖ P_u)`) on the log-coordinate set `noisyLocSetS`.
The paper's `ass:identeps` bounds `KL(P_ϑ ‖ P⋆)` from below by `c|v|² − C` in the paper's local parameter
`v = Δₙ⁻¹(ϑ^ε − ϑ^ε₀)` (`σ_ε²` linear), i.e. on `noisyLinSet`, the same direction and coordinates as the round-52h
`thm:bvm` clauses. Here:

* `hkl_locS_of_klFwd_lin_52l` (generic): the paper's form implies the 52f form (`klM_lower_of_klFwd_lin` — spectral
  comparability of the two KL directions — then `lower_lin_to_log` — change of the noise coordinate);
* **`semipar_noisy_ii_klfwd_52l`**, **`semipar_noisy_iii_klfwd_52l`**: the (a), (b), (c)-ML conclusions of
  `semipar_noisy_{ii,iii}_paper_52f` with `ass:identeps` for the `h*`-model in the paper's form.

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

include hσ in
/-- **`ass:identeps` in the paper's form implies the form used by the noisy ML theorems**: a lower bound
`c‖v‖² − C₀ ≤ KL(P_{noisyLinG v} ‖ P₀)` on `noisyLinSet` (paper's direction and local coordinates) gives
`c'‖u‖² − C₀' ≤ klM(u)` (`= KL(P₀ ‖ P_u)`) on `noisyLocSetS`. Any norming `Δ → 0`. -/
theorem hkl_locS_of_klFwd_lin_52l (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet Δ σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n (noisyLinG Δ σ0sq n v) P.η0))
        (multivariateGaussian 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n 0 P.η0))).toReal) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS Δ σ0sq Θ Sσ n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0 := by
  obtain ⟨α, β, hα, hSab⟩ := exists_Icc_of_isCompact hSc hSpos
  have hklM := P.klM_lower_of_klFwd_lin K x Δ hΔ σ0sq hσ hΔ0 hΘU hSpos ⟨α, β, hα, hSab⟩ hkl
  exact P.lower_lin_to_log Δ hσ hα hSab (fun n => hΔ n _)
    (fun n u => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0) hklM

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`, branch (ii), (a), (b), (c)-ML, with `ass:identeps` for the `h*`-model in the paper's form**
(`KL(P_ϑ ‖ P⋆)` in the paper's local parameter): the conclusions of `semipar_noisy_ii_paper_52f`. -/
theorem semipar_noisy_ii_klfwd_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    let M := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).toModel (P2Atoms.triv (q + 1) r' K)
    -- (a)
    (LANAt X (P.augN A hs).η0 ∧
      (∀ a b, Tendsto (fun n => X.Γ n (A.ι (ηs, 0)) a b - X.Γ n (P.augN A hs).η0 a b) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n (A.ι (ηs, 0)) ω - M.Z n M.η0 ω) atTop 0 ∧
      MutContig (Pb X (P.augN A hs).η0) (Pb X (A.ι (ηs, 0)))) ∧
    -- (b)
    LamMinimaxAt X (P.augN A hs).η0 ∧
    -- (c)
    (∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
          ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (P.augN A hs).η0) ((P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S →
      ConvP (Pb X (P.augN A hs).η0)
          (fun n ω => ‖(S n ω).1 - (X.Γ n (P.augN A hs).η0)⁻¹ *ᵥ X.Z n (P.augN A hs).η0 ω‖) ∧
        AttainsAt X (fun n ω => (S n ω).1) (P.augN A hs).η0 ∧
        ((∀ n, Measurable fun ω => (S n ω).1) →
          ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
            Tendsto (fun k => X.Γ (φ k) (P.augN A hs).η0) atTop (𝓝 Γ) →
            TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
              (fun k => Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
                ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper (P.augN A hs).η0 (φ k))
              (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK
    (P.jetInfoLower_of_infoEpsJet hK hγd hjet)
  obtain ⟨hΔ0, -, -⟩ := (PA).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((PA).hinfo_of_jetInfoLower K x σ0sq hjetA)
  exact P.semipar_noisy_ii_paper_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc
    hSpos hS0 ((PA).hkl_locS_of_klFwd_lin_52l K x σ0sq hσ (ΔA) ((PA).natΔ_pos K x σ0sq) hΔ0 hΘU hSc hSpos hkl)

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`, branch (iii), (a), (b), (c)-ML, with `ass:identeps` for the `h*`-model in the paper's form**:
the conclusions of `semipar_noisy_iii_paper_52f`. -/
theorem semipar_noisy_iii_klfwd_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    let M := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).toModel (P2Atoms.triv (q + 1) r' K)
    -- (a)
    (LANAt X (P.augN A hs).η0 ∧
      (∀ a b, Tendsto (fun n => X.Γ n (A.ι (ηs, 0)) a b - X.Γ n (P.augN A hs).η0 a b) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n (A.ι (ηs, 0)) ω - M.Z n M.η0 ω) atTop 0 ∧
      MutContig (Pb X (P.augN A hs).η0) (Pb X (A.ι (ηs, 0)))) ∧
    -- (b)
    LamMinimaxAt X (P.augN A hs).η0 ∧
    -- (c)
    (∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
          ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (P.augN A hs).η0) ((P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S →
      ConvP (Pb X (P.augN A hs).η0)
          (fun n ω => ‖(S n ω).1 - (X.Γ n (P.augN A hs).η0)⁻¹ *ᵥ X.Z n (P.augN A hs).η0 ω‖) ∧
        AttainsAt X (fun n ω => (S n ω).1) (P.augN A hs).η0 ∧
        ((∀ n, Measurable fun ω => (S n ω).1) →
          ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
            Tendsto (fun k => X.Γ (φ k) (P.augN A hs).η0) atTop (𝓝 Γ) →
            TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
              (fun k => Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
                ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper (P.augN A hs).η0 (φ k))
              (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  obtain ⟨hΔ0, -, -⟩ := (PA).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hQ.1 hK hγd
    ((PA).hinfo_of_jetInfoLower K x σ0sq hjetA)
  exact P.semipar_noisy_iii_paper_52f K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc
    hSpos hS0 ((PA).hkl_locS_of_klFwd_lin_52l K x σ0sq hσ (ΔA) ((PA).natΔ_pos K x σ0sq) hΔ0 hΘU hSc hSpos hkl)

end P1ScoreFamily

end

end MLEJets.Bridge
