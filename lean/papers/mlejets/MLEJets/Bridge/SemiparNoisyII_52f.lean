import MLEJets.Bridge.NoisyStabEta_52f
import MLEJets.Bridge.InfoEpsJet_51m
import MLEJets.Bridge.Part2PaperFK2_51m

/-!
# `thm:semipar`, branch (ii) (measurement error, `thm:part2`(b)) from the paper's hypotheses

`semipar_noisy_ii_52f` (SemiparNoisy_52f) took `ass:infoeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` at the truth as a
hypothesis. The paper derives it from `ass:infoeps` of the working family at its truth through `thm:lk-main`(c1)
(`supp/semipar.tex`, "Assumption ass:infoeps at the truth, with measurement error"); this is
`augN_jetInfoLower_of_c1_52f` (NoisyStabEta_52f). Here:

* **`semipar_noisy_ii_paper_52f`**: branch (ii) of `thm:semipar` with `ass:infoeps` of the WORKING family at its truth
  in the paper's form (`InfoEpsJet`), and `ass:identeps` for the `h*`-model; conclusions (a) LAN at the truth,
  `Γₙ(η*,0) − Γₙ → 0` (the working family at `η*` has, to first order, the same information), the score difference
  `Zₙ(η*,0) − Zₙ → 0` under `P⋆` (in the skeleton model of the noisy data), contiguity; (b) the minimax bound at the
  truth; (c) the working ML (nuisance fixed at `η*` or maximised over `H`) over `Θ × H₁ × S`, `S` compact:
  expansion, attainment, limit law.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`, branch (ii), from the paper's hypotheses**: the working family satisfies the hypotheses of
`thm:part2`(b) used here (`U ∈ 𝓝ϑ₀`, `2γ_j ≤ d`, locations in a bounded `D`, `Kₙ → ∞`, `ass:infoeps` at its truth
in the paper's form, `ass:score`(a) `JointC2`), `H` compact convex with `η₀, η* ∈ H ⊆ H'`, `Θ`, `S` compact in
`(0,∞)` with `σ₀²` interior, and `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` (`hkl`). With `PA = P.augN A hs`,
`X` its noisy experiment (natural norming of the `h*`-model):
(a) LAN at the truth; `Γₙ(ι(η*,0)) − Γₙ(truth) → 0`; `Zₙ(ι(η*,0)) − Zₙ(truth) → 0` under `P⋆`; contiguity;
(b) `LamMinimaxAt` at the truth;
(c) the working ML over `Θ × H₁ × S`, `H₁ = {ι(η*,0)}` or `ι(H × {0})`: expansion, attainment, limit law. -/
theorem semipar_noisy_ii_paper_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
        ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.klM n u (P.augN A hs).η0) :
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
  intro X M
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK
    (P.jetInfoLower_of_infoEpsJet hK hγd hjet)
  have hmain := P.semipar_noisy_ii_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc hSpos
    hS0 hjetA hkl
  obtain ⟨⟨hlan, hmc⟩, hlam, hml⟩ := hmain
  -- (c1), (c2) at `ι(η*,0)` for the augmented family
  obtain ⟨hΔ0, hnJ, hnE⟩ := (P.augN A hs).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((P.augN A hs).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hsl : A.ι (ηs, 0) ∈ (P.augN A hs).H' := (P.semiparHA_props A hs hHc hHv hη₀ hH).2.2.2
    ⟨(ηs, 0), ⟨hηs, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  have hst := (P.augN A hs).noisy_stab_eta_52f K x _ ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ
    (P2Atoms.triv (q + 1) r' K) hU hd hD hxD hK1 hΔ0 hnJ hnE hsl
  refine ⟨⟨hlan, fun a b => ?_, hst.2.1, hmc⟩, hlam, hml⟩
  have hc := (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).isCovModel (P2Atoms.triv (q + 1) r' K))
  have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hst.1 a) b
  simp only [Matrix.sub_apply, Matrix.zero_apply, hc.Γn_eq_info] at h
  exact h

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar` (a)–(c) with measurement error, from `ass:infoeps` of the `h*`-model at the truth** (`hjetA`):
the conclusions of `semipar_noisy_ii_paper_52f`. Branch (ii) supplies `hjetA` by `augN_jetInfoLower_of_c1_52f`, branch
(iii) by `augN_jetInfoLower_52f`. -/
theorem semipar_noisy_full_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjetA : (P.augN A hs).JetInfoLower K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
        ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.klM n u (P.augN A hs).η0) :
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
  intro X M
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hmain := P.semipar_noisy_ii_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc hSpos
    hS0 hjetA hkl
  obtain ⟨⟨hlan, hmc⟩, hlam, hml⟩ := hmain
  -- (c1), (c2) at `ι(η*,0)` for the augmented family
  obtain ⟨hΔ0, hnJ, hnE⟩ := (P.augN A hs).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((P.augN A hs).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hsl : A.ι (ηs, 0) ∈ (P.augN A hs).H' := (P.semiparHA_props A hs hHc hHv hη₀ hH).2.2.2
    ⟨(ηs, 0), ⟨hηs, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  have hst := (P.augN A hs).noisy_stab_eta_52f K x _ ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ
    (P2Atoms.triv (q + 1) r' K) hU hd hD hxD hK1 hΔ0 hnJ hnE hsl
  refine ⟨⟨hlan, fun a b => ?_, hst.2.1, hmc⟩, hlam, hml⟩
  have hc := (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).isCovModel (P2Atoms.triv (q + 1) r' K))
  have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hst.1 a) b
  simp only [Matrix.sub_apply, Matrix.zero_apply, hc.Γn_eq_info] at h
  exact h

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`, branch (iii), from the paper's hypotheses** (designs without large gaps, the first part of
`thm:part2`(a)(iii): `ass:nlnondeg` with `log f` slowly varying at the truth, `QuasiUnifK2`; plus `ass:identeps` for
the `h*`-model): the conclusions of `semipar_noisy_ii_paper_52f`, `ass:infoeps` of the `h*`-model derived
(`augN_jetInfoLower_52f`). -/
theorem semipar_noisy_iii_paper_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
        ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.klM n u (P.augN A hs).η0) :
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
              (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) :=
  P.semipar_noisy_full_52f K x σ0sq hσ A hs hU hd hγd hK hD hQ.1
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc hSpos hS0 hkl

end P1ScoreFamily

end

end MLEJets.Bridge
