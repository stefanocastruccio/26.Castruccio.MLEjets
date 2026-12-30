import MLEJets.Bridge.SemiparNoisyAug_52f
import MLEJets.Bridge.NlRepeatDesign_51m
import MLEJets.Bridge.Part2PaperFK2_51m

/-!
# `thm:semipar`, measurement-error branches (ii) and (iii)

`supp/semipar.tex` l.19–31: the working family `P` (nuisance `η ∈ H`), data with spectral density
`f⋆ = f_{ϑ₀,η₀}(1+h*)` (`hs : HStar d γ'`), plus measurement error. Route (proof of `thm:semipar`): the augmented family
`PA = P.augN A hs` (`lem:semiaug`, `SemiparNoisyAug_52f`), nuisance `e = ι(η,t)`, truth `ι(η₀,1)`, nuisance set
`H_A = ι(H × [0,1])` (compact, convex, contains the truth and the slice `ι(H × {0})`); the working maximum likelihood
estimator with the nuisance fixed at `η*` or maximised over `H` is the maximiser of the augmented likelihood over
`Θ × H₁ × S` with `H₁ = {ι(η*,0)}` or `ι(H × {0})` (`augN_noisyCov_Sig_slice`), which does not contain the truth; the
52f theorem `noisy_mle_sub_Sc_paper_52f` (any `H₁ ⊆ H_A`, `ass:identeps` at the truth only) applies.

* `noisy_mutContig_52f`: `thm:lk-main`(c3) for the noisy data at every `η` of a convex bounded `H ⊆ H'` with
  `η₀ ∈ H` (any norming).
* **`semipar_noisy_ii_52f`** (branch (ii), `thm:part2`(b) hypotheses): (a) contiguity of `P⋆` and the working laws at
  `(η*,0)`; (b) the local asymptotic minimax bound at the truth of the `h*`-model; (c) the working ML (nuisance
  fixed at `η*` or maximised over `H`), `σ_ε²` over the paper's compact `S`: expansion around `Γₙ⁻¹Zₙ⋆`,
  attainment of the bound and the limit law `N(0,Γ⁻¹)`. Takes `hjetA`, `ass:infoeps` for the model
  `ϑ ↦ f_{ϑ,η₀}(1+h*)` at the truth; the paper derives it from the working family through (c1), which is done in
  `SemiparNoisyII_52f` (`semipar_noisy_ii_paper_52f`, via `augN_jetInfoLower_of_c1_52f`).
* **`semipar_noisy_iii_52f`** (branch (iii), designs without large gaps, the first part of `thm:part2`(a)(iii)
  plus `ass:identeps` for the `h*`-model): the same conclusions, with `ass:infoeps` at the truth of the `h*`-model
  DERIVED from `ass:nlnondeg` of the working family at the truth (`augN_nlNondegAt`, `rawInfo_jet_lower_rep`).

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
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:lk-main`(c3) for the noisy data**: for `H ⊆ H'` convex and bounded with `η₀ ∈ H`, the laws at `(ϑ₀,η₀)` and
at `(ϑ₀,η)`, `η ∈ H`, are mutually contiguous (any norming, locations in a bounded set). -/
theorem noisy_mutContig_52f [Nontrivial E] (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) {H : Set (P2Vec r)} (hHb : Bornology.IsBounded H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {η : P2Vec r} (hη : η ∈ H) :
    MutContig (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0)
      (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η) := by
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : (P.noisyRepS K x Δ hΔ σ0sq hσ 0).HF5 C₀ d := h5
  obtain ⟨Dh, hDh⟩ := (hHb.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - (P.noisyRepS K x Δ hΔ σ0sq hσ 0).η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have h0 : ∀ᶠ n in atTop, (0 : Fin (q + 1) → ℝ) ∈ P.noisyUκ Δ 0 n := Eventually.of_forall fun n =>
    ⟨by simpa [p3Loc_zero] using P.θ0_mem, by simp⟩
  exact mutContig_of_l2_specOn (CovData.isCovExper_toExper _) (P.noisyRepS_whitens K x Δ hΔ σ0sq hσ 0) rfl h0 hHv
    hη₀ hDη (P.cκ_pos σ0sq 0) (P.noisyRepS_specOn K x Δ hΔ σ0sq hσ 0 le_rfl hH) h5
    (P.noisyRepS_hW K x Δ hΔ σ0sq hσ 0 hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ 0)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ 0 hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ 0 hH) hη

section Semipar

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

/-- The augmented nuisance set `H_A = ι(H × [0,1])`. -/
def semiparHA (H : Set (P2Vec r)) : Set (P2Vec r') := A.ι '' (H ×ˢ Icc (0 : ℝ) 1)

lemma semiparHA_props {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') :
    IsCompact (semiparHA A H) ∧ Convex ℝ (semiparHA A H) ∧ (P.augN A hs).η0 ∈ semiparHA A H ∧
      semiparHA A H ⊆ (P.augN A hs).H' := by
  refine ⟨(hHc.prod isCompact_Icc).image A.ι.continuous,
    (hHv.prod (convex_Icc 0 1)).linear_image A.ι.toLinearMap, ⟨(P.η0, 1), ⟨hη₀, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have := hs.δ_pos
  refine ⟨by rw [A.π₁_ι]; exact hH hp1, ?_⟩
  rw [A.π₂_ι]; exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩

include hσ in
/-- **`thm:semipar`, branch (ii) (measurement error, `thm:part2`(b) hypotheses)**: with `PA = P.augN A hs` the
augmented family (nuisance `ι(η,t)`, truth `ι(η₀,1)`, data from `f⋆ = f_{ϑ₀,η₀}(1+h*)` plus noise), its natural
norming, and the working family's `H` compact convex with `η₀, η* ∈ H`, `ass:score`(a) (`JointC2`):
(a) local asymptotic normality at the truth; the laws under `f⋆` and under the working family at `(ϑ₀,η*)` are
mutually contiguous;
(b) the local asymptotic minimax bound `Γ⁻¹` holds at the truth of the `h*`-model;
(c) for `H₁ = {ι(η*,0)}` (working ML with the nuisance fixed at `η*`) or `H₁ = ι(H × {0})` (maximised over `H`),
over `Θ × H₁ × S` with `S` the paper's compact set of noise variances, every maximiser selection satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ⋆ + o_P(1)` under `f⋆`, attains the bound, and has the limit law `N(0,Γ⁻¹)`.
The likelihood maximised in (c) is the working family's (`augN_noisyCov_Sig_slice`).
Hypotheses: those of `thm:part2`(b) for the working family that the proof uses (`U ∈ 𝓝ϑ₀`, `2γ_j ≤ d`, locations
in a bounded `D`, `Kₙ → ∞`), `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` (`hkl`), and **`hjetA`: `ass:infoeps`
(jet part) for that model at the truth**, which the paper derives from the working family by (c1)
(`augN_jetInfoLower_of_c1_52f`; paper-form statement `semipar_noisy_ii_paper_52f`). -/
theorem semipar_noisy_ii_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hjetA : (P.augN A hs).JetInfoLower K x σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
        ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.klM n u (P.augN A hs).η0) :
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    -- (a) LAN at the truth; contiguity of the truth and the working family at `(ϑ₀,η*)`
    (LANAt X (P.augN A hs).η0 ∧ MutContig (Pb X (P.augN A hs).η0) (Pb X (A.ι (ηs, 0)))) ∧
    -- (b) the minimax bound at the truth
    LamMinimaxAt X (P.augN A hs).η0 ∧
    -- (c) the working maximum likelihood estimator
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
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨HAc, HAv, hmem, HAsub⟩ := P.semiparHA_props A hs hHc hHv hη₀ hH
  have hsl : A.ι (ηs, 0) ∈ semiparHA A H := ⟨(ηs, 0), ⟨hηs, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  obtain ⟨hΔ0, hnJ, hnE⟩ := (P.augN A hs).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((P.augN A hs).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have h0 := (P.augN A hs).noisy_gaussCond0 K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ
    (P2Atoms.triv (q + 1) r' K) hU hD hxD hK1 hΔ0 hnJ hnE
  have g0 := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
    hσ).gaussCond0_covData (P2Atoms.triv (q + 1) r' K) h0
  refine ⟨⟨(partA_of_cov (CovData.isCovExper_toExper _) g0).1,
    (P.augN A hs).noisy_mutContig_52f K x _ _ σ0sq hσ hd hD hxD HAc.isBounded HAv hmem HAsub hsl⟩,
    (P.augN A hs).noisy_lamMinimaxAt_eta K x _ _ σ0sq hσ hU hD hxD hK1 hΔ0 hnJ hnE (P.augN A hs).η0_mem, ?_⟩
  intro H₁ hH₁ S hS
  have hsub : H₁ ⊆ semiparHA A H ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hsl, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]
      exact ⟨image_mono (prod_mono subset_rfl (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)),
        ⟨A.ι (ηs, 0), (ηs, 0), ⟨hηs, rfl⟩, rfl⟩⟩
  exact (P.augN A hs).noisy_mle_sub_Sc_paper_52f K x σ0sq hσ (P.augN_jointC2 A hs hJ) HAc HAv hmem HAsub hsub.1
    hsub.2 hU hd hγd hK hjetA hD hxD hΘ hΘU hSc hSpos hS0 hkl hS

end Semipar

section Semipar3

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

include hσ in
/-- **`ass:infoeps` (jet part) at the truth of the `h*`-model on designs without large gaps**, from `ass:nlnondeg` of
the working family at its truth (`augN_nlNondegAt`, `rawInfo_jet_lower_rep`). -/
theorem augN_jetInfoLower_52f (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0) {D : Set E}
    (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    (P.augN A hs).JetInfoLower K x σ0sq := by
  obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
  obtain ⟨a, b, c, e, f⟩ := P.augN_nlNondegAt A hs hnd
  exact (P.augN A hs).rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill

include hσ in
/-- **`thm:semipar`, branch (iii) (measurement error, the first part of `thm:part2`(a)(iii): designs without large
gaps, prop:nlorders' class, repeats allowed), with `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)`**: the
conclusions of `semipar_noisy_ii_52f`, with `ass:infoeps` at the truth of the `h*`-model derived from `ass:nlnondeg`
of the working family at its truth (`augN_jetInfoLower_52f`). Remaining hypotheses: the paper's (`U ∈ 𝓝ϑ₀`,
`2γ_j ≤ d`, the design class `QuasiUnifK2`, `Kₙ → ∞`, `ass:nlnondeg` with `log f` slowly varying at the truth,
`ass:score`(a) `JointC2`, `H` compact convex with `η₀, η* ∈ H ⊆ H'`, `Θ`, compact `S ⊂ (0,∞)` with `σ₀²` interior,
`ass:identeps` for the `h*`-model). -/
theorem semipar_noisy_iii_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    (LANAt X (P.augN A hs).η0 ∧ MutContig (Pb X (P.augN A hs).η0) (Pb X (A.ι (ηs, 0)))) ∧
    LamMinimaxAt X (P.augN A hs).η0 ∧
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
  P.semipar_noisy_ii_52f K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hJ hHc hHv hη₀ hH hηs hΘ hΘU hSc hSpos hS0
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hkl

end Semipar3

end P1ScoreFamily

end

end MLEJets.Bridge
