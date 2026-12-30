import MLEJets.Bridge.SemiparNoisy_52f
import MLEJets.Bridge.NoisyBvmLinPaper_52g
import MLEJets.Bridge.NoisyBvmProper_52h
import MLEJets.Bridge.SemiparNoisyII_52f
import MLEJets.Bridge.NoisyBvmPaper_52h

/-!
# `thm:semipar`, branches (ii), (iii) (measurement error): the posterior clause of (c)

`supp/semipar.tex` l.27–28 and proof of (c): "For the posterior, Theorem `thm:lk-main`(f) applies with `π_H` the
image of the nuisance prior on `H × {0}`." Data from `f⋆ = f_{ϑ₀,η₀}(1+h*)` plus measurement error; the augmented
family `PA = P.augN A hs`, nuisance `e = ι(η,t)`, truth `ι(η₀,1)`, nuisance set
`H_A = ι(H × [0,1])` (`semiparHA`). The posterior of the working family with nuisance prior `π_H` on `H` (or the point
mass at `η* ∈ H`) is the posterior of the augmented family with nuisance prior the image of `π_H` on `ι(H × {0})`:
the likelihood ratios on the slice `t = 0` are those of the working family (`augN_noisyCov_Sig_slice`), and the
posterior does not depend on the reference point of the likelihood ratio.

The noisy Bernstein–von Mises theorem is applied to
`PA` with `H := H_A ∋ ι(η₀,1)`; `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` is stated in the paper's direction
`KL(P_ϑ ‖ P⋆)`; `ass:infoeps` of the `h*`-model at the truth is
derived (branch (ii): `augN_jetInfoLower_of_c1_52f`, the paper's route via (c1); branch (iii):
`augN_jetInfoLower_52f`). The conclusion is the unconditional `BvMLik'` (properness: `noisy_lin_contOn`,
`bvmLik'_of_bvmLik_ev`), under `P⋆`, centred at `Γₙ⋆⁻¹Zₙ⋆`, for every admissible prior density of
`v = Δₙ⋆⁻¹(ϑ^ε − ϑ^ε₀)` on `Δₙ⋆⁻¹(Θ × S − (ϑ₀,σ₀²))` (`σ_ε²` in the paper's linear local coordinate) and every
nuisance prior carried by any `H₁ ⊆ H_A`, in particular by `ι(H × {0})` (any probability on `H`, point mass at `η*`).

* `semipar_noisy_post_52l` (generic, from `ass:infoeps` of the `h*`-model);
* **`semipar_noisy_post_ii_52l`** (branch (ii), `thm:part2`(b) hypotheses, `ass:infoeps` of the working family);
* **`semipar_noisy_post_iii_52l`** (branch (iii), designs without large gaps, `ass:nlnondeg` at the truth);
* `slice_sub_semiparHA_52l`, `slice_mem_semiparHA_52l`.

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

/-- The working slice `ι(H × {0})` lies in the augmented nuisance set `H_A = ι(H × [0,1])`. -/
lemma slice_sub_semiparHA_52l (H : Set (P2Vec r)) : A.ι '' (H ×ˢ {(0 : ℝ)}) ⊆ semiparHA A H := by
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  refine ⟨p, ⟨hp1, ?_⟩, rfl⟩
  rw [Set.mem_singleton_iff.1 hp2]
  exact ⟨le_rfl, zero_le_one⟩

/-- The working family at `η* ∈ H` is the point `ι(η*,0)` of the slice. -/
lemma slice_mem_semiparHA_52l {H : Set (P2Vec r)} {ηs : P2Vec r} (hηs : ηs ∈ H) :
    A.ι (ηs, 0) ∈ A.ι '' (H ×ˢ {(0 : ℝ)}) :=
  ⟨(ηs, 0), ⟨hηs, Set.mem_singleton _⟩, rfl⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior, measurement error, from `ass:infoeps` of the `h*`-model at the truth** (`hjetA`):
the working family satisfies the hypotheses of `thm:part2`(b) used here and those of `thm:bvm` (`Θ` compact with
`ϑ₀` interior and a uniform margin in `U`, `S` compact in `(0,∞)` with `σ₀²` interior, `ass:score`(a) `JointC2`),
`H` compact convex with `η₀ ∈ H ⊆ H'`, and `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` in the paper's
direction (`hkl`). Then under `P⋆`, for every nuisance prior carried by any `H₁ ⊆ ι(H × [0,1])` (in particular the
image of a nuisance prior on `H × {0}`) and every admissible prior density of the local parameter, the posterior is
`N(Γₙ⋆⁻¹Zₙ⋆, Γₙ⋆⁻¹)` up to `o_P(1)` in total variation and its mean is `Γₙ⋆⁻¹Zₙ⋆ + o_P(1)` (`BvMLik'`). -/
theorem semipar_noisy_post_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjetA : (PA).JetInfoLower K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    ∀ H₁ ⊆ semiparHA A H,
      BvMLik' (Pb X (PA).η0) (fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω)
        (fun n => X.Z n (PA).η0) (fun n => X.Γ n (PA).η0) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁ := by
  intro X H₁ hH₁
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := (PA).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((PA).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hklM := (PA).klM_lower_of_klFwd_lin K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ hΔ0 hΘU hSpos
    (exists_Icc_of_isCompact hSc hSpos) hkl
  have h52 := (PA).noisy_bvm_lin_paper_52g K x σ0sq hσ hU hd hγd hK hjetA hD hxD hΘ hΘU hSc hSpos hS0 hklM
  obtain ⟨hHAc, hHAv, hHA0, hHA⟩ := P.semiparHA_props A hs hHc hHv hη₀ hH
  have hΘe : Θ ⊆ (PA).U := by
    obtain ⟨ε, hε, hm⟩ := hΘU
    exact fun θ hθ => hm θ hθ θ (by simpa using hε)
  refine bvmLik'_of_bvmLik_ev (h52.2 (P.augN_jointC2 A hs hJ) _ hHAc hHAv hHA0 hHA H₁ hH₁) hHAc hH₁ ?_
  refine Eventually.of_forall fun n => ?_
  obtain ⟨Kc, hKc, hsub, hc⟩ := (PA).noisy_lin_contOn K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ
    hΘc hΘe hSc hSpos hHA n
  exact ⟨Kc, hKc, hsub, fun ω => (CA).covData.continuousOn_logLik_comp hc ω⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior, branch (ii)** (measurement error, `thm:part2`(b)): the conclusion of
`semipar_noisy_post_52l` from `ass:infoeps` of the WORKING family at its truth in the paper's form (`InfoEpsJet`);
`ass:infoeps` of the `h*`-model at the truth is derived by `thm:lk-main`(c1) (`augN_jetInfoLower_of_c1_52f`).
Stated for nuisance priors carried by the working slice `ι(H × {0})` (the paper's "image of the nuisance prior on
`H × {0}`"; point mass at `ι(η*,0)`, `η* ∈ H`, included) and, more generally, by any `H₁ ⊆ ι(H × [0,1])`. -/
theorem semipar_noisy_post_ii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    (∀ H₁ ⊆ A.ι '' (H ×ˢ {(0 : ℝ)}),
      BvMLik' (Pb X (PA).η0) (fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω)
        (fun n => X.Z n (PA).η0) (fun n => X.Γ n (PA).η0) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) ∧
    (∀ H₁ ⊆ semiparHA A H,
      BvMLik' (Pb X (PA).η0) (fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω)
        (fun n => X.Z n (PA).η0) (fun n => X.Γ n (PA).η0) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK
    (P.jetInfoLower_of_infoEpsJet hK hγd hjet)
  have h := P.semipar_noisy_post_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA hJ hHc hHv hη₀ hH hΘc hΘ hΘU
    hSc hSpos hS0 hkl
  exact ⟨fun H₁ hH₁ => h H₁ (hH₁.trans (slice_sub_semiparHA_52l A H)), h⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior, branch (iii)** (measurement error, designs without large gaps, the first part of
`thm:part2`(a)(iii): `ass:nlnondeg` at the truth, `QuasiUnifK2`): the conclusion of `semipar_noisy_post_ii_52l`;
`ass:infoeps` of the `h*`-model at the truth is derived from `ass:nlnondeg` (`augN_jetInfoLower_52f`). -/
theorem semipar_noisy_post_iii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    (∀ H₁ ⊆ A.ι '' (H ×ˢ {(0 : ℝ)}),
      BvMLik' (Pb X (PA).η0) (fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω)
        (fun n => X.Z n (PA).η0) (fun n => X.Γ n (PA).η0) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) ∧
    (∀ H₁ ⊆ semiparHA A H,
      BvMLik' (Pb X (PA).η0) (fun n v e ω => X.L n (noisyLinG (ΔA) σ0sq n v) e ω)
        (fun n => X.Z n (PA).η0) (fun n => X.Γ n (PA).η0) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) := by
  intro X
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have h := P.semipar_noisy_post_52l K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjetA hJ hHc hHv hη₀ hH hΘc hΘ hΘU
    hSc hSpos hS0 hkl
  exact ⟨fun H₁ hH₁ => h H₁ (hH₁.trans (slice_sub_semiparHA_52l A H)), h⟩

end P1ScoreFamily

end

end MLEJets.Bridge
