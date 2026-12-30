import MLEJets.Bridge.NoisyBvmProper_52h
import MLEJets.Bridge.P1MleDerived
import MLEJets.Bridge.P1ScoreLocalTheta

/-!
# `thm:bvm` with measurement error, for the paper's family, unconditional, paper's KL direction

The 52g noisy clauses (`noisy_bvm_lin_paper_IE_52g`, `noisy_reml_bvm_lin_paper_IE_52g`) had three defects:
(1) the conclusion `BvMLik` is conditional on a proper posterior with a first moment; (2) the family is a
`P1ScoreFamily` (global differentiability, measurability, local domination, bounded `U`, `H'`: stronger than the
paper); (3) `ass:identeps` bounds `KL(P₀ ‖ P_u)` (`covData.klM`), while the paper (`ass:ident` for the noisy data) bounds
`KL(P_ϑ ‖ P₀)`.

Here, for `P : P1ScoreLocal' q (P2Vec r) d` (`ass:ellip` + `ass:score`(a) on `U × H'`) with the `C²` clause
`P.ScoreC2`, a compact convex `Θ ⊆ U` with `ϑ₀` interior, and `R > 0`, the 52g theorems are applied to the extension
`Pe = (retΘ …).extend R hR` (equal to `P` on `Θ × (H' ∩ B(η₀,R))`, `extend_ell_eq_52h`), as the no-noise clauses do;
`ass:infoeps` (`InfoEpsJet`) is stated for `Pe`, and `ass:identeps` in the paper's direction:

  `hkl : ∃ c C₀ > 0, ∀ᶠ n, ∀ v ∈ Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²)), c‖v‖² - C₀ ≤ KL(P_{ϑ₀+Δₙv, σ₀²+Δₙ,εvₑ, η₀} ‖ P₀)`.

It is converted into the bound on `klM` by `klM_lower_of_klFwd_lin` (spectral comparability of the two directions).
The conclusions are the unconditional `BvMLik'` (properness: `noisy_lin_contOn`, `bvmLik'_of_bvmLik_ev`):

* `noisy_bvm_lin_paper_52h`: full likelihood; nuisance prior the point mass at `η₀`, and for every compact convex
  `H` with `η₀ ∈ H ⊆ H' ∩ B(η₀,R)`, every nuisance prior carried by any `H₁ ⊆ H`;
* `noisy_reml_bvm_lin_paper_52h`: unknown mean, every `ξ`, restricted likelihood and flat prior on `ξ`, same priors.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.MeanE ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)}
  (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
  (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "Δε" => P1ScoreFamily.natΔ (Pe) K x σ0sq

local notation "Cε" => P1ScoreFamily.noisyCov (Pe) K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) σ0sq hσ

/-- **The extension is the paper's family on `Θ × (H' ∩ B(η₀,R))`** (`RetData.ℓe_eq`): the log spectral density,
hence the covariances, likelihood, score and information used in the statements, are those of `P` there. -/
theorem extend_ell_eq_52h {θ : Fin q → ℝ} (hθ : θ ∈ Θ) {η : P2Vec r} (hη : η ∈ P.H')
    (hηR : η ∈ Metric.ball P.η0 R) (ω : E) : (Pe).ℓ θ η ω = P.ℓ θ η ω := by
  obtain ⟨ε, hε, hm⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  exact P1ScoreLocal.RetData.ℓe_eq _ R hR (hm θ hθ θ (by simpa using hε)) ⟨hη, hηR⟩ ω

include hσ in
/-- **`thm:bvm` / `prop:bvm` with measurement error, full likelihood, the paper's family and local coordinates,
unconditional** (`P : P1ScoreLocal'` with `ass:score`(a)'s `C²` clause; `Θ` compact convex, `ϑ₀ ∈ int Θ`, `Θ ⊆ U`;
`S` compact in `(0,∞)` with `σ₀²` interior; `ass:infoeps` at the truth (`InfoEpsJet`), locations in a bounded set,
`Kₙ → ∞`, `2γ_j ≤ d`, `d ≥ 1`; `ass:identeps` at `η₀` in the paper's direction `KL(P_ϑ ‖ P₀)` on
`Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))`): for every admissible prior density of `v = Δₙ⁻¹(ϑ^ε - ϑ^ε₀)` (`BvMPrior`), the posterior of
`v` is `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` up to `o_P(1)` in total variation and its mean is `Γₙ⁻¹Zₙ(η₀) + o_P(1)` (`BvMLik'`):
for the nuisance prior the point mass at `η₀`, and for every compact convex `H ∋ η₀` inside `H' ∩ B(η₀,R)` and every
nuisance prior carried by any `H₁ ⊆ H` (point mass at `η* ∈ H`, any probability on `H`). -/
theorem noisy_bvm_lin_paper_52h (hC2 : P.ScoreC2) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : (Pe).InfoEpsJet K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (Pe).noisyLinSet (Δε) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cε).covData.Sig n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) P.η0))
        (multivariateGaussian 0 ((Cε).covData.Sig n 0 P.η0))).toReal) :
    let X := (Cε).covData.toExper
    BvMLik' (Pb X P.η0) (fun n v η ω => X.L n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) η ω)
        (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) ((Pe).noisyLinSet (Δε) σ0sq Θ Sσ) {P.η0} ∧
      ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ Metric.ball P.η0 R →
        ∀ H₁ ⊆ H, BvMLik' (Pb X P.η0) (fun n v η ω => X.L n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) η ω)
          (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) ((Pe).noisyLinSet (Δε) σ0sq Θ Sσ) H₁ := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  have hmarg := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘe : Θ ⊆ (Pe).U := by
    obtain ⟨ε, hε, hm⟩ := hmarg
    exact fun θ hθ => hm θ hθ θ (by simpa using hε)
  obtain ⟨hΔ0, -, -⟩ := (Pe).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    ((Pe).hinfo_of_jetInfoLower K x σ0sq ((Pe).jetInfoLower_of_infoEpsJet hK hγd hjet))
  have hklM := (Pe).klM_lower_of_klFwd_lin K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) σ0sq hσ hΔ0 hmarg hSpos
    (exists_Icc_of_isCompact hSc hSpos) hkl
  have h52 := (Pe).noisy_bvm_lin_paper_IE_52g K x σ0sq hσ hU hd hγd hK hjet hD hxD hΘ hmarg hSc hSpos hS0 hklM
  have hLcomp : ∀ H : Set (P2Vec r), H ⊆ (Pe).H' → ∀ᶠ n in atTop, ∃ Kc : Set (Fin (q + 1) → ℝ), IsCompact Kc ∧
      (Pe).noisyLinSet (Δε) σ0sq Θ Sσ n ⊆ Kc ∧ ∀ ω, ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r =>
        X.L n (P1ScoreFamily.noisyLinG (Δε) σ0sq n z.1) z.2 ω) (Kc ×ˢ H) := by
    intro H hH
    refine Eventually.of_forall fun n => ?_
    obtain ⟨Kc, hKc, hs, hc⟩ := (Pe).noisy_lin_contOn K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) σ0sq hσ
      hΘc hΘe hSc hSpos hH n
    exact ⟨Kc, hKc, hs, fun ω => (Cε).covData.continuousOn_logLik_comp hc ω⟩
  refine ⟨bvmLik'_of_bvmLik_ev h52.1 isCompact_singleton subset_rfl
    (hLcomp _ (singleton_subset_iff.2 (Pe).η0_mem)), fun H hHc hHv hη₀ hH hHR H₁ hH₁ => ?_⟩
  have hHe : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  exact bvmLik'_of_bvmLik_ev (h52.2 hJ H hHc hHv hη₀ hHe H₁ hH₁) hHc hH₁ (hLcomp H hHe)

include hσ in
/-- **`thm:bvm` / `prop:bvm` with measurement error and an unknown mean (restricted likelihood, flat prior on `ξ`), the
paper's family and local coordinates, unconditional** (hypotheses of `noisy_bvm_lin_paper_52h`, plus regressors
`X` injective and contrasts `A` spanning `ker Xᵀ`): for every `ξ`, the restricted posterior and the flat-prior
marginal posterior of `v` are `BvMLik'` under `P_ξ`, centred at `Γₙ⁻¹Zₙ(y - Xξ)`; nuisance prior the point mass at
`η₀`, or any prior carried by any `H₁ ⊆ H`, `H ∋ η₀` compact convex inside `H' ∩ B(η₀,R)`. -/
theorem noisy_reml_bvm_lin_paper_52h (hC2 : P.ScoreC2) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : (Pe).InfoEpsJet K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (Pe).noisyLinSet (Δε) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cε).covData.Sig n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) P.η0))
        (multivariateGaussian 0 ((Cε).covData.Sig n 0 P.η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (Cε).covData X hX Ac hspan hk
    (∀ ξ : Fin r₀ → ℝ,
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ)
          (fun n v η y => Dm.meanExt.LA n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((Pe).noisyLinSet (Δε) σ0sq Θ Sσ) {P.η0} ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ)
          (fun n v η y => Dm.LFlat n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((Pe).noisyLinSet (Δε) σ0sq Θ Sσ) {P.η0}) ∧
    (∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ Metric.ball P.η0 R →
      ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ)
          (fun n v η y => Dm.meanExt.LA n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((Pe).noisyLinSet (Δε) σ0sq Θ Sσ) H₁ ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ)
          (fun n v η y => Dm.LFlat n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((Pe).noisyLinSet (Δε) σ0sq Θ Sσ) H₁) := by
  intro Dm
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  have hmarg := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘe : Θ ⊆ (Pe).U := by
    obtain ⟨ε, hε, hm⟩ := hmarg
    exact fun θ hθ => hm θ hθ θ (by simpa using hε)
  obtain ⟨hΔ0, -, -⟩ := (Pe).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    ((Pe).hinfo_of_jetInfoLower K x σ0sq ((Pe).jetInfoLower_of_infoEpsJet hK hγd hjet))
  have hklM := (Pe).klM_lower_of_klFwd_lin K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) σ0sq hσ hΔ0 hmarg hSpos
    (exists_Icc_of_isCompact hSc hSpos) hkl
  have h52 := (Pe).noisy_reml_bvm_lin_paper_IE_52g K x σ0sq hσ hU hd hγd hK hjet hD hxD hΘ hmarg hSc hSpos hS0 hklM
    X hX Ac hspan hk
  have hLcomp : ∀ H : Set (P2Vec r), H ⊆ (Pe).H' → ∀ᶠ n in atTop, ∃ Kc : Set (Fin (q + 1) → ℝ), IsCompact Kc ∧
      (Pe).noisyLinSet (Δε) σ0sq Θ Sσ n ⊆ Kc ∧ ∀ y, ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r =>
        Dm.meanExt.LA n (P1ScoreFamily.noisyLinG (Δε) σ0sq n z.1) z.2 y) (Kc ×ˢ H) := by
    intro H hH
    refine Eventually.of_forall fun n => ?_
    obtain ⟨Kc, hKc, hs, hc⟩ := (Pe).noisy_lin_contOn K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) σ0sq hσ
      hΘc hΘe hSc hSpos hH n
    exact ⟨Kc, hKc, hs, fun y => Dm.continuousOn_LA_comp hc y⟩
  have hflat : Dm.LFlat = Dm.meanExt.LA := Dm.LFlat_eq_LA
  have hsingle := hLcomp _ (singleton_subset_iff.2 (Pe).η0_mem)
  refine ⟨fun ξ => ⟨bvmLik'_of_bvmLik_ev (h52.1 ξ).1 isCompact_singleton subset_rfl hsingle, ?_⟩,
    fun H hHc hHv hη₀ hH hHR H₁ hH₁ ξ => ?_⟩
  · have h3 := (h52.1 ξ).2
    rw [hflat] at h3 ⊢
    exact bvmLik'_of_bvmLik_ev h3 isCompact_singleton subset_rfl hsingle
  · have hHe : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
    have h2 := h52.2 hJ H hHc hHv hη₀ hHe H₁ hH₁ ξ
    refine ⟨bvmLik'_of_bvmLik_ev h2.1 hHc hH₁ (hLcomp H hHe), ?_⟩
    rw [hflat]
    have h3 := h2.2
    rw [hflat] at h3
    exact bvmLik'_of_bvmLik_ev h3 hHc hH₁ (hLcomp H hHe)

end

end MLEJets.Bridge
