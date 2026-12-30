import MLEJets.Bridge.NoisyBvmLinK_52g
import MLEJets.Bridge.NoisyLinCoord_52g

/-!
# `thm:bvm` with measurement error in the paper's coordinates, `σ_ε² ∈ S` compact (paper form)

`supp/remlbvm.tex` `thm:bvm` (l.23-28) and `prop:bvm` (l.49-56), measurement-error clauses: under the hypotheses of
`thm:part2`(b) and `ass:identeps`, with a prior on `(ϑ, σ_ε²)` over `Θ × S` and `σ_ε²` included in the local
parameter `v = Δₙ⁻¹(ϑ^ε - ϑ^ε₀)` (l.10; **linear** in `σ_ε²`), the posterior of `v` is asymptotically
`N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation in probability and its mean is `Γₙ⁻¹Zₙ(η₀) + o_P(1)`, for the full
likelihood and (every mean `ξ`) the restricted likelihood and the flat prior on `ξ`; nuisance prior a point mass
or any probability on `H`.

* The likelihood of the paper's parameter `(ϑ₀ + Δₙv, σ₀² + Δₙ,ε vₑ, η)` is `Lₙ(noisyLinG v, η)` (`noisyLinG_noise`,
  `jetRest_noisyLinG`); the local parameter set is `noisyLinSet Θ S = Δₙ⁻¹(Θ × S - (ϑ₀, σ₀²))`.
* `ass:identeps` is assumed in the paper's coordinates (`hkl`: `c‖v‖² - C ≤ KL` on `noisyLinSet Θ S` at `η₀`).
* `Δₙ = diag(Iₙ)^{-1/2}` (natural norming); `Zₙ`, `Γₙ` are the normalised score and information of the model at the
  truth (the coordinate change has derivative the identity at the truth, so they are the paper's).

Declarations: `P1ScoreFamily.noisy_bvm_lin_paper_52g`, `noisy_reml_bvm_lin_paper_52g` (`ass:infoeps` at the truth
as `JetInfoLower`), `noisy_bvm_lin_paper_IE_52g`, `noisy_reml_bvm_lin_paper_IE_52g` (the paper's form `InfoEpsJet`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

include hσ in
/-- **`thm:bvm` / `prop:bvm` with measurement error, full likelihood, in the paper's local coordinates, `σ_ε² ∈ S`
compact, from the paper's conditions** (`thm:part2`(b): natural norming, `ass:infoeps` at the truth, locations in a
bounded set, `Kₙ → ∞`, `2γ_j ≤ d`, `d ≥ 1`; `ass:identeps` on `Θ × S` at `η₀` in the paper's coordinates;
`Θ ∈ 𝓝ϑ₀` with a uniform neighbourhood inside `U`; `S` compact in `(0,∞)` with `σ₀²` in its interior). For every
prior density of `v = Δₙ⁻¹(ϑ^ε - ϑ^ε₀)` on `Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))` that is bounded and converges to a positive
constant uniformly on balls (`BvMPrior`):

* nuisance prior the point mass at `η₀`: `BvMLik` (TV and posterior mean);
* with `ass:score`(a) (`JointC2`) and `H ⊆ H'` compact convex with `η₀ ∈ H`: `BvMLik` for every nuisance prior
  carried by any `H₁ ⊆ H` (point mass at any `η* ∈ H`, any probability measure on `H`). -/
theorem noisy_bvm_lin_paper_52g (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n
        (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) P.η0) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    BvMLik (Pb X P.η0) (fun n v η ω => X.L n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η ω) (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0)
        (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} ∧
      (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
        ∀ H₁ ⊆ H, BvMLik (Pb X P.η0) (fun n v η ω => X.L n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η ω) (fun n => X.Z n P.η0)
          (fun n => X.Γ n P.η0) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁) := by
  intro X
  have hSb := exists_Icc_of_isCompact hSc hSpos
  obtain ⟨α, β, hα, hSab⟩ := hSb
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU ⟨α, β, hα, hSab⟩
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hb := P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0
  have hpos : ∀ n, 0 < P.natΔ K x σ0sq n (Fin.last q) := fun n => P.natΔ_pos K x σ0sq n _
  have hklS := P.lower_lin_to_log (P.natΔ K x σ0sq) hσ hα hSab hpos
    (fun n u => (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0) hkl
  have hg0 := noisyLinG_zero (P.natΔ K x σ0sq) σ0sq
  have hgc := fun T δ hδ => noisyLinG_close (P.natΔ K x σ0sq) hσ hpos (hΔ0 (Fin.last q)) T δ hδ
  have hgV : ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      noisyLinG (P.natΔ K x σ0sq) σ0sq n v ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n :=
    Eventually.of_forall fun n v hv => P.noisyLinG_mem (P.natΔ K x σ0sq) hσ hSpos (hpos n) hv
  have ha : 0 < 1 / max 1 (β / σ0sq) := by positivity
  have hga : ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      1 / max 1 (β / σ0sq) * ‖v‖ ≤ ‖noisyLinG (P.natΔ K x σ0sq) σ0sq n v‖ :=
    Eventually.of_forall fun n v hv => P.noisyLinG_lower (P.natΔ K x σ0sq) hσ hα hSab (hpos n) hv
  refine ⟨?_, fun hJ H hHc hHv hη₀ hH => ?_⟩
  · exact P.noisy_bvm_lin_fixed_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hU hd hD hxD hK1 hΔ0
      hnJ hnE hb hhull hklS hEig _ hg0 hgc hgV ha hga
  · exact P.noisy_bvm_lin_joint_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH hU
      hd hD hxD hK1 hΔ0 hnJ hnE hb hhull hklS hEig _ hg0 hgc hgV ha hga

include hσ in
/-- **`thm:bvm` / `prop:bvm` with measurement error and an unknown mean (restricted likelihood, flat prior on `ξ`), in
the paper's local coordinates, `σ_ε² ∈ S` compact, from the paper's conditions** (those of
`noisy_bvm_lin_paper_52g`, plus regressors `X` injective and contrasts `A` spanning `ker Xᵀ`): for every `ξ`, the
restricted posterior and the flat-prior marginal posterior of `v` are `BvMLik` under `P_ξ`, centred at
`Γₙ⁻¹Zₙ(y - Xξ)`; nuisance prior the point mass at `η₀`, or (with `ass:score`(a), `H ⊆ H'` compact convex,
`η₀ ∈ H`) any prior carried by any `H₁ ⊆ H`. -/
theorem noisy_reml_bvm_lin_paper_52g (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n
        (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    (∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.meanExt.LA n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} ∧
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.LFlat n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0}) ∧
    (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
      ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.meanExt.LA n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ ∧
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.LFlat n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁) := by
  intro Dm
  have hSb := exists_Icc_of_isCompact hSc hSpos
  obtain ⟨α, β, hα, hSab⟩ := hSb
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU ⟨α, β, hα, hSab⟩
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hb := P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0
  have hpos : ∀ n, 0 < P.natΔ K x σ0sq n (Fin.last q) := fun n => P.natΔ_pos K x σ0sq n _
  have hklS := P.lower_lin_to_log (P.natΔ K x σ0sq) hσ hα hSab hpos
    (fun n u => (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0) hkl
  have hg0 := noisyLinG_zero (P.natΔ K x σ0sq) σ0sq
  have hgc := fun T δ hδ => noisyLinG_close (P.natΔ K x σ0sq) hσ hpos (hΔ0 (Fin.last q)) T δ hδ
  have hgV : ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      noisyLinG (P.natΔ K x σ0sq) σ0sq n v ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n :=
    Eventually.of_forall fun n v hv => P.noisyLinG_mem (P.natΔ K x σ0sq) hσ hSpos (hpos n) hv
  have ha : 0 < 1 / max 1 (β / σ0sq) := by positivity
  have hga : ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      1 / max 1 (β / σ0sq) * ‖v‖ ≤ ‖noisyLinG (P.natΔ K x σ0sq) σ0sq n v‖ :=
    Eventually.of_forall fun n v hv => P.noisyLinG_lower (P.natΔ K x σ0sq) hσ hα hSab (hpos n) hv
  refine ⟨?_, fun hJ H hHc hHv hη₀ hH => ?_⟩
  · exact P.noisy_reml_bvm_lin_fixed_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hU hd hD hxD hK1
      hΔ0 hnJ hnE hb hhull hklS hEig X hX Ac hspan hk _ hg0 hgc hgV ha hga
  · exact P.noisy_reml_bvm_lin_joint_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH
      hU hd hD hxD hK1 hΔ0 hnJ hnE hb hhull hklS hEig X hX Ac hspan hk _ hg0 hgc hgV ha hga

include hσ in
/-- `noisy_bvm_lin_paper_52g` with `ass:infoeps` at the truth in the paper's form (`InfoEpsJet`). -/
theorem noisy_bvm_lin_paper_IE_52g (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.InfoEpsJet K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n
        (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) P.η0) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    BvMLik (Pb X P.η0) (fun n v η ω => X.L n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η ω) (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0)
        (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} ∧
      (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
        ∀ H₁ ⊆ H, BvMLik (Pb X P.η0) (fun n v η ω => X.L n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η ω) (fun n => X.Z n P.η0)
          (fun n => X.Γ n P.η0) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact P.noisy_bvm_lin_paper_52g K x σ0sq hσ hU hd hγd hK (P.jetInfoLower_of_infoEpsJet hK hγd hjet) hD hxD hΘ hΘU
    hSc hSpos hS0 hkl

include hσ in
/-- `noisy_reml_bvm_lin_paper_52g` with `ass:infoeps` at the truth in the paper's form (`InfoEpsJet`). -/
theorem noisy_reml_bvm_lin_paper_IE_52g (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.InfoEpsJet K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n
        (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    (∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.meanExt.LA n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} ∧
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.LFlat n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0}) ∧
    (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
      ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.meanExt.LA n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁ ∧
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.LFlat n (noisyLinG (P.natΔ K x σ0sq) σ0sq n v) η y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (P.noisyLinSet (P.natΔ K x σ0sq) σ0sq Θ Sσ) H₁) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact P.noisy_reml_bvm_lin_paper_52g K x σ0sq hσ hU hd hγd hK (P.jetInfoLower_of_infoEpsJet hK hγd hjet) hD hxD hΘ
    hΘU hSc hSpos hS0 hkl X hX Ac hspan hk

end P1ScoreFamily

end

end MLEJets.Bridge
