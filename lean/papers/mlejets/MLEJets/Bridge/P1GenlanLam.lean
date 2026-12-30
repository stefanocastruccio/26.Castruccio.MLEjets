import MLEJets.Bridge.P1OneStepL2
import MLEJets.Bridge.P1ScoreLocalF
import MLEJets.Bridge.LamMinimax

/-!
# Part 1: `thm:genlan` with the local asymptotic **minimax** bound, from the paper's assumptions

`genlan_paper_F` (`MLEJets.Bridge.P1ScoreLocalF`) states the efficiency half of `thm:genlan` ("no estimator does better
than the bound of Theorem `thm:efficiency`, whatever the value of the nuisance, and the one-step estimator attains
it") through `LamAt`, the convolution theorem for *regular* estimators, and only at `η₀`. Here the bound is the
local asymptotic minimax theorem `LamMinimaxAt` (`MLEJets.Bridge.LamMinimax`): for **every** a.e.-measurable estimator
and every bowl-shaped lower semicontinuous loss, at **every** nuisance value `η ∈ H₂` (local experiments
`P_{ϑ₀+Δu,η}` with the norming `Δ` of the truth, as in `thm:lk-main`(c)), together with its squared-error form for
every linear combination `aᵀϑ̂` (`thm:efficiency` wording), and the one-step attainment (`genmle_a_paper_F`).

Chain (each layer as the corresponding `genmle_a_*` layer of `MLEJets.Bridge.P1OneStepL2`, without the one-step
inputs): `genlam_P1L2_wN` (covariance data: `GaussCond0`, `NuisCondEigen` at every `η ∈ H₂`, then
`lamMinimaxAt_of_nuisCondEigen`) → `P1ScoreFamily.genlam_P1Score` → `genlam_P1Score_model` → `genlam_paper_F`
(`P : P1ScoreLocal'`, the paper's assumptions) → `genlan_paper_LAM` (everything of `thm:genlan`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- **Minimax bound at every `η ∈ H₂` for the Part 1 model on an arbitrary design, `L²` route**: with the
hypotheses of `genmle_a_P1L2_wN` other than the one-step inputs (and other than `hR`, `hglob`, not used),
`LamMinimaxAt M.E η` for every `η ∈ H₂` (`GaussCond0`, `NuisCondEigen` at `η` as in `genmle_a_P1L2_wN`, then
`lamMinimaxAt_of_nuisCondEigen`). -/
theorem genlam_P1L2_wN (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') {H₂ Hc : Set N}
    (hN : ∀ η ∈ Hc, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg (wN γ') η)
    (hFη : ∀ η ∈ H₂, ∀ n, C.F n 0 η = C.F 0 0 η)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂) :
    ∀ η ∈ H₂, LamMinimaxAt M.E η := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀c : M.E.η₀ ∈ Hc := hHc.2.2.1 hη₀
  have I := hmain Hc hHc.1 hHc.2.1 hη₀c hHc.2.2.2 hel hsc hnorm
  have hC0 : C.η0 ∈ Hc := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hη₀c
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens (l2Rep_HW hγ' _) hN
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hdri := integrable_dSig_of_dom DrE hdrm hdom
  have hBase : ∀ η ∈ H₂, BaseB C DrE D2rE η :=
    fun η hη => baseB_of_symb hx hpos I (hHc.2.2.1 hη) (hFη η hη) hdr hC2 hmm hnorm.2.1
  have hc0 := hC _ hC0
  have h0 := paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC
  intro η hη
  exact lamMinimaxAt_of_nuisCondEigen hX
    (nuisCondEigen_of_repMatL2 h0 (paperHypNuisL2_of_l2Rep Wh hdrm hdri (hHc.2.2.1 hη) (hBase η hη)))

end Main

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {hx : ∀ n, Function.Injective (x n)}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
  {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **Minimax bound at every `η ∈ H₂` for a family satisfying `ass:ellip`, `ass:score`(a)** (`P1ScoreFamily`) on a
design in a bounded set: `genlam_P1L2_wN` with the family-side inputs derived as in `genmle_a_P1Score`. -/
theorem genlam_P1Score (hR : M.R = (P.cov K x M.Δ).toRep Wh (P.DrE M.Δ) (P.D2rE M.Δ) M.Δ P.m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hR𝒰 : ∀ n, M.𝒰 n ⊆ 𝒰 n) (hRH : M.H' ⊆ Hs) (hH' : M.H' ⊆ P.H')
    (h𝒰 : ∀ n, ∀ u ∈ M.𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U)
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    {H₂ Hc : Set N}
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂) :
    ∀ η ∈ H₂, LamMinimaxAt M.E η := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR hR𝒰 (hHcH.trans hRH))
  have hN : ∀ η ∈ Hc, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hHc.2.2.2 hη))
  have hFη : ∀ η ∈ H₂, ∀ n, (P.cov K x M.Δ).F n 0 η = (P.cov K x M.Δ).F 0 0 η :=
    fun η _ n => P.hFη K x M.Δ η n
  exact genlam_P1L2_wN (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN hFη hΓ hΔ hpsd hJ hel hsc hinfo
    hHc hη₀

end P1ScoreFamily

section LamModel

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **Minimax bound at every `η ∈ H₂` for a family satisfying `ass:ellip`, `ass:score`(a), on its model**:
`genlam_P1Score` with the model links derived as in `genmle_a_P1Score_model`. -/
theorem genlam_P1Score_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {H₂ Hc : Set N} (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hη₀ : P.η0 ∈ H₂) :
    ∀ η ∈ H₂, LamMinimaxAt (𝓜).E η := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  exact P.genlam_P1Score (𝓜) (K := K) (x := x) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => subset_rfl) subset_rfl subset_rfl (fun _ _ hu => hu) hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo hHc hη₀

end LamModel

section LamF

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} (Θ : Set (Fin q → ℝ))

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- **Local asymptotic minimax bound at every `η ∈ H₂` from the paper's assumptions** (`P : P1ScoreLocal'`, the
hypotheses of `genlan_paper_F`): `LamMinimaxAt (𝓜).E η` for every `η ∈ H₂` (in particular at the truth `η₀`). -/
theorem genlam_paper_F (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) :
    ∀ η ∈ H₂, LamMinimaxAt (𝓜).E η := by
  have hr := P.toLocal.rr_pos
  refine genlam_P1Score_model (P.toLocal.extend R hR) hx (Θ := Metric.closedBall P.θ0 (P.toLocal.rr / 2))
    (O := P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂)
    hD hxD hK (Metric.closedBall_mem_nhds _ (by positivity))
    ⟨P.toLocal.rr / 2, by positivity, fun θ hθ θ' h => ?_⟩ hKt hγd hinfo
    ⟨hHc.1, hHc.2.1, hHc.2.2.1, fun η hη => ⟨hHc.2.2.2 hη, hHcR hη⟩⟩ hη₀
  show θ' ∈ Metric.ball P.toLocal.θ0 P.toLocal.rr
  have h2 : ‖θ - P.θ0‖ ≤ P.toLocal.rr / 2 := by rw [← dist_eq_norm]; exact hθ
  have h1 : ‖θ' - θ‖ < P.toLocal.rr / 2 := h
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖θ' - P.toLocal.θ0‖ = ‖(θ' - θ) + (θ - P.θ0)‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ ‖θ' - θ‖ + ‖θ - P.θ0‖ := norm_add_le _ _
    _ < P.toLocal.rr := by linarith

end LamF

end MLEJets.Bridge

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set WithLp

section Paper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} (Θ : Set (Fin q → ℝ))

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- The laws of the Part 1 model are probability measures (Gaussian). -/
lemma model_isProbabilityMeasure (n : ℕ) (u : Fin q → ℝ) (η : N) : IsProbabilityMeasure ((𝓜).E.P n u η) :=
  (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u η

/-- **`thm:genlan` (`sections/part1.tex` Theorem 2(b)) with the minimax efficiency statement, from the paper's
assumptions** (`P : P1ScoreLocal'`, the hypotheses of `genlan_paper_F` and of `genmle_a_paper_F`):
1. the conclusions of `genlan_paper_F` (LAN at `η₀`, score moments and CLT, `LamAt`; (c1)–(c3) at every `η ∈ H₂`;
   the field statements);
2. **"no estimator does better than the bound, whatever the value of the nuisance"**: `LamMinimaxAt (𝓜).E η` for every
   `η ∈ H₂` — along every subsequence with `Γ_{φ k}(η) → Γ ≻ 0`, every a.e.-measurable estimator of the local parameter
   and every bowl-shaped lower semicontinuous loss, `∫ℓ dN(0,Γ⁻¹) ≤ sup_I liminf_k max_{h∈I} E ℓ(T_k - h)`;
3. **"and the one-step estimator attains it"**: for every `η ∈ H₂` the one-step estimator expands under `P_{ϑ₀,η}` and
   attains the bound there (`AttainsAt`, `genmle_a_paper_F`). -/
theorem genlan_paper_LAM (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) {ηs : N} (hηs : ηs ∈ H₂) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) ηs i j)) :
    ((LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreMoments (𝓜).E ∧ ScoreCLT (𝓜).E ∧ LamAt (𝓜).E (𝓜).E.η₀) ∧
      (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
        ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
        MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
      ((𝓜).Dense → (𝓜).O.indep ∧ (𝓜).O.expConv H₂)) ∧
    (∀ η ∈ H₂, LamMinimaxAt (𝓜).E η) ∧
    (∀ η ∈ H₂, ExpandsUnder (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η η ∧
      AttainsAt (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η) :=
  ⟨genlan_paper_F P hR hx Θ hD hxD hK hKt hγd hHc hHcR hη₀ hinfo,
    genlam_paper_F P hR hx Θ hD hxD hK hKt hγd hHc hHcR hη₀ hinfo,
    genmle_a_paper_F P hR hx Θ hD hxD hK hKt hγd hHc hHcR hη₀ hinfo hηs hD2c hT hadm⟩

/-- **`thm:efficiency` (Theorem 1(a)) on the Part 1 model, from the paper's assumptions**: "the worst-case mean squared
error of any combination of jet-term estimators is asymptotically at least that given by the inverse Fisher
information". For every `η ∈ H₂` (in particular the truth `η₀`), every subsequence `φ` along which
`Γ_{φ k}(η) → Γ ≻ 0`, every estimator `T_k` of the local parameter `Δ⁻¹(ϑ̂ - ϑ₀)` (a.e. measurable) and every
`a ∈ ℝ^q`: `aᵀΓ⁻¹a ≤ sup_{I finite} liminf_k max_{h ∈ I} E_{ϑ₀+Δh,η}(aᵀ(T_k - h))²`. -/
theorem efficiency_paper_mse (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) {η : N} (hη : η ∈ H₂) {φ : ℕ → ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hφ : StrictMono φ)
    (hΓ : Tendsto (fun k => (𝓜).E.Γ (φ k) η) atTop (𝓝 Γ)) (hpd : Γ.PosDef)
    (T : ∀ k, EuclideanSpace ℝ (Fin (K (φ k))) → Fin q → ℝ) (hTm : ∀ k, AEMeasurable (T k) ((𝓜).E.P (φ k) 0 η))
    (a : Fin q → ℝ) :
    ENNReal.ofReal (a ⬝ᵥ Γ⁻¹ *ᵥ a) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun k => I.sup fun h =>
          ∫⁻ ω, ENNReal.ofReal ((a ⬝ᵥ (T k ω - h.ofLp)) ^ 2) ∂((𝓜).E.P (φ k) h.ofLp η)) atTop :=
  (genlam_paper_F P hR hx Θ hD hxD hK hKt hγd hHc hHcR hη₀ hinfo η hη).mse
    (fun n u => model_isProbabilityMeasure P hR hx Θ (Dset := Dset) (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) n u η)
    hφ hΓ hpd T hTm a

end Paper

end MLEJets.Bridge
