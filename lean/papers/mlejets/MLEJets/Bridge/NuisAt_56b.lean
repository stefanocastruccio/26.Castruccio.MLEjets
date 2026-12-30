import MLEJets.Bridge.CorRemlLaw51t
import MLEJets.Bridge.P1L2Mle
import MLEJets.Bridge.ThmGdmleB2_53y
import MLEJets.Bridge.GdmleAttains_55e

/-!
# LAN, the bounds and the transfer of efficient expansions at every nuisance value, Part 1 model

For the L² model of a family satisfying `ass:ellip`, `ass:score`(a), at every `η ∈ H` (`H` compact convex):
`LANAt η`; `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`; the convolution bound `LamAt η`; the transfer of an efficient
expansion from any `ηs ∈ H` to `η`; and attainment at `η` (`thm:lk-main`(a), (c4), (c5)). Same route and hypotheses
as `GdmleAttains_55e` (`NuisCondEigen` at every `η ∈ H`), with all the conclusions instead of the last one only.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.MeanE

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- Expansion and attainment at every `η ∈ Hc`, Part 1 covariance data, `L²` route. -/
theorem nuisAt_P1L2_56b (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') {Hc : Set N}
    (hN : ∀ η ∈ Hc, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg (wN γ') η)
    (hFη : ∀ η ∈ Hc, ∀ n, C.F n 0 η = C.F 0 0 η)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ M.E.η₀ ∈ Hc ∧ Hc ⊆ M.H')
    (hHyp : ∀ η ∈ Hc, HypC M.E M.R η) {η : N} (hη : η ∈ Hc) :
    LANAt M.E η ∧ ConvP (Pb M.E η) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧ LamAt M.E η ∧
    (∀ ηs ∈ Hc, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin q → ℝ, ExpandsUnder M.E T ηs ηs →
      ExpandsUnder M.E T η η) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin q → ℝ, ExpandsUnder M.E T η η → AttainsAt M.E T η) := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have I := hmain Hc hHc.1 hHc.2.1 hHc.2.2.1 hHc.2.2.2 hel hsc hnorm
  have hC0 : C.η0 ∈ Hc := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hHc.2.2.1
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens (l2Rep_HW hγ' _) hN
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hdri := integrable_dSig_of_dom DrE hdrm hdom
  have hc0 := hC _ hC0
  have h0 := paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC
  have hcond : ∀ η ∈ Hc, NuisCondEigen (C.toCovData hx hpos DrE) η := fun η hη =>
    nuisCondEigen_of_repMatL2 h0
      (paperHypNuisL2_of_l2Rep Wh hdrm hdri hη (baseB_of_symb hx hpos I hη (hFη η hη) hdr hC2 hmm hnorm.2.1))
  have hc4 := c4_of_cov_eigen hX (hcond _ hη) M.R (hHyp _ hη)
  exact ⟨hc4.1, hc4.2, lamAt_of_cov hX (hcond _ hη).lan (hcond _ hη).hlind, fun ηs hηs T hT =>
    c5_of_cov_eigen hX (hcond _ hηs) (hcond _ hη) M.R (hHyp _ hηs) (hHyp _ hη) T hT,
    fun T hT => c5_attains_of_cov_eigen hX (gaussCond0_of_repMatL2 h0) (hcond _ hη) M.R (hHyp _ hη) hT⟩

end Main

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}

/-- `nuisAt_P1L2_56b` for a family satisfying `ass:ellip`, `ass:score`(a). -/
theorem nuisAt_56b {hx : ∀ n, Function.Injective (x n)}
    (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
    {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
    {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (hR : M.R = (P.cov K x M.Δ).toRep Wh (P.DrE M.Δ) (P.D2rE M.Δ) M.Δ P.m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hR𝒰 : ∀ n, M.𝒰 n ⊆ 𝒰 n) (hRH : M.H' ⊆ Hs) (hH' : M.H' ⊆ P.H')
    (h𝒰 : ∀ n, ∀ u ∈ M.𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U)
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    {Hc : Set N}
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ M.E.η₀ ∈ Hc ∧ Hc ⊆ M.H')
    (hHyp : ∀ η ∈ Hc, HypC M.E M.R η) {η : N} (hη : η ∈ Hc) :
    LANAt M.E η ∧ ConvP (Pb M.E η) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧ LamAt M.E η ∧
    (∀ ηs ∈ Hc, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder M.E T ηs ηs →
      ExpandsUnder M.E T η η) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder M.E T η η → AttainsAt M.E T η) := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR hR𝒰 (hHcH.trans hRH))
  have hN : ∀ η ∈ Hc, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hHc.2.2.2 hη))
  exact nuisAt_P1L2_56b (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN (fun η _ n => P.hFη K x M.Δ η n)
    hΓ hΔ hpsd hJ hel hsc hinfo hHc hHyp hη

variable (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`thm:nuislan`(b), `cor:adaptive`(a)-(b), and attainment, at every `η ∈ H`, on the model of a family** (model
norming); see the module docstring. -/
theorem nuisAt_model_56b (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    (hHyp : ∀ η ∈ H, HypC (𝓜).E (𝓜).R η) {η : N} (hη : η ∈ H) :
    LANAt (𝓜).E η ∧ ConvP (Pb (𝓜).E η) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧ LamAt (𝓜).E η ∧
    (∀ ηs ∈ H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder (𝓜).E T ηs ηs →
      ExpandsUnder (𝓜).E T η η) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder (𝓜).E T η η → AttainsAt (𝓜).E T η) := by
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
  exact P.nuisAt_56b (𝓜) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => subset_rfl) subset_rfl subset_rfl (fun _ _ hu => hu) hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo
    (Hc := H) ⟨hHc, hHv, hη₀, hH⟩ hHyp hη

end P1ScoreFamily

end MLEJets.Bridge
