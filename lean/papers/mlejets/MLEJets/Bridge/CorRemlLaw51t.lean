import MLEJets.Bridge.P1GenlanLam
import MLEJets.Bridge.P1RemlF2

/-!
# `cor:reml`, the limit-law sentence ("Hence ... `N(0,Γ⁻¹)` whatever `ξ`")

`cor_reml_paper_F2` gives the expansion `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)` under every `ξ` for the REML and
the profile maximisers. The corollary then claims: along every subsequence on which `Γₙ → Γ`, the rescaled error has
the limit `N(0,Γ⁻¹)` whatever `ξ`. Here:

* `attainsAt_η₀_P1L2_wN`, `P1ScoreFamily.attainsAt_η₀_P1Score`, `attainsAt_η₀_P1Score_model`: on the Part 1 model,
  **every** sequence `T` with `ExpandsUnder E T η₀ η₀` attains the bound at the truth (`AttainsAt`), from
  `GaussCond0` (built as in `genlam_P1L2_wN`) and `attainsAt_of_cov` (the `c1` premise is trivial at `η₀`);
* `MeanData.tendstoInDistribution_shift`: transport of a limit law through `Pξ = P₀ ∘ (Mξ + ·)⁻¹`;
* `P1ScoreLocal'.cor_reml_law_paper_51t`: for the REML and the profile maximisers (nuisance fixed at `η* ∈ H` or
  maximised over `H`), with a measurable `ϑ`-component, under every `ξ`, along every subsequence with
  `Γ_{φk} → Γ ≻ 0`: `Δ⁻¹(ϑ̂-ϑ₀) ⇒ N(0,Γ⁻¹)` under `P_ξ`, from the hypotheses of `cor_reml_paper_F2` only.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.MeanE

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

/-- **Attainment at the truth for every expanding sequence**, Part 1 covariance data, `L²` route: with the
hypotheses of `genlam_P1L2_wN` (for `H₂ = {η₀}`), every `T` with `Tₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` attains the
bound at `η₀`. -/
theorem attainsAt_η₀_P1L2_wN (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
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
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ M.E.η₀ ∈ Hc ∧ Hc ⊆ M.H') :
    ∀ T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin q → ℝ, ExpandsUnder M.E T M.E.η₀ M.E.η₀ →
      AttainsAt M.E T M.E.η₀ := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have I := hmain Hc hHc.1 hHc.2.1 hHc.2.2.1 hHc.2.2.2 hel hsc hnorm
  have hC0 : C.η0 ∈ Hc := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hHc.2.2.1
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens (l2Rep_HW hγ' _) hN
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hdri := integrable_dSig_of_dom DrE hdrm hdom
  have hc0 := hC _ hC0
  have h0 := paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC
  have g0 := gaussCond0_of_repMatL2 h0
  intro T hT
  have hlan := g0.lan
  have hlind := g0.hnorm
  rw [← hX.η₀_eq] at hlan hlind
  exact attainsAt_of_cov hX hlan hlind (fun i j => by simp) hT

end Main

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {hx : ∀ n, Function.Injective (x n)}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
  {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **Attainment at the truth for every expanding sequence**, for a family satisfying `ass:ellip`, `ass:score`(a)
(`attainsAt_η₀_P1L2_wN` with the family-side inputs of `genlam_P1Score`). -/
theorem attainsAt_η₀_P1Score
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
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ M.E.η₀ ∈ Hc ∧ Hc ⊆ M.H') :
    ∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder M.E T M.E.η₀ M.E.η₀ →
      AttainsAt M.E T M.E.η₀ := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR hR𝒰 (hHcH.trans hRH))
  have hN : ∀ η ∈ Hc, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hHc.2.2.2 hη))
  exact attainsAt_η₀_P1L2_wN (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN hΓ hΔ hpsd hJ hel hsc hinfo hHc

end P1ScoreFamily

section AttModel

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **Attainment at the truth for every expanding sequence, on the model of a family** (`ass:ellip`,
`ass:score`(a), bounded design, `2γ_a ≤ d`, `ass:info`; links as in `genlam_P1Score_model`). -/
theorem attainsAt_η₀_P1Score_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜)) (hη₀ : P.η0 ∈ P.H') :
    ∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder (𝓜).E T (𝓜).E.η₀ (𝓜).E.η₀ →
      AttainsAt (𝓜).E T (𝓜).E.η₀ := by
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
  exact P.attainsAt_η₀_P1Score (𝓜) (K := K) (x := x) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => subset_rfl) subset_rfl subset_rfl (fun _ _ hu => hu) hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo
    (Hc := {P.η0}) ⟨isCompact_singleton, convex_singleton _, rfl, singleton_subset_iff.2 hη₀⟩

end AttModel

/-- The data laws `Pξ = N(Mξ, Σ₀)` are probability measures. -/
instance MeanData.isProbabilityMeasure_Pξ {m : ℕ → ℕ} {q : ℕ} {N : Type*} {r₀ : ℕ} (D : MeanData m q N r₀)
    (n : ℕ) (ξ : Fin r₀ → ℝ) : IsProbabilityMeasure (D.Pξ n ξ) := by
  unfold MeanData.Pξ; infer_instance

/-- **A limit of uniformly coercive symmetric matrices is positive definite**: if `Aₖ` is symmetric,
`c xᵀx ≤ xᵀAₖx` eventually (`c > 0`) and `Aₖ → Γ`, then `Γ ≻ 0`. (Used to derive `Γ ≻ 0` from `ass:info`.) -/
theorem posDef_of_tendsto_coercive {q : ℕ} {A : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hsymm : ∀ᶠ k in atTop, (A k).IsSymm) (hlim : Tendsto A atTop (𝓝 Γ))
    (hc : ∃ c > (0 : ℝ), ∀ᶠ k in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ quad (A k) x) : Γ.PosDef := by
  obtain ⟨c, hc0, hev⟩ := hc
  have hT : Tendsto (fun k => (A k)ᵀ) atTop (𝓝 Γᵀ) :=
    (Continuous.tendsto (continuous_id.matrix_transpose) Γ).comp hlim
  have hsym : Γᵀ = Γ := by
    refine tendsto_nhds_unique (hT.congr' ?_) hlim
    filter_upwards [hsymm] with k hk
    exact hk
  have hherm : Γ.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  have hq : Tendsto (fun k => quad (A k) x) atTop (𝓝 (quad Γ x)) := by
    have hquadc : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => quad M x := by
      unfold quad; fun_prop
    exact (hquadc.tendsto Γ).comp hlim
  have hle : c * (x ⬝ᵥ x) ≤ quad Γ x :=
    ge_of_tendsto hq (hev.mono fun k hk => hk x)
  have hxx : 0 < x ⬝ᵥ x := by
    have : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    rw [this]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      exact hx (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i))
  have : 0 < quad Γ x := lt_of_lt_of_le (mul_pos hc0 hxx) hle
  simpa [quad] using this

section RemlLaw

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`cor:reml`, limit law "whatever `ξ`"** (fixed design, known smoothness, no noise), from the hypotheses of
`cor_reml_paper_F2` only: for the REML and the profile maximisers (nuisance fixed at `η* ∈ H` or maximised over `H`)
with a measurable `ϑ`-component, under every mean coefficient `ξ`, along every subsequence `φ` on which
`Γ_{φk} → Γ ≻ 0`, the rescaled error `Δ⁻¹(ϑ̂-ϑ₀)` converges in law under `P_ξ` to `N(0,Γ⁻¹)`, the bound of the model
with known mean (`Γ ≻ 0` follows from `ass:info`). (Regularity is not claimed, as in the paper.) -/
theorem cor_reml_law_paper_51t (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) (𝓜).Uθ H₁ S → (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
          Tendsto (fun k => (𝓜).E.Γ (φ k) (𝓜).E.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => D.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro H₁ hH₁ ξ G hG S hS hSm φ Γ hφ hΓ
  have hΓpd : Γ.PosDef := by
    refine posDef_of_tendsto_coercive (A := fun k => (𝓜).E.Γ (φ k) (𝓜).E.η₀)
      (Eventually.of_forall fun k => ?_) hΓ ?_
    · rw [show (𝓜).E.Γ (φ k) (𝓜).E.η₀ = _ from (CovData.isCovExper_toExper _).isGaussianExper.Γ_eq (φ k)]
      exact AsymptoticStats.gInfo_transpose _ (φ k)
    · obtain ⟨c, hc, hev⟩ := hinfo.2.1
      exact ⟨c, hc, hφ.tendsto_atTop.eventually hev⟩
  have hexp := cor_reml_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo D hDC hid hH hHR hηs
    H₁ hH₁ ξ G hG S hS
  set T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ := fun n Y => (S n (D.shift n ξ Y)).1 with hTdef
  have hP0 : (fun n => (𝓜).E.P n 0 (𝓜).E.η₀) = fun n => D.Pξ n 0 := by
    funext n; rw [D.Pξ_zero, hDC]; rfl
  have hmap : (fun n => D.Pξ n ξ) = fun n => (D.Pξ n 0).map (D.shift n ξ) :=
    funext fun n => D.Pξ_eq_map n ξ
  have hT : ExpandsUnder (𝓜).E T (𝓜).E.η₀ (𝓜).E.η₀ := by
    have h1 : ConvP (fun n => (D.Pξ n 0).map (D.shift n ξ))
        (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)‖) := by
      rw [← hmap]; exact hexp
    have h2 := (convP_map_iff (fun n => D.shift n ξ)).1 h1
    show ConvP (fun n => (𝓜).E.P n 0 (𝓜).E.η₀) _
    rw [hP0]
    have e : (fun n ω => ‖(S n (D.shift n ξ ω)).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ
        (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ (D.shift n ξ ω))‖) =
        fun n Y => ‖T n Y - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ Y‖ := by
      funext n Y
      simp [hTdef, MeanData.meanExt_noise, MeanData.shift_apply]
    rw [e] at h2
    exact h2
  have hη₀ : (Pe).η0 ∈ (Pe).H' := by
    have h := hid.2.2.2.1
    exact ⟨hH h, hHR h⟩
  have hatt := attainsAt_η₀_P1Score_model (Pe) hx (Θ := Θ) (Dset := Dset)
    (O := P1ScoreFamily.fieldO (Pe) K x hx Dset) (trE2 := P1ScoreFamily.trG (Pe) K x hx)
    (kl₁ := P1ScoreFamily.klG (Pe) K x hx) (kl₂ := P1ScoreFamily.klM' (Pe) K x hx) hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hη₀ T hT
  have hTm : ∀ n, AEMeasurable (T n) ((𝓜).E.P n 0 (𝓜).E.η₀) := fun n =>
    ((hSm n).comp (D.shift n ξ).measurable).aemeasurable
  have hb := hatt (fun n u => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u _) hTm φ Γ hφ hΓ hΓpd 0
  have e2 : (fun k => (𝓜).E.P (φ k) (0 : EuclideanSpace ℝ (Fin q)).ofLp (𝓜).E.η₀) = fun k => D.Pξ (φ k) 0 :=
    funext fun k => congrFun hP0 (φ k)
  have h3 : TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
      (fun k => (D.Pξ (φ k) 0).map (D.shift (φ k) ξ)) (multivariateGaussian 0 Γ⁻¹) := by
    refine (tendstoInDistribution_map_equiv_iff (fun k => D.shift (φ k) ξ)).2 ?_
    simp only [e2, sub_zero] at hb
    exact hb
  convert h3 using 1
  exact funext fun k => D.Pξ_eq_map (φ k) ξ

end RemlLaw

end MLEJets.Bridge
