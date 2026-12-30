import MLEJets.Bridge.CorRemlLaw51t
import MLEJets.Bridge.P1L2Mle
import MLEJets.Bridge.ThmGdmleB2_53y

/-!
# Expansion under every `P_{ϑ₀,η}` and limit law, for an arbitrary sequence `T`

* `P1ScoreFamily.expandAttain_model_55e`: on the Part 1 model of a family, for every `η ∈ H`: a sequence `T` (no
  measurability) with `T = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` satisfies `T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`
  (`thm:lk-main`(c2)-(c5)), and a sequence with the latter expansion attains the bound at `η` (`AttainsAt`).
  It extends `attainsAt_η₀_P1Score_model` (51t, `η = η₀`).
* `measurable_score_55e`: the scores `Zₙ(η)` are measurable (`Σ⁻¹`-quadratic forms of the data).
* `ml_renorm_all_55e` (general): `ml_renorm_at_53y` with the expansion for EVERY `T`, no measurability; the tightness
  of `T` comes from that of the canonical measurable sequence `Γₙ⁻¹Zₙ(η)`. Measurability of `T` is a premise of the limit
  law only (review item M-2).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.MeanE

/-- The scores of Gaussian covariance data are measurable functions of the data. -/
theorem measurable_score_55e {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} (hX : IsCovExper X C) (n : ℕ) (η : N) : Measurable (X.Z n η) := by
  rw [hX.Z_eq]
  refine measurable_pi_iff.2 fun a => ?_
  unfold CovData.score
  exact ((AsymptoticStats.measurable_quadForm _).sub_const _).div_const _

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- Expansion and attainment at every `η ∈ Hc`, Part 1 covariance data, `L²` route. -/
theorem expandAttain_P1L2_55e (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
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
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin q → ℝ, ExpandsUnder M.E T M.E.η₀ M.E.η₀ →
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
  exact ⟨fun T hT => c5_of_cov_eigen hX (hcond _ hHc.2.2.1) (hcond _ hη) M.R (hHyp _ hHc.2.2.1) (hHyp _ hη) T hT,
    fun T hT => c5_attains_of_cov_eigen hX (gaussCond0_of_repMatL2 h0) (hcond _ hη) M.R (hHyp _ hη) hT⟩

end Main

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}

/-- `expandAttain_P1L2_55e` for a family satisfying `ass:ellip`, `ass:score`(a). -/
theorem expandAttain_55e {hx : ∀ n, Function.Injective (x n)}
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
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder M.E T M.E.η₀ M.E.η₀ →
      ExpandsUnder M.E T η η) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder M.E T η η → AttainsAt M.E T η) := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR hR𝒰 (hHcH.trans hRH))
  have hN : ∀ η ∈ Hc, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hHc.2.2.2 hη))
  exact expandAttain_P1L2_55e (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN (fun η _ n => P.hFη K x M.Δ η n)
    hΓ hΔ hpsd hJ hel hsc hinfo hHc hHyp hη

variable (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **Expansion under `P_{ϑ₀,η}` and attainment at `η`, on the model of a family**; see the module docstring. -/
theorem expandAttain_model_55e (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    (hHyp : ∀ η ∈ H, HypC (𝓜).E (𝓜).R η) {η : N} (hη : η ∈ H) :
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ, ExpandsUnder (𝓜).E T (𝓜).E.η₀ (𝓜).E.η₀ →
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
  exact P.expandAttain_55e (𝓜) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => subset_rfl) subset_rfl subset_rfl (fun _ _ hu => hu) hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo
    (Hc := H) ⟨hHc, hHv, hη₀, hH⟩ hHyp hη

end P1ScoreFamily

end MLEJets.Bridge

namespace MLEJets.MlRenormR55e

open MeasureTheory Filter Topology Matrix AsymptoticStats ProbabilityTheory MLEJets.MlRenormR53y

open GaussianLean.Skeleton.LK in
/-- **Expansion and limit law in a rescaled diagonal norming, under `P_{ϑ₀,η}`, for every sequence** `u` expanding as
`Γₙ(η₀)⁻¹Zₙ(η) + o_P(1)`: the expansion in the norming `Δ/ρ` needs no measurability of `u`; the limit law holds if `u`
is measurable. Also the tightness of `Zₙ(η)`. -/
theorem ml_renorm_all_55e {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} (E : Exper Ω q N)
    (η : N) (hP : ∀ n v, IsProbabilityMeasure (E.P n v η))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (hΓn : Tendsto (fun n => E.Γ n E.η₀) atTop (𝓝 Γ)) (hΓη : Tendsto (fun n => E.Γ n η) atTop (𝓝 Γ))
    (hZm : ∀ n, Measurable (E.Z n η)) (hatt : ∀ T : ∀ n, Ω n → Fin q → ℝ, ExpandsUnder E T η η → AttainsAt E T η)
    (u : ∀ n, Ω n → Fin q → ℝ) (hexp : ExpandsUnder E u η η) :
    letI : ∀ n, IsProbabilityMeasure (Pb E η n) := fun n => hP n 0
    AsymptoticStats.ConvP (Pb E η)
      (fun n ω => ‖(fun a => ρ n a * u n ω a) - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * E.Z n η ω a)‖) ∧
    ((∀ n, Measurable (u n)) →
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * u n ω a)) atTop id (Pb E η)
        (multivariateGaussian 0 Γ⁻¹)) := by
  have : ∀ n, IsProbabilityMeasure (Pb E η n) := fun n => hP n 0
  -- the canonical sequence `Γₙ⁻¹Zₙ(η)` is tight
  set T₀ : ∀ n, Ω n → Fin q → ℝ := fun n ω => (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n η ω
  have hT₀m : ∀ n, Measurable (T₀ n) := fun n =>
    measurable_pi_iff.2 fun a => by
      simp only [T₀, Matrix.mulVec, dotProduct]
      exact Finset.measurable_fun_sum _ fun b _ => ((measurable_pi_iff.1 (hZm n) b).const_mul _)
  have hT₀ : ExpandsUnder E T₀ η η := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => Eq.symm ?_
    have : {ω | ε ≤ |‖T₀ n ω - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n η ω‖|} = ∅ := by
      ext ω; simp [T₀, hε]
    rw [this, measure_empty]
  have hAB := hatt T₀ hT₀ (fun n v => hP n v) (fun n => (hT₀m n).aemeasurable) id Γ strictMono_id hΓη hΓ
  have h0 := hAB 0
  simp only [sub_zero] at h0
  have hT₀b : ∀ a, AsymptoticStats.BddP (Pb E η) (fun n ω => T₀ n ω a) := by
    intro a
    have hb := AsymptoticStats.bddP_norm_of_tendstoInDistribution h0
    refine hb.of_abs_le fun n ω => ?_
    rw [abs_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (T₀ n ω)) a
  have hub : ∀ a, AsymptoticStats.BddP (Pb E η) (fun n ω => u n ω a) := by
    intro a
    have hw : AsymptoticStats.ConvP (Pb E η) (fun n ω => u n ω a - T₀ n ω a) :=
      (convP_norm_iff.1 (show AsymptoticStats.ConvP (Pb E η) (fun n ω => ‖u n ω - T₀ n ω‖) from hexp)) a
    refine (hw.add_bddP (hT₀b a)).of_abs_le fun n ω => le_of_eq ?_
    congr 1; ring
  exact ⟨convP_renorm_53y (P := Pb E η) (Z := fun n ω => E.Z n η ω) hΓn
      (isUnit_iff_ne_zero.2 hΓ.det_pos.ne') hρ hexp hub,
    fun hm => (ml_renorm_at_53y E η hP hΓ hρ hΓn hΓη u hm hexp (hatt u hexp)).2⟩

end MLEJets.MlRenormR55e
