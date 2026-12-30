import MLEJets.Bridge.NuisPkg_56b
import MLEJets.Bridge.P1GenlanLam

/-!
# The packages of `NuisPkg_56b` on the Part 1 model; `cor:field`, score part

* **`P1ScoreFamily.nuisModel_56b`**: on the model `P.model K x hx Θ D O …` of a family satisfying `ass:ellip`,
  `ass:score`(a) and under `ass:info`, `H ⊆ H'` compact containing `η₀` (not necessarily convex: a
  polytope between `H` and the open convex `H'` is used), `Γₙ(η₀) → Γ ≻ 0` and any renorming `ρₙ → 1`: the conclusions of `thm:nuislan`,
  `thm:indep` (if the points become dense in `D`), `cor:adaptive`(a)-(b) (`NuisLan_56b`, `Indep_56b`, `Adapt_56b`).
* **`P1ScoreFamily.fieldSub_56b`** (`cor:field`, first sentence): `Zₙ(η₀)` asymptotically independent of every
  functional of the field on `D`, and along every subsequence with `Γₙ → Γ ≻ 0` the joint convergence with the
  likelihood ratios and the convergence of the experiments to `N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_D`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Shared56b GaussianLean.Density
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv)

/-- The laws of Gaussian covariance data are given by the likelihood ratio `exp Lₙ(u,η)` with respect to `P₀`. -/
theorem covExper_dens_56b {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} (hX : IsCovExper X C) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    Measurable (X.L n u η) ∧
      X.P n u η = (X.P n 0 X.η₀).withDensity fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω)) := by
  have hS0 := C.Sig_pd n 0 C.η₀
  have hS1 := C.Sig_pd n u η
  have hL : X.L n u η = fun y => Real.log (mvGaussianPDFReal (C.Sig n u η) y / mvGaussianPDFReal (C.Sig n 0 C.η₀) y) := by
    rw [hX.L_eq]; rfl
  refine ⟨?_, ?_⟩
  · rw [hL]
    exact ((measurable_mvGaussianPDFReal _).div (measurable_mvGaussianPDFReal _)).log
  · rw [hX.P_eq, hX.P_eq, hX.η₀_eq, multivariateGaussian_eq_withDensity_ratio hS0 hS1, hL]
    congr 1; funext y
    rw [Real.exp_log (div_pos (mvGaussianPDFReal_pos hS1 y) (mvGaussianPDFReal_pos hS0 y))]

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- The model-norming facts at every `η` of a compact convex `H`. -/
theorem modelFacts_56b (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') :
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
    (∀ η ∈ H, LANAt (𝓜).E η) ∧
    (∀ η ∈ H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ,
      ExpandsUnder (𝓜).E T η η → AttainsAt (𝓜).E T η) ∧
    (∀ η ∈ H, FieldEquiv P.μ0 Dset (P.Qf η)) ∧
    ((𝓜).Dense → P1FieldIndep P.μ0 (𝓜).E x Dset ∧ ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => EuclideanSpace ℝ (Fin d) → ℝ) (fun _ => gaussianField P.μ0)
      (fun n y => (𝓜).E.L n 0 η (fieldData x n y) - fieldLogLik P.μ0 Dset (P.Qf η) y)) := by
  have hinfo' : InfoAss (P.model K x hx Θ Dset (P.fieldOt K x hx Dset) trE2 kl₁ kl₂) := hinfo
  have hF := P.fieldThm_t hx hD hxD hK hΘ hΘU hKt hγd hinfo'
  have hlan := genlan_P1Score_model P hx hD hxD hK hΘ hΘU hF hKt hγd hinfo' (H₂ := H) (Hc := H)
    ⟨hHc, hHv, subset_rfl, hH⟩ hη₀
  -- the hypotheses `HypC` at every `η ∈ H`
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hHyp : ∀ η ∈ H, HypC (𝓜).E (𝓜).R η := by
    have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
    have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
    have hnorm := info_norming (𝓜) hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _) hJ hinfo
    have hV := P.verifyLemma_model hx (O := O) (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) hD hxD hK hΘ hΘU
    exact hypC_of_verify (𝓜) hV P.ellipP P.scoreP hnorm (H := H) (Hc := H) ⟨hHc, hHv, subset_rfl, hH⟩ hη₀
  have hA := fun η (hη : η ∈ H) => P.nuisAt_model_56b hx (O := O) (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) hD hxD hK
    hΘ hΘU hKt hγd hinfo hHc hHv hη₀ hH hHyp hη
  have he : ∀ η ∈ H, FieldEquiv P.μ0 Dset (P.Qf η) := fun η hη => P.fieldEquiv hD (hH hη)
  refine ⟨hlan.2.1, fun η hη => (hA η hη).1, fun η hη => (hA η hη).2.2.2.2, he,
    fun hDense => ⟨(hlan.2.2 hDense).1, fun η hη => ?_⟩⟩
  have hfd := P1ScoreFamily.dense_of hK hxD hDense
  have := P.Qf_prob η
  refine convP_congr_ae (fun n => ?_) (AsymptoticStats.field_lk_i_convP P.μ0 Dset (fun n => fieldDesign (x n))
    hfd.subset hfd.2 (P.Qf η) (he η hη))
  filter_upwards [P.L_eq_field hx n η] with y h1
  show _ = (P.expE K x hx).L n 0 η (fieldData x n y) - _
  rw [h1]

/-- A compact `H ⊆ H'`, `H'` open convex, lies in a compact convex subset of `H'` (a polytope). -/
theorem hull_56b [FiniteDimensional ℝ N] (hHo : IsOpen P.H') {H : Set N} (hHc : IsCompact H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') : ∃ Hc : Set N, IsCompact Hc ∧ Convex ℝ Hc ∧ P.η0 ∈ Hc ∧ Hc ⊆ P.H' ∧ H ⊆ Hc := by
  -- finitely many simplices with vertices in `H'` cover `H`
  have hloc : ∀ y ∈ H, ∃ F : Finset N, (F : Set N) ⊆ P.H' ∧ convexHull ℝ (F : Set N) ∈ 𝓝 y := by
    intro y hy
    obtain ⟨F, h1, h2⟩ := (convex_singleton y).exists_subset_interior_convexHull_finset_of_isCompact
      isCompact_singleton (by rw [hHo.mem_nhdsSet]; exact singleton_subset_iff.2 (hH hy))
    exact ⟨F, (subset_convexHull ℝ _).trans h2, mem_interior_iff_mem_nhds.1 (h1 rfl)⟩
  choose! F hF hFn using hloc
  obtain ⟨T, hT, hcov⟩ := hHc.elim_nhds_subcover (fun y => convexHull ℝ (F y : Set N)) hFn
  classical
  set G : Finset N := T.biUnion F
  have hG : (G : Set N) ⊆ P.H' := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
    exact hF y (hT y hy) hzy
  have hHG : H ⊆ convexHull ℝ (G : Set N) := fun z hz => by
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
    exact convexHull_mono (fun w hw => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)) hzy
  exact ⟨convexHull ℝ (G : Set N), G.finite_toSet.isCompact_convexHull ℝ, convex_convexHull ℝ _, hHG hη₀,
    convexHull_min hG P.H'_convex, hHG⟩

/-- **The conclusions of `thm:nuislan`, `thm:indep`, `cor:adaptive`(a)-(b) on the Part 1 model**, in any norming
`ρₙΔₙ`, `ρₙ → 1`, with the limit `Γ`; see the module docstring. -/
theorem nuisModel_56b [FiniteDimensional ℝ N] (hHo : IsOpen P.H') (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    {H : Set N} (hHc : IsCompact H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => (𝓜).E.Γ n (𝓜).E.η₀) atTop (𝓝 Γ))
    {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) :
    NuisLan_56b (𝓜).E ρ Γ H ∧ ((𝓜).Dense → Indep_56b P.μ0 (𝓜).E x Dset P.Qf ρ Γ H) ∧ Adapt_56b (𝓜).E ρ Γ H := by
  obtain ⟨Hc, h1, h2, h3, h4, hHH⟩ := P.hull_56b hHo hHc hη₀ hH
  obtain ⟨hc, hLAN, hatt, he, hfld⟩ := P.modelFacts_56b hx hD hxD hK hΘ hΘU hKt hγd hinfo h1 h2 h3 h4
  have hX := CovData.isCovExper_toExper ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (P.DrE (P.Δn K x hx)))
  refine pkg_mono_56b hHH (nuisPkg_56b (μ := P.μ0) (t := x) (D := Dset) (Qf := P.Qf) h3
    (fun n u η => ?_) (P.law0 K x hx) (fun n u η => (covExper_dens_56b hX n u η).2)
    (fun n u η => (covExper_dens_56b hX n u η).1) (fun n η => measurable_score_55e hX n η) hc hLAN hatt P.Qf_prob
    he hfld hΓ hΓn hρ)
  exact hX.isProbabilityMeasure_all n u η

/-- **`cor:field`, first sentence, on the Part 1 model** (`ass:ellip`, `ass:score`(a), `ass:info`, points dense in
`D`): the score `Zₙ(η₀)` is asymptotically independent of every bounded functional of the field on `D`, and along every
subsequence `φ` on which `Γₙ → Γ ≻ 0` the vector `(Zₙ(η₀), Lₙ(η₁), …)` converges jointly to `(Z, L(η₁), …)` with
`Z ~ N(0,Γ)` independent of the field, and the experiments `(P_{ϑ₀+Δₙu,η} : u, η ∈ H)` converge to
`(N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_D)`. -/
theorem fieldSub_56b [FiniteDimensional ℝ N] (hHo : IsOpen P.H') (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜)) (hDense : (𝓜).Dense)
    {H : Set N} (hHc : IsCompact H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') :
    P1FieldIndep P.μ0 (𝓜).E x Dset ∧
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ Γ : Matrix (Fin q) (Fin q) ℝ, Γ.PosDef →
      Tendsto (fun i => (𝓜).E.Γ (φ i) (𝓜).E.η₀) atTop (𝓝 Γ) →
      (∀ (k : ℕ) (ηs : Fin k → N), (∀ j, ηs j ∈ H) →
        TendstoInDistribution
          (fun i y => scoreLikVec ((𝓜).E.Z (φ i) (𝓜).E.η₀ (fieldData x (φ i) y))
            (fun j => (𝓜).E.L (φ i) 0 (ηs j) (fieldData x (φ i) y)))
          atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik P.μ0 Dset (P.Qf (ηs j)) p.1))
          (fun _ => gaussianField P.μ0) ((gaussianField P.μ0).prod (multivariateGaussian 0 Γ))) ∧
      ExpConv_56b P.μ0 (𝓜).E x Dset P.Qf H (fun _ _ => 1) φ Γ := by
  obtain ⟨Hc, h1, h2, h3, h4, hHH⟩ := P.hull_56b hHo hHc hη₀ hH
  obtain ⟨hc, hLAN, hatt, he, hfld⟩ := P.modelFacts_56b hx hD hxD hK hΘ hΘU hKt hγd hinfo h1 h2 h3 h4
  obtain ⟨hind, hL⟩ := hfld hDense
  have hX := CovData.isCovExper_toExper ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (P.DrE (P.Δn K x hx)))
  have hP : ∀ n u η, IsProbabilityMeasure ((𝓜).E.P n u η) := fun n u η =>
    hX.isProbabilityMeasure_all n u η
  refine ⟨hind, fun φ hφ Γ hΓ hΓn => ⟨fun k ηs hηs => ?_, ?_⟩⟩
  · have h := score_lik_joint_56b (Qf := P.Qf) (ρ := fun _ _ => 1) hind (fun n => measurable_score_55e hX n _)
      hφ.tendsto_atTop hΓ.posSemidef hΓn (fun _ => tendsto_const_nhds) ηs
      (fun n j => (covExper_dens_56b hX n 0 (ηs j)).1) (fun j => hL _ (hHH (hηs j)))
    simpa only [one_mul] using h
  · refine expConv_56b hind (fun n => measurable_score_55e hX n _) hP (P.law0 K x hx)
      (fun n u η => (covExper_dens_56b hX n u η).2) (fun n u η => (covExper_dens_56b hX n u η).1) hφ.tendsto_atTop hΓ
      hΓn (fun _ => tendsto_const_nhds) P.Qf_prob (fun η hη => he η (hHH hη)) (fun η hη => hL η (hHH hη))
      fun η hη u => ?_
    have hη' := hHH hη
    have hlan := lan_at_truth_56b (hc η hη').2.2 (hc η hη').2.1 (ρ := fun _ _ => 1) (fun _ => tendsto_const_nhds) u
      (V := fun n => quad ((𝓜).E.Γ n η) u / 2) (by
        have := hLAN η hη' (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩
        simpa only [one_mul] using this)
    -- `quad(Γ_{φ i}(η), u) → quad(Γ, u)`
    have hΓη : Tendsto (fun i => (𝓜).E.Γ (φ i) η) atTop (𝓝 Γ) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
        have h := (((hc η hη').1 i j).comp hφ.tendsto_atTop).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn i) j)
        rw [zero_add] at h
        exact h.congr fun n => by simp
    have hq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => quad M u / 2 := by unfold quad; fun_prop
    have hdet : Tendsto (fun i => quad Γ u / 2 - quad ((𝓜).E.Γ (φ i) η) u / 2) atTop (𝓝 0) := by
      have h := ((hq.tendsto Γ).comp hΓη).const_sub (quad Γ u / 2)
      rw [sub_self] at h
      exact h
    have hsub : AsymptoticStats.ConvP (Ω := fun i => EuclideanSpace ℝ (Fin (K (φ i))))
        (fun i => (𝓜).E.P (φ i) 0 (𝓜).E.η₀) (fun i ω => ((𝓜).E.L (φ i) (fun a => 1 * u a) η ω -
          (𝓜).E.L (φ i) 0 η ω) - (u ⬝ᵥ (fun a => 1 * (𝓜).E.Z (φ i) (𝓜).E.η₀ ω a) -
            quad ((𝓜).E.Γ (φ i) η) u / 2)) := fun ε hε => (hlan ε hε).comp hφ.tendsto_atTop
    refine (hsub.add (AsymptoticStats.ConvP.of_tendsto hdet)).of_abs_le fun i ω => le_of_eq ?_
    congr 1; ring

end P1ScoreFamily

end MLEJets.Bridge
