import MLEJets.Bridge.ThmGdperiodicPaper_56b
import MLEJets.Bridge.ExpConvStd_56n
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace MLEJets.Periodic
open Filter Topology Matrix Metric GaussianLean
variable {d p : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
structure PerDesignEv (Pat : PerPattern d p) (Dd : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (h : ℕ → ℝ) :
    Prop where
  distinct : Pat.Distinct
  bdd : Bornology.IsBounded Dd
  frontier_null : MeasureTheory.volume (frontier Dd) = 0
  interior_ne : (interior Dd).Nonempty
  inj : ∀ n, Function.Injective (x n)
  one_le : ∀ᶠ n in atTop, 1 ≤ K n
  h_pos : ∀ n, 0 < h n
  h_zero : Tendsto h atTop (𝓝 0)
  mem : ∀ n j, x n j ∈ Dd
  rep : ∃ (r : ∀ n, Fin (K n) → Fin p) (lam : ∀ n, Fin (K n) → Fin d → ℤ),
    (∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j))) ∧
    ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l

end MLEJets.Periodic
namespace RevJ
open MeasureTheory Filter Topology ProbabilityTheory
theorem tid_shift {F : Type*} [SeminormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → F}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → F} (hX : ∀ n, AEMeasurable (X n) (P n)) (k : ℕ)
    (H : TendstoInDistribution (fun n => X (n + k)) atTop Z (fun n => P (n + k)) ν) :
    TendstoInDistribution X atTop Z P ν :=
  ⟨hX, H.aemeasurable_limit, (tendsto_add_atTop_iff_nat k).1 H.tendsto⟩
end RevJ
namespace MLEJets.Bridge.P1ScoreLocal'
open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic ProbabilityTheory MLEJets.Shared56b MLEJets.MeanE

variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
theorem gdperiodic_ev (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {R : ℝ} (hR : 0 < R)
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hd : 0 < d) (hγd : ∀ a, 2 * P.γ a ≤ d) (Pat : PerPattern d p) {Dd : Set E} {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → E} {h : ℕ → ℝ} (hdes : PerDesignEv Pat Dd K x h)
    -- Assumption C for `Ĩ^per`, with limit `Γ^per`
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    -- (B2) at the truth
    {CB : ℝ} (hB2 : P.B2At_56b P.η0 CB) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe K x hdes.inj Θ Dd (P1ScoreFamily.fieldO Pe K x hdes.inj Dd)
      (P1ScoreFamily.trG Pe K x hdes.inj) (P1ScoreFamily.klG Pe K x hdes.inj) (P1ScoreFamily.klM' Pe K x hdes.inj)
    let Ip : ℕ → N → Fin q → Fin q → ℝ := fun n η a b =>
      Pat.Iper (volume (closure Dd)).toReal (h n) (P.fηL_56b η) (P.gηL_56b η) a b
    let Δh : ℕ → Fin q → ℝ := fun n a => Ip n P.η0 a a ^ (-(1 : ℝ) / 2)
    let ρ : ℕ → Fin q → ℝ := fun n a => Δh n a / M.Δ n a
    let Iη : ℕ → N → Matrix (Fin q) (Fin q) ℝ := fun n η => Pe.IθAt_56b K x hdes.inj n η
    -- (1) information and LAN
    ((∀ a b, Tendsto (fun n => Δh n a * (Iη n P.η0 a b - Ip n P.η0 a b) * Δh n b) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, ∀ u : Fin q → ℝ, p3Loc P.θ0 (M.Δ n) (fun a => ρ n a * u a) = P.θ0 + fun a => Δh n a * u a) ∧
      (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
        ConvP (Pb M.E M.E.η₀) (fun n ω => (M.E.L n (fun a => ρ n a * u n a) M.E.η₀ ω - M.E.L n 0 M.E.η₀ ω) -
          (u n ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) - quad Γ (u n) / 2))) ∧
      ∀ (_hP : ∀ n u, IsProbabilityMeasure (M.E.P n u M.E.η₀)),
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * M.E.Z n M.E.η₀ ω a)) atTop id
          (fun n => M.E.P n 0 M.E.η₀) (multivariateGaussian 0 Γ)) ∧
    -- (2) maximum likelihood and REML
    (P.ScoreC2 →
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
        c * ‖fun a => (θ a - P.θ0 a) / Δh n a‖ ^ 2 - C ≤ P.BnPerL Pat (h n) θ) →
      ∀ (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) (AL : ℝ), 0 ≤ AL →
      (∀ θ ∈ Θ, ∀ ω : E, HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω) → (∀ θ ∈ Θ, ∀ ω : E, ‖Lω θ ω‖ ≤ AL * (1 + ‖ω‖)⁻¹) →
      ∀ (Gω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ)),
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E,
        HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 ω')) (Gω θ a ω) ω) →
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E,
        ‖Gω θ a ω‖ ≤ AL * wN (P.γ a) ‖ω‖ * (1 + ‖ω‖)⁻¹ * Real.exp (P.ℓ θ P.η0 ω)) →
      letI : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n =>
        (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 M.E.η₀
      -- maximum likelihood
      (∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ {P.η0} S → (∀ n, Measurable fun ω => (S n ω).1) →
        AsymptoticStats.ConvP (Pb M.E M.E.η₀) (fun n ω =>
          ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a) -
            Γ⁻¹ *ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a)‖) ∧
        TendstoInDistribution
          (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a))
          atTop id (Pb M.E M.E.η₀) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- REML
      ∀ (r₀ : ℕ) (k : ℕ → ℕ) (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
        (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
        (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n),
        let DM : MeanData K q N r₀ := meanDataOfSpan (m := K) ((Pe.cov K x M.Δ).toCovData hdes.inj (fun _ _ _ _ => Real.exp_pos _) (Pe.DrE M.Δ))
          Xr hXr Ac hspan hk
        ∀ (ξ : Fin r₀ → ℝ) (S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N),
          MaxSel DM.meanExt.LA (fun n => DM.meanExt.Pξ n ξ) M.Uθ {P.η0} S → (∀ n, Measurable fun ω => (S n ω).1) →
          letI : ∀ n, IsProbabilityMeasure (DM.Pξ n ξ) := fun n => MeanData.isProbabilityMeasure_Pξ DM n ξ
          TendstoInDistribution
            (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a))
            atTop id (fun n => DM.Pξ n ξ) (multivariateGaussian 0 Γ⁻¹)) ∧
    -- (3) nuisance: `thm:nuislan` and `thm:indep`
    ∀ H : Set N, IsCompact H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ ball P.η0 R → (∀ η ∈ H, P.B2At_56b η CB) →
      (∀ η ∈ H, ∀ a b, Tendsto (fun n => Δh n a * (Ip n η a b - Ip n P.η0 a b) * Δh n b) atTop (𝓝 0) ∧
        Tendsto (fun n => Δh n a * (Iη n η a b - Ip n P.η0 a b) * Δh n b) atTop (𝓝 0)) ∧
      NuisLan_56b M.E ρ Γ H ∧
      (Dd ⊆ closure (interior Dd) → Indep_56b Pe.μ0 M.E x Dd Pe.Qf ρ Γ H ∧
        ∀ (u0 : Fin q → ℝ) (e0 : N), e0 ∈ H → ∀ (k : ℕ) (u : Fin k → Fin q → ℝ) (ηs : Fin k → N), (∀ j, ηs j ∈ H) →
          ∀ (_hP : ∀ n u η, IsProbabilityMeasure (M.E.P n u η)),
          have := Pe.Qf_prob
          TendstoInDistribution
            (fun n ω => (WithLp.toLp 2 fun j => M.E.L n (fun a => ρ n a * u j a) (ηs j) ω -
              M.E.L n (fun a => ρ n a * u0 a) e0 ω : EuclideanSpace ℝ (Fin k))) atTop
            (fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 fun j =>
              prodLLR_56b Γ (u j) (AsymptoticStats.fieldLogLik Pe.μ0 Dd (Pe.Qf (ηs j))) p -
                prodLLR_56b Γ u0 (AsymptoticStats.fieldLogLik Pe.μ0 Dd (Pe.Qf e0)) p)
            (fun n => M.E.P n (fun a => ρ n a * u0 a) e0)
            ((Pe.Qf e0).prod (multivariateGaussian (WithLp.toLp 2 u0) Γ⁻¹))) := by
  intro Pe M Ip Δh ρ Iη
  obtain ⟨hDi, hDb, hfr, hDint, hx, hK1, hh, hh0, hxD, r, lam, hxe, hfull⟩ := id hdes
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hK1.and (hh0.eventually (ge_mem_nhds one_pos)))
  have hdes' : PerDesign_56b Pat Dd (fun n => K (n + k)) (fun n => x (n + k)) (fun n => h (n + k)) :=
    ⟨hDi, hDb, hfr, hDint, fun n => hx _, fun n => (hk _ (Nat.le_add_left _ _)).1, fun n => hh _,
      fun n => (hk _ (Nat.le_add_left _ _)).2, hh0.comp (tendsto_add_atTop_nat k), fun n => hxD _,
      fun n => r (n + k), fun n => lam (n + k), fun n => hxe _, fun n => hfull _⟩
  have hC' : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h (n + k)), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h (n + k)) P.f0L P.g0L a a := by
    obtain ⟨cA, h1, h2⟩ := hC
    exact ⟨cA, h1, (tendsto_add_atTop_nat k).eventually h2⟩
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := P.thm_gdperiodic_paper_56b hR hΘc hΘcv hΘU hΘ hd hγd Pat hdes' hC' hΓ
    (fun a b => (hW a b).comp (tendsto_add_atTop_nat k)) hB2
  have sh : ∀ {α : Type _} {f : ℕ → α} {l : Filter α}, Tendsto (fun n => f (n + k)) atTop l → Tendsto f atTop l :=
    fun h => (tendsto_add_atTop_iff_nat k).1 h
  have she : ∀ {p : ℕ → Prop}, (∀ᶠ n in atTop, p (n + k)) → ∀ᶠ n in atTop, p n := fun h => by
    obtain ⟨m, hm⟩ := eventually_atTop.1 h
    exact eventually_atTop.2 ⟨m + k, fun n hn => by
      have := hm (n - k) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩
  have hPall : ∀ n u η, IsProbabilityMeasure (M.E.P n u η) := fun n u η =>
    (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u η
  have hXc := CovData.isCovExper_toExper ((Pe.cov K x M.Δ).toCovData hdes.inj (fun _ _ _ _ => Real.exp_pos _) (Pe.DrE M.Δ))
  have hZm : ∀ n η, Measurable (M.E.Z n η) := fun n η => measurable_score_55e hXc n η
  have hLm : ∀ n u η, Measurable (M.E.L n u η) := fun n u η => (covExper_dens_56b hXc n u η).1
  have hZe : ∀ n η, Measurable fun ω => (WithLp.toLp 2 (fun a => ρ n a * M.E.Z n η ω a) : EuclideanSpace ℝ (Fin q)) :=
    fun n η => (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a =>
      (measurable_pi_iff.1 (hZm n η) a).const_mul (ρ n a))
  refine ⟨⟨fun a b => sh (a1 a b), she a2, fun u hu ε hε => sh (a3 (fun n => u (n + k))
      (by obtain ⟨T, hT⟩ := hu; exact ⟨T, fun n => hT _⟩) ε hε), fun hP => ?_⟩, ?_, ?_⟩
  · have := fun n => hP n 0
    exact RevJ.tid_shift (fun n => (hZe n _).aemeasurable) k (a4 fun n u => hP _ _)
  · intro hC2 hID Lω AL hAL hLd hLb Gω hGd hGb
    obtain ⟨b1, b2⟩ := a5 hC2 (by
      obtain ⟨c, C, hc, hE⟩ := hID
      exact ⟨c, C, hc, (tendsto_add_atTop_nat k).eventually hE⟩) Lω AL hAL hLd hLb Gω hGd hGb
    have hsm : ∀ n (v : (EuclideanSpace ℝ (Fin (K n))) → (Fin q → ℝ)), Measurable v → Measurable fun ω =>
        (WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (v ω) a - P.θ0 a) / Δh n a) : EuclideanSpace ℝ (Fin q)) :=
      fun n v hv => (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a =>
        ((((measurable_pi_iff.1 hv a).const_mul (M.Δ n a)).const_add (P.θ0 a)).sub_const (P.θ0 a)).div_const (Δh n a))
    refine ⟨fun Sl hS hSm => ?_, ?_⟩
    · obtain ⟨c1, c2⟩ := b1 (fun n => Sl (n + k)) (hS.comp (tendsto_add_atTop_nat k)) (fun n => hSm _)
      have : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n => hPall n 0 _
      exact ⟨fun ε hε => sh (c1 ε hε), RevJ.tid_shift (fun n => (hsm n _ (hSm n)).aemeasurable) k c2⟩
    · intro r₀ kk Xr hXr Ac hspan hkk DM ξ Sl hS hSm
      have c := b2 r₀ (fun n => kk (n + k)) (fun n => Xr (n + k)) (fun n => hXr _) (fun n => Ac (n + k))
        (fun n => hspan _) (fun n => hkk _) ξ (fun n => Sl (n + k)) (hS.comp (tendsto_add_atTop_nat k)) (fun n => hSm _)
      have : ∀ n, IsProbabilityMeasure (DM.Pξ n ξ) := fun n => MeanData.isProbabilityMeasure_Pξ DM n ξ
      exact RevJ.tid_shift (fun n => (hsm n _ (hSm n)).aemeasurable) k c
  · intro H hHc hη₀ hH hHR hBH
    obtain ⟨d1, d2, d3⟩ := a6 H hHc hη₀ hH hHR hBH
    refine ⟨fun η hη a b => ⟨sh (d1 η hη a b).1, sh (d1 η hη a b).2⟩, fun η hη => ?_, fun hDc => ?_⟩
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := d2 η hη
      refine ⟨⟨fun a b => sh (e1 a b), fun a b => sh (e2 a b)⟩, ⟨fun u hu ε hε => sh (e3 (fun n => u (n + k))
        (by obtain ⟨T, hT⟩ := hu; exact ⟨T, fun n => hT _⟩) ε hε), fun hP => ?_⟩, fun ε hε => sh (e5 ε hε)⟩
      have := fun n => hP n 0
      exact RevJ.tid_shift (fun n => (hZe n _).aemeasurable) k (e4 fun n u => hP _ _)
    · obtain ⟨⟨f1, f2, f3⟩⟩ := And.intro (d3 hDc) trivial
      have hfd := fun n => measurable_fieldData x n
      have hE : ExpConv_56b Pe.μ0 M.E x Dd Pe.Qf H ρ id Γ := by
        intro kk u ηs hηs
        obtain ⟨g1, g2⟩ := f3 kk u ηs hηs
        exact ⟨RevJ.tid_shift (fun n => ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
          (hLm n _ (ηs j)).comp (hfd n))).aemeasurable) k g1, fun j => ⟨fun A hA => sh ((g2 j).1 (fun n => A (n + k)) (hA.comp (tendsto_add_atTop_nat k))),
            fun A hA => sh ((g2 j).2 (fun n => A (n + k)) (hA.comp (tendsto_add_atTop_nat k)))⟩⟩
      have hHR' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
      refine ⟨⟨fun η hη => ⟨(f1 η hη).1, fun ε hε => sh ((f1 η hη).2.1 ε hε),
        fun A hA => sh ((f1 η hη).2.2.1 (fun n => A (n + k)) (hA.comp (tendsto_add_atTop_nat k))),
        fun A hA => sh ((f1 η hη).2.2.2 (fun n => A (n + k)) (hA.comp (tendsto_add_atTop_nat k)))⟩,
        ⟨fun u s V C hV hb => sh (f2.1 u s V C hV hb), fun kk ηs hηs => ?_⟩, hE⟩, fun u0 e0 he0 kk u ηs hηs hP =>
          Pe.expConv_standard_model hx hDb hHR' hΓ hE hP u0 e0 he0 kk u ηs hηs⟩
      exact RevJ.tid_shift (fun n => (AsymptoticStats.measurable_scoreLikVec
        (fun a => ((measurable_pi_iff.1 (hZm n _) a).comp (hfd n)).const_mul _)
        (fun j => (hLm n _ (ηs j)).comp (hfd n))).aemeasurable) k (f2.2 kk ηs hηs)
end MLEJets.Bridge.P1ScoreLocal'
