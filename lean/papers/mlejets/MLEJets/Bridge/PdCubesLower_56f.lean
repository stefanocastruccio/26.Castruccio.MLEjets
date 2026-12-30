import MLEJets.Bridge.PdLowerTools_56f
import MLEJets.Bridge.PdReduce_56f
import MLEJets.Bridge.PdClose_56f
import MLEJets.Bridge.PdGram_56f

/-!
# the lower bound of `prop:density`(b) by the test vectors of the cubes

* **`cubes_lower_56f`**: for the cubes, tapers and `ρ_{i-}` of `pd_cubes_56f`: for every `ζ > 0`, eventually, for all `v`,
  `(1-η)²(1+η)⁻⁴∑_i{(1-η)(J_n(ρ_{i-};v) - 2ζJ_n(v)) - η⁻¹ζJ_n(v)} ≤ ϖ(1+η)³(1-η)⁻¹·2vᵀI_nv`, `J_n(ϱ;v) = ∫s_v²φ_ϱ²`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper GaussianLean.WeightedL2 MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f MLEJets.DensityR56f
  MLEJets.TvClose

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖p_k‖ ≥ (1-ε)‖q_k‖` from the closeness of the coefficient form. -/
lemma _root_.MLEJets.DensityR56f.close_single_56f {N : ℕ} {f χ : E → ℝ} {t : Fin N → E} {u : Fin N → E → ℝ} {L ε : ℝ} {S : Finset (Fin d → ℤ)}
    (hq : ∀ k : E, 0 < ‖qVec f χ k‖)
    (g2 : ∀ c : (Fin d → ℤ) → ℂ, ‖∑ k : ↥S, c k.1 • (((‖qVec f χ (lat L k.1)‖ : ℂ))⁻¹ •
          (pVec f χ t u (lat L k.1) - qVec f χ (lat L k.1)))‖ ≤ ε * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2)) :
    ∀ k ∈ S, (1 - ε) * ‖qVec f χ (lat L k)‖ ≤ ‖pVec f χ t u (lat L k)‖ := by
  classical
  intro k hk
  have h1 := g2 (Pi.single k 1)
  have hsum : ∑ k' : ↥S, (Pi.single k 1 : (Fin d → ℤ) → ℂ) k'.1 • (((‖qVec f χ (lat L k'.1)‖ : ℂ))⁻¹ •
      (pVec f χ t u (lat L k'.1) - qVec f χ (lat L k'.1))) =
      ((‖qVec f χ (lat L k)‖ : ℂ))⁻¹ • (pVec f χ t u (lat L k) - qVec f χ (lat L k)) := by
    rw [Finset.sum_eq_single (⟨k, hk⟩ : ↥S) (fun j _ hj => by
      have : j.1 ≠ k := fun h => hj (Subtype.ext h)
      simp [Pi.single_apply, this]) (by simp)]
    simp
  rw [hsum, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h' => absurd hk h')] at h1
  simp only [Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one, mul_one] at h1
  have hq0 := hq (lat L k)
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hq0] at h1
  have h2 := norm_sub_norm_le (qVec f χ (lat L k)) (pVec f χ t u (lat L k))
  rw [norm_sub_rev] at h2
  linarith

/-- The choice of the closeness level. -/
lemma _root_.MLEJets.DensityR56f.eps_choice_56f {ι : Type*} [Fintype ι] {η Γ1 Γ2 c : ℝ} (hη : 0 < η) (hΓ : Γ1 < Γ2) (hΓ1 : 0 ≤ Γ1) (C ε' : ι → ℝ) (hε' : ∀ i, 0 < ε' i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 1 ≤ (1 - ε) ^ 2 * (1 + η) ∧ (Real.sqrt Γ1 + ε * c) ^ 2 ≤ Γ2 ∧ ∀ i, C i * ε ≤ ε' i := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, 1 ≤ (1 - ε) ^ 2 * (1 + η) := by
    have : Continuous fun ε : ℝ => (1 - ε) ^ 2 * (1 + η) := by fun_prop
    exact (this.tendsto 0).eventually (le_mem_nhds (by simp; exact hη))
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, (Real.sqrt Γ1 + ε * c) ^ 2 ≤ Γ2 := by
    have : Continuous fun ε : ℝ => (Real.sqrt Γ1 + ε * c) ^ 2 := by fun_prop
    exact (this.tendsto 0).eventually (ge_mem_nhds (by simp only [zero_mul, add_zero]; rw [Real.sq_sqrt hΓ1]; exact hΓ))
  have h3 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, C i * ε ≤ ε' i := eventually_all.2 fun i => by
    have : Continuous fun ε : ℝ => C i * ε := by fun_prop
    exact (this.tendsto 0).eventually (ge_mem_nhds (by simpa using hε' i))
  have h4 : ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ 1 / 4 := eventually_le_nhds (by norm_num)
  obtain ⟨ε, ⟨h5, h6, h7, h8⟩, h9⟩ := (((h1.and (h2.and (h3.and h4))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)).exists
  exact ⟨ε, h9, h8, h5, h6, h7⟩

/-- The coefficients of distinct cubes have disjoint supports for small `r`. -/
lemma _root_.MLEJets.DensityR56f.disj_coef_56f {χ χ' : E → ℝ} (hχ : HasCompactSupport χ) (hdis : Disjoint (tsupport χ) (tsupport χ')) :
    ∃ δ > (0 : ℝ), ∀ {N : ℕ} (t : Fin N → E) (u : Fin N → E → ℝ) (r : ℝ), r < δ → (∀ j y, r < dist (t j) y → u j y = 0) →
      ∀ j, (∀ k : E, lprCoef u (modul k (cplx χ)) j = 0) ∨ (∀ k : E, lprCoef u (modul k (cplx χ')) j = 0) := by
  classical
  obtain ⟨δ, hδ, hdj⟩ := hdis.exists_thickenings hχ.isCompact (isClosed_tsupport χ')
  refine ⟨δ, hδ, fun t u r hr hu j => ?_⟩
  have key : ∀ ψ : E → ℝ, t j ∉ thickening δ (tsupport ψ) → ∀ k : E, lprCoef u (modul k (cplx ψ)) j = 0 := by
    intro ψ hj k
    unfold lprCoef
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ψ
    · have : r < dist (t j) y := by
        by_contra hc
        exact hj (mem_thickening_iff.2 ⟨y, hy, (not_lt.1 hc).trans_lt hr⟩)
      simp [hu j y this]
    · have : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [modul, cplx, this]
  by_cases h1 : t j ∈ thickening δ (tsupport χ)
  · exact Or.inr (key χ' fun h2 => Set.disjoint_left.1 hdj h1 h2)
  · exact Or.inl (key χ h1)

set_option maxHeartbeats 4000000 in
/-- **The lower bound by the cubes.** -/
theorem cubes_lower_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E}
    (hD : Bornology.IsBounded D) {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (hKn : Tendsto Kn atTop atTop) (h : AssNlequi_56f P.s D ρ m rr x) {cρ ϱ : ℝ} (hcρ : 0 < cρ) (hϱ : 0 < ϱ)
    (hρp : ∀ y ∈ closure D, ρ y ≤ ϱ) {η L : ℝ} (hη : 0 < η) (hη1 : η < 1) (hL : 0 < L) {I : Finset (Fin d → ℤ)} {ρm : (Fin d → ℤ) → ℝ}
    {χ : (Fin d → ℤ) → E → ℝ} (hI : ∀ k ∈ I, Taper.cube (fun i => L * k i) L ⊆ interior D)
    (hm : ∀ k ∈ I, cρ ≤ ρm k ∧ ∀ y ∈ Taper.cube (fun i => L * k i) L, ρm k ≤ ρ y ∧ ρ y ≤ (1 + η) * ρm k)
    (hχ : ∀ k, IsTaper (χ k) ∧ tsupport (χ k) ⊆ interior (Taper.cube (fun i => L * k i) L) ∧ (∀ x, 0 ≤ χ k x ∧ χ k x ≤ 1) ∧
        (1 - η) * L ^ d ≤ ∫ x, χ k x ^ 2) :
    ∀ ζ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      ((1 - η) / (1 + η) ^ 2) ^ 2 * ∑ k ∈ I, ((1 - η) * (P.Jl_56f σ0sq (ρm k) (Kn n) v - 2 * (ζ * P.Jl_56f σ0sq ϱ (Kn n) v)) -
          η⁻¹ * (ζ * P.Jl_56f σ0sq ϱ (Kn n) v)) ≤
        (2 * Real.pi / L) ^ d * ((1 + η) ^ 3 / (1 - η) * (2 * (v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v)))) := by
  classical
  intro ζ hζ
  have hs := P.s_pos_56f hd
  have h1η : 0 < 1 - η := by linarith
  have hLd : 0 < L ^ d := by positivity
  set f : E → ℝ := P.f0_56f with hfdef
  have hfm : Measurable f := P.f0_meas_56f
  have hfi : Integrable f := P.f0_int_56f hd
  have hC0 : 0 < P.C0 := by
    have h1 := (Real.exp_pos (P.ℓ P.θ0 P.η0 0)).trans_le (P.hi 0)
    simpa using h1
  have hflo : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-P.s) ≤ f ω := P.lo
  have hfup : ∀ ω : E, f ω ≤ P.C0 * (1 + ‖ω‖) ^ (-P.s) := P.hi
  have h2s : 2 * (P.s / 2) = P.s := by ring
  have hf : DensityRatio f (P.C0 / P.c0) (2 * (P.s / 2)) :=
    densityRatio_of_power P.c0_pos (by positivity) hfm (by rw [h2s]; exact hflo) (by rw [h2s]; exact hfup)
  have hii : SlowVar f := hnd.1
  have hfe : ∀ ω, f (-ω) = f ω := fun ω => by simp only [f, f0_56f]; rw [P.even P.θ0 P.θ0_mem P.η0 P.η0_mem]
  -- the tapers
  have hXpos : ∀ k, 0 < ∫ x, χ k x ^ 2 := fun k => lt_of_lt_of_le (by positivity) (hχ k).2.2.2
  have hne : ∀ k, ∃ x, χ k x ≠ 0 := fun k => by
    by_contra hc
    push Not at hc
    have := hXpos k
    simp [hc] at this
  have hne' : ∀ k, ∃ x, cplx (χ k) x ≠ 0 := fun k => by
    obtain ⟨x, hx⟩ := hne k; exact ⟨x, by simpa [cplx] using hx⟩
  have habs : ∀ k x, |χ k x| ≤ 1 := fun k x => abs_le.2 ⟨by linarith [((hχ k).2.2.1 x).1], ((hχ k).2.2.1 x).2⟩
  have hsupp0 : ∀ k, Function.support (χ k) ⊆ Taper.cube (fun i => L * k i) L := fun k =>
    (subset_tsupport _).trans ((hχ k).2.1.trans interior_subset)
  have hdisT : ∀ k l, k ≠ l → Disjoint (tsupport (χ k)) (tsupport (χ l)) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun y hy hy' => hkl ?_
    have h1 : cellPt_56f L y = latPt_56f L k := interior_cube_sub_56f hL k ((hχ k).2.1 hy)
    have h2 : cellPt_56f L y = latPt_56f L l := interior_cube_sub_56f hL l ((hχ l).2.1 hy')
    exact latPt_injective_56f hL (h1.symm.trans h2)
  have hqpos : ∀ k (w : E), 0 < ‖qVec f (χ k) w‖ := by
    intro k w
    obtain ⟨c₀, hc₀, hlow⟩ := qnorm_ge hf (hχ k).1.cplx (hne' k)
    rw [TaperGrid.norm_qVec hf hfi (hχ k).1]
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (mul_pos hc₀ (hf.pos _)) (hlow _))
  -- the compacts
  set K₀ : Set E := ⋃ k ∈ I, Taper.cube (fun i => L * k i) L with hK₀d
  have hK₀ : IsCompact K₀ := I.isCompact_biUnion fun k _ => isCompact_cube _ _
  have hK₀D : K₀ ⊆ interior D := iUnion₂_subset hI
  obtain ⟨K₁, hK₁, hK01, hK1D⟩ := exists_compact_between hK₀ isOpen_interior hK₀D
  have hcK : ∀ k ∈ I, Taper.cube (fun i => L * k i) L ⊆ K₀ := fun k hk => subset_biUnion_of_mem (u := fun k : Fin d → ℤ => Taper.cube (fun i => L * k i) L) hk
  have hρc : ∀ k ∈ I, ContinuousOn ρ (Taper.cube (fun i => L * k i) L) := fun k hk =>
    h.rho_cont.mono ((hI k hk).trans (interior_subset.trans subset_closure))
  -- the constants
  obtain ⟨M, hM1, hband⟩ := P.band_int_56f σ0sq hσ hd hγd hnd hϱ ζ hζ
  have hM0 : 0 < M := by linarith
  have hdiag := fun i : ↥I => P.diag_sum_56f σ0sq hσ hd hγd hnd hlg hϱ hf (hχ i.1).1 (hne i.1) hL hM1 ζ hζ
  choose ε' hε' ρd hρd using hdiag
  have hquad := fun i : ↥I => quad_pCoef_paper.{0} hf hfi (hχ i.1).1 (hne i.1) (Finset.univ : Finset (Fin q)) P.γ (fun a _ => P.γ_nonneg a)
  choose Cq hCq0 hquad using hquad
  obtain ⟨ρg, hgram⟩ := lem_pd_gram_56f hf hfi hii (χ := fun i : ↥I => χ i.1) (fun i => (hχ i.1).1) (fun i => hne i.1) (fun i j => L * (i.1 j : ℝ)) hL
    (fun i => hsupp0 i.1) (fun i j hij y => by
      by_cases hy : y ∈ tsupport (χ i.1)
      · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.1 (hdisT i.1 j.1 fun h => hij (Subtype.ext h)) hy), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
    (B := 1) (fun i => habs i.1) (Γ := 1 / (1 - η)) (fun i => by
      rw [one_pow, mul_one, div_le_div_iff₀ (hXpos i.1) h1η]; linarith [(hχ i.1).2.2.2]) η hη
  have hqas := fun i : ↥I => qnorm_asymp hf hii (hχ i.1).1.cplx (hne' i.1) η hη
  choose ρq hρq using hqas
  set r₀ := √d * (2 * Real.pi / L) with hr₀
  set ρ0 := |ρg| + ∑ i, |ρd i| + ∑ i, |ρq i| + 2 * r₀ + 1 with hρ0
  have hr₀0 : 0 ≤ r₀ := by positivity
  have hsd0 : 0 ≤ ∑ i, |ρd i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq0 : 0 ≤ ∑ i, |ρq i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hρ0g : ρg ≤ ρ0 := by have := le_abs_self ρg; simp only [ρ0]; linarith
  have hρ0d : ∀ i, ρd i ≤ ρ0 := fun i => by
    have h1 := le_abs_self (ρd i)
    have h2 := Finset.single_le_sum (f := fun i => |ρd i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have := abs_nonneg ρg
    simp only [ρ0]; linarith
  have hρ0q : ∀ i, ρq i ≤ ρ0 := fun i => by
    have h1 := le_abs_self (ρq i)
    have h2 := Finset.single_le_sum (f := fun i => |ρq i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have := abs_nonneg ρg
    simp only [ρ0]; linarith
  have hρ01 : 1 ≤ ρ0 := by have := abs_nonneg ρg; simp only [ρ0]; linarith
  have hρ0r : 2 * r₀ ≤ ρ0 := by have := abs_nonneg ρg; simp only [ρ0]; linarith
  set Γ1 := 1 / (1 - η) + η with hΓ1
  set Γ2 := 1 / (1 - η) + 2 * η with hΓ2
  have hΓ10 : 0 ≤ Γ1 := by positivity
  obtain ⟨ε, hε0, hε4, hεη, hεΓ, hεq⟩ := eps_choice_56f (ι := ↥I) (η := η) (Γ1 := Γ1) (Γ2 := Γ2) (c := Real.sqrt (Fintype.card ↥I)) hη
    (by simp only [Γ1, Γ2]; linarith) hΓ10 (fun i => Cq i * P.Cℓ) ε' hε'
  have hε1 : ε < 1 := by linarith
  set ζN := η * (1 - η) * (L ^ d / ϱ) / (1 + η) ^ 2 with hζN
  have hζN0 : 0 < ζN := by positivity
  set lamb := (1 - η) / (1 + η) ^ 2 with hlam
  have hlam0 : 0 < lamb := by positivity
  set Γ' := (1 + η) ^ 3 / (1 - η) with hΓ'
  have hΓ'0 : 0 < Γ' := by positivity
  -- the events
  obtain ⟨CW, κ', Cu, -, hCu, -, hwt⟩ := weights_lpr_56f h hKn hK₁ hK1D
  obtain ⟨-, hKr, hKbig⟩ := band_56f h hKn hd P.s_gt hM0
  have hE2 : ∀ᶠ n in atTop, ∀ i : ↥I, ∀ S : Finset (Fin d → ℤ), (∀ k ∈ S, ‖lat L k‖ ≤ M * (Kn n : ℝ) ^ P.s⁻¹) → ∀ c : (Fin d → ℤ) → ℂ,
      |Kn n * ∑ j, ‖lprCoef (uw_56f m K₁ (x n) (rr n)) (tvComb (χ i.1) L S c) j‖ ^ 2 - ∫ y, ‖tvComb (χ i.1) L S c y‖ ^ 2 / ρ y| ≤
        ζN * ∑ k ∈ S, ‖c k‖ ^ 2 :=
    eventually_all.2 fun i => noise_taper_56f hD h hKn hK₀ hK₁ hK01 hK1D (hχ i.1).1 _ hL (hχ i.1).2.1
      ((hχ i.1).2.1.trans (interior_subset.trans (hcK i.1 i.2))) (hKbig 1) hKr ζN hζN0
  have hE3 := eventually_all.2 fun i : ↥I => close_taper_56f h hKn hd P.s_gt hK₁ hK1D hfm hfi P.c0_pos hC0 hflo hfup (hχ i.1).1 (hne i.1)
    (habs i.1) _ hL (hsupp0 i.1) (fun y hy => image_eq_zero_of_notMem_tsupport fun hy' =>
      hy (interior_subset (hK01 (hcK i.1 i.2 (interior_subset ((hχ i.1).2.1 hy')))))) P.γ P.γ_nonneg hγd hM0 ε hε0
  have hE4 := hKn.eventually (hband ρ0)
  have hE5 := hKn.eventually (P.latt_sum_56f σ0sq hσ hd hγd hnd hlg hϱ hL hM1 hρ01 hρ0r ζ hζ)
  have hE6 := eventually_all.2 fun i : ↥I => hKn.eventually (hρd i ρ0 (hρ0d i))
  have hE7 : ∀ᶠ n in atTop, ∀ i i' : ↥I, i ≠ i' → ∀ j, (∀ k : E, lprCoef (uw_56f m K₁ (x n) (rr n)) (modul k (cplx (χ i.1))) j = 0) ∨
      (∀ k : E, lprCoef (uw_56f m K₁ (x n) (rr n)) (modul k (cplx (χ i'.1))) j = 0) := by
    refine eventually_all.2 fun i => eventually_all.2 fun i' => ?_
    by_cases hii' : i = i'
    · exact Eventually.of_forall fun n hc => absurd hii' hc
    · obtain ⟨δ, hδ, hdj⟩ := disj_coef_56f (hχ i.1).1.compact (hdisT i.1 i'.1 fun h => hii' (Subtype.ext h))
      filter_upwards [hwt, h.r_lim.eventually_lt_const hδ] with n hw hr _
      exact hdj (x n) _ (rr n) hr hw.2.2.2.1
  filter_upwards [hwt, hE2, hE3, hE4, hE5, hE6, hE7, hKn.eventually_ge_atTop 1] with n hw hnoise hclose hbandn hlattn hdiagn hdisn hn1 v
  obtain ⟨-, hub, -, -, -, hum⟩ := hw
  have hN0 : (0 : ℝ) < Kn n := by exact_mod_cast hn1
  set u := uw_56f m K₁ (x n) (rr n) with hu
  set Kk := M * (Kn n : ℝ) ^ P.s⁻¹ with hKk
  set S := annIdx d (2 * Real.pi / L) ρ0 Kk with hSd
  have hSm : ∀ k ∈ S, ρ0 ≤ ‖lat L k‖ ∧ ‖lat L k‖ ≤ Kk := fun k hk => (mem_annIdx (by positivity) k).1 hk
  set J := P.Jl_56f σ0sq ϱ (Kn n) v with hJ
  have hmpos : ∀ i : ↥I, 0 < ρm i.1 := fun i => hcρ.trans_le (hm i.1 i.2).1
  have hmϱ : ∀ i : ↥I, ρm i.1 ≤ ϱ := fun i => by
    have hy : (WithLp.toLp 2 fun j => L * (i.1 j : ℝ) : E) ∈ Taper.cube (fun j => L * (i.1 j : ℝ)) L := fun j => ⟨le_rfl, by simp; exact hL.le⟩
    exact ((hm i.1 i.2).2 _ hy).1.trans (hρp _ (subset_closure (interior_subset (hI i.1 i.2 hy))))
  have hcub := fun i : ↥I => noise_cube_56f (hχ i.1).1 (hχ i.1).2.2.1 hL (hχ i.1).2.1 S (hρc i.1 i.2) hη (hmpos i) (hm i.1 i.2).2 hn1 hσ hum hub
    (hnoise i S fun k hk => (hSm k hk).2)
  have hcl := fun i : ↥I => hclose i S fun k hk => (hSm k hk).2
  have hpq := fun i : ↥I => close_single_56f (t := x n) (hqpos i.1) (hcl i).1
  have hζi : ∀ i : ↥I, ζN ≤ η * (1 - η) * (L ^ d / ρm i.1) / (1 + η) ^ 2 := fun i => by
    have : L ^ d / ϱ ≤ L ^ d / ρm i.1 := div_le_div_of_nonneg_left hLd.le (hmpos i) (hmϱ i)
    simp only [ζN]; gcongr
  have hXm : ∀ i : ↥I, (1 - η) * (L ^ d / ρm i.1) ≤ (∫ y, χ i.1 y ^ 2) / ρm i.1 := fun i => by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hχ i.1).2.2.2 (hmpos i).le
  have hsi : Integrable fun ω => P.sv_56f v ω * f ω :=
    P.mul_f0_int_56f hd (P.measurable_sv_56f v) (C := Real.sqrt (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2)) fun ω => Real.abs_le_sqrt (P.sv_sq_le_const_56f v ω)
  obtain ⟨-, htr⟩ := trace_lower_56f hf hfi hfe hsi (P.sv_even_56f v) hσ (t := x n) (u := u) (χ := fun i : ↥I => χ i.1) (L := L) (S := S)
    (Γ1 := Γ1) (Γ2 := Γ2) (Γ' := Γ') hΓ10 hε0.le hε1 hΓ'0.le (fun i => σ0sq / Kn n * (L ^ d / ρm i.1 + ζN)) (fun i => hqpos i.1)
    (hgram S fun k hk => hρ0g.trans (hSm k hk).1) (fun i => (hcl i).1) hεΓ (fun i => (hcub i).1)
    (fun j i i' hij => (hdisn i i' hij j).imp (fun h k _ => h _) (fun h k _ => h _))
    (fun i k hk => gram_num_56f hη hη1 hεη hε1 (norm_nonneg _) (hpq i k hk) rfl (by positivity)
      (div_pos hLd (hmpos i)) (hXm i) (hζi i) (by
        refine le_trans (le_of_eq ?_) ((hcub i).2 k hk).1
        rw [div_div, mul_comm (ρm i.1)]))
  rw [← P.hrep_sv_56f σ0sq hσ hd x n v] at htr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htr (by positivity))
  rw [← Finset.sum_coe_sort I, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- one cube
  set φ : (Fin d → ℤ) → ℝ := fun k => P.locFrac_56f σ0sq (Kn n) (ρm i.1) (lat L k) with hφ
  set sg : (Fin d → ℤ) → ℝ := fun k => ∫ ω, P.sv_56f v ω * f ω * ‖∑ j, pCoef f (χ i.1) (x n) u (lat L k) j * Christoffel.wave (x n j) ω‖ ^ 2 with hsg
  have hφ0 : ∀ k, 0 ≤ φ k := fun k => P.locFrac_nonneg_56f σ0sq hσ _ (hmpos i).le _
  have hφ1 : ∀ k, φ k ≤ 1 := fun k => P.locFrac_le_one_56f σ0sq hσ _ (hmpos i).le _
  have hdg := hdiagn i v sg fun k hk => by
    have hk' := hSm k hk
    have hp0 : pVec f (χ i.1) (x n) u (lat L k) ≠ 0 := by
      have := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1 - ε) (hqpos i.1 (lat L k))) (hpq i k hk)
      exact norm_pos_iff.1 this
    have h1 := hquad i (x n) u (lat L k) (fun a => P.Cℓ * |v a|) (fun a _ => mul_nonneg P.Cℓ_nonneg (abs_nonneg _)) hε0.le hε4
      (P.measurable_sv_56f v) (fun ω => by
        unfold sv_56f
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        have h2 := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem a ω
        have e : wN (P.γ a) ‖ω‖ = (1 + ‖ω‖) ^ (-P.γ a) := by unfold wN; rw [abs_of_nonneg (norm_nonneg ω)]
        rw [e] at h2
        calc |v a| * |P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)| ≤ |v a| * (P.Cℓ * (1 + ‖ω‖) ^ (-P.γ a)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = _ := by ring)
      ((hcl i).2 k hk).1 (fun a _ => ((hcl i).2 k hk).2 a) hp0
    refine h1.trans (add_le_add le_rfl ?_)
    have h3 : 0 ≤ ∑ a, |v a| * GaussianLean.R1.wP (P.γ a) (lat L k) := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
    calc Cq i * ε * ∑ a, P.Cℓ * |v a| * (1 + ‖lat L k‖) ^ (-P.γ a) =
        Cq i * P.Cℓ * ε * ∑ a, |v a| * GaussianLean.R1.wP (P.γ a) (lat L k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by unfold GaussianLean.R1.wP; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hεq i) h3
  have hlt := hlattn v (ρm i.1) (hmpos i)
  have hbd := hbandn v (ρm i.1) (hmpos i) (hmϱ i)
  have hterm : ∀ k ∈ S, lamb ^ 2 * ((1 - η) * (φ k ^ 2 * P.sv_56f v (lat L k) ^ 2) - η⁻¹ * (sg k - P.sv_56f v (lat L k)) ^ 2) ≤
      (‖pVec f (χ i.1) (x n) u (lat L k)‖ ^ 2 /
        (‖pVec f (χ i.1) (x n) u (lat L k)‖ ^ 2 + σ0sq * ∑ j, ‖lprCoef u (modul (lat L k) (cplx (χ i.1))) j‖ ^ 2) * sg k) ^ 2 := by
    intro k hk
    have hXi := hXpos i.1
    set X := ∫ y, χ i.1 y ^ 2 with hX
    have hfk := hf.pos (lat L k)
    set ν := σ0sq * ∑ j, ‖lprCoef u (modul (lat L k) (cplx (χ i.1))) j‖ ^ 2 with hν
    have hν0 : 0 ≤ ν := by positivity
    have hA : 0 < (2 * Real.pi) ^ d * X * f (lat L k) := by positivity
    have hB : 0 < σ0sq * X / (Kn n * ρm i.1) := div_pos (mul_pos hσ hXi) (mul_pos hN0 (hmpos i))
    have hQA : (1 - η) * ((2 * Real.pi) ^ d * X * f (lat L k)) ≤ ‖qVec f (χ i.1) (lat L k)‖ ^ 2 := by
      have h1 := hρq i (lat L k) ((hρ0q i).trans (hSm k hk).1)
      rw [finrank_euclideanSpace_fin] at h1
      have e1 : ∫ y, ‖cplx (χ i.1) y‖ ^ 2 = X := integral_congr_ae (Eventually.of_forall fun y => by simp [cplx])
      rw [e1] at h1
      have hq0 : 0 ≤ qnorm f (angFT (cplx (χ i.1))) (lat L k) := integral_nonneg fun ω => mul_nonneg (hf.pos ω).le (sq_nonneg _)
      rw [TaperGrid.norm_qVec hf hfi (hχ i.1).1, Real.sq_sqrt hq0]
      linarith [(abs_le.1 h1).1]
    have hνB : ν ≤ (1 + η) * (σ0sq * X / (Kn n * ρm i.1)) := by
      refine ((hcub i).2 k hk).2.trans ?_
      have h1 : ζN ≤ η * (X / ρm i.1) := by
        refine (hζi i).trans ?_
        have h2 := mul_le_mul_of_nonneg_left (hXm i) hη.le
        have h3 : 0 ≤ η * ((1 - η) * (L ^ d / ρm i.1)) := mul_nonneg hη.le (mul_nonneg h1η.le (div_pos hLd (hmpos i)).le)
        refine le_trans ?_ h2
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg h3 hη.le, mul_nonneg h3 (sq_nonneg η)]
      calc σ0sq / Kn n * (X / ρm i.1 + ζN) ≤ σ0sq / Kn n * (X / ρm i.1 + η * (X / ρm i.1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by have := (hmpos i).ne'; field_simp
    have hr := ratio_num_56f hη hη1 hεη hε1 (norm_nonneg _) (hpq i k hk) hA hB hQA hν0 hνB
    have hφe : φ k = (2 * Real.pi) ^ d * X * f (lat L k) / ((2 * Real.pi) ^ d * X * f (lat L k) + σ0sq * X / (Kn n * ρm i.1)) := by
      simp only [φ, locFrac_56f, f, f0_56f]
      have := (hmpos i).ne'
      have := Real.exp_pos (P.ℓ P.θ0 P.η0 (lat L k))
      have h4 : 0 < Real.exp (P.ℓ P.θ0 P.η0 (lat L k)) + σ0sq / ((2 * Real.pi) ^ d * Kn n * ρm i.1) :=
        add_pos this (div_pos hσ (mul_pos (mul_pos (by positivity) hN0) (hmpos i)))
      have e5 : (2 * Real.pi) ^ d * X * Real.exp (P.ℓ P.θ0 P.η0 (lat L k)) + σ0sq * X / (Kn n * ρm i.1) =
          (2 * Real.pi) ^ d * X * (Real.exp (P.ℓ P.θ0 P.η0 (lat L k)) + σ0sq / ((2 * Real.pi) ^ d * Kn n * ρm i.1)) := by
        have : (2 * Real.pi) ^ d ≠ 0 := by positivity
        field_simp
      rw [e5, mul_div_mul_left _ _ (by positivity)]
    rw [← hφe] at hr
    set R := ‖pVec f (χ i.1) (x n) u (lat L k)‖ ^ 2 / (‖pVec f (χ i.1) (x n) u (lat L k)‖ ^ 2 + ν)
    have h6 : (lamb * φ k) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (mul_nonneg hlam0.le (hφ0 k)) hr 2
    set sk := P.sv_56f v (lat L k)
    have h7 : (1 - η) * sk ^ 2 - η⁻¹ * (sg k - sk) ^ 2 ≤ sg k ^ 2 := by
      have e6 : sg k ^ 2 - ((1 - η) * sk ^ 2 - η⁻¹ * (sg k - sk) ^ 2) = η⁻¹ * (η * sk + (sg k - sk)) ^ 2 + (sg k - sk) ^ 2 := by
        field_simp; ring
      have : 0 ≤ η⁻¹ * (η * sk + (sg k - sk)) ^ 2 + (sg k - sk) ^ 2 := by positivity
      linarith
    have h8 : (1 - η) * (φ k ^ 2 * sk ^ 2) - η⁻¹ * (sg k - sk) ^ 2 ≤ φ k ^ 2 * sg k ^ 2 := by
      have h9 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (φ k))
      have h10 : φ k ^ 2 * (η⁻¹ * (sg k - sk) ^ 2) ≤ η⁻¹ * (sg k - sk) ^ 2 :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hφ0 k) (hφ1 k))
      nlinarith
    calc _ ≤ lamb ^ 2 * (φ k ^ 2 * sg k ^ 2) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (lamb * φ k) ^ 2 * sg k ^ 2 := by ring
      _ ≤ R ^ 2 * sg k ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set w := (2 * Real.pi / L) ^ d
  set A1 := ∑ k ∈ S, φ k ^ 2 * P.sv_56f v (lat L k) ^ 2
  set A2 := ∑ k ∈ S, (sg k - P.sv_56f v (lat L k)) ^ 2
  have h1 : P.Jl_56f σ0sq (ρm i.1) (Kn n) v - 2 * (ζ * J) ≤ w * A1 := by
    have e7 : P.Jl_56f σ0sq (ρm i.1) (Kn n) v = ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq (Kn n) (ρm i.1) ω ^ 2 := rfl
    rw [e7]; linarith
  have h2 : w * A2 ≤ ζ * J := hdg
  have h3 := mul_le_mul_of_nonneg_left h1 h1η.le
  have h4 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hη).le
  calc _ ≤ lamb ^ 2 * ((1 - η) * (w * A1) - η⁻¹ * (w * A2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end MLEJets.Bridge.P1ScoreLocal'
