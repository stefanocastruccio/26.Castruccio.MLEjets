import MLEJets.W.NlBetaAffTrUpK
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffID2
import MLEJets.Bridge.K2r.W_NlBetaAffID2Four

/-! Generated (version 51m): the theorems of `W/NlBetaAffTrUpK.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **Growth of `tr(Eₙ(u)²)` on the near region** (no named input): `affL2RepNat_trE_le_of_ID2` with (ID2) from
`affID2_near` and `|Δₑuₑ| ≤ B₂` from the box. -/
theorem affL2RepNat_trE_le_near_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace ≤ Cg * (1 + ‖u‖) ^ 2 := by
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  exact affL2RepNat_trE_le_of_ID2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ _ (B2 := B 2) (fun n u hu => hu.1 2) hC₂
    (hK.eventually_gt_atTop 0) hID2

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **Growth of `tr(Eₙ(u)²)` on `P2near(1, L, 4, box)`** (no named input): `affL2RepNat_trE_le_of_ID2` with (ID2) from
`affID2_near` and `|Δₑuₑ| ≤ B₂` from the box. -/
theorem affL2RepNat_trE_le_near4_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace ≤ Cg * (1 + ‖u‖) ^ 2 := by
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  exact affL2RepNat_trE_le_of_ID2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ _ (B2 := B 2) (fun n u hu => hu.1 2) hC₂
    (hK.eventually_gt_atTop 0) hID2

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **The `(b)` bound of `TailHSBody` for `affCovK` on `P2near(1, L, 4, box)` at `η₀`** (no named input): (F1) from
`affModelK_hypF1_near` (`specLo` is the least eigenvalue of `I + Eₙ(u)`), `tr(Eₙ(u)²) ≤ C(1+‖u‖)²` from
`affL2RepNat_trE_le_near`; then `affCovK_trace_chaosMat_sq_le`. -/
theorem affCovK_trace_chaosMat_sq_le_near4_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ p : EuclideanSpace ℝ (Fin 0),
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
        Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
  intro C
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨c1, C1, hc1, hF⟩ := affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (calU := P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) (T0 := B 0)
    (T2 := B 2 / σ0sq) (Eventually.of_forall fun n u hu => ⟨hu 0, by
      rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
  obtain ⟨Cg, hCg0, htr⟩ := affL2RepNat_trE_le_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill w Cn (B := B)
  refine ⟨c1⁻¹ ^ 2 * Cg, by positivity, ?_⟩
  filter_upwards [hF, htr, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0] with n hFn htrn hLn u hu p
  have hu4 : WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L (2 * 2)
      (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n :=
    ⟨hu.1, lt_of_lt_of_le hu.2 (by norm_num)⟩
  have hlo := (hFn _ hu4 η0 rfl).1
  exact affCovK_trace_chaosMat_sq_le a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hc1
    (fun i => hlo.trans (ciInf_le (Finite.bddBelow_range _) i)) (htrn _ hu) p

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The `(b)` bound of `TailHSBody` for `affCovK` on `P2near(1, L, 4, box)`, sup norm** (the norm of `TailHSBody`). -/
theorem affCovK_trace_chaosMat_sq_le_near4'_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ p : EuclideanSpace ℝ (Fin 0),
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n u p).trace ≤
        Cg * (1 + ‖u‖) ^ 2 := by
  intro C
  obtain ⟨Cg, hCg0, h⟩ := affCovK_trace_chaosMat_sq_le_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn (B := B)
  refine ⟨4 * Cg, by positivity, ?_⟩
  filter_upwards [h] with n hn u hu p
  have h1 := hn u hu p
  have h2 : (1 + ‖WithLp.toLp 2 u‖) ^ 2 ≤ 4 * (1 + ‖u‖) ^ 2 := by
    have := norm_toLp_le_two_mul u
    have h0 : 0 ≤ ‖WithLp.toLp 2 u‖ := norm_nonneg _
    nlinarith [norm_nonneg u]
  calc _ ≤ _ := h1
    _ ≤ Cg * (4 * (1 + ‖u‖) ^ 2) := mul_le_mul_of_nonneg_left h2 hCg0
    _ = _ := by ring

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The natural normings of `affCNat`**: `Δₙₐ → 0` for every coordinate and `|Δₙ₁|Lₙ ≤ 2` eventually
(`linkNlBeta_natΔ_orders`: `Δₙⱼ log Nₙ → 0` for the field coordinates; `Δₙₑ² ≤ 2D²/Kₙ` for the noise). -/
theorem affNatΔ_small_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∀ b, Tendsto (fun n => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b) atTop
      (𝓝 0)) ∧
    ∀ᶠ n in atTop, |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1| * L n ≤ 2 := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  have hLn : ∀ n, L n = Real.log (noiseFreq β0 (K n)) := fun n => by rw [hL n]; rfl
  have hLT := tendsto_L_of_K hβ0 hL hK
  have hpos : ∀ n b, 0 < P.natΔ L K xd σ0sq n b := fun n b => P.natΔ_pos L K xd σ0sq n b
  -- field coordinates: `Δ ≤ Δ·L` once `L ≥ 1`
  have hfield : ∀ j : Fin 2, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc j)) atTop (𝓝 0) := fun j => by
    have h := hlog j
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n _).le) ?_ h
    filter_upwards [hLT.eventually_ge_atTop 1] with n hn
    rw [← hLn n]
    exact le_mul_of_one_le_right (hpos n _).le hn
  -- the noise coordinate
  set Dc := 2 * ((∫ ω, P.f0 ω) + σ0sq) ^ 2
  have hnoise : Tendsto (fun n => P.natΔ L K xd σ0sq n 2) atTop (𝓝 0) := by
    have hK' : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
    have hsq : Tendsto (fun n => Real.sqrt (Dc / (K n : ℝ))) atTop (𝓝 0) := by
      have := (hK'.const_div_atTop Dc)
      have h0 := (Real.continuous_sqrt.tendsto 0).comp this
      rwa [Real.sqrt_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n _).le) ?_ hsq
    filter_upwards [hK.eventually_gt_atTop 0] with n hn
    have h1 := affNatΔ_last_sq_mul_le a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n hn
    have hKr : (0 : ℝ) < K n := by exact_mod_cast hn
    rw [Real.le_sqrt (hpos n _).le (by positivity), le_div_iff₀ hKr]
    exact h1
  refine ⟨fun b => ?_, ?_⟩
  · fin_cases b
    · exact hfield 0
    · exact hfield 1
    · exact hnoise
  · have h := hlog 1
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with n hn
    rw [abs_of_pos (hpos n 1), hLn n]
    exact hn.le

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **The `(b)` clause of `TailHSBody affCovK (P2near(1, L, 2, box)) {η₀}`** (`ℝ⁰`-parametrization `L = 0`, centres
`ctrOf`, any `Hc`): the cylinders around the lattice centres lie in `P2near(1, L, 4, 2·box)` eventually
(`cyl_ctrOf_subset`; `Δₙₐ ≤ Bₐ` and `|Δₙ₁|Lₙ ≤ 2` eventually by `affNatΔ_small`), where `affCovK_trace_chaosMat_sq_le_near4'` applies. -/
theorem affCovK_trace_chaosMat_sq_le_cyl_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    (Hc : Set (EuclideanSpace ℝ (Fin 0))) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) Hc,
      ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n z.1 z.2 *
        (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).chaosMat n z.1 z.2).trace ≤
        Cg * (1 + ‖z.1‖) ^ 2 := by
  intro C
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨hΔ0, hΔL⟩ := affNatΔ_small_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨Cg, hCg0, h⟩ := affCovK_trace_chaosMat_sq_le_near4'_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD
    hx A0 hK hfill w Cn (B := fun b => 2 * B b)
  refine ⟨Cg, hCg0, ?_⟩
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hsmall : ∀ b, ∀ᶠ n in atTop, |Δ n b| ≤ B b := fun b =>
    ((hΔ0 b).abs.eventually (gt_mem_nhds (by simpa using hB b))).mono fun n hn => by simpa using hn.le
  filter_upwards [h, eventually_all.2 hsmall, hΔL, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0]
    with n hn hsn hΔLn hLn j z hz
  have hΔ1 : |Δ n 1| ≤ 2 / L n := by rw [le_div_iff₀ hLn]; exact hΔLn
  have h24 : 2 / L n + 2 / L n = 4 / L n := by ring
  have hb : Metric.closedBall (0 : Fin (2 + 1) → ℝ) 1 ⊆ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    intro u hu
    have hu1 : ∀ a, |u a| ≤ 1 := fun a => by
      have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hu) a
      rwa [Real.norm_eq_abs] at this
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| := fun a => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu1 a)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2 * B a
      linarith [hle a, hsn a, hB a]
    · show |Δ n 1 * u 1| < 4 / L n
      have : 0 < 2 / L n := by positivity
      linarith [hle 1]
  have hh : cubeHull {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n} ⊆
      {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    rintro x ⟨k, hkx, y, hy, hky⟩
    have hxy := abs_sub_le_one_of_cube hkx hky
    have hle : ∀ a, |Δ n a * x a| ≤ |Δ n a * y a| + |Δ n a| := fun a => by
      have e : Δ n a * x a = Δ n a * y a + Δ n a * (x a - y a) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxy a)
    have hyb : ∀ a, |Δ n a * y a| ≤ B a := hy.1
    have hyn : |Δ n 1 * y 1| < 2 / L n := hy.2
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * x a| ≤ 2 * B a
      linarith [hle a, hsn a, hyb a]
    · show |Δ n 1 * x 1| < 4 / L n
      linarith [hle 1]
  have hz' := cyl_ctrOf_subset hb hh Hc j hz
  exact hn z.1 hz'.1 z.2

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
open AsymptoticStats (dirMat MatC1On)
variable {d : ℕ}
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`TailHSBody affCovK (P2near(1, L, 2, box)) {η₀}` from `(a)` and `(c)`** (`r = 0`, `L = 0`, `H₁' = {0}`,
`Hc = ℝ⁰`, `s = 5`, centres `ctrOf`): the cover and lattice tail are the library's (`exists_norm_sub_ctrOf_le`,
`tsum_ctrOf_le`, `exists_tail_cubeCtr_le`), the `(b)` bound is `affCovK_trace_chaosMat_sq_le_cyl`. Still named:
`hC1` (the `C¹` of the chaos matrix on the cylinders, derivative field `Np'`) and `hder` (`tr (∂ᵢN)² ≤ C_d`). -/
theorem affCovK_tailHSBody_of_der_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    (Np' : ∀ n, (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) →
      Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) →L[ℝ] ℝ) {Cd : ℝ}
    (hC1 : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
      (fun z => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (Np' n) (fun _ => 0) (fun _ => 0))
    (hder : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ,
      ∀ i, (dirMat (Np' n z) (stdBasis (2 + 1) 0 i) * dirMat (Np' n z) (stdBasis (2 + 1) 0 i)).trace ≤ Cd) :
    TailHSBody (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n}) {η0} := by
  obtain ⟨Cb, hCb0, hb⟩ := affCovK_trace_chaosMat_sq_le_cyl_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn hB univ
  have hsq : ((2 + 1 : ℕ) : ℝ) < 5 := by norm_num
  refine ⟨0, 0, {0}, univ, 5, fun n j => GaussianLean.TailLattice.ctrOf
    {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j, Np', max Cb Cd, ?h1, ?h2, ?h3, ?h4, ?h5,
    ?h6, ?h7, ?h8, ?h9, ?h10, ?h11⟩
  case h1 =>
    intro η hη
    rw [mem_singleton_iff.1 hη]
    exact ⟨0, rfl, by simp; rfl⟩
  case h2 => exact subset_univ _
  case h3 => exact convex_univ
  case h4 => exact (Set.subsingleton_of_subsingleton).isCompact
  case h5 => exact ⟨0, by rw [interior_univ]; exact mem_univ _⟩
  case h6 => norm_num
  case h7 => norm_num
  case h8 => exact Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu
  case h9 => exact hC1
  case h10 =>
    filter_upwards [hb, hder] with n hbn hdn j z hz
    exact ⟨(hbn j z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      fun i => (hdn j z hz i).trans (le_max_right _ _)⟩
  case h11 =>
    intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le _ (by linarith)).trans hT⟩

end MLEJets.NlBetaW
end
