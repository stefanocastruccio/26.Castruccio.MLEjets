import MLEJets.W.NlBetaAffFR2EvAsym
import MLEJets.Bridge.K2r.W_NlBetaAffFarAssemblyAsym

/-! Generated (version 51m): the theorems of `W/NlBetaAffFR2EvAsym.lean` used by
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
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open GaussianLean.Taper
open scoped Matrix Matrix.Norms.L2Operator
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c) on `H = {η₀}` with the upper-bracket bound (iii) as the only far-region input**:
`affFamilyK_nlbeta_c_box_FR2` at the lattice step `sₙ = 2π⌈Lₙ⌉/L_χ`, with `hFR2` from `affK_hFR2_of_up` (items (i),
(ii) of (FR2) and all its rates proved). Inputs beyond those of `affFamilyK_nlbeta_c_box_FR2`: `2β₀κ₁ > 1` (paper:
`2β₀κ₁ > 2`), a taper `χ` supported in a cube and in `B(c,r)`, `B(c,2r) ⊆ D`, the LPR degree `m` of
`lem:nlsparse`(a), and (iii). -/
theorem affFamilyK_nlbeta_c_box_up_asym_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hBβ : B 1 ≤ Wq.h) (hCh : 0 < Ch) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (c : EuclideanSpace ℝ (Fin d)) {rr : ℝ} (hrr : 0 < rr) (hχK : ∀ x, x ∉ Metric.closedBall c rr → χ x = 0)
    (hDc : Metric.closedBall c (2 * rr) ⊆ D₂) (m : ℕ) (hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v)
    (hUp : ∃ Cup : ℝ, 0 ≤ Cup ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} (e : Fin k → Fin (K n)), Function.Injective e →
      ∀ u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c rr) (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
        (lprCW d m) (lprKappa d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) m →
      ∀ R : ℕ, nlLsc β0 (K n) ≤ R →
      ∀ p ∈ affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n,
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ Wq τ0 η0 L n (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Cup * L n ^ (-(2 * β0 * κ₁)))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hβ0 : 0 < β0 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                          linarith
  have hκ₁0 : 0 ≤ κ₁ := by
    by_contra hc; push Not at hc
    have : 2 * β0 * κ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc.le
    linarith
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hsp : ∀ᶠ n in atTop, 0 < 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ∧
      2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ≤ 4 * Real.pi / Lχ * L n := by
    filter_upwards [hLt.eventually (eventually_ge_atTop 1)] with n hn
    have hc0 : (0 : ℝ) < ((⌈L n⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈L n⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hc1 : ((⌈L n⌉₊ : ℕ) : ℝ) ≤ 2 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L n by linarith)
      linarith
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hLχ]
    nlinarith [Real.pi_pos]
  exact affFamilyK_nlbeta_c_box_FR2_asym_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK'
    hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hBβ hCh hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp H v hH
    (fun _ _ => affK_hFR2_of_up a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hK hCh hfill hB hκ₁ hχ hne a0 hLχ h1 hsupp
      c hrr hχK hDc m hβm hm H v hH hUp) hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open GaussianLean.Taper
open scoped Matrix Matrix.Norms.L2Operator
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c) on `H = {η₀}`, (iii) for every taper as the only far-region input**: as
`affFamilyK_nlbeta_c_box_up`, with the taper `χ` and the ball `B(c,r)`, `B(c,2r) ⊆ D`, chosen in the proof
(`exists_taper_ball_cube`, `c ∈ int D`); (iii) is asked for every such taper (as `lem:nlsparse`(a) is stated). -/
theorem affFamilyK_nlbeta_c_box_up'_asym_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hBβ : B 1 ≤ Wq.h) (hCh : 0 < Ch) {κ₁ : ℝ} (hκ₁ : 1 < 2 * β0 * κ₁)
    (m : ℕ) (hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)))
    (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H v)
    (hUp : ∀ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a0 : Fin d → ℝ) (Lχ : ℝ) (c : EuclideanSpace ℝ (Fin d)) (rr : ℝ),
      IsTaper χ → (∃ x, χ x ≠ 0) → 0 < Lχ → (∀ x, |χ x| ≤ 1) → Function.support χ ⊆ cube a0 Lχ → 0 < rr →
      (∀ x, x ∉ Metric.closedBall c rr → χ x = 0) → Metric.closedBall c (2 * rr) ⊆ D₂ →
      ∃ Cup : ℝ, 0 ≤ Cup ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} (e : Fin k → Fin (K n)), Function.Injective e →
      ∀ u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c rr) (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
        (lprCW d m) (lprKappa d m * (Ch * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d) m →
      ∀ R : ℕ, nlLsc β0 (K n) ≤ R →
      ∀ p ∈ affPset a ha hdm hmβ Wq τ0 η0 L K xd σ0sq B n,
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ Wq τ0 η0 L n (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 * affFplus a ha hdm hmβ Wq τ0 η0 L n
            (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Cup * L n ^ (-(2 * β0 * κ₁)))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hrr : 0 < ε / 4 := by positivity
  have hDc : Metric.closedBall c (2 * (ε / 4)) ⊆ D₂ := fun y hy =>
    interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hy))
  obtain ⟨χ, hχ, hne, h1, hsupp, hχK⟩ := exists_taper_ball_cube c hrr
  have hL2 : (0 : ℝ) < 2 * (ε / 4) := by positivity
  exact affFamilyK_nlbeta_c_box_up_asym_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD ⟨c, hc⟩ hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hBβ hCh hκ₁ hχ hne _ hL2 h1 hsupp c hrr hχK hDc m hβm hm H v hH
    (hUp χ _ _ c _ hχ hne hL2 h1 hsupp hrr hχK hDc) hb hdes

end MLEJets.NlBetaW
end
