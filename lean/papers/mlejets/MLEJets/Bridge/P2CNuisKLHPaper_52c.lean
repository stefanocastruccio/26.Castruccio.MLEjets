import MLEJets.Bridge.P2CNuisKLHAff_52c

/-!
# `thm:part2`(c): the identification bound at `η₀` as a standalone theorem, and (KH) with one input

The 51m chain proves the trace identification bound `tr(Eₙ(u)²) ≥ c|u|² − C` on the near part of the centred box
inside the link `affFamilyK_nlbeta_c_box_htr_U51m_K2r` (prop:nlorders designs) and uses it there only. Here it is
extracted as a theorem (same proof: `aff_hfield_rem_of_design_K2r`, `affID2_near_K2r`,
`affL2RepNat_htr_of_field_rem`), so that it can be used with the nuisance free:

* **`affModelK_htr_box_52c`**: the identification bound at `η₀` on `P2near(2, box)`, prop:nlorders designs, any `d`;
* **`affModelK_KH_paper_52c`**: (KH) on the near part of the paper's raw `Θ × S`, uniformly in `η ∈ H` with
  `a(η) ∈ [a₋, a₊]`, with the single input `hdiff` (`tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d` on near × `H`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **The identification bound at `η₀` on the near part of the centred box** (prop:nlorders designs, any `d`):
`tr(Eₙ(u)²) ≥ c|u|² − C`. The proof of the link `affFamilyK_nlbeta_c_box_htr_U51m_K2r`, as a theorem. -/
theorem affModelK_htr_box_52c (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hCh : 0 < Ch) (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace := by
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  have hdβ : (d : ℝ) < 2 * β0 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
  obtain ⟨m, hmd, hβm, hm⟩ := exists_closeExp_order hd hdβ
  obtain ⟨hθ0, hθ, hεK, hKpT⟩ := aff_theta_props (d := d) hK hdβ one_pos
  obtain ⟨hρT, hρK, hρr⟩ := aff_rho_props hd hKpT
  obtain ⟨hh, hh0, hfeq, hKp, hKpN⟩ := aff_fill_props hd hK hβ0 hCh one_pos hm
  obtain ⟨hNf, hLN, hNe⟩ := Nf_max_props hβ0 hL
  obtain ⟨hΛ₁, hΛb, hS1, hS2, hS3⟩ := aff_scalar_logs hNf hLN (tendsto_L_of_K hβ0 hL hK) one_pos (ha η0)
    (maternCa (a η0)) (maternCa_pos (ha η0)).le
  have hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hfeq] with n hn he y hy
    obtain ⟨i, hi⟩ := hn y hy
    exact ⟨i, hi.trans_eq he⟩
  have hα : 0 < (2 * β0 - d) / 4 := by linarith
  have hβα : (d : ℝ) < 2 * (β0 - (2 * β0 - d) / 4) := by linarith
  obtain ⟨⟨cΔ, CΔ, hcΔ, hordN⟩, -⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD trivial A0 hK hfill
  have hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      cΔ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 *
        max (noiseFreq β0 (K n)) 1 ^ d := by
    filter_upwards [hordN, hK.eventually_ge_atTop 1] with n hn hK1 j
    rw [hNe n hK1]; exact (hn j).1
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := aff_hfield_rem_of_design_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ
    A0 w Cn B hDi trivial m hmd hβm _ hh hh0 hfillh _ hKp hKpT hKpN _ hρT hρK hρr hα hβα
    (fun n => max (noiseFreq β0 (K n)) 1) hNf hLN (tendsto_L_of_K hβ0 hL hK) _ hθ hθ0
    (Eventually.of_forall hΛ₁) (Eventually.of_forall hΛb) hS1 hS2 hS3 hcΔ one_pos
    (Eventually.of_forall fun n => le_rfl) hord (hK.eventually_gt_atTop 0) hεK
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK
    hfill w Cn (B := B)
  exact affL2RepNat_htr_of_field_rem a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    (fun n => P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (B2 := B 2) (fun n u hu => hu.1 2) hc₁ hC₂ (hK.eventually_gt_atTop 0) ε hε hε0 hfield hID2


include ha in
/-- `a` is bounded above and below by positive constants on a compact `H` on which it is continuous. -/
lemma exists_a_bounds {H : Set (P2Vec r)} (hHc : IsCompact H) (hne : H.Nonempty) (haH : ContinuousOn a H) :
    ∃ alo ahi : ℝ, 0 < alo ∧ alo ≤ ahi ∧ ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi := by
  obtain ⟨η₁, hη₁, hmin⟩ := hHc.exists_isMinOn hne haH
  obtain ⟨η₂, hη₂, hmax⟩ := hHc.exists_isMaxOn hne haH
  exact ⟨a η₁, a η₂, ha η₁, isMaxOn_iff.1 hmax η₁ hη₁, fun η hη => ⟨isMinOn_iff.1 hmin η hη, isMaxOn_iff.1 hmax η hη⟩⟩

set_option maxHeartbeats 2000000 in
/-- **(KH) for the (c) model on the near part of the paper's raw `Θ × S`, uniformly over a compact `H`** (`a`
continuous on `H`), prop:nlorders designs, any `d`, with the single input `hdiff`: the Hilbert–Schmidt bound
`tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d` on near × `H`. (The identification bound at `η₀` is `affModelK_htr_box_52c`, the
spectral bracket on near × `H` is `affModelK_KH_52c`.) -/
theorem affModelK_KH_paper_52c (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hCh : 0 < Ch) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hne : H.Nonempty) (haH : ContinuousOn a H) {Cd : ℝ} :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    (∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      ((Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀) * (Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀)).trace ≤ Cd) →
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      c' * ‖u‖ ^ 2 - C' ≤ Cv.klM n u.ofLp η := by
  intro M Cv U hdiff
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc hne haH
  set Bv : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBv
  obtain ⟨c, C, hc, htr⟩ := affModelK_htr_box_52c a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK
    hfill hCh w Cn Bv
  have htr' : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace :=
    htr.mono fun n hn u hu => hn u ⟨rawV_near_box hσ hslo hΘr n u.ofLp hu.1 hu.2, hu.2⟩
  exact affModelK_KH_52c a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn Θr hslo hΘr halo hah haB hc
    htr' hdiff


set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint ML over `Θr × H`, `H` compact, with (KH) discharged** (prop:nlorders designs, any `d`):
existence of a stage-statistic joint maximiser, and the efficiency of every joint maximiser from (FarH), (d3H),
(ChH) (as in `affFamilyK_nlbeta_c_jointH_52c`) and the Hilbert–Schmidt nuisance bound `hdiff` on near × `H`. -/
theorem affFamilyK_nlbeta_c_jointH_KH_52c (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) {Cd : ℝ} :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    -- (d3H)
    AsymptoticStats.UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H →
    -- (hdiff): the Hilbert–Schmidt nuisance bound, which gives (KH)
    (∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      ((C.Ef n u.ofLp η - C.Ef n u.ofLp C.η₀) * (C.Ef n u.ofLp η - C.Ef n u.ofLp C.η₀)).trace ≤ Cd) →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε : ENNReal}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M 1 L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
            (C.chaosMat n u η).trace)|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M C U hfar hd3 hdiff hfarC
  have hKH := affModelK_KH_paper_52c a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn
    Θr hslo hΘr hHc ⟨η0, hη0⟩ haH hdiff
  exact affFamilyK_nlbeta_c_jointH_52c a ha hdm hmβ Wq τ0 η0 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hcK'
    hKn w Cn hw hCn Θr hΘc hslo (fun v hv => (hΘr v hv).2.2.2.2.1) hΘ0 hHc hη0 haH hfar hd3 hKH hfarC

end MLEJets.NlBetaW
