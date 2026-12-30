import MLEJets.Bridge.P1PropQumle51oLip

/-!
# `prop:qumle` over a nuisance set: the last input weakened to asymptotic equicontinuity

The paper's proof of (d3) (supp/tool_lik.tex l.317-322) uses the Lipschitz bound in `(u,η)` with an
`O_P(1)` constant (`LkNuisRemLip`) only through a finite `δ`-net argument, for which asymptotic equicontinuity in
probability of the nuisance remainder suffices. This file states that weaker input and closes the chain with it.

* `LkNuisRemEqui` (def): for every `T`, `t > 0`, `ε > 0` there is `δ > 0` with, eventually,
  `P₀(∃ w, w' ∈ {‖u‖≤T} × H₁ : dist(w,w') < δ, |Rₙ(w) − Rₙ(w')| ≥ t) ≤ ε`;
* `lkNuisRemEqui_of_lip`: `LkNuisRemLip ⟹ LkNuisRemEqui`;
* `lkNuisRem_of_pt_equi`: pointwise convergence + equicontinuity ⟹ `LkNuisRem` (finite `δ`-net);
* **`prop_qumle_paper_51o_gen_Equi`**: `prop:qumle` (both claims) over `Θ × H₁`, any closed nonempty `H₁ ⊆ H`, the
  only named input `LkNuisRemEqui` (weaker than `LkNuisRemLip`, so this strengthens `prop_qumle_paper_51o_gen_Lip`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set MLEJets.Bridge
open scoped ENNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
  [NormedSpace ℝ N] {d : ℕ}

/-- **Asymptotic equicontinuity in probability of the nuisance remainder** (named; implied by the stochastic
Lipschitz bound `LkNuisRemLip`, supp/tool_lik.tex l.318-320). -/
def LkNuisRemEqui (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ (T t : ℝ) (ε : ℝ≥0∞), 0 < t → 0 < ε →
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
      ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
        dist w w' < δ ∧ t ≤ |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ≤ ε

/-- **The Lipschitz bound implies equicontinuity.** -/
theorem lkNuisRemEqui_of_lip {E : Exper Ω q N} {R : Rep q N d} (hlip : LkNuisRemLip E R) : LkNuisRemEqui E R := by
  intro U 𝒰 H H₁ hA T t ε ht hε
  obtain ⟨M, hM⟩ := hlip U 𝒰 H H₁ hA T ε hε
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨t / M', div_pos ht hM'0, hM.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
  obtain ⟨w, hw, w', hw', hd, htw⟩ := hω
  refine ⟨w, hw, w', hw', ?_⟩
  have hd0 : 0 ≤ dist w w' := dist_nonneg
  have h1 : M * dist w w' ≤ M' * dist w w' := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
  have h2 : M' * dist w w' < t := by rw [lt_div_iff₀ hM'0] at hd; linarith
  linarith

/-- **The nuisance remainder from pointwise convergence and equicontinuity** (finite `δ`-net of the compact
`{‖u‖ ≤ T} × H₁`). -/
theorem lkNuisRem_of_pt_equi {E : Exper Ω q N} {R : Rep q N d} (hpt : LkNuisRemPt E R) (hequi : LkNuisRemEqui E R) :
    LkNuisRem E R := by
  intro U 𝒰 H H₁ hA T ε hε
  have hP := hA.1
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hHk : IsCompact H := hP.2.2.2.2.1
  have hH₁c : IsClosed H₁ := hP.2.2.2.2.2.2.2.2.2.1
  have hKc : IsCompact (Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁) :=
    (isCompact_closedBall _ _).prod (hHk.of_isClosed_subset hH₁c hH₁H)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  have hε2 : (0 : ℝ≥0∞) < ε' / 2 := ENNReal.half_pos hε'.ne'
  obtain ⟨δ, hδ, hM⟩ := hequi U 𝒰 H H₁ hA T (ε / 2) (ε' / 2) (half_pos hε) hε2
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hKc hδ
  have hsum : Tendsto (fun n => ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum htf.toFinset (fun w hw =>
      hpt U 𝒰 H H₁ hA w.1 w.2 (htK ((Set.Finite.mem_toFinset htf).1 hw)).2 (ε / 2) (half_pos hε))
    simpa using this
  filter_upwards [hM, hsum.eventually (ge_mem_nhds hε2)] with n h1 h2
  calc Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
        ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}
      ≤ Pb E E.η₀ n ({ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
            dist w w' < δ ∧ ε / 2 ≤ |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ∪
          ⋃ w ∈ htf.toFinset, {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨u, hu, η, hη, hεu⟩ := hω
        have hw0 : (u, η) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁ :=
          ⟨mem_closedBall_zero_iff.2 hu, hη⟩
        obtain ⟨w, hwt, hwd⟩ := mem_iUnion₂.1 (hcov hw0)
        have hd : dist (u, η) w < δ := Metric.mem_ball.1 hwd
        by_cases hbad : ε / 2 ≤ |nuisRem E n (u, η).1 (u, η).2 ω - nuisRem E n w.1 w.2 ω|
        · exact Or.inl ⟨(u, η), hw0, w, htK hwt, hd, hbad⟩
        · refine Or.inr (mem_iUnion₂.2 ⟨w, (Set.Finite.mem_toFinset htf).2 hwt, ?_⟩)
          rw [not_le] at hbad
          have htri := abs_sub_abs_le_abs_sub (nuisRem E n u η ω) (nuisRem E n w.1 w.2 ω)
          show ε / 2 ≤ |nuisRem E n w.1 w.2 ω|
          have : ε ≤ |nuisRem E n u η ω| := hεu
          simp only at hbad
          linarith
    _ ≤ Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
            dist w w' < δ ∧ ε / 2 ≤ |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} +
          ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ε' / 2 + ε' / 2 := add_le_add h1 h2
    _ = ε' := ENNReal.add_halves ε'

/-- **Equicontinuity is trivial when the nuisance is known.** -/
theorem lkNuisRemEqui_of_singleton {E : Exper Ω q N} {R : Rep q N d} (hB : ∀ η, R.Bpt η → η = E.η₀) :
    LkNuisRemEqui E R :=
  lkNuisRemEqui_of_lip (lkNuisRemLip_of_singleton hB)

end GaussianLean.Skeleton.LK

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`prop:qumle`, both claims, over `Θ × H₁` for any closed nonempty `H₁ ⊆ H`, the only named input the asymptotic
equicontinuity `LkNuisRemEqui` of the nuisance remainder** (weaker than the stochastic Lipschitz bound of
supp/tool_lik.tex l.318-320; the pointwise remainder, (d3) at `η₀`, Steps 1, 2 and the contiguity are derived). -/
theorem prop_qumle_paper_51o_gen_Equi [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    (hequi : LkNuisRemEqui ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)))
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S) :
    (ConvP (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Z n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ ω‖)) ∧
      ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
          (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
          (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet L (P.ΔP L Kd x hx) Θn H₁ (cutP C0 L) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
            (P.DrC L (P.ΔP L Kd x hx))).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  exact P.prop_qumle_paper_51o_gen_rem hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n hSB Wh O hD2c
    (lkNuisRem_of_pt_equi (lkNuisRemPt_of_mat (CovData.isCovExper_toExper _)
      (P.lkNuisRemPtMat_repQ hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill
        hcs hsep hL hK1 hN hHc hSB Wh D2ℓ hC0
        (P.lkNuisRemPtK_repQ hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill
          hcs hsep hL hK1 hN hHc hSB Wh D2ℓ hC0))) hequi)
    hF3 hc4 hIV hFarB hMη hC0' hgradAll hη₁ hS

end NlBetaFamily

end MLEJets.NlBeta
