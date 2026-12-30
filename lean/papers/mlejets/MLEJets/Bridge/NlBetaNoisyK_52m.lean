import MLEJets.Bridge.NlBetaNoisyTrunc_52m
import MLEJets.Bridge.P2HypKTrace

/-!
# `prop:nlbeta`(c), general family: (K) on the near region from the identification (trace) bound

Paper: `supp/part2.tex` l.612–620: "(K) on `Uₙ`: Proposition `prop:kl-ID` as in the proof of Proposition `prop:nlkl`
[…] Hence the divergence is at least `c|u|² − C` on `Uₙ`." `prop:kl-ID`(a) (`supp/tool_kl.tex`) turns the spectral
bracket (F1) and a lower bound `tr(Eₙ(u)²) ≥ c|u|² − C` into the divergence bound.

* **`nlbeta_hypK_of_trace_52m`**: for the general-family model `modelG_52m`, (K) on `P2near(2,U)` from (F1) on
  `P2near(4,𝒰)` (proved: `nlbeta_hypF1_near_52m`), `cubeHull(U) ⊆ 𝒰` and the identification bound
  `c|u|² − C ≤ tr(Eₙ(u)²)` on `P2near(2,U)` for the representation `repG_52m` (`P2IsCovAt.hypK_of_trace`; the
  general-family analogue of `affModelK_hypK_of_trace`).
* **`nlbeta_c_eta0_paper_tr_52m`**: `nlbeta_c_eta0_paper_nat_52m` with (K) replaced by that identification bound
  (the content of `prop:kl-ID` with `ass:nlbeta`(iv)).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix
open Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- **(K) on the near region from the identification bound** (see the module doc). -/
theorem nlbeta_hypK_of_trace_52m (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) {Θ' : Set (Fin q → ℝ)}
    {U : ℕ → Set (P2Vec (q + 1))}
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ P.noisyRawU_52m L Δ σ0sq κ Θ' n)
    (hLpos : ∀ᶠ n in atTop, 0 < L n)
    (hF1 : (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypF1
      (P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L (2 * 2)
        (P.noisyRawU_52m L Δ σ0sq κ Θ')) {P.η0})
    {c C : ℝ} (hcpos : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)
        (Fin.castSucc P.iβ) L 2 U n,
      c * ‖u‖ ^ 2 - C ≤ ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).E n u.ofLp).trace) :
    (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypK
      (P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2 U) := by
  set M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
  set R := P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs
  have hW := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  obtain ⟨c1, C1, hc1, hF⟩ := hF1
  have hsub : ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 U n,
      u ∈ P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ') n := by
    filter_upwards [hcub, hLpos] with n hn hLn u hu
    refine ⟨hn (subset_p2CubeHull (U n) hu.1), lt_of_lt_of_le hu.2 ?_⟩
    exact div_le_div_of_nonneg_right (by norm_num) hLn.le
  have hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
    ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local R d)
  refine hc.toP2IsCovAt.hypK_of_trace (C₀ := C1) (C := C) hc1 ?_ hcpos ?_
  · filter_upwards [hF, hsub] with n hn hs u hu x
    obtain ⟨hlo, hhi, -⟩ := hn u (hs u hu) P.η0 rfl
    have heig : ∀ i, c1 ≤ 1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n)
        (R.r n u.ofLp R.η₀)).eigenvalues i ∧
        1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp R.η₀)).eigenvalues i
          ≤ C1 := fun i =>
      ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
    exact R.sig_bracket_of_eig hW n u.ofLp heig x
  · filter_upwards [htr] with n hn u hu
    have := R.trace_sig_sq_eq hW n u.ofLp
    exact (hn u hu).trans_eq this.symm

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family under `NlBetaAss_52m`, `Lₙ = log N_n`, with (K) from the
identification bound**: `nlbeta_c_eta0_paper_nat_52m` with the input (K) replaced by `c|u|² − C ≤ tr(Eₙ(u)²)` on
`P2near(2,U)` (`nlbeta_hypK_of_trace_52m`). -/
theorem nlbeta_c_eta0_paper_tr_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
    Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN
      Cn).Γn n P.η0) cE CE) →
    ∀ {Cnz : ℝ}, ((∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) →
    (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {cK CK : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0
        wN Cn) (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n,
      cK * ‖u‖ ^ 2 - CK ≤ ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs).E n u.ofLp).trace) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0}) →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
     ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_nat_52m D2ℓ L K xd Δ hΔ σ0sq hσ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔ0 hβL cE CE hcE hEig Cnz hnoise hω Ds cK CK hcK htr hfar hd3
    hfarC hb hdes
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  obtain ⟨θlo, θhi, hbox⟩ := h.box
  have hΘc : IsCompact Θ := by rw [hbox]; exact isCompact_Icc
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hcub := P.cubeHull_noisyRawU_52m L Δ hΔ σ0sq hσ (κ0 := κ0) (κ := κ) hκ hΘc h.isOpen' h.sub hΔ0 hβL
    (U := P.noisyRawSet_52m L Δ σ0sq Θ S) (fun n => P.noisyRawSet_sub_52m L Δ σ0sq hσ hSκ n)
  obtain ⟨c1, C1, hc1, hev⟩ := P.nlbeta_hypF1_near_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ
    Cs ((A0.withL2Spec (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs)).withL2Nuis
      (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs) wN Cn) hd hN (2 * 2)
    (hκ0.trans hκ.le) _ hA1 hbA hKA (P.band_props_52m L Δ hLt hβL).2 (hK.eventually_gt_atTop 0)
  have hF1 : (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypF1
      (P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)
        (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) {P.η0} :=
    ⟨c1, C1, hc1, hev.mono fun n hn u hu η hη => by
      rw [Set.mem_singleton_iff.1 hη]; exact hn u hu P.η0 hN.η0mem⟩
  have hKid := P.nlbeta_hypK_of_trace_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    hcub (hLt.eventually_gt_atTop 0) hF1 hcK htr
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hΔ0 hβL hcE hEig hnoise hω Ds (fun _ _ => hKid) hfar hd3 hfarC
    hb hdes

end NlBetaFamily

end MLEJets.NlBeta
