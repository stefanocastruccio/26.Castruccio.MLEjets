import MLEJets.Bridge.NlBetaNoisyK_52m
import MLEJets.Bridge.L2D3L4
import MLEJets.Bridge.L2NuisBaseL4

/-!
# `prop:nlbeta`(b),(c), general family: (d3) of `thm:lk-main` at `η₀` (uniform quadratic approximation)

Paper: `supp/tool_lik.tex`, `thm:lk-main`(d) Step 3 (uniform quadratic approximation of the log-likelihood ratio on
balls), used in the proof of `prop:nlbeta`(c) through (U1) of `thm:far-U` (`supp/part2.tex` l.620).

For the general-family model `modelG_52m` (`NlBetaNoisyCG_52m`), (d3) at `η₀` follows from the generic
`L2Rep.unifQuadApproxOn_base_L4` once the representation `repG_52m` has `LocalM`, `RegL4` and second symbol
derivatives continuous in `u` on balls; the last needs `log f` to be `C²` (`ass:F`, `NlBetaAss_52m.D2cont`).

* `continuousAt_Dℓ_52m`: the score `ϑ ↦ Dℓ_ϑ` is continuous where its coordinates are differentiable;
* `continuousAt_D2rN_52m`: `v ↦ D2rN(v)` is continuous at every `v` with `ϑ(n,v) ∈ Θ'` (`Θ'` open);
* **`repG_hC2_52m`**: `u ↦ ∂²R_u` is continuous on every ball, eventually;
* **`nlbeta_d3_52m`**: (d3) at `η₀` for `modelG_52m`;
* **`nlbeta_c_eta0_paper_d3_52m`**: `nlbeta_c_eta0_paper_tr_52m` with the input (d3) discharged.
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

lemma continuousAt_Dℓ_52m {θ : Fin q → ℝ} {η : P2Vec r} {ω : EuclideanSpace ℝ (Fin d)}
    (h : ∀ a, DifferentiableAt ℝ (fun t => P.Dℓ t η ω (Pi.single a 1)) θ) :
    ContinuousAt (fun t => P.Dℓ t η ω) θ := by
  rw [continuousAt_clm_apply]
  intro y
  simp_rw [P.Dℓ_apply_sum _ _ _ y]
  exact tendsto_finsetSum _ fun a _ => continuousAt_const.mul (h a).continuousAt

lemma continuousAt_cptN_52m (L : ℕ → ℝ) (δ : ℕ → Fin q → ℝ) (n : ℕ) (v : Fin q → ℝ) :
    ContinuousAt (fun v => P.cptN L δ n v) v := by
  show ContinuousAt (fun v => P.ϑ0 + P.cclm (L n) (δ n) v) v
  exact (continuous_const.add (P.cclm (L n) (δ n)).continuous).continuousAt

/-- `v ↦ D2rN(v)` is continuous at `v` when the score is differentiable near `ϑ(n,v)` and `D²ℓ` is continuous there. -/
lemma continuousAt_D2rN_52m (L : ℕ → ℝ) (δ : ℕ → Fin q → ℝ) (n : ℕ) (a : Fin q) {v : Fin q → ℝ}
    {η : P2Vec r} {ω : EuclideanSpace ℝ (Fin d)}
    (hD : ∀ b, DifferentiableAt ℝ (fun t => P.Dℓ t η ω (Pi.single b 1)) (P.cptN L δ n v))
    (hD2 : ContinuousAt (fun t => D2ℓ t η ω a) (P.cptN L δ n v)) :
    ContinuousAt (fun v => P.D2rN D2ℓ L δ n a v η ω) v := by
  have hc := P.continuousAt_cptN_52m L δ n v
  have hℓ : ContinuousAt (fun v => Real.exp (P.ℓ (P.cptN L δ n v) η ω) / P.f0 ω) v := by
    have h1 : ContinuousAt (fun t => P.ℓ t η ω) (P.cptN L δ n v) := (P.d1 (P.cptN L δ n v) η ω).continuousAt
    exact (Real.continuous_exp.continuousAt.comp (h1.comp hc)).div_const _
  have hDl : ContinuousAt (fun v => P.Dℓ (P.cptN L δ n v) η ω) v :=
    ContinuousAt.comp (g := fun t => P.Dℓ t η ω) (P.continuousAt_Dℓ_52m hD) hc
  have hD2' : ContinuousAt (fun v => D2ℓ (P.cptN L δ n v) η ω a) v :=
    ContinuousAt.comp (g := fun t => D2ℓ t η ω a) hD2 hc
  have hDr : ContinuousAt (fun v => P.DrC L δ n v η ω) v := by
    show ContinuousAt (fun v => (Real.exp (P.ℓ (P.cptN L δ n v) η ω) / P.f0 ω) •
      (P.Dℓ (P.cptN L δ n v) η ω).comp (P.cclm (L n) (δ n))) v
    exact hℓ.smul (hDl.clm_comp (continuousAt_const (y := P.cclm (L n) (δ n))))
  have hsc : ContinuousAt (fun v => δ n a * (P.Dℓ (P.cptN L δ n v) η ω (Pi.single a 1) +
      (if a = P.iβ then 2 * L n else 0))) v :=
    ((hDl.clm_apply (continuousAt_const (y := (Pi.single a 1 : Fin q → ℝ)))).add continuousAt_const).const_mul
      (δ n a)
  have hA : ContinuousAt (fun v => (Real.exp (P.ℓ (P.cptN L δ n v) η ω) / P.f0 ω) •
      (δ n a • (D2ℓ (P.cptN L δ n v) η ω a).comp (P.cclm (L n) (δ n)))) v :=
    hℓ.smul ((hD2'.clm_comp (continuousAt_const (y := P.cclm (L n) (δ n)))).const_smul (δ n a))
  unfold D2rN
  exact hA.add (hsc.smul hDr)

/-- **The second symbol derivatives of `repG_52m` are continuous on balls**, eventually (`log f` is `C²` on the open
`Θ' ∋ ϑ₀`, `Δₙ → 0`, `Δₙ_βLₙ → 0`). -/
theorem repG_hC2_52m {Θ' : Set (Fin q → ℝ)} (hΘ' : IsOpen Θ') (h0 : P.ϑ0 ∈ Θ')
    (hD2 : ∀ θ ∈ Θ', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ)
    (hD2c : ∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ')
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).D2r n a u
      (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).η₀ x) (closedBall 0 T) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΘ' P.ϑ0 h0
  filter_upwards [P.cptN_near L (jetΔ Δ) (fun a => hΔ0 (Fin.castSucc a)) hβL T ρ hρ] with n hn a x
  intro u hu
  have hu' : ‖u‖ ≤ T := by simpa using hu
  have hjet : P.cptN L (jetΔ Δ) n (jetRest q u) ∈ Θ' := hball (hn _ ((norm_jetRest_le u).trans hu'))
  refine ContinuousAt.continuousWithinAt ?_
  cases x with
  | inl p =>
    show ContinuousAt (fun u => P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u P.η0 (Sum.inl p)) u
    by_cases h : a = Fin.last q
    · simp only [noisyD2rB_52m, Sum.elim_inl, h, dite_true]; exact continuousAt_const
    · simp only [noisyD2rB_52m, Sum.elim_inl, h, dite_false]
      have hcomp := (P.continuousAt_D2rN_52m D2ℓ L (jetΔ Δ) n (a.castPred h)
        (v := jetRest q u) (η := P.η0) (ω := p.1)
        (fun b => (hD2 _ hjet p.1 b).differentiableAt)
        ((hD2c p.1 (a.castPred h)).continuousAt (hΘ'.mem_nhds hjet))).comp
        (jetRest q).continuous.continuousAt
      exact hcomp.clm_comp continuousAt_const
  | inr j =>
    show ContinuousAt (fun u => P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u P.η0 (Sum.inr j)) u
    by_cases h : a = Fin.last q
    · simp only [noisyD2rB_52m, Sum.elim_inr, h, ite_true]
      have hnoiseCts : Continuous (fun u : Fin (q + 1) → ℝ =>
          Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n) := by fun_prop
      exact hnoiseCts.continuousAt.smul continuousAt_const
    · simp only [noisyD2rB_52m, Sum.elim_inr, h, ite_false]; exact continuousAt_const

/-- **(d3) at `η₀` for the general-family model** (`thm:lk-main`(d), Step 3): from `LocalM`, `RegL4` of `repG_52m`
and `log f` `C²` on `Θ' ∋ ϑ₀` at `η₀`. The statement is the `hd3` input of `nlbeta_c_eta0_G_52m`. -/
theorem nlbeta_d3_52m (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) {Θ' : Set (Fin q → ℝ)} (hΘ' : IsOpen Θ')
    (h0 : P.ϑ0 ∈ Θ')
    (hD2 : ∀ θ ∈ Θ', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ)
    (hD2c : ∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ')
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hLM : (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).LocalM)
    (hR : (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).RegL4) :
    let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
        ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
          (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
      (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0} := by
  intro hc
  set R := P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs
  have hdv : hc.cov.IsDeriv := (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData_isDeriv
  have hW : R.WhitensAt hc.cov.Sig _ :=
    L2Rep.whitensAt_of_whitensCov (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
      (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z)))
  have hη : NuisCondEigen hc.cov R.η₀ := L2Rep.nuisCondEigen_base_L4 hdv hW rfl hLM hR
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n R.η₀ i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self (hc.cov.info n hc.cov.η₀ i j)).symm
  exact L2Rep.unifQuadApproxOn_base_L4 hc.cov.isCovExper_toExper hdv hW rfl hLM hR
    (fun T => P.repG_hC2_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs hΘ' h0 hD2 hD2c hΔ0 hβL T) hη hc1

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family under `NlBetaAss_52m`, `Lₙ = log N_n`, (K) from the
identification bound, (d3) proved** (`nlbeta_d3_52m`, using that `log f` is `C²`, `NlBetaAss_52m.D2cont`): every
maximiser of the likelihood over `Θ × {η₀} × S` expands. Remaining inputs: the orders of `prop:nlbeta`(a) (rates,
eigenvalues of `Γₙ`, noise clause, (V3) in frequency form), the identification bound (`prop:kl-ID` with
`ass:nlbeta`(iv)), `cor:far`(c) at `C₀ = 2`, and the far-region chaos bound on `P2near(2,U)`. -/
theorem nlbeta_c_eta0_paper_d3_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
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
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_tr_52m D2ℓ L K xd Δ hΔ σ0sq hσ h hS hSκ hLn hK
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  refine ⟨max Cs0 (max (CsN R (C + Real.log 2) BH) 1), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔ0 hβL cE CE hcE hEig Cnz hnoise hω Ds cK CK hcK htr hfar
    hfarC hb hdes
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨Cη, RH, hnb⟩ := h.nuis
  have hη0' : P.η0 ∈ H' := hnb.mem
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3_of_orders_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnoise
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) (lt_of_le_of_lt hκ0 hκ)
    ((le_max_right _ _).trans hCs) hρ' hΘρ' hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm (Eventually.of_forall hint2) (Eventually.of_forall hint4)
  have hd3 := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn h.isOpen'
    h.ϑ0_mem_52m (fun θ hθ ω a => h.D2 θ hθ P.η0 hη0' ω a) (fun ω a => h.D2cont P.η0 hη0' ω a) hΔ0 hβL hLM hR
  exact hmain Cs κ ((le_max_left _ _).trans hCs) hκ A0 wN Cn hwN hCn hd hD hxD hΔ0 hβL hcE hEig hnoise hω Ds
    hcK htr hfar hd3 hfarC hb hdes

end NlBetaFamily

end MLEJets.NlBeta
