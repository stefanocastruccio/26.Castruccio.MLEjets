import MLEJets.Bridge.NlBetaFarPaperReml_53r
import MLEJets.Bridge.NlBetaRemlFar_53r

/-!
# `cor:reml` clause F for a general `NlBetaFamily`, nuisance fixed at `η₀`: the paper-level statements (53r)

Paper: main text `cor:reml` (clause F: unknown smoothness with measurement error, under the conditions of
`thm:part2`(c)); `supp/remlbvm.tex` l.16–22; `supp/prop:reml`, `prop:qureml`; `supp/tool_lik.tex` l.335–361.

* **`nlbeta_reml_c_paper_53r`**: the REML/profile version of `nlbeta_c_paper_53h` (`prop:nlbeta`(c), `(τ,β)` jets):
  under `NlBetaAss_52m` + `QuNearF3w` + the design of `nlbeta_c_paper_53h` (verbatim), for every regressor matrix
  `X` of full rank and contrasts `Ac` spanning `ker Xᵀ`, every REML or profile maximiser over the paper's raw
  `Θ × {η₀} × S` satisfies, for every `ξ`, `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under `P_ξ`, and (measurable
  `ϑ`-component) `→ N(0, Γ⁻¹)` along every subsequence with `Γ_{φ(k)}(η₀) → Γ`.
* **`nlbeta_prof_c_paper_53r`**: the profile-likelihood case spelled out (`G = Lpr`).
* **`nlbeta_reml_c_paper_J_53r`**: general jets, with `ass:infoeps` (`NlBetaInfoEps_52u`) as input (the REML version
  of `nlbeta_c_paper_J_53h`).

The two premises of `RemlConcl_53r` are discharged here: the `C²` data of `log f` at `η₀` from the package
(`D2`, `D2cont`, `isOpen'`), and the far-region data of the contrasts by `NlBetaAss_52m.contrFar_53r`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks MLEJets.MeanE MLEJets.Bridge.R53r GaussianLean.Skeleton.LK
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d}
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ} {c C : ℝ}

/-- The `C²` premise of `RemlConcl_53r` from the package `NlBetaAss_52m`. -/
theorem NlBetaAss_52m.c2_53r
    {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∃ Θ'' : Set (Fin q → ℝ), IsOpen Θ'' ∧ P.ϑ0 ∈ Θ'' ∧
      (∀ θ ∈ Θ'', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ) ∧
      (∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ'') :=
  ⟨Θ', h.isOpen', h.ϑ0_mem_52m, fun θ hθ ω a => h.D2 θ hθ P.η0 h.η0_mem'_53h ω a,
    fun ω a => h.D2cont P.η0 h.η0_mem'_53h ω a⟩

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F for a general family, nuisance fixed at `η₀`, `(τ,β)` jets** (REML and profile, every `ξ`,
expansion and limit law; hypotheses those of `nlbeta_c_paper_53h` plus the regressor/contrast data). -/
theorem nlbeta_reml_c_paper_53r (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
      (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
      {Dm : MeanData K (q + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (P.covG_53r D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk →
      RemlStmt_53r Dm (fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S n})
        {P.η0} := by
  obtain ⟨Cs0, hmain⟩ := nlbeta_c_paper_53h_reml_53r L K xd D2ℓ σ0sq hσ h hF3 h2 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    r₀ k X hX Ac hspan hk Dm hDm => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill hb hdes h.c2_53r
    X hX Ac hspan hk hDm
    (h.contrFar_53r hd _ L K xd _ _ σ0sq hσ hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn X hX Ac hspan hk hDm)

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, profile likelihood, general family, `(τ,β)` jets, nuisance at `η₀`**: the case
`G = Lpr` of `nlbeta_reml_c_paper_53r` (every `ξ`, expansion and limit law). -/
theorem nlbeta_prof_c_paper_53r (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
      (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
      {Dm : MeanData K (q + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (P.covG_53r D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk →
      ∀ ξ : Fin r₀ → ℝ, ∀ Sel : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel Dm.meanExt.Lpr (fun n => Dm.meanExt.Pξ n ξ)
          (fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S n}) {P.η0} Sel →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(Sel n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
        ((∀ n, Measurable fun ω => (Sel n ω).1) →
          ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
            Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
            TendstoInDistribution (fun k ω => WithLp.toLp 2 ((Sel (φ k) ω).1)) atTop id
              (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨Cs0, hmain⟩ := nlbeta_reml_c_paper_53r L K xd D2ℓ σ0sq hσ h hF3 h2 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    r₀ k X hX Ac hspan hk Dm hDm ξ Sel hSel => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill hb hdes X hX Ac hspan hk hDm
    ξ _ (Set.mem_insert_of_mem _ rfl) Sel hSel

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F for a general family, nuisance fixed at `η₀`, general jets** (the REML version of
`nlbeta_c_paper_J_53h`): as `nlbeta_reml_c_paper_53r` without the `(τ,β)` restriction, with `ass:infoeps`
(`NlBetaInfoEps_52u`) as input. -/
theorem nlbeta_reml_c_paper_J_53r (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
      (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
      {Dm : MeanData K (q + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (P.covG_53r D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk →
      RemlStmt_53r Dm (fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S n})
        {P.η0} := by
  obtain ⟨Cs0, hmain⟩ := nlbeta_c_paper_J_53h_reml_53r L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    r₀ k X hX Ac hspan hk Dm hDm => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hm hCh hfill hb hdes h.c2_53r
    X hX Ac hspan hk hDm
    (h.contrFar_53r hd _ L K xd _ _ σ0sq hσ hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn X hX Ac hspan hk hDm)

end NlBetaFamily

end MLEJets.NlBeta
