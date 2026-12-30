import MLEJets.Bridge.NlBetaFarPaper_53h
import MLEJets.Bridge.RemlConvD3_51v
import MLEJets.Bridge.ContrTailL4_51v
import MLEJets.Bridge.ContrD3L4_51v
import MLEJets.Bridge.RemlOpCondL4_51v
import MLEJets.Bridge.ContrKL51v
import MLEJets.Bridge.DprL4_51v
import MLEJets.Bridge.NoisyReml51t
import MLEJets.Bridge.L2TailHSBaseL4

/-!
# `cor:reml` clause F for a general `NlBetaFamily`, nuisance fixed at `η₀`: the base reduction (53r)

Paper: main text `cor:reml`; `supp/remlbvm.tex` l.16–22 (REML/profile under the conditions of `thm:part2`(c));
`supp/tool_lik.tex` l.335–361 (REML as the likelihood of the contrasts, the profile term `D_n`);
`supp/part2.tex`, proof of `prop:nlbeta`(c).

The REML/profile analogue of the ML chain `nlbeta_c_eta0_G_ev_52u → … → nlbeta_c_paper_53h` is obtained by replacing,
in every layer, the ML conclusion by **`RemlConcl_53r`**: for regressors `X` of full rank and contrasts `Ac` spanning
`ker Xᵀ`, every REML or profile maximiser over `Uₙ × {η₀}` expands, `ϑ̂ = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under every `P_ξ`,
and has the limit law `N(0, Γ⁻¹)` along subsequences (`RemlStmt_53r`). `RemlConcl_53r` carries two premises that are
discharged at the top (`NlBetaRemlTop_53r`): the `C²` data of `log f` at `η₀` (for (d3) of the contrasts) and the
far-region data of the contrasts (`RemlFarData_53r`).

* `tailHSBody_contr_base_L4_53r`: `TailHSBody` of the contrasts at the base point `H₁ = {η₀}` (unbounded envelopes):
  `L2Rep.tailHSBody_base_L4` on the compressed representation `R.contr Q`.
* **`nlbeta_c_eta0_G_ev_52u_reml_53r`**: the REML/profile version of `nlbeta_c_eta0_G_ev_52u` (same hypotheses).
  Derived inside: (d3) at `η₀` of the contrasts (`unifQuadApproxOn_contr_base_L4`), `lem:remlfin`
  (`remlOpCond_of_l2_L4`), `TailHSBody` of the contrasts, (K) of the contrasts (`klM_of_hypK`, `klM_contr_lower`),
  `EigBdd`, admissibility of `Dpr` (`dAdm_Dpr_ev_L4`), the law (`law_of_expand_51t`, `nuisCondEigen_base_L4`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53r

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.MeanE
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

/-- **The far-region data of the contrasts** on `(Uₙ ∖ Uₙ^near) × {η₀}` in the form of `MeanData.far_U_c_d3`. -/
def RemlFarData_53r {m : ℕ → ℕ} {q r r₀ : ℕ} (Dm : MeanData m q (P2Vec r) r₀) (Uc Unear : ℕ → Set (Fin q → ℝ)) :
    Prop :=
  ∃ (Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)) (κf an bn : ℕ → ℝ),
    (∀ n, (Uc n \ Unear n) ×ˢ ({Dm.C.η₀} : Set (P2Vec r)) ⊆ Af n) ∧
    Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κf n / 2)) atTop (𝓝 0) ∧
    (∀ n, 0 < an n) ∧ (∀ n, an n ≤ bn n) ∧
    (∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) ∧
    (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) ∧
    Tendsto (fun n => κf n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop

/-- **The REML/profile statement** (expansion and limit law, every `ξ`, REML and profile) for maximisers over
`Uc × H₁`. -/
def RemlStmt_53r {m : ℕ → ℕ} {q r r₀ : ℕ} (Dm : MeanData m q (P2Vec r) r₀) (Uc : ℕ → Set (Fin q → ℝ))
    (H₁ : Set (P2Vec r)) : Prop :=
  ∀ ξ : Fin r₀ → ℝ,
    ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
      Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × P2Vec r,
      MaxSel G (fun n => Dm.meanExt.Pξ n ξ) Uc H₁ S →
      ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹))

/-- `S ⊆ cubeHull S`-free form: the Euclidean norm of a vector is at most `q` times its sup norm. -/
lemma norm_toLp_le_53r {q : ℕ} (v : Fin q → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin q))‖ ≤ q * ‖v‖ :=
  GaussianLean.Skeleton.norm_toLp_le_card_mul v

/-- The sup norm is at most the Euclidean norm. -/
lemma norm_le_toLp_53r {q : ℕ} (u : Fin q → ℝ) : ‖u‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q)) i

end MLEJets.Bridge.R53r

namespace MLEJets.Bridge.L2Rep

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.MeanE
open scoped ENNReal

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
  [MeasurableSpace X]

set_option maxHeartbeats 1000000 in
/-- **`TailHSBody` of the contrast data at the base point `H₁ = {η₀}`, unbounded envelopes**:
`tailHSBody_base_L4` on the compressed representation `R.contr Q` (symbols, envelopes and (E) are those of `R`;
(F1) by `specOn_contr`, (F4) by `hF4_contr_L4`, the weighted integrals only decrease). -/
theorem tailHSBody_contr_base_L4_53r {C : CovData m q N}
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (h𝒰c : ∀ n, Convex ℝ (𝒰 n)) (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hF1 : R.SpecOn 𝒰 {R.η₀} c₁ C₁) (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u, AEStronglyMeasurable (R.r n u R.η₀) (R.ν n))
    (hE : R.HE 𝒰 {R.η₀}) :
    TailHSBody (contrCov C A hA) U {C.η₀} := by
  set Q := contrQ C A hA V with hQdef
  have hQ : ∀ n, Q n * (Q n)ᵀ = 1 := contrQ_mul_transpose_l2 C A hA hW hη
  set RA := R.contr Q hQ with hRA
  have hWA : RA.WhitensCov (contrCov C A hA).Sig (contrW C A hA) := R.whitens_contr C A hA hW hη hint
  have hIA : ∀ᶠ n in atTop, RA.EnvInt n := by
    filter_upwards [hI] with n hn
    refine ⟨hn.1, fun a => ⟨?_, ?_⟩⟩
    · exact (R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => sq_nonneg _) ((hn.1 a).pow 2) (hn.2 a).1).1
    · exact (R.integrable_contr_chrW (Q := Q) (hQ := hQ)
        (fun x => by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _) ((hn.1 a).pow 4) (hn.2 a).2).1
  exact tailHSBody_base_L4 (R := RA) (C := contrCov C A hA) (V := contrW C A hA) hWA hη h𝒰c h𝒰b hhull hc₁
    (R.specOn_contr hint hF1) (R.hF4_contr_L4 h4 hI) hMm hIA hrm hE

end MLEJets.Bridge.L2Rep

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.MeanE MLEJets.Bridge.R53r
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- **The covariance data of the general-family model** `modelG_52m` (`Σₙ(u,η)` of `P.noisyCov`, `η₀`). -/
abbrev covG_53r (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) : CovData K (q + 1) (P2Vec r) :=
  ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
    ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
      (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)).cov

/-- **The REML/profile conclusion** replacing the ML conclusion `∀ uh eh, M.IsMax … → M.Expand …` along the chain:
given the `C²` data of `log f` at `η₀` and the far-region data of the contrasts, for every regressor/contrast pair,
every REML or profile maximiser over `Uₙ × {η₀}` expands under every `P_ξ` and has the limit law `N(0, Γ⁻¹)`. -/
def RemlConcl_53r (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) (U : ℕ → Set (P2Vec (q + 1))) : Prop :=
  (∃ Θ'' : Set (Fin q → ℝ), IsOpen Θ'' ∧ P.ϑ0 ∈ Θ'' ∧
    (∀ θ ∈ Θ'', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ) ∧
    (∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ'')) →
  ∀ {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (q + 1) (P2Vec r) r₀},
    Dm = meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk →
    RemlFarData_53r Dm (fun n => {u | WithLp.toLp 2 u ∈ U n})
      (fun n => {u | WithLp.toLp 2 u ∈
        P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2 U n}) →
    RemlStmt_53r Dm (fun n => {u | WithLp.toLp 2 u ∈ U n}) {P.η0}

set_option maxHeartbeats 8000000 in
/-- **`cor:reml` clause F for a general family, nuisance at `η₀`, base layer**: the REML/profile version of
`nlbeta_c_eta0_G_ev_52u`, with exactly its hypotheses (see the module docstring). -/
theorem nlbeta_c_eta0_G_ev_52u_reml_53r (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) (hwN : ∀ t, 0 ≤ wN t)
    (hCn : 0 ≤ Cn)
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hK : ∀ᶠ n in atTop, 0 < K n)
    {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θ' H w R CF BH) (hN2 : P.QuNearF2 Θ' H w CF D2ℓ) (hwm : ∀ j, Measurable (w j))
    (hCs : max (CsN R CF BH) 1 ≤ Cs) {κ0 : ℝ}
    (hκ0 : 0 < κ0) (hκ : κ0 < κ) (hΘ : IsCompact Θ) (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ')
    (h0' : P.ϑ0 ∈ Θ') {U : ℕ → Set (P2Vec (q + 1))}
    (hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n)
    (hUb : ∀ T, ∀ᶠ n in atTop, closedBall (0 : P2Vec (q + 1)) T ⊆ U n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).Γn n P.η0) c C)
    {Cnz : ℝ} (hnoise : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hV3 : P.V3ev_52u D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs)
    (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, max (2 * 2 / L n) 0 * Real.log (1 + Atr n) ≤ Bb)
    (hKA : Tendsto (fun n => (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2))) atTop (𝓝 0))
    (Ds : P2Design (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn))
    (hKid : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypK
        (P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          U))
    (hfar : P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L U {P.η0})
    (hd3 :
      let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0})
    (hfarC :
      let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
      let M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 U n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    P.RemlConcl_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn U := by
  unfold RemlConcl_53r MLEJets.Bridge.R53r.RemlStmt_53r
  intro hD2p r₀ k X hX Ac hspan hk Dm hDm hfarD
  obtain ⟨Θ'', hΘ''o, h0'', hD2, hD2c⟩ := hD2p
  obtain ⟨Af, κf, an, bn, hAf, hDf, han, hab, heig, heig0, hκf⟩ := hfarD
  obtain ⟨hint2, hint4, hL2, hL4⟩ := hV3
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hΘ' P.ϑ0 h0'
  set M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn with hMdef
  set Rg := P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs with hRg
  have hLoc : Rg.LocalM :=
    P.noisyRepB_localM_ev_52u D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm
      (fun n => le_max_right _ _) (hκ0.trans hκ) hCs hρ' hΘρ' hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hReg : Rg.RegL4 :=
    P.noisyRepB_regL4_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hwm
      hint2 hint4
  set hcm := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
      ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
        (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d) with hcmdef
  have hW : Rg.WhitensCov hcm.cov.Sig _ := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
    (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  have hdv : hcm.cov.IsDeriv := (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData_isDeriv
  have hint : ∀ n u η, Rg.IntSymb n (Rg.r n u η) := fun n u η =>
    P2CovData.l2Rep_intSymb (C := P.noisyCov L K xd Δ hΔ σ0sq hσ) (P.noisyBase L K xd Δ hΔ σ0sq hσ)
      (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z)) n u η
  have hdmη : ∀ n a u η, AEStronglyMeasurable (Rg.dr n a u η) (Rg.ν n) := by
    intro n a u η
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_fun_sum ?_ measurable_const
    · show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        P.noisyDrB_52m L Δ σ0sq n u η (Sum.inl p) (Pi.single a 1)
      simp_rw [P.noisyDrB_inl_52m]
      by_cases h : a = Fin.last q
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]
        exact (P.DrC_meas_at L (jetΔ Δ) n _ _ η).comp measurable_fst
  have hdm : ∀ n a u, AEStronglyMeasurable (Rg.dr n a u Rg.η₀) (Rg.ν n) := fun n a u => hdmη n a u _
  have hC2 := fun T => P.repG_hC2_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs hΘ''o h0'' hD2 hD2c hΔ0 hβL T
  -- (F1) on `P2near(4, 𝒰) × {η₀}` and (E)
  have hF1 : M.HypF1 (P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) H :=
    P.nlbeta_hypF1_near_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 hd hN (2 * 2)
      (hκ0.trans hκ).le Atr hA1 hbA hKA hbt hK
  obtain ⟨c1, C1, hc1, hev⟩ := hF1
  have hSpec : Rg.SpecOn (P.nearFQ_52m L Δ σ0sq κ Θ') {Rg.η₀} c1 C1 := by
    filter_upwards [hev] with n hn u hu η hη i
    rw [Set.mem_singleton_iff.1 hη]
    obtain ⟨hlo, hhi, -⟩ := hn (WithLp.toLp 2 u) hu P.η0 hN.η0mem
    exact ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
  have hE0 := P.noisyRepB_HE_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2
    (fun n => le_max_right _ _) (hκ0.le.trans hκ.le) hCs
  have hE : Rg.HE (P.nearFQ_52m L Δ σ0sq κ Θ') {Rg.η₀} := by
    filter_upwards [hE0] with n hn u hu η hη
    rw [Set.mem_singleton_iff.1 hη]
    exact hn u ⟨⟨hu.1.1, hu.2.le.trans (le_max_left _ _)⟩, hu.1.2⟩ P.η0 hN.η0mem
  -- the near set and its properties
  set Unear : ℕ → Set (Fin (q + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
    P2near M (Fin.castSucc P.iβ) L 2 U n} with hUnear
  have hball𝒰 : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.nearFQ_52m L Δ σ0sq κ Θ' n :=
    fun T => P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans hκ) hρ' hΘρ' hΔ0 hβL hLt T
  have hnear𝒰 : ∀ᶠ n in atTop, Unear n ⊆ P.nearFQ_52m L Δ σ0sq κ Θ' n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨h1, h2⟩ := hUsub n hu1
    refine ⟨⟨hsub h1, h2.trans hκ.le⟩, ?_⟩
    have h24 : 2 / L n ≤ 2 * 2 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    exact lt_of_lt_of_le hu2 h24
  have hUball : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ Unear n := by
    intro T
    have hT1 : (0 : ℝ) < |T| + 1 := by positivity
    have hsm : ∀ᶠ n in atTop, |Δ n (Fin.castSucc P.iβ) * L n| * (|T| + 1) < 2 := by
      have h := (hβL.abs.mul_const (|T| + 1))
      rw [abs_zero, zero_mul] at h
      exact h.eventually (gt_mem_nhds two_pos)
    filter_upwards [hUb (((q + 1 : ℕ) : ℝ) * |T|), hsm, hLt.eventually_gt_atTop 0] with n hb hsn hLn u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    refine ⟨hb ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_toLp_le_53r u).trans
        (mul_le_mul_of_nonneg_left (hu.trans (le_abs_self T)) (Nat.cast_nonneg _))
    · show |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
      have hu1 : |u (Fin.castSucc P.iβ)| ≤ |T| :=
        ((norm_le_pi_norm u _).trans hu).trans (le_abs_self T)
      rw [lt_div_iff₀ hLn]
      have e : |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| * L n =
          |Δ n (Fin.castSucc P.iβ) * L n| * |u (Fin.castSucc P.iβ)| := by
        rw [abs_mul, abs_mul, abs_of_pos hLn]; ring
      rw [e]
      calc |Δ n (Fin.castSucc P.iβ) * L n| * |u (Fin.castSucc P.iβ)|
          ≤ |Δ n (Fin.castSucc P.iβ) * L n| * (|T| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < 2 := hsn
  subst hDm
  set Dm := meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk with hDmdef
  -- (d3) of the contrasts at `η₀`
  have hbase : UnifQuadApproxOn (Pb (contrCov Dm.C Dm.A Dm.A_inj).toExper (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      (fun n u η y => (contrCov Dm.C Dm.A Dm.A_inj).toExper.L n u η y -
        (contrCov Dm.C Dm.A Dm.A_inj).toExper.L n 0 η y)
      (fun n => (contrCov Dm.C Dm.A Dm.A_inj).toExper.Z n (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      (fun n => (contrCov Dm.C Dm.A Dm.A_inj).toExper.Γ n (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      {(contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀} :=
    L2Rep.unifQuadApproxOn_contr_base_L4 (C := hcm.cov) Dm.A Dm.A_inj hdv hW rfl hint hdm hLoc hReg hC2
  have hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper {(contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀} :=
    contrNuisRem_singleton (contrCov Dm.C Dm.A Dm.A_inj).toExper
  have hd3A := unifQuadApproxOn_of_base_rem hbase hrem
  have hop : MLEJets.RemlFin.RemlOpCond Dm.C := remlOpCond_of_l2_L4 (C := hcm.cov) hW rfl hdv hLoc hReg
  -- `EigBdd Γₙ(η₀)`
  have hEigB : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
    have hE' := eigBdd_of_euclid hc hEig
    have hX' := (CovData.isCovExper_toExper hcm.cov).isGaussianExper
    convert hE' using 2 with n
    have h1 : Dm.C.toExper.Γ n Dm.C.toExper.η₀ = _ := hX'.Γ_eq n
    have h2 : M.Γn n P.η0 = hcm.cov.info n hcm.cov.η₀ := hcm.covLik.Γ_eq n
    rw [h1, h2, CovData.info_eq]
  -- (K) of the contrasts
  have hkl' : ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ ({Rg.η₀} : Set (P2Vec r)),
      c' * ‖u‖ ^ 2 - C' ≤ hcm.cov.klM n u η := by
    obtain ⟨c', C', hc', hkl⟩ := P2IsCovModel.klM_of_hypK hcm (hKid hb hdes)
    refine ⟨c', C', hc', hkl.mono fun n hn u hu η hη => ?_⟩
    rw [Set.mem_singleton_iff.1 hη]
    have h := hn (WithLp.toLp 2 u) hu
    have hsq : ‖u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_toLp_53r u) 2
    have : c' * ‖u‖ ^ 2 ≤ c' * ‖WithLp.toLp 2 u‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hc'.le
    exact le_trans (by linarith) h
  have hklA : ∃ c' C₀ : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ ({P.η0} : Set (P2Vec r)),
      c' * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η :=
    klM_contr_lower (C := hcm.cov) Dm.A Dm.A_inj hW rfl hint hk hc1 hSpec hnear𝒰 hkl'
  -- `TailHSBody` of the contrasts
  have htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear {P.η0} :=
    L2Rep.tailHSBody_contr_base_L4_53r (C := hcm.cov) Dm.A Dm.A_inj hW rfl hint
      (fun n => P.convex_nearFQ_52m L Δ σ0sq κ hN.conv n) hball𝒰
      (P.cubeHull_nearFQ_52m L Δ hΔ σ0sq hσ κ hκ hΘ hΘ' hsub hΔ0 hβL hLt hUsub) hc1 hSpec hLoc.2.1 hReg.2.2.1
      (Rg.envInt_of_regL4 hReg) hReg.1 hE
  -- admissibility of the profile term
  have hrm : ∀ n u η, AEStronglyMeasurable (Rg.r n u η) (Rg.ν n) := by
    intro n u η
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_fun_sum ?_ measurable_const
    exact (((Real.measurable_exp.comp (P.meas _ _)).div
      (P.noisyBase L K xd Δ hΔ σ0sq hσ).f0_meas).sub_const 1).comp measurable_fst
  have hr0 : ∀ᶠ n in atTop, ∀ η ∈ ({P.η0} : Set (P2Vec r)),
      Integrable (fun x => |Rg.r n 0 η x| * chrW (Rg.φ n) x) (Rg.ν n) := by
    refine Eventually.of_forall fun n η hη => ?_
    rw [Set.mem_singleton_iff.1 hη]
    have hz : ∀ x, Rg.r n 0 Rg.η₀ x = 0 := fun x => Rg.r_zero n x
    have e : (fun x => |Rg.r n 0 P.η0 x| * chrW (Rg.φ n) x) = fun _ => (0 : ℝ) := funext fun x => by
      rw [show P.η0 = Rg.η₀ from rfl, hz x, abs_zero, zero_mul]
    rw [e]; exact integrable_zero _ _ _
  have hdadm : ∃ D' : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear ({P.η0} : Set (P2Vec r)) ∧
      ∀ᶠ n in atTop, D' n = Dm.Dpr n :=
    Dm.dAdm_Dpr_ev_L4 hW rfl hc1 hSpec hE hLoc.1 hrm hdmη (Rg.envInt_of_regL4 hReg) hr0 hball𝒰 hnear𝒰
  -- assembly
  intro ξ G hG S hS
  have hexp := Dm.far_U_c_d3 hUball subset_rfl hd3A htail hklA hop hEigB (Set.mem_singleton _)
    (AsymptoticStats.Contig.refl _) hdadm (fun n u hu => hu.1) hAf hDf han hab heig heig0 hκf ξ G hG S hS
  refine ⟨hexp, fun hSm => ?_⟩
  have hη : NuisCondEigen Dm.C Dm.C.η₀ :=
    L2Rep.nuisCondEigen_base_L4 hdv (L2Rep.whitensAt_of_whitensCov hW) rfl hLoc hReg
  refine MeanData.law_of_expand_51t Dm ?_ hEigB ξ hexp hSm
  intro T hT
  exact attainsAt_of_cov (CovData.isCovExper_toExper _) hη.lan hη.hlind
    (fun i j => (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (sub_self _).symm) hT

end NlBetaFamily

end MLEJets.NlBeta
