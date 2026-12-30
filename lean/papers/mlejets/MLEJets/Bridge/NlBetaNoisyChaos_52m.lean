import MLEJets.Bridge.NlBetaNoisyD3_52m
import MLEJets.Bridge.L2TailHSBaseL4
import MLEJets.DeriveP23Tail

/-!
# `prop:nlbeta`(c), general family: the far-region chaos bound of `thm:lk-main`(d1) (Step 2)

Paper: `supp/tool_lik.tex`, proof of `thm:lk-main`(d), Step 2 (the chaos part of the log-likelihood ratio is
`o(|u|²)` uniformly on `{T < |u|}` within `Uₙ`, from Hilbert–Schmidt growth bounds on cubes), used in `prop:nlbeta`(c)
through (U1) of `thm:far-U`.

For the general-family model `modelG_52m` this follows from the generic `L2Rep.tailHSBody_base_L4` (unbounded
symbols and envelopes, base point `H₁ = {η₀}`) applied to `repG_52m` on `𝒰ₙ = P2near(4, 𝒰)`:

* `nearFQ_52m`: `𝒰ₙ` in plain coordinates; `convex_nearFQ_52m`, `balls_nearFQ_52m`, `cubeHull_nearFQ_52m` ((P) for it);
* **`repG_tailHSBody_52m`**: `TailHSBody` of the model's covariance on `P2near(2,U) × {η₀}`, from (F1) on
  `P2near(4,𝒰)` (`nlbeta_hypF1_near_52m`), `LocalM` and `RegL4` of `repG_52m` and ass:F(i)–(ii);
* **`nlbeta_farChaos_52m`**: the far-region chaos bound in the form of the `hfarC` input of `nlbeta_c_eta0_G_52m`;
* **`nlbeta_c_eta0_paper_main_52m`**: `nlbeta_c_eta0_paper_d3_52m` with `hfarC` discharged. Remaining inputs: the
  orders of `prop:nlbeta`(a), the identification bound (`prop:kl-ID` with `ass:nlbeta`(iv)) and `cor:far`(c);
* **`nlbeta_c_eta0_paper_natΔ_52m`**: the same at the natural norming, noise clause discharged.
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

/-- `𝒰ₙ = P2near(4, noisyRawU κ Θ')` in plain coordinates. -/
def nearFQ_52m (Θ' : Set (Fin q → ℝ)) (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | WithLp.toLp 2 u ∈ P.noisyRawU_52m L Δ σ0sq κ Θ' n ∧
    |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 * 2 / L n}

theorem convex_nearFQ_52m {Θ' : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θ') (n : ℕ) :
    Convex ℝ (P.nearFQ_52m L Δ σ0sq κ Θ' n) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · have := P.convex_noisyRawU_52m L Δ σ0sq κ hΘ n hu.1 hv.1 ha hb hab
    exact this
  · have e : Δ n (Fin.castSucc P.iβ) * (a • u + b • v) (Fin.castSucc P.iβ) =
        a * (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)) + b * (Δ n (Fin.castSucc P.iβ) * v (Fin.castSucc P.iβ)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    rcases eq_or_lt_of_le ha with h0 | hapos
    · subst h0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hv.2
    · calc |a * (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)) + b * (Δ n (Fin.castSucc P.iβ) * v (Fin.castSucc P.iβ))|
          ≤ a * |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| + b * |Δ n (Fin.castSucc P.iβ) * v (Fin.castSucc P.iβ)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (2 * 2 / L n) + b * (2 * 2 / L n) := by
            refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2 hapos) (mul_le_mul_of_nonneg_left hv.2.le hb)
        _ = 2 * 2 / L n := by rw [← add_mul, hab, one_mul]

include hΔ hσ in
theorem balls_nearFQ_52m {Θ' : Set (Fin q → ℝ)} (hκ : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ) (hΘρ : ball P.ϑ0 ρ ⊆ Θ')
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.nearFQ_52m L Δ σ0sq κ Θ' n := by
  have hc : Tendsto (fun n => nc Δ σ0sq n * max T 0) atTop (𝓝 0) := by
    have := ((hΔ0 (Fin.last q)).div_const σ0sq).mul_const (max T 0)
    simpa [nc] using this
  have hb : Tendsto (fun n => |Δ n (Fin.castSucc P.iβ) * L n| * max T 0) atTop (𝓝 0) := by
    simpa using hβL.abs.mul_const (max T 0)
  filter_upwards [P.cptN_near L (jetΔ Δ) (fun a => hΔ0 (Fin.castSucc a)) hβL T ρ hρ,
    hc.eventually (ge_mem_nhds hκ), hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 * 2)),
    hLt.eventually_gt_atTop 0] with n hn hcn hbn hLn u hu
  have hu' : ‖u‖ ≤ T := by simpa using hu
  have hT0 : ∀ i, |u i| ≤ max T 0 := fun i =>
    (((norm_le_pi_norm u i).trans hu').trans (le_max_left _ _)).trans' (le_of_eq (Real.norm_eq_abs _).symm)
  refine ⟨⟨hΘρ (hn _ ((norm_jetRest_le u).trans hu')), ?_⟩, ?_⟩
  · have hc0 : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le
    show |nc Δ σ0sq n * u (Fin.last q)| ≤ κ
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_left (hT0 _) hc0).trans hcn
  · rw [lt_div_iff₀ hLn]
    calc |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| * L n
        = |Δ n (Fin.castSucc P.iβ) * L n| * |u (Fin.castSucc P.iβ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hLn]; ring
      _ ≤ |Δ n (Fin.castSucc P.iβ) * L n| * max T 0 := mul_le_mul_of_nonneg_left (hT0 _) (abs_nonneg _)
      _ < 2 * 2 := hbn

include hΔ hσ in
theorem cubeHull_nearFQ_52m {κ0 : ℝ} (hκ : κ0 < κ) {Θ Θ' : Set (Fin q → ℝ)} (hΘ : IsCompact Θ)
    (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ') (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    {U : ℕ → Set (P2Vec (q + 1))} (hU : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n) :
    ∀ᶠ n in atTop, GaussianLean.Skeleton.LK.cubeHull
      {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈ U n ∧
        |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n} ⊆ P.nearFQ_52m L Δ σ0sq κ Θ' n := by
  have hb : Tendsto (fun n => |Δ n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by simpa using hβL.abs
  filter_upwards [P.cubeHull_noisyRawU_52m L Δ hΔ σ0sq hσ hκ hΘ hΘ' hsub hΔ0 hβL hU,
    hb.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2)), hLt.eventually_gt_atTop 0] with n hn hbn hLn x hx
  obtain ⟨k, hkx, y, hy, hky⟩ := hx
  refine ⟨hn ⟨k, ⟨WithLp.toLp 2 y, hy.1, hky⟩, hkx⟩, ?_⟩
  have hxy : |x (Fin.castSucc P.iβ) - y (Fin.castSucc P.iβ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hky (Fin.castSucc P.iβ)).1, (hky (Fin.castSucc P.iβ)).2,
      (hkx (Fin.castSucc P.iβ)).1, (hkx (Fin.castSucc P.iβ)).2]
  have hΔb : |Δ n (Fin.castSucc P.iβ)| ≤ 2 / L n := by
    rw [le_div_iff₀ hLn]
    calc |Δ n (Fin.castSucc P.iβ)| * L n = |Δ n (Fin.castSucc P.iβ) * L n| := by
          rw [abs_mul, abs_of_pos hLn]
      _ ≤ 2 := hbn
  have e : Δ n (Fin.castSucc P.iβ) * x (Fin.castSucc P.iβ) = Δ n (Fin.castSucc P.iβ) * y (Fin.castSucc P.iβ) +
      Δ n (Fin.castSucc P.iβ) * (x (Fin.castSucc P.iβ) - y (Fin.castSucc P.iβ)) := by ring
  rw [e]
  calc |Δ n (Fin.castSucc P.iβ) * y (Fin.castSucc P.iβ) +
        Δ n (Fin.castSucc P.iβ) * (x (Fin.castSucc P.iβ) - y (Fin.castSucc P.iβ))|
      ≤ |Δ n (Fin.castSucc P.iβ) * y (Fin.castSucc P.iβ)| +
        |Δ n (Fin.castSucc P.iβ)| * |x (Fin.castSucc P.iβ) - y (Fin.castSucc P.iβ)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul (Δ n (Fin.castSucc P.iβ)) (x (Fin.castSucc P.iβ) - y (Fin.castSucc P.iβ))]
    _ < 2 / L n + 2 / L n * 1 := add_lt_add_of_lt_of_le hy.2 (mul_le_mul hΔb hxy (abs_nonneg _) (by positivity))
    _ = 2 * 2 / L n := by ring

/-- **The far-region chaos bound for the general-family model** (Step 2 of `thm:lk-main`(d), via
`L2Rep.tailHSBody_base_L4` on `𝒰ₙ = P2near(4, 𝒰)` and `farChaos_of_tailHSBody`): from (F1) on `P2near(4,𝒰) × {η₀}`,
`LocalM` and `RegL4` of `repG_52m`, ass:F(i)–(ii) on `Θ' × H` and (P) (`Θ` compact inside the open convex `Θ'`,
`U ⊆` image of `Θ × {|t| ≤ κ₀}`, `κ₀ < κ`). The conclusion is the `hfarC` input of `nlbeta_c_eta0_G_52m`. -/
theorem nlbeta_farChaos_52m (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θ' H w R CF BH) (hN2 : P.QuNearF2 Θ' H w CF D2ℓ) (hCs : max (CsN R CF BH) 1 ≤ Cs)
    {κ0 : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ) (hΘ : IsCompact Θ) (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ')
    (h0' : P.ϑ0 ∈ Θ') {U : ℕ → Set (P2Vec (q + 1))} (hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    (hLM : (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).LocalM)
    (hR : (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).RegL4)
    (hF1 : (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypF1
      (P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L (2 * 2)
        (P.noisyRawU_52m L Δ σ0sq κ Θ')) {P.η0}) :
    let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
        ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
          (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M (Fin.castSucc P.iβ) L 2 U n},
        T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε := by
  intro hc M
  set Rg := P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs
  have hW : Rg.WhitensCov hc.cov.Sig _ := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
    (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 hΘ' P.ϑ0 h0'
  obtain ⟨c1, C1, hc1, hev⟩ := hF1
  have hSpec : Rg.SpecOn (P.nearFQ_52m L Δ σ0sq κ Θ') {Rg.η₀} c1 C1 := by
    filter_upwards [hev] with n hn u hu η hη i
    rw [Set.mem_singleton_iff.1 hη]
    obtain ⟨hlo, hhi, -⟩ := hn (WithLp.toLp 2 u) hu P.η0 rfl
    exact ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
  have hE0 := P.noisyRepB_HE_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2
    (fun n => le_max_right _ _) (hκ0.trans hκ.le) hCs
  have hE : Rg.HE (P.nearFQ_52m L Δ σ0sq κ Θ') {Rg.η₀} := by
    filter_upwards [hE0] with n hn u hu η hη
    rw [Set.mem_singleton_iff.1 hη]
    exact hn u ⟨⟨hu.1.1, hu.2.le.trans (le_max_left _ _)⟩, hu.1.2⟩ P.η0 hN.η0mem
  have hTail : TailHSBody hc.cov (fun n => {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near M (Fin.castSucc P.iβ) L 2 U n}) {hc.cov.η₀} :=
    L2Rep.tailHSBody_base_L4 hW rfl (fun n => P.convex_nearFQ_52m L Δ σ0sq κ hN.conv n)
      (fun T => P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans_lt hκ) hρ hΘρ hΔ0 hβL hLt T)
      (P.cubeHull_nearFQ_52m L Δ hΔ σ0sq hσ κ hκ hΘ hΘ' hsub hΔ0 hβL hLt hUsub) hc1 hSpec hLM.2.1 hR.2.2.1
      (Rg.envInt_of_regL4 hR) hR.1 hE
  intro c' hc' ε hε
  exact farChaos_of_tailHSBody hTail hc' hε

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, for a general `NlBetaFamily` under `ass:nlbeta` + `ass:F` (`NlBetaAss_52m`), ML
over `Θ × {η₀} × S`, `Lₙ = log N_n`**: every maximiser of the likelihood satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`, for every envelope constant `C_* ≥ C_{*,0}` and every `κ > κ₀`.
Everything of the near region of `thm:lk-main` is proved ((P), (F1)–(F5), (E), (N), (B), (K) from the identification
bound, (d3), the chaos bound). The ONLY remaining inputs are the three analytic ingredients the paper also invokes:
(1) the orders of `prop:nlbeta`(a) (`Δₙ → 0`, `Δₙ_βLₙ → 0`, eigenvalues of `Γₙ` in `[c,C]`, `Δ²ₙₑK_n ≤ C`, the
(V3) envelope orders in frequency form); (2) the identification bound `c|u|² − C ≤ tr(Eₙ(u)²)` on `P2near(2,U)`
(`prop:kl-ID` with `ass:nlbeta`(iv)); (3) `cor:far`(c) at `C₀ = 2` (`thm:far-U`(c) with `ass:nlbeta`(iii)). -/
theorem nlbeta_c_eta0_paper_main_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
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
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_d3_52m D2ℓ L K xd Δ hΔ σ0sq hσ h hS hSκ hLn hK
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  refine ⟨max Cs0 (max (CsN R (C + Real.log 2) BH) 1), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔ0 hβL cE CE hcE hEig Cnz hnoise hω Ds cK CK hcK htr hfar
    hb hdes
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  obtain ⟨θlo, θhi, hbox⟩ := h.box
  have hΘc : IsCompact Θ := by rw [hbox]; exact isCompact_Icc
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3_of_orders_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnoise
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  have hCs' : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hLM := P.noisyRepB_localM_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) (lt_of_le_of_lt hκ0 hκ)
    hCs' hρ' hΘρ' hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm (Eventually.of_forall hint2) (Eventually.of_forall hint4)
  obtain ⟨c1, C1, hc1, hev⟩ := P.nlbeta_hypF1_near_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ
    Cs ((A0.withL2Spec (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs)).withL2Nuis
      (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs) wN Cn) hd hN (2 * 2)
    (hκ0.trans hκ.le) _ hA1 hbA hKA hbt (hK.eventually_gt_atTop 0)
  have hF1 : (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypF1
      (P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)
        (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) {P.η0} :=
    ⟨c1, C1, hc1, hev.mono fun n hn u hu η hη => by
      rw [Set.mem_singleton_iff.1 hη]; exact hn u hu P.η0 hN.η0mem⟩
  exact hmain Cs κ ((le_max_left _ _).trans hCs) hκ A0 wN Cn hwN hCn hd hD hxD hΔ0 hβL hcE hEig hnoise hω Ds
    hcK htr hfar (fun {_} hc' {_} hε => P.nlbeta_farChaos_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ
      σ0sq hσ κ Cs A0 wN Cn hN hN2 hCs' hκ0 hκ hΘc h.isOpen' h.sub h.ϑ0_mem_52m (U := P.noisyRawSet_52m L Δ σ0sq Θ S)
      (fun n => P.noisyRawSet_sub_52m L Δ σ0sq hσ hSκ n) hΔ0 hβL hLt hLM hR hF1 hc' hε) hb hdes

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, with the paper's natural norming `Δₙ = diag(Iₙ)^{-1/2}`**
(`natΔ`): `nlbeta_c_eta0_paper_main_52m` with the noise clause of `prop:nlbeta`(a) (`Δ²ₙₑK_n ≤ 4σ₀⁴`, `Δₙₑ → 0`,
`natΔ_noise`, every design in a bounded set) discharged. Remaining inputs: the jet part of `prop:nlbeta`(a)
(`Δₙₐ → 0` for the jet coordinates, `Δₙ_βLₙ → 0`, the eigenvalue bounds of `Γₙ`, the (V3) orders), the
identification bound and `cor:far`(c). -/
theorem nlbeta_c_eta0_paper_natΔ_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ a : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0)) →
    Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN
      Cn).Γn n P.η0) cE CE) →
    (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {cK CK : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0
        wN Cn) (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cK * ‖u‖ ^ 2 - CK ≤ ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_main_52m D2ℓ L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    σ0sq hσ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔj hβL cE CE hcE hEig hω Ds cK CK hcK htr hfar hb hdes
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hΔ0 hβL hcE hEig hnz hω Ds hcK htr hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
