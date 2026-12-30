import MLEJets.Bridge.NlBetaNoisyNear_52m
import MLEJets.Bridge.P2NlBetaBase

/-!
# `prop:nlbeta`(c) for a general `NlBetaFamily`, nuisance at `η₀`: the reduction to the remaining analytic inputs

Paper: `supp/part2.tex`, proof of (b) and of the near region in (c) (l.594–620) and of the far region (l.622–629).
`Uₙ` is the image of `Θ × S`; in Lean any maximisation set inside the image of `Θ × {σ₀²e^t : |t| ≤ κ₀}` that
contains every ball eventually. `𝒰ₙ` is the image of `Θ' × S'` (`S' = {σ₀²e^t : |t| ≤ κ}`, `κ > κ₀`); `Θ` compact
inside the open `Θ'`.

(P) for these sets (any `NlBetaFamily`):
* **`convex_noisyRawU_52m`**: `𝒰ₙ` is convex (`Θ'` convex; centred coordinates are affine in raw ones);
* **`balls_noisyRawU_52m`**: `𝒰ₙ` contains every ball eventually (`Θ' ⊇ B(ϑ₀,ρ)`, `Δₙ → 0`, `Δₙ_βLₙ → 0`);
* **`cubeHull_noisyRawU_52m`**: `cubeHull(Uₙ) ⊆ 𝒰ₙ` eventually (`Θ` compact `⊆ Θ'` open, `κ₀ < κ`).

Assembly:
* **`nlbeta_hypNlBetaNear2_52m`**: the near-region hypothesis `P2HypNlBetaNear2` of `prop:nlbeta` at `C₀ = 2`,
  `H = {η₀}`, for the general-family model with the local atoms read on `noisyRepB_52m`: (P) as above, (E) by
  `nlbeta_hypE_near_52m`, (F2)–(F5) and (B) from `nlbeta_hypNlBetaLocal_52m`. Named inputs: (F1), (N) and (K) on the
  near sets, and the local hypotheses `HypNlBetaLocal` (whose `LocalM` part is `noisyRepB_localM_52m`).
* **`nlbeta_c_eta0_52m`**: **`prop:nlbeta`(c) for a general family, nuisance at `η₀`**: every maximiser of the
  likelihood over `Uₙ × {η₀}` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` (`P2IsCovModel.nlbeta_c2_base_cov`). Named
  inputs: `cor:far`(c) at `C₀ = 2` (`hfar`), (F1), (N), (K) on the near sets, the local hypotheses, (d3) and the
  far-region chaos bound of `thm:lk-main`(d1) on `P2near(2,U)`.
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
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-! ### (P) -/

lemma cptN_jet_add_52m (n : ℕ) (u v : P2Vec (q + 1)) :
    P.cptN L (jetΔ Δ) n (jetRest q (u + v).ofLp) =
      P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) + P.cclm (L n) (jetΔ Δ n) (jetRest q v.ofLp) := by
  simp only [cptN, WithLp.ofLp_add, map_add]
  abel

lemma norm_ofLp_le_52m (u : P2Vec (q + 1)) : ‖jetRest q u.ofLp‖ ≤ ‖u‖ :=
  (norm_jetRest_le _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i)

/-- **`𝒰ₙ` is convex.** -/
theorem convex_noisyRawU_52m (κ : ℝ) {Θc : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θc) (n : ℕ) :
    Convex ℝ (P.noisyRawU_52m L Δ σ0sq κ Θc n) := by
  intro u hu v hv a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_⟩
  · have e : P.cptN L (jetΔ Δ) n (jetRest q (a • u + (1 - a) • v).ofLp) =
        a • P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) + (1 - a) • P.cptN L (jetΔ Δ) n (jetRest q v.ofLp) := by
      simp only [cptN, WithLp.ofLp_add, WithLp.ofLp_smul, map_add, map_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact hΘ hu.1 hv.1 ha hb hab
  · have e : nc Δ σ0sq n * (a • u + (1 - a) • v) (Fin.last q) =
        a * (nc Δ σ0sq n * u (Fin.last q)) + (1 - a) * (nc Δ σ0sq n * v (Fin.last q)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
    calc |a * (nc Δ σ0sq n * u (Fin.last q)) + (1 - a) * (nc Δ σ0sq n * v (Fin.last q))|
        ≤ a * |nc Δ σ0sq n * u (Fin.last q)| + (1 - a) * |nc Δ σ0sq n * v (Fin.last q)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul a, abs_mul (1 - a), abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * κ + (1 - a) * κ := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = κ := by ring

include hΔ hσ in
/-- **`𝒰ₙ` contains every ball eventually.** -/
theorem balls_noisyRawU_52m {κ : ℝ} (hκ : 0 < κ) {Θc : Set (Fin q → ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
    (hΘρ : ball P.ϑ0 ρ ⊆ Θc) (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (0 : P2Vec (q + 1)) T ⊆ P.noisyRawU_52m L Δ σ0sq κ Θc n := by
  have hc : Tendsto (fun n => nc Δ σ0sq n * max T 0) atTop (𝓝 0) := by
    have := ((hΔ0 (Fin.last q)).div_const σ0sq).mul_const (max T 0)
    simpa [nc] using this
  filter_upwards [P.cptN_near L (jetΔ Δ) (fun a => hΔ0 (Fin.castSucc a)) hβL T ρ hρ,
    hc.eventually (ge_mem_nhds hκ)] with n hn hcn u hu
  have hu' : ‖u‖ ≤ T := by simpa using hu
  refine ⟨hΘρ (hn _ ((norm_ofLp_le_52m u).trans hu')), ?_⟩
  have h1 : |u (Fin.last q)| ≤ max T 0 := by
    have := PiLp.norm_apply_le u (Fin.last q)
    rw [Real.norm_eq_abs] at this
    exact (this.trans hu').trans (le_max_left _ _)
  have hc0 : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul_of_nonneg_left h1 hc0).trans hcn

include hΔ hσ in
/-- **`cubeHull(Uₙ) ⊆ 𝒰ₙ` eventually** for `Uₙ ⊆` the image of `Θ × S` (`Θ` compact), `𝒰ₙ` the image of `Θ' × S'`
(`Θ'` open, `Θ ⊆ Θ'`, `κ₀ < κ`). -/
theorem cubeHull_noisyRawU_52m {κ0 κ : ℝ} (hκ : κ0 < κ) {Θ Θ' : Set (Fin q → ℝ)} (hΘ : IsCompact Θ)
    (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ') (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {U : ℕ → Set (P2Vec (q + 1))} (hU : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n) :
    ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ P.noisyRawU_52m L Δ σ0sq κ Θ' n := by
  obtain ⟨δ, hδ, hδs⟩ := hΘ.exists_cthickening_subset_open hΘ' hsub
  have hc : Tendsto (fun n => nc Δ σ0sq n) atTop (𝓝 0) := by
    simpa [nc] using (hΔ0 (Fin.last q)).div_const σ0sq
  filter_upwards [P.cptN_near L (jetΔ Δ) (fun a => hΔ0 (Fin.castSucc a)) hβL 1 δ hδ,
    hc.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < κ - κ0))] with n hn hcn x hx
  obtain ⟨k, ⟨y, hy, hky⟩, hkx⟩ := hx
  have hxy : ∀ i, |(x - y) i| ≤ 1 := fun i => by
    simp only [PiLp.sub_apply]
    rw [abs_le]; constructor <;> linarith [(hky i).1, (hky i).2, (hkx i).1, (hkx i).2]
  have hyU := hU n hy
  have hxe : x = y + (x - y) := by abel
  refine ⟨?_, ?_⟩
  · have hjn : ‖jetRest q (x - y).ofLp‖ ≤ 1 := (norm_jetRest_le _).trans
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        simpa [Real.norm_eq_abs] using hxy i)
    have hb := hn _ hjn
    have hdist : dist (P.cptN L (jetΔ Δ) n (jetRest q x.ofLp)) (P.cptN L (jetΔ Δ) n (jetRest q y.ofLp)) < δ := by
      rw [hxe, P.cptN_jet_add_52m, dist_eq_norm]
      simp only [add_sub_cancel_left]
      rw [mem_ball, dist_eq_norm, cptN, add_sub_cancel_left] at hb
      exact hb
    rw [hxe] at hdist ⊢
    refine hδs (Metric.mem_cthickening_of_dist_le _ _ δ Θ hyU.1 ?_)
    rw [hxe] at hdist
    simpa using hdist.le
  · have hc0 : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le
    have e : nc Δ σ0sq n * x (Fin.last q) =
        nc Δ σ0sq n * y (Fin.last q) + nc Δ σ0sq n * (x - y) (Fin.last q) := by
      simp only [PiLp.sub_apply]; ring
    rw [e]
    calc |nc Δ σ0sq n * y (Fin.last q) + nc Δ σ0sq n * (x - y) (Fin.last q)|
        ≤ |nc Δ σ0sq n * y (Fin.last q)| + nc Δ σ0sq n * |(x - y) (Fin.last q)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul (nc Δ σ0sq n) ((x - y) (Fin.last q)), abs_of_nonneg hc0]
      _ ≤ κ0 + nc Δ σ0sq n * 1 := add_le_add hyU.2 (mul_le_mul_of_nonneg_left (hxy _) hc0)
      _ ≤ κ := by linarith

/-! ### The near-region hypothesis and `prop:nlbeta`(c) at `η₀` -/

variable (A : P2Atoms (q + 1) r K) (κ0 κ Cs : ℝ)

/-- The general-family model with the local atoms read on `noisyRepB_52m` at the band `bₙ = max(4/Lₙ, 0)` of the
near region `P2near(2C₀, ·)`, `C₀ = 2`. -/
def modelB_52m : P2Model (q + 1) r :=
  (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel
    (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)

/-- **The near-region hypothesis of `prop:nlbeta` at `C₀ = 2`, `H = {η₀}`, for a general family**: `Uₙ` the image of
`Θ × S` (`|t| ≤ κ₀`), `𝒰ₙ` that of `Θ' × S'` (`|t| ≤ κ`, `κ₀ < κ`). (P) and (E) are proved; named inputs: the
local hypotheses `hloc` (see `nlbeta_hypNlBetaLocal_52m`, `noisyRepB_localM_52m`), (F1) and (N) on `P2near(4,𝒰)`,
(K) on `P2near(2,U)`. -/
theorem nlbeta_hypNlBetaNear2_52m {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θ' H w R CF BH) (hN2 : P.QuNearF2 Θ' H w CF D2ℓ) (hCs : max (CsN R CF BH) 1 ≤ Cs)
    (hκ0 : 0 < κ0) (hκ : κ0 < κ) (hΘ : IsCompact Θ) (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ')
    (h0' : P.ϑ0 ∈ Θ') {U : ℕ → Set (P2Vec (q + 1))}
    (hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n)
    (hUb : ∀ T, ∀ᶠ n in atTop, closedBall (0 : P2Vec (q + 1)) T ⊆ U n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLpos : ∀ᶠ n in atTop, 0 < L n)
    (nobs : ℕ → ℝ) (Ds : P2Design (P.modelB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ Cs))
    (hloc : Ds.HypNlBetaLocal nobs {P.η0})
    (hrest : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (let M := P.modelB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ Cs
      M.HypF1 (P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) {M.η0} ∧
      M.HypN (P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) {M.η0} ∧
      M.HypK (P2near M (Fin.castSucc P.iβ) L 2 U))) :
    P2HypNlBetaNear2 Ds nobs (Fin.castSucc P.iβ) L U
      (P.noisyRawU_52m L Δ σ0sq κ Θ') {P.η0} := by
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hΘ' P.ϑ0 h0'
  refine Ds.hypNlBetaNear2_singleton nobs (Fin.castSucc P.iβ) hloc hLpos hβL
    (fun n => P.convex_noisyRawU_52m L Δ σ0sq κ hN.conv n)
    (fun T => P.balls_noisyRawU_52m L Δ hΔ σ0sq hσ (hκ0.trans hκ) hρ' hΘρ' hΔ0 hβL T)
    hUb
    (P.cubeHull_noisyRawU_52m L Δ hΔ σ0sq hσ hκ hΘ hΘ' hsub hΔ0 hβL hUsub)
    (fun hb hdes => ?_)
  obtain ⟨hF1, hNu, hK⟩ := hrest hb hdes
  refine ⟨hF1, ?_, hNu, hK⟩
  have hE := P.nlbeta_hypE_near_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A d hN hN2 (hκ0.trans hκ).le 2 hCs
  exact hE.mono fun n hn u hu η hη => hn u hu η (by rw [Set.mem_singleton_iff.1 hη]; exact hN.η0mem)

/-- **`prop:nlbeta`(c) for a general `NlBetaFamily`, nuisance at `η₀`** (`supp/part2.tex` l.572–574, `H₁ = {η₀}`):
every maximiser of the likelihood over `Uₙ × {η₀}` (`Uₙ` the image of `Θ × S` in centred coordinates) satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. Proved: (P), (E), and the reduction of `thm:lk-main`(d1) to (d3), (K) and the
chaos bound. Named inputs: `cor:far`(c) at `C₀ = 2` (`hfar`; `thm:far-U`(c) with `ass:nlbeta`(iii)), the local
hypotheses (`hloc`), (F1), (N), (K) on the near sets (`hrest`), (d3) at `η₀` (`hd3`) and the far-region chaos bound
on `P2near(2,U)` (`hfarC`). -/
theorem nlbeta_c_eta0_52m {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θ' H w R CF BH) (hN2 : P.QuNearF2 Θ' H w CF D2ℓ) (hCs : max (CsN R CF BH) 1 ≤ Cs)
    (hκ0 : 0 < κ0) (hκ : κ0 < κ) (hΘ : IsCompact Θ) (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ')
    (h0' : P.ϑ0 ∈ Θ') {U : ℕ → Set (P2Vec (q + 1))}
    (hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n)
    (hUb : ∀ T, ∀ᶠ n in atTop, closedBall (0 : P2Vec (q + 1)) T ⊆ U n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLpos : ∀ᶠ n in atTop, 0 < L n)
    (nobs : ℕ → ℝ) (Ds : P2Design (P.modelB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ Cs))
    (hloc : Ds.HypNlBetaLocal nobs {P.η0})
    (hrest : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (let M := P.modelB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ Cs
      M.HypF1 (P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) {M.η0} ∧
      M.HypN (P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) {M.η0} ∧
      M.HypK (P2near M (Fin.castSucc P.iβ) L 2 U)))
    (hfar : P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L U {P.η0})
    (hd3 :
      let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0})
    (hfarC :
      let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
      let M := P.modelB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ Cs
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 U n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := P.modelB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ Cs
    ∀ uh eh, M.IsMax M.L U {P.η0} uh eh → M.Expand uh P.η0 := by
  intro M
  have hnear := P.nlbeta_hypNlBetaNear2_52m D2ℓ w L K xd Δ hΔ σ0sq hσ A κ0 κ Cs hN hN2 hCs hκ0 hκ hΘ hΘ' hsub
    h0' hUsub hUb hΔ0 hβL hLpos nobs Ds hloc hrest
  exact ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
    (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)).nlbeta_c2_base_cov
    Ds nobs (Fin.castSucc P.iβ) L _ _ hfar hnear hd3 hfarC hb hdes

end NlBetaFamily

end MLEJets.NlBeta
