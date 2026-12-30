import MLEJets.Bridge.RemlAffKKL_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model, nuisance fixed at `η₀`, on the paper's raw `Θ × S` (53f)

Paper: main text `cor:reml`; `supp/remlbvm.tex` l.16–22; `supp/part2.tex` l.534–539 (the raw parameter set
`Θ × S`, `S` compact in `(0,∞)` with `σ₀²` interior), proof of `prop:nlbeta`(c).

Maximisation set: `Uₙ = {u : ϑ(n,u) ∈ Θr}` (the paper's raw `Θ × S` in centred coordinates, `rawV`), near part
`Uₙ^near = {u ∈ Uₙ : |Δₙ_β u_β| < 2/Lₙ}` (`P2near(2)`, as in the ML proof).

* `rawNear_ball_53f`: every ball lies eventually in `Uₙ^near`.
* **`affK_reml_fix0_paper_53f`** (expansion) and **`affK_reml_law_fix0_paper_53f`** (limit law `N(0,Γ⁻¹)`):
  REML and profile maximisers over `Uₙ × {η₀}`, every `ξ`. Derived: (d3) at `η₀`, `lem:remlfin`, (K) of the
  contrasts, `EigBdd Γₙ(η₀)`, contiguity, `AttainsAt`. **Named inputs (contrast experiment only)**: `htail`
  (`TailHSBody` of the contrasts on `Uₙ^near × {η₀}`), `hdadm` (admissibility of the profile term `Dpr` on
  `Uₙ^near × {η₀}`), and the far-region data of the contrasts (`hDf`, `heig`, `heig0`, `hκ` on a set
  `Afₙ ⊇ (Uₙ ∖ Uₙ^near) × {η₀}`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- Every ball (in `Fin 3 → ℝ`) lies eventually in the near part `{u : ϑ(n,u) ∈ Θr, |Δₙ_β u_β| < 2/Lₙ}`. -/
theorem rawNear_ball_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (Θr : Set (Fin 3 → ℝ)) (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (fun n => {v : P2Vec (2 + 1) |
            rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) n} := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hΔ0 := affNat_natΔ_tendsto_zero a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨-, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hT1 : (0 : ℝ) < |T| + 1 := by positivity
  have hsm : ∀ᶠ n in atTop, |Δ n 1 * L n| * (|T| + 1) < 2 := by
    have h := (hΔL.abs.mul_const (|T| + 1))
    rw [abs_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds two_pos)
  filter_upwards [rawV_ball hσ hΔ0 hΔL hΘ0 (2 * T), hsm, hLt.eventually_gt_atTop 0] with n hb hsn hLn u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  refine ⟨hb ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_toLp_le_two_mul u).trans (by linarith)
  · show |Δ n 1 * (WithLp.toLp 2 u : P2Vec (2 + 1)) 1| < 2 / L n
    have hu1 : |u 1| ≤ |T| := ((norm_le_pi_norm u 1).trans hu).trans (le_abs_self T)
    rw [lt_div_iff₀ hLn]
    have e : |Δ n 1 * u 1| * L n = |Δ n 1 * L n| * |u 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hLn]; ring
    show |Δ n 1 * u 1| * L n < 2
    rw [e]
    calc |Δ n 1 * L n| * |u 1| ≤ |Δ n 1 * L n| * (|T| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < 2 := hsn

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η₀`, on the paper's raw `Θ × S`** (affine-link Matérn, unknown
smoothness, measurement error; any `d ≥ 1`; prop:nlorders designs): every REML or profile maximiser over
`Uₙ × {η₀}` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under every `P_ξ`. Named inputs: `TailHSBody` of the
contrasts and admissibility of `Dpr` on the near part, and the far-region data of the contrasts (see the module
docstring); everything else is derived. -/
theorem affK_reml_fix0_paper_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    -- named: `TailHSBody` of the contrasts on the near part
    TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear ({η0} : Set (P2Vec r)) →
    -- named: admissibility of the profile term
    (∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear ({η0} : Set (P2Vec r)) ∧
      ∀ᶠ n in atTop, D' n = Dm.Dpr n) →
    -- named: far-region data of the contrasts
    ∀ {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)}, (∀ n, (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)) ⊆ Af n) →
    ∀ {κ an bn : ℕ → ℝ}, Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0) →
    (∀ n, 0 < an n) → (∀ n, an n ≤ bn n) →
    (∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U ({η0} : Set (P2Vec r)) S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro M Δ U Unear htail hdadm Af hA κ an bn hDf han hab heig heig0 hκ ξ G hG S hS
  have hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
    subst hDm
    exact affK_eigBdd_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
      hw hCn
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ ({η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η := by
    subst hDm
    exact affK_contr_kl_fix0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn Θr
      hslo hΘr _ _ hk
  have hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n := fun T =>
    rawNear_ball_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr hΘ0 T
  have hsub : ∀ n, Unear n ⊆ U n := fun n u hu => hu.1
  have hexp := affK_reml_red_fix0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    X hX Ac hspan hk hDm hUball htail hklA hEig hdadm hsub hA hDf han hab heig heig0 hκ ξ G hG S hS
  exact hexp

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η₀`, limit law** (hypotheses of `affK_reml_fix0_paper_53f`): every
REML or profile maximiser over `Uₙ × {η₀}` with a measurable `ϑ`-component has the limit `N(0, Γ⁻¹)` under every
`P_ξ`, along every subsequence with `Γ_{φ(k)}(η₀) → Γ`. -/
theorem affK_reml_law_fix0_paper_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    -- named: `TailHSBody` of the contrasts on the near part
    TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear ({η0} : Set (P2Vec r)) →
    -- named: admissibility of the profile term
    (∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear ({η0} : Set (P2Vec r)) ∧
      ∀ᶠ n in atTop, D' n = Dm.Dpr n) →
    -- named: far-region data of the contrasts
    ∀ {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)}, (∀ n, (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)) ⊆ Af n) →
    ∀ {κ an bn : ℕ → ℝ}, Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0) →
    (∀ n, 0 < an n) → (∀ n, an n ≤ bn n) →
    (∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U ({η0} : Set (P2Vec r)) S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro M Δ U Unear htail hdadm Af hA κ an bn hDf han hab heig heig0 hκ ξ G hG S hS
  have hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
    subst hDm
    exact affK_eigBdd_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
      hw hCn
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ ({η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η := by
    subst hDm
    exact affK_contr_kl_fix0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn Θr
      hslo hΘr _ _ hk
  have hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n := fun T =>
    rawNear_ball_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr hΘ0 T
  have hsub : ∀ n, Unear n ⊆ U n := fun n u hu => hu.1
  have hexp := affK_reml_red_fix0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    X hX Ac hspan hk hDm hUball htail hklA hEig hdadm hsub hA hDf han hab heig heig0 hκ ξ G hG S hS
  intro hSm
  exact affK_reml_law_of_expand_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    X hX Ac hspan hk hDm hEig ξ hexp hSm

end MLEJets.NlBetaW
