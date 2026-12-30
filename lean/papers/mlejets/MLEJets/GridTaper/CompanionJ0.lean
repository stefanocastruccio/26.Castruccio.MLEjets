import MLEJets.GridTaper.CompanionLoc
/-!
# Companion Theorem `thm:grid`(a) with one basis function (`J = 0`): what remains of the localization inputs
(companion paper: `results.tex`, Theorem `thm:grid`(a); `appendix.tex`, Section `app:grid`; proof of `thm:clt`,
Step 2)

Of the five fields of `GridLocInputs`, three are derived here from the paper's model (`GridModelPaper`) alone:
* `loc_rowSum` and `loc_eps_decay` (any `J`; `GridModelPaper.loc_rowSum`, `GridModelPaper.loc_eps_decay` in
  `CompanionLoc`, from the uniform Lemma `lem:loc`);
* `step2_symm` for `J = 0` (`step2_symm_J0`): with one basis function `a^h_0 ≡ 1`, so the weights `u_t(k)` do not
  depend on `k` and the symmetrization term vanishes identically.

The two Step-2 limits `step2_complete` (local stationarity, Lemma `lem:locstat`, and `∑_m |ρ_χ(m)|² = κ_χ`) and
`step2_conj` (conjugate terms) are kept as the hypotheses `GridStep2J0`. Under them: `thm_grid_a_J0_F`,
`grid_pilot_J0_F`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean AsymptoticStats
open scoped Real Topology

namespace Microergodic

variable {d : ℕ}

namespace GridModelPaper

variable {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- With one basis function the regressor is `a^h_0 ≡ 1`. -/
lemma a_eq_one_J0 (N : ℕ) (k : Fin d → ℤ) : D.a N k = fun _ => 1 := by
  funext j
  fin_cases j
  exact div_self (M.positivity.B0_pos N k).ne'

/-- **Step 2, symmetrization, for `J = 0`**: the term vanishes identically. -/
theorem step2_symm_J0 (t : Fin 1 → ℝ) : Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N,
    rSq (D.S f N) (D.w N) k l * (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
  symm
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  have : uW (D.K N) (D.a N) t k = uW (D.K N) (D.a N) t l := by
    unfold uW; rw [M.a_eq_one_J0 N k, M.a_eq_one_J0 N l]
  rw [this, sub_self]; ring

end GridModelPaper

/-- The two Step-2 limits not derived here (`J = 0`): completing the lattice (local stationarity,
Lemma `lem:locstat`, uniform version) and the conjugate terms. -/
structure GridStep2J0 (D : GridDesign d 0) (f : Freq d → ℝ) : Prop where
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- For `J = 0` the model and `GridStep2J0` give all of `GridLocInputs`. -/
theorem GridModelPaper.toLocInputs_J0 {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ}
    {e : Fin 1 → Freq d → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    (A : GridStep2J0 D f) : GridLocInputs D f μ where
  loc_rowSum := M.loc_rowSum
  loc_eps_decay := M.loc_eps_decay
  step2_symm := M.step2_symm_J0
  step2_complete := A.step2_complete
  step2_conj := A.step2_conj

/-- **Theorem `thm:grid`(a), `J = 0`**, from the model and the two remaining Step-2 limits:
`D_N^{1/2}(μ̂^h_{N,0} - μ_0) ⇒ N(0, μ₀²κ_χ)`. -/
theorem thm_grid_a_J0_F (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR) (A : GridStep2J0 D f)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_J0 D f μ e β γ γR M (M.toLocInputs_J0 A) ξ hξ hY

/-- **The pilot for `J = 0`** from the model and the two remaining Step-2 limits:
`h^{-d/2}(log μ̂^h_{N,0} - log μ_0) = O_P(1)`. -/
theorem grid_pilot_J0_F (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR) (A : GridStep2J0 D f)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  grid_pilot_J0 D f μ e β γ γR M (M.toLocInputs_J0 A) ξ hξ

end Microergodic
