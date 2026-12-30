import MLEJets.Bridge.BoundsSClauses_56a
import MLEJets.Bridge.BoundsSEff_56a
import MLEJets.Bridge.CorMaternD4Unknown_51q
import MLEJets.GridTaper.ClosedformAnyRef_54c

/-!
# `cor:boundsS` (`supp/part3.tex`), all clauses

Setting: `AssLanS_56a` (the hypotheses of `thm:lanS`), `Δ_h = centDelta`, `L = log(1/h)`, `n = N n`.

* **Header** `AssLanS_56a.header_56a`: the convolution bound (every regular estimator, `convolution_unknown`) and the
  local asymptotic minimax bound for `Δ_h⁻¹(T_h − ϑ₀ᶜ)` are `N(0,Γ⁻¹)`.
* **(a)** `matern_assLanS_56a`: Matérn, `d = 4`, `ν` unknown satisfies the hypotheses, `Γ = gamma4 ρ₀`;
  `matern_alpha2_56a`: the variance bound of `α²` is `Δ_aa²·1 ∼ 16π²/{|D|β₀²log(1/h)}`, with `ν` unknown and with `ν`
  known; `closedform_a1_d4_unknown_anyref_log_54c`, `closedform_a1_d4_unknown_anyref_ev_54c`: the spectral moment
  estimator with unknown smoothness has variance `16π²/{|D|β₀²eff(χ)log(1/h)}`, efficiency `eff(χ)`;
  `exists_effTap_gt_56a`: `eff(χ)` is arbitrarily close to `1`.
* **(b)** `AssLanS_56a.raw_errors_56a` with `centDelta_beta_bounds_56a` (`Δ_ββ ≍ h^{d/2}`) and `AssLanS_56a.order_n`
  (`h^{d/2}log(1/h) ≍ n^{-1/2}log n`): exact order of `τ̂−τ₀`, domination by `2(β̂−β₀)log(1/h)`, perfect correlation;
  `AssLanS_56a.beta_known_56a`: `β` known; `AssLanS_56a.tau_known_56a`: raw `τ` known; the rates are attained by
  the last two clauses of `raw_errors_56a`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternD4U
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

section Theta

variable {p d : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}

/-- Squared-error bound for `θ_j`, `β` unknown. -/
theorem AssLanS_56a.theta_unknown_56a (H : AssLanS_56a L x₀ U γ Dd N h m Γ) (j : Fin p)
    (t : ∀ n, EuclideanSpace ℝ (Fin (N n)) → ℝ) (ht : ∀ n, AEMeasurable (t n) (jetLaw_56a L h m n x₀)) :
    ENNReal.ofReal (Γ⁻¹ j.succ.castSucc j.succ.castSucc) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin (p + 2))),
      liminf (fun n => I.sup fun u => ∫⁻ y, ENNReal.ofReal
        (((t n y - (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u).2.1 j) / centDelta Dd L x₀ h n j.succ.castSucc) ^ 2)
          ∂(jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u))) atTop := by
  have h1 := H.header_56a.2.2 (EuclideanSpace.single j.succ.castSucc 1)
    (fun n y => (t n y - x₀.2.1 j) / centDelta Dd L x₀ h n j.succ.castSucc) (fun n => ((ht n).sub_const _).div_const _)
  have e : (EuclideanSpace.single (j.succ.castSucc : Fin (p + 2)) (1 : ℝ)).ofLp ⬝ᵥ Γ⁻¹ *ᵥ
      (EuclideanSpace.single (j.succ.castSucc : Fin (p + 2)) (1 : ℝ)).ofLp = Γ⁻¹ j.succ.castSucc j.succ.castSucc := by simp
  rw [e] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1; funext I; congr 1; funext n; congr 1; funext u; congr 1; funext y
  congr 2
  have ex : (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u).2.1 j =
      x₀.2.1 j + centDelta Dd L x₀ h n j.succ.castSucc * u j.succ.castSucc := by
    simp [jetPt_56a, cent, jetOf, ofJet]
  have := H.delta_pos n j.succ.castSucc
  rw [ex]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  field_simp
  ring

/-- Squared-error bound for `θ_j`, `β` known. -/
theorem AssLanS_56a.theta_known_56a (H : AssLanS_56a L x₀ U γ Dd N h m Γ) (j : Fin p)
    (t : ∀ n, EuclideanSpace ℝ (Fin (N n)) → ℝ) (ht : ∀ n, AEMeasurable (t n) (jetLaw_56a L h m n x₀)) :
    let x := fun (w : EuclideanSpace ℝ (Fin (p + 1))) (n : ℕ) => ((x₀.1 + centDelta Dd L x₀ h n 0 * w 0,
      fun j => x₀.2.1 j + centDelta Dd L x₀ h n j.succ.castSucc * w j.succ, x₀.2.2) : Jet p)
    ENNReal.ofReal ((redG_56a Γ)⁻¹ j.succ j.succ) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin (p + 1))),
      liminf (fun n => I.sup fun w => ∫⁻ y, ENNReal.ofReal
        (((t n y - (x w n).2.1 j) / centDelta Dd L x₀ h n j.succ.castSucc) ^ 2) ∂(jetLaw_56a L h m n (x w n))) atTop := by
  intro x
  have h1 := H.beta_known_56a.1.2.2 (EuclideanSpace.single j.succ 1)
    (fun n y => (t n y - x₀.2.1 j) / centDelta Dd L x₀ h n j.succ.castSucc) (fun n => ((ht n).sub_const _).div_const _)
  have e : (EuclideanSpace.single (j.succ : Fin (p + 1)) (1 : ℝ)).ofLp ⬝ᵥ (redG_56a Γ)⁻¹ *ᵥ
      (EuclideanSpace.single (j.succ : Fin (p + 1)) (1 : ℝ)).ofLp = (redG_56a Γ)⁻¹ j.succ j.succ := by simp
  rw [e] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1; funext I; congr 1; funext n; congr 1; funext w; congr 1; funext y
  congr 2
  have := H.delta_pos n j.succ.castSucc
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, x]
  field_simp
  ring

end Theta

/-- **Matérn, `d = 4`, `ν` unknown**, `log f = τ − β log(a+|ω|²)`, `a = α²`, `β = ν + 2`: the hypotheses of `thm:lanS` hold
for every `a₀ > 0`, `β₀ > 2`, with `Γ = gamma4 ρ₀`. -/
theorem matern_assLanS_56a {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (4 : ℝ) < 2 * β₀)
    {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin 4 → ℤ)} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) :
    AssLanS_56a (matL (d := 4)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) (fun _ => (2 : ℝ)) Dd N h m (gamma4 (rho0 4 β₀)) := by
  have hβ' : ((4 : ℕ) : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  have hfull := gammaS_b_d4_full (τ₀ := τ₀) hDd0 hβ ha
  exact ⟨matern_assE ha hβ', matern_assF le_rfl ha, matL_logScale, matU_isOpen a₀ β₀, matU_convex a₀ β₀, matX0_mem ha,
    by omega, hh, hh1, htend, hm, hDm, hDd, hDd0, hDf, hgrid, matern_hG_seq_all le_rfl ha hβ' hDd0 hh hh1 htend,
    matern_hG2 le_rfl ha hβ' (fun hs hpos hT a b => hfull.2.2.2.2.2.1.limit hs hpos hT a b) hh htend,
    hfull.2.2.2.2.2.1.posDef⟩

/-- **`cor:boundsS`(a), the bound for `α²`**, Matérn, `d = 4`. For every estimator `t` of `a = α²` the squared error
normalised by `Δ_aa²` has the local asymptotic minimax lower bound `1`, over the full local neighbourhoods (`ν` unknown)
and over those with `β = β₀` (`ν` known); and `Δ_aa²/(16π²/{|D|β₀²log(1/h)}) → 1`. -/
theorem matern_alpha2_56a {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (4 : ℝ) < 2 * β₀)
    {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin 4 → ℤ)} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) :
    let x₀ := matX0 τ₀ a₀ β₀
    let Δ := centDelta Dd (matL (d := 4)) x₀ h
    let xU := fun (u : EuclideanSpace ℝ (Fin 3)) n => jetPt_56a x₀ h Δ n u
    let xK := fun (w : EuclideanSpace ℝ (Fin 2)) (n : ℕ) =>
      ((τ₀ + Δ n 0 * w 0, fun j => a₀ + Δ n j.succ.castSucc * w j.succ, β₀) : Jet 1)
    -- `ν` unknown
    (∀ t : ∀ n, EuclideanSpace ℝ (Fin (N n)) → ℝ, (∀ n, AEMeasurable (t n) (jetLaw_56a matL h m n x₀)) →
      1 ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin 3)), liminf (fun n => I.sup fun u =>
        ∫⁻ y, ENNReal.ofReal (((t n y - (xU u n).2.1 0) / Δ n 1) ^ 2) ∂(jetLaw_56a matL h m n (xU u n))) atTop) ∧
    -- `ν` known
    (∀ t : ∀ n, EuclideanSpace ℝ (Fin (N n)) → ℝ, (∀ n, AEMeasurable (t n) (jetLaw_56a matL h m n x₀)) →
      1 ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin 2)), liminf (fun n => I.sup fun w =>
        ∫⁻ y, ENNReal.ofReal (((t n y - (xK w n).2.1 0) / Δ n 1) ^ 2) ∂(jetLaw_56a matL h m n (xK w n))) atTop) ∧
    -- the bound in raw units
    Tendsto (fun n => Δ n 1 ^ 2 / (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2 * Real.log (1 / h n))))
      atTop (𝓝 1) := by
  intro x₀ Δ xU xK
  have H := matern_assLanS_56a (τ₀ := τ₀) ha hβ hh hh1 hm htend hDm hDd hDd0 hDf hgrid
  have hρ : |rho0 4 β₀| < 1 := (gammaS_b_d4_full (τ₀ := τ₀) hDd0 hβ ha).2.2.2.2.2.2.1
  have hinv := (gamma4_inv hρ).2
  have e0 : redG_56a (p := 1) (gamma4 (rho0 4 β₀)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [redG_56a, gamma4]
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h1 := H.theta_unknown_56a 0 t ht
    have h2 : ENNReal.ofReal ((gamma4 (rho0 4 β₀))⁻¹ (Fin.castSucc (Fin.succ (0 : Fin 1))) (Fin.castSucc (Fin.succ (0 : Fin 1)))) = 1 := by
      show ENNReal.ofReal ((gamma4 (rho0 4 β₀))⁻¹ 1 1) = 1
      rw [hinv, ENNReal.ofReal_one]
    exact h2.symm.le.trans h1
  · have h1 := H.theta_known_56a 0 t ht
    have h2 : ENNReal.ofReal ((redG_56a (p := 1) (gamma4 (rho0 4 β₀)))⁻¹ (Fin.succ (0 : Fin 1)) (Fin.succ (0 : Fin 1))) = 1 := by
      rw [e0]; simp
    exact h2.symm.le.trans h1
  · have h1 := matern_d4_alpha2_bound (τ₀ := τ₀) ha hβ hDd0 hh htend
    rw [hinv] at h1
    simpa using h1

/-- Matérn, `d = 4`: `τ` is asymptotically orthogonal to `a`, so with `β` known the variance bound for `τ` is
`2/n{1+o(1)}` (`AssLanS_56a.beta_known_56a`). -/
theorem matern_tau_orth_56a (ρ : ℝ) : (redG_56a (p := 1) (gamma4 ρ))⁻¹ 0 0 = 1 := by
  have e0 : redG_56a (p := 1) (gamma4 ρ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [redG_56a, gamma4]
  rw [e0]; simp

/-- **`cor:boundsS`**, all clauses (see the header of this file for the map). -/
theorem cor_boundsS_paper_56a :
    -- header
    (type_of% @AssLanS_56a.header_56a) ∧
    -- (a)
    (type_of% @matern_assLanS_56a) ∧ (type_of% @matern_alpha2_56a) ∧
    (type_of% @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_log_54c) ∧
    (type_of% @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_ev_54c) ∧
    (type_of% @exists_effTap_gt_56a) ∧
    -- (b)
    (type_of% @AssLanS_56a.raw_errors_56a) ∧ (type_of% @centDelta_beta_bounds_56a) ∧ (type_of% @AssLanS_56a.order_n) ∧
    (type_of% @AssLanS_56a.beta_known_56a) ∧ (type_of% @AssLanS_56a.tau_known_56a) ∧
    (type_of% @matern_tau_orth_56a) :=
  ⟨@AssLanS_56a.header_56a, @matern_assLanS_56a, @matern_alpha2_56a,
    @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_log_54c,
    @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_ev_54c, @exists_effTap_gt_56a,
    @AssLanS_56a.raw_errors_56a, @centDelta_beta_bounds_56a, @AssLanS_56a.order_n, @AssLanS_56a.beta_known_56a,
    @AssLanS_56a.tau_known_56a, @matern_tau_orth_56a⟩

end MLEJets.Bridge
