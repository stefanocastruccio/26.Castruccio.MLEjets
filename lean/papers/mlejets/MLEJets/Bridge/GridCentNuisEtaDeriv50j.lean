import MLEJets.Bridge.GridCentNuisSymb50j
import MLEJets.Bridge.P3L2RepNuis

/-!
# Groundwork for (N) on `𝒰 × H`: the `η`-derivative of the folded density, termwise

Paper: `supp/part3.tex`, `lem:pc-symb`(c) ("`|(∂_η f_{ϑ,η})_h| ≤ Cm_{γ'}f_{0,h}`") and `lem:pc-nuis`(i) (first-order
bounds of (N)). Only Assumption H(i) (`AssHS`: `hasDeriv_L`, `bd_L`) is used.

* **`AssHS.hasFDerivAt_foldSum_eta`**: for `y ∈ U`, `η ∈ H'` and `ω` with the fold of `f_{y,η₀}` summable at `ω`,
  `e ↦ (f_{y,e})_h(ω) = ∑_q e^{L_e(y,ω+2πq/h)}` is differentiable at `η` with derivative
  `∑_q e^{L_η(y,ω_q)}∂_ηL_η(y,ω_q)` (termwise differentiation on a ball inside the open `H'`, dominated by
  `C_N e^{C_N(|η-η₀|+δ)}e^{L_{η₀}(y,ω_q)}`).
* **`AssHS.norm_foldSum_eta_deriv_le`**: `‖∑_q e^{L_η(y,ω_q)}∂_ηL_η(y,ω_q)‖ ≤ C_N e^{C_N|η-η₀|}∑_q w_{γ'}(ω_q)e^{L_{η₀}(y,ω_q)}`,
  the input of the folding bound `foldRatio_bound` (envelope `w_{γ'}`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

section etaDeriv

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `e^{L_e(y,ξ)} ≤ e^{C_N|e-η₀|}e^{L_{η₀}(y,ξ)}` on `H'`. -/
lemma AssHS.exp_L_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {y : Jet p} (hy : y ∈ U) {e : P3Vec r}
    (he : e ∈ H') (ξ : Fin d → ℝ) :
    Real.exp (L e y ξ) ≤ Real.exp (CN * ‖e - η0‖) * Real.exp (L η0 y ξ) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := (abs_le.1 (hH.abs_L_sub_le hy he (hH.H_sub hH.η0_mem) ξ)).2
  linarith

/-- **Termwise `η`-derivative of the folded density** at `η ∈ H'`. -/
theorem AssHS.hasFDerivAt_foldSum_eta (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {y : Jet p} (hy : y ∈ U)
    {η : P3Vec r} (hη : η ∈ H') (hb : ℝ) (ω : Fin d → ℝ)
    (hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / hb) • intVec q))) :
    HasFDerivAt (fun e => foldSum hb (fun ξ => Real.exp (L e y ξ)) ω)
      (∑' q : Fin d → ℤ, Real.exp (L η y (ω + (2 * π / hb) • intVec q)) •
        dηL η y (ω + (2 * π / hb) • intVec q)) η := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hH.isOpen η hη
  have hCN := hH.CN_nonneg
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hw1 : ∀ ξ' : Fin d → ℝ, Partials19b.wEnv γ' ξ' ≤ 1 := fun ξ' => Partials19b.wEnv_le_one hγ ξ'
  have hf : ∀ (q : Fin d → ℤ) (e : P3Vec r), e ∈ Metric.ball η δ →
      HasFDerivAt (fun e' => Real.exp (L e' y (ω + (2 * π / hb) • intVec q)))
        (Real.exp (L e y (ω + (2 * π / hb) • intVec q)) • dηL e y (ω + (2 * π / hb) • intVec q)) e :=
    fun q e he => (hH.hasDeriv_L y hy e (hball he) _).exp
  have hf' : ∀ (q : Fin d → ℤ) (e : P3Vec r), e ∈ Metric.ball η δ →
      ‖Real.exp (L e y (ω + (2 * π / hb) • intVec q)) • dηL e y (ω + (2 * π / hb) • intVec q)‖ ≤
        CN * Real.exp (CN * (‖η - η0‖ + δ)) * Real.exp (L η0 y (ω + (2 * π / hb) • intVec q)) := by
    intro q e he
    have he' := hball he
    have hde : ‖e - η0‖ ≤ ‖η - η0‖ + δ := by
      have : ‖e - η‖ < δ := by rw [← dist_eq_norm]; exact he
      calc ‖e - η0‖ = ‖(e - η) + (η - η0)‖ := by congr 1; abel
        _ ≤ ‖e - η‖ + ‖η - η0‖ := norm_add_le _ _
        _ ≤ ‖η - η0‖ + δ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hH.exp_L_le hy he' (ω + (2 * π / hb) • intVec q)
    have h2 : ‖dηL e y (ω + (2 * π / hb) • intVec q)‖ ≤ CN := (hH.bd_L y hy e he' _).trans
      (mul_le_of_le_one_right hCN (hw1 _))
    have h3 : Real.exp (CN * ‖e - η0‖) ≤ Real.exp (CN * (‖η - η0‖ + δ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hde hCN)
    calc Real.exp (L e y (ω + (2 * π / hb) • intVec q)) * ‖dηL e y (ω + (2 * π / hb) • intVec q)‖
        ≤ (Real.exp (CN * (‖η - η0‖ + δ)) * Real.exp (L η0 y (ω + (2 * π / hb) • intVec q))) * CN :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)) h2 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hf0 : Summable fun q : Fin d → ℤ => Real.exp (L η y (ω + (2 * π / hb) • intVec q)) :=
    Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) (fun q => hH.exp_L_le hy hη _) (hs.mul_left _)
  have key := hasFDerivAt_tsum_of_isPreconnected
    (f := fun (q : Fin d → ℤ) (e : P3Vec r) => Real.exp (L e y (ω + (2 * π / hb) • intVec q)))
    (f' := fun (q : Fin d → ℤ) (e : P3Vec r) =>
      Real.exp (L e y (ω + (2 * π / hb) • intVec q)) • dηL e y (ω + (2 * π / hb) • intVec q))
    (u := fun q => CN * Real.exp (CN * (‖η - η0‖ + δ)) * Real.exp (L η0 y (ω + (2 * π / hb) • intVec q)))
    (hs.mul_left _) Metric.isOpen_ball (convex_ball η δ).isPreconnected hf hf' (Metric.mem_ball_self hδ) hf0
    (Metric.mem_ball_self hδ)
  exact key

/-- **Bound on the `η`-derivative of the folded density**: `‖∂_η(f_{y,η})_h(ω)‖ ≤ C_N e^{C_N|η-η₀|}(w_{γ'}f_{y,η₀})_h(ω)`. -/
theorem AssHS.norm_foldSum_eta_deriv_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {y : Jet p} (hy : y ∈ U)
    {η : P3Vec r} (hη : η ∈ H') (hb : ℝ) (ω : Fin d → ℝ)
    (hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / hb) • intVec q))) :
    ‖∑' q : Fin d → ℤ, Real.exp (L η y (ω + (2 * π / hb) • intVec q)) • dηL η y (ω + (2 * π / hb) • intVec q)‖ ≤
      CN * Real.exp (CN * ‖η - η0‖) *
        foldSum hb (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω := by
  have hCN := hH.CN_nonneg
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set ξ : (Fin d → ℤ) → Fin d → ℝ := fun q => ω + (2 * π / hb) • intVec q
  set K := CN * Real.exp (CN * ‖η - η0‖)
  have hbd : ∀ q, ‖Real.exp (L η y (ξ q)) • dηL η y (ξ q)‖ ≤
      K * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q))) := fun q => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hH.exp_L_le hy hη (ξ q)
    have h2 : ‖dηL η y (ξ q)‖ ≤ CN * GaussianLean.wEnv γ' (ξ q) :=
      (hH.bd_L y hy η hη (ξ q)).trans (mul_le_mul_of_nonneg_left (wEnvE_le_wEnv hγ _) hCN)
    calc Real.exp (L η y (ξ q)) * ‖dηL η y (ξ q)‖ ≤
        (Real.exp (CN * ‖η - η0‖) * Real.exp (L η0 y (ξ q))) * (CN * GaussianLean.wEnv γ' (ξ q)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by simp only [K]; ring
  have hws : Summable fun q => GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q)) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le)
      (fun q => mul_le_of_le_one_left (Real.exp_pos _).le (GaussianLean.wEnv_le_one hγ _)) hs
  have hsum : Summable fun q => K * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q))) := hws.mul_left K
  unfold foldSum
  calc ‖∑' q, Real.exp (L η y (ξ q)) • dηL η y (ξ q)‖
      ≤ ∑' q, K * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q))) :=
        tsum_of_norm_bounded hsum.hasSum hbd
    _ = K * ∑' q, GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q)) := tsum_mul_left

end etaDeriv

section nuisN1

open MeasureTheory GaussianLean.L2Compression

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

open Matrix GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **First-order bounds of (N) on the near set × `H`** (`lem:pc-nuis`(i), `L²` form `HN1on`) for the joint
representation `centNuisRep` (any derivative fields and envelopes, radius `dist(ω,Λ_h^*)`), with `w' = wN γ'`:
`η ↦ r_{u,η}(x)` is differentiable within `H` with `‖∂_ηr_{u,η}(x)‖ ≤ C_n m_{γ'}(ω)`. Only Assumption H(i) and
Assumptions E–F at `η₀` are used. -/
theorem centNuisRep_HN1on_near_K (Knear : ℝ) (hKnear : 0 ≤ Knear)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).HN1on (wN γ')
      (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}) H := by
  have hη0 := hH.η0_mem
  have hE := hH.E η0 hη0
  have hF := hH.F η0 hη0
  have hLS := hH.logScale η0 hη0
  have hCN := hH.CN_nonneg
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  obtain ⟨D0, hD⟩ := hH.H_compact.isBounded.subset_closedBall η0
  have hDη : ∀ η ∈ H, ‖η - η0‖ ≤ D0 := fun η hη => by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hD hη)
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set ε := (2 * x₀.2.2 - d) / 8
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((2 : ℕ) : ℝ) * ε + cmEps d x₀) := by
    simp only [ε, cmEps]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 2 * Knear) 2 hc (fun η => (hb η).1)
    (fun η => (hb η).2) hε he₀ (by linarith) has
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K Knear hF hU hUc hx₀ hLS
  set Cn := CN * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀))
  refine ⟨Cn, Eventually.of_forall fun n u hu x => ?_⟩
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.ptS n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ cmTheta d x₀ U (h n) := S0.ptS_mem n _
  have hy : y ∈ U := hv.1.1
  have hvpt : v = S0.pt n (WithLp.toLp 2 u) := by simp only [v, P3FoldModelN.ptS]; exact ite_eq_left hu.1
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by
    have e : (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
        Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
      centModel_beta_sub (hH.E _ (cnH_mem hη0 η0)) (hH.F _ (cnH_mem hη0 η0)) hU hUc hx₀
        (hH.logScale _ (cnH_mem hη0 η0)) N η0 Δ noise h m hΔ hh hh1 hm n u
    rw [hvpt, e]; exact hu.2
  -- summability of the fold of `f_{y,η₀}`
  have hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / h n) • intVec q)) := by
    refine summable_fold_of_le (C := S0.B n) (hh n) (S0.s_gt n) (fun ξ => (Real.exp_pos _).le) (fun ξ => ?_) ω
    have := S0.hi n v hv ξ
    have e : S0.fθ n v ξ = Real.exp (L η0 y ξ) := by
      show Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) v) ξ) = _
      rw [cnH_of_mem hη0]
    rwa [e] at this
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  have hZ : 0 < Z := by
    have hs0 : Summable fun q : Fin d → ℤ => Real.exp (L η0 x₀ (ω + (2 * π / h n) • intVec q)) :=
      summable_fold_of_le (C := C) (hh n) (by linarith) (fun ξ => (Real.exp_pos _).le)
        (fun ξ => (hb ξ).2) ω
    exact hs0.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  set D := fun η : P3Vec r => ∑' q : Fin d → ℤ, Real.exp (L η y (ω + (2 * π / h n) • intVec q)) •
    dηL η y (ω + (2 * π / h n) • intVec q)
  refine ⟨fun η => Z⁻¹ • D η, fun η hη => ⟨?_, ?_⟩⟩
  · -- the derivative
    have hg := ((hH.hasFDerivAt_foldSum_eta hy (hH.H_sub hη) (h n) ω hs).mul_const Z⁻¹).sub_const 1
    refine hg.hasFDerivWithinAt.congr (fun e he => ?_) ?_
    · show (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n (WithLp.toLp 2 u) e x.1 /
        S0.toFoldCov.F n 0 η0 x.1 - 1 = _
      rw [centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he,
        show S0.toFoldCov.F n 0 η0 x.1 = cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eq,
        div_eq_mul_inv]
      rfl
    · show (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
        S0.toFoldCov.F n 0 η0 x.1 - 1 = _
      rw [centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη,
        show S0.toFoldCov.F n 0 η0 x.1 = cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eq,
        div_eq_mul_inv]
      rfl
  · -- the bound
    have h1 := hH.norm_foldSum_eta_deriv_le hy (hH.H_sub hη) (h n) ω hs
    have hlog := hC₀ (h n) (hh n) (hh1 n) v hv hδ
    have hδε : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hv.2
    have he : 0 ≤ 2 * |(jetOf v).2.2 - x₀.2.2| := by positivity
    have hee : 2 * |(jetOf v).2.2 - x₀.2.2| ≤ cmEps d x₀ := by linarith
    have heK : 2 * |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 2 * Knear := by linarith
    have h2 := hR 0 (by norm_num) (h n) (hh n) (hh1 n) _ he hee heK 1 γ' C₀ zero_le_one hγ
      (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ))
      (fun ξ => Real.exp_pos _) hlog (fun ξ => by
        rw [abs_of_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le), pow_zero, mul_one,
          one_mul]) ω
    rw [pow_zero, mul_one] at h2
    have hF0 : 0 ≤ foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω :=
      tsum_nonneg fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le
    rw [abs_of_nonneg (div_nonneg hF0 hZ.le)] at h2
    have hρ : wN γ' (l2RhoD h n x) = mEnv (h n) γ' ω := wN_l2RhoD γ' h n x
    show ‖Z⁻¹ • D η‖ ≤ Cn * wN γ' (l2RhoD h n x)
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hZ)]
    have h3 : Real.exp (CN * ‖η - η0‖) ≤ Real.exp (CN * D0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hDη η hη) hCN)
    have hA : 0 ≤ CN * Real.exp (CN * D0) := by positivity
    calc Z⁻¹ * ‖D η‖ ≤ Z⁻¹ * (CN * Real.exp (CN * ‖η - η0‖) *
          foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hZ).le
      _ ≤ Z⁻¹ * (CN * Real.exp (CN * D0) *
          foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω) := by gcongr
      _ = CN * Real.exp (CN * D0) *
          (foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω / Z) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ CN * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀) * mEnv (h n) γ' ω) :=
          mul_le_mul_of_nonneg_left h2 hA
      _ = Cn * mEnv (h n) γ' ω := by simp only [Cn]; ring

/-- **First-order bounds of (N) on the near set × `H`** (`lem:pc-nuis`(i), `L²` form `HN1on`) for the joint
representation `centNuisRep` (any derivative fields and envelopes, radius `dist(ω,Λ_h^*)`), with `w' = wN γ'`:
`η ↦ r_{u,η}(x)` is differentiable within `H` with `‖∂_ηr_{u,η}(x)‖ ≤ C_n m_{γ'}(ω)`. Only Assumption H(i) and
Assumptions E–F at `η₀` are used. -/
theorem centNuisRep_HN1on_near
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).HN1on (wN γ')
      (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) H :=
  centNuisRep_HN1on_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm 1 zero_le_one

end nuisN1

end MLEJets.Bridge
