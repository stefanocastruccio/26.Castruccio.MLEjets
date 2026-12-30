import MLEJets.Bridge.GridCentNuisMix50n
import MLEJets.Bridge.P3MaternInfoS
import MLEJets.AssFMVT

/-!
# The folding domination for the `y`-derivative of the folded `η`-score

From Assumptions E and F at `η ∈ H` (`AssHS.E`, `AssHS.F`), the log-scale structure, `U` open convex with
`ϑ₀ ∈ U`: at every `x ∈ U` with `β_x > d/2` there is a ball `B(x,δ) ⊆ U` and a summable `g` with
`e^{L_η(y,ω_q)}(1 + log(1+|ω_q|²)) ≤ g_q` for `y ∈ B(x,δ)` (`ω_q = ω + (2π/h)q`, `h > 0`); hence
(**`AssHS.hasFDerivAt_foldSum_score_y'`**) the folded `η`-score has Fréchet `y`-derivative `∑_q scoreTermY` there,
with no domination hypothesis.

The near-set bounds `cnLη_norm_le_near`, `cnLη_deriv_{tau,th,beta}_norm_le` and **`cnRepJ_HNmixOn_near`**
(`HNmixOn (wN γ')` for `cnRepJ Cs` on the near set × `H` with the field `cnLη`, for every `Cs ≥ C₀`), first proved
here, are now stated in GridCentNuisDom_K51d as the case `K₀ = 1` of their `_K` versions (same proofs, general
near-set constant).

Also: **`cnLη_hasFDerivWithinAt_u`** (step (2): the `u`-derivative of the field `cnLη` within any `𝒰` inside the
near set, `Z⁻¹(∑_q scoreTermY) ∘ A_h ∘ diag(Δₙ)`; `β > d/2` there is derived from `cmTheta` and Assumption E);
**`AssHS.first_unif`** (Assumption F(i) with one constant over `η ∈ H`, from F(i) at `η₀` and H(i));
**`AssHS.summable_scoreTermY`**, **`tsum_scoreTermY_comp_single`**, **`AssHS.tsum_scoreTermY_comp_beta`** (the
summed derivative on `e_a`, and the `τ` cancellation in the centred `β` direction after summation).

`β_x > d/2` holds on the near set for large `n` (`β → β₀ > d/2`, Assumption E); on all of `Θ'` it is the paper's
`β_- > d/2` (`supp/part3.tex` l.704).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Folding domination** on a ball around `x ∈ U` with `β_x > d/2`, at `η ∈ H`. -/
theorem AssHS.foldDom (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) {e : P3Vec r} (he : e ∈ H) {x : Jet p} (hx : x ∈ U) (hxβ : (d : ℝ) / 2 < x.2.2)
    {hb : ℝ} (hhb : 0 < hb) (ω : Fin d → ℝ) :
    ∃ δ > 0, Metric.ball x δ ⊆ U ∧ ∃ g : (Fin d → ℤ) → ℝ, Summable g ∧
      ∀ y ∈ Metric.ball x δ, ∀ q : Fin d → ℤ,
        Real.exp (L e y (ω + (2 * π / hb) • intVec q)) *
          (1 + Real.log (1 + nsq (ω + (2 * π / hb) • intVec q))) ≤ g q := by
  obtain ⟨C, hC0, hmvt⟩ := logL_mvt (hH.F e he) hU hUc hx₀ (hH.logScale e he)
  obtain ⟨c, CE, hc, hCE, hEb⟩ := (hH.E e he).bounds
  have hβ0 : 0 ≤ x₀.2.2 := le_trans (by positivity) (hH.E e he).decay.le
  obtain ⟨δ0, hδ0, hb0⟩ := Metric.isOpen_iff.1 hU x hx
  set βs : ℝ := (x.2.2 + d / 2) / 2 with hβs
  set δ : ℝ := min δ0 (x.2.2 - βs) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by rw [hβs]; linarith)
  set R : ℝ := ‖x - x₀‖ + δ
  set A : ℝ := (1 + C * p + C) * R
  set K : ℝ := CE * Real.exp A
  have h2 : (d : ℝ) < 2 * βs := by rw [hβs]; linarith
  have hsub : Metric.ball x δ ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hb0
  refine ⟨δ, hδ, hsub, fun q => K * ((1 + nsq (ω + (2 * π / hb) • intVec q)) ^ (-βs) +
      (1 + nsq (ω + (2 * π / hb) • intVec q)) ^ (-βs) * Real.log (1 + nsq (ω + (2 * π / hb) • intVec q))),
    ?_, ?_⟩
  · exact ((MaternInfoS.summable_rpow_fold one_pos h2 hhb ω).add
      (MaternInfoS.summable_rpow_log_fold one_pos h2 hhb ω)).mul_left K
  intro y hy q
  set ζ := ω + (2 * π / hb) • intVec q
  set ℓ := Real.log (1 + nsq ζ)
  have hn : 0 < 1 + nsq ζ := by linarith [nsq_nonneg ζ]
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith [nsq_nonneg ζ])
  have hyU := hsub hy
  have hdist : ‖y - x‖ < δ := by rw [← dist_eq_norm]; exact hy
  have hcoordβ : ∀ z : Jet p, |z.2.2| ≤ ‖z‖ := fun z => by
    have := (norm_snd_le z.2).trans (norm_snd_le z); rwa [Real.norm_eq_abs] at this
  have hcoordτ : ∀ z : Jet p, |z.1| ≤ ‖z‖ := fun z => by
    have := norm_fst_le z; rwa [Real.norm_eq_abs] at this
  have hcoordθ : ∀ (z : Jet p) j, |z.2.1 j| ≤ ‖z‖ := fun z j => by
    have := (norm_le_pi_norm z.2.1 j).trans ((norm_fst_le z.2).trans (norm_snd_le z))
    rwa [Real.norm_eq_abs] at this
  have hyβ : βs < y.2.2 := by
    have h1 := hcoordβ (y - x)
    have h3 : (y - x).2.2 = y.2.2 - x.2.2 := rfl
    rw [h3] at h1
    have : δ ≤ x.2.2 - βs := min_le_right _ _
    have := (abs_le.1 h1).1
    linarith
  have hyR : ‖y - x₀‖ ≤ R := by
    have : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
      calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    simp only [R]; linarith
  have hA : |y.1 - x₀.1| + C * ∑ j, |y.2.1 j - x₀.2.1 j| + C * |y.2.2 - x₀.2.2| ≤ A := by
    have t1 : |y.1 - x₀.1| ≤ R := (hcoordτ (y - x₀)).trans hyR
    have t3 : |y.2.2 - x₀.2.2| ≤ R := (hcoordβ (y - x₀)).trans hyR
    have t2 : ∑ j, |y.2.1 j - x₀.2.1 j| ≤ p * R := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hcoordθ (y - x₀) j).trans hyR
      simpa using this
    have := mul_le_mul_of_nonneg_left t2 hC0
    have := mul_le_mul_of_nonneg_left t3 hC0
    simp only [A]; nlinarith
  have hm := hmvt y hyU ζ
  have hLy : L e y ζ ≤ L e x₀ ζ - (y.2.2 - x₀.2.2) * ℓ + A := by
    have := (abs_le.1 (hm.trans hA)).2
    linarith
  -- `e^{L_η(ϑ₀,ζ)} ≤ C_E e^{-β₀ℓ}`
  have hE0 : Real.exp (L e x₀ ζ) ≤ CE * Real.exp (-(x₀.2.2 * ℓ)) := by
    refine (hEb ζ).2.trans (mul_le_mul_of_nonneg_left ?_ hCE.le)
    have he0 : 0 ≤ Partials19b.eNorm ζ := Real.sqrt_nonneg _
    have hpos : 0 < 1 + Partials19b.eNorm ζ := by linarith
    rw [Real.rpow_def_of_pos hpos]
    refine Real.exp_le_exp.2 ?_
    have hsq : 1 + nsq ζ ≤ (1 + Partials19b.eNorm ζ) ^ 2 := by
      have := Partials19b.eNorm_sq ζ; nlinarith
    have hl : ℓ ≤ 2 * Real.log (1 + Partials19b.eNorm ζ) := by
      have := Real.log_le_log hn hsq
      rw [Real.log_pow] at this; exact_mod_cast this
    nlinarith
  have hEy : Real.exp (L e y ζ) ≤ K * (1 + nsq ζ) ^ (-βs) := by
    rw [Real.rpow_def_of_pos hn]
    calc Real.exp (L e y ζ) ≤ Real.exp (L e x₀ ζ - (y.2.2 - x₀.2.2) * ℓ + A) := Real.exp_le_exp.2 hLy
      _ = Real.exp (L e x₀ ζ) * Real.exp (-(y.2.2 - x₀.2.2) * ℓ + A) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ CE * Real.exp (-(x₀.2.2 * ℓ)) * Real.exp (-(y.2.2 - x₀.2.2) * ℓ + A) :=
          mul_le_mul_of_nonneg_right hE0 (Real.exp_pos _).le
      _ = K * Real.exp (-(y.2.2 * ℓ)) := by
          simp only [K]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ K * Real.exp (ℓ * -βs) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith
  have hP := Real.rpow_nonneg hn.le (-βs)
  calc Real.exp (L e y ζ) * (1 + ℓ) ≤ K * (1 + nsq ζ) ^ (-βs) * (1 + ℓ) :=
        mul_le_mul_of_nonneg_right hEy (by linarith)
    _ = _ := by ring

/-- **Step (1), summed, unconditional**: at `η ∈ H` and `x ∈ U` with `β_x > d/2` (`h > 0`), the folded
`η`-score `y ↦ ∑_q e^{L_η(y,ω_q)}∂_ηL_η(y,ω_q)` has Fréchet derivative `∑_q scoreTermY` at `x`. Inputs:
Assumption H(i)–(ii) at `η` (`AssHS`), `U` open convex, `ϑ₀ ∈ U`, `H` convex with nonempty interior (thm:jointbeta). -/
theorem AssHS.hasFDerivAt_foldSum_score_y' (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    {e : P3Vec r} (he : e ∈ H) {x : Jet p} (hx : x ∈ U) (hxβ : (d : ℝ) / 2 < x.2.2)
    {hb : ℝ} (hhb : 0 < hb) (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => ∑' q : Fin d → ℤ, Real.exp (L e y (ω + (2 * π / hb) • intVec q)) •
        dηL e y (ω + (2 * π / hb) • intVec q))
      (∑' q : Fin d → ℤ, scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q)) x := by
  obtain ⟨δ, hδ, hsub, g, hg, hdom⟩ := hH.foldDom hU hUc hx₀ he hx hxβ hhb ω
  exact hH.hasFDerivAt_foldSum_score_y hU hHc hHi hδ hsub he hb ω hg hdom

/-! ## Step (2), summed: the `u`-derivative of the field `cnLη` on the near set -/

/-- `CompleteSpace` for the derivatives in `y` (instance search times out without the intermediate step). -/
instance instCompleteSpaceJetCLM50n : CompleteSpace (Jet p →L[ℝ] P3Vec r →L[ℝ] ℝ) := by
  have : CompleteSpace (P3Vec r →L[ℝ] ℝ) := inferInstance
  exact ContinuousLinearMap.instCompleteSpace

/-- The diagonal map `diagCLM` (`Part3SymbDiff`) applied. -/
lemma diagCLM_apply_50n {q : ℕ} (D : Fin q → ℝ) (v : Fin q → ℝ) : diagCLM D v = fun b => D b * v b := by
  funext b; simp [diagCLM]

section cnLηu

open MeasureTheory GaussianLean.L2Compression

local notation "E" => EuclideanSpace ℝ (Fin d)

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **Step (2)**: on any `𝒰` inside the near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ}`, `v ↦ cnLη n v η x` has Fréchet derivative
within `𝒰` at `u` equal to `Z⁻¹ (∑_q D_y(e^{L_η}∂_ηL_η)(y_u, ω_q)) ∘ A_h ∘ diag(Δₙ)` (`Z = (f_{ϑ₀,η₀})_h(ω)`,
`y_u = A_h(ϑ₀ + Δₙu)`), for `η ∈ H` (`H` convex with nonempty interior, thm:jointbeta). -/
theorem cnLη_hasFDerivWithinAt_u (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (n : ℕ)
    (𝒰 : Set (Fin (p + 2) → ℝ))
    (h𝒰 : ∀ v ∈ 𝒰, (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 v) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {u : Fin (p + 2) → ℝ} (hu : u ∈ 𝒰) {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    HasFDerivWithinAt (fun v => cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n v η x)
      ((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
        (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) 𝒰 u := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set ω := WithLp.ofLp x.1
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  set T : (Fin (p + 2) → ℝ) → (Fin (p + 2) → ℝ) := fun v => WithLp.ofLp S0.ϑ0 + fun b => Δ n b * v b
  have hT : HasFDerivAt T (diagCLM (Δ n)) u := by
    refine ((diagCLM (Δ n)).hasFDerivAt.const_add (WithLp.ofLp S0.ϑ0)).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    simp only [T, diagCLM_apply_50n]
  have hpt : ∀ v, S0.pt n (WithLp.toLp 2 v) = WithLp.toLp 2 (T v) := by
    intro v
    simp only [P3FoldModelN.pt, T]
    rfl
  have hmem := h𝒰 u hu
  have hv : S0.pt n (WithLp.toLp 2 u) ∈ cmTheta d x₀ U (h n) := hmem
  set y := cent x₀.2.2 (h n) (S0.pt n (WithLp.toLp 2 u))
  have hyU : y ∈ U := hv.1.1
  have hyβ : (d : ℝ) / 2 < y.2.2 := by
    have hdec := (hH.E η0 hH.η0_mem).decay
    have h1 := hv.2
    have : y.2.2 = (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 := rfl
    rw [this]
    have := (abs_lt.1 h1).1
    unfold cmEps at this
    linarith
  have main := (hH.hasFDerivAt_foldSum_score_y' hU hUc hx₀ hHc hHi hη hyU hyβ (hh n) ω).comp u
    ((hasFDerivAt_cent x₀.2.2 (h n) (T u)).comp u hT)
  refine (main.const_smul Z⁻¹).hasFDerivWithinAt.congr (fun v hv => ?_) ?_
  · unfold cnLη
    rw [P3FoldModelN.ptS, ite_eq_left (h𝒰 v hv), hpt v]
    rfl
  · unfold cnLη
    rw [P3FoldModelN.ptS, ite_eq_left hmem, hpt u]
    rfl

end cnLηu

/-! ## Assumption F(i) uniformly over `η ∈ H` (from F(i) at `η₀` and H(i); `H` compact, `H'` convex) -/

/-- **Assumption F(i) with one constant for all `η ∈ H`**: from F(i) at `η₀` and the mixed bounds `bd_th`,
`bd_be` of H(i), integrated along segments of the convex `H'` (`AssHS.abs_pd_sub_le`), `H` bounded (compact);
no input beyond the paper. -/
theorem AssHS.first_unif (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ H, ∀ y ∈ U, ∀ ω,
      (∀ j, |pd (L e) y (eTh j) ω| ≤ C * Partials19b.wEnv (γ j) ω) ∧
        |pd (L e) y eBe ω + Real.log (1 + nsq ω)| ≤ C := by
  obtain ⟨C0, hC0⟩ := (hH.F η0 hH.η0_mem).first
  obtain ⟨D0, hD⟩ := hH.H_compact.isBounded.subset_closedBall η0
  have hDη : ∀ η ∈ H, ‖η - η0‖ ≤ D0 := fun η hη => by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hD hη)
  have hD0 : 0 ≤ D0 := (norm_nonneg _).trans (hDη _ hH.η0_mem)
  have hCN := hH.CN_nonneg
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set C := max C0 0 + CN * D0
  refine ⟨C, by positivity, fun e he y hy ω => ⟨fun j => ?_, ?_⟩⟩
  · have hγj := ((hH.F η0 hH.η0_mem).order j).1
    have hwj0 := Partials19b.wEnv_nonneg (γ j) ω
    have hw1 := Partials19b.wEnv_le_one hγ' ω
    have h1 := hH.abs_pd_sub_le hy (hH.H_sub he) (hH.H_sub hH.η0_mem) (eTh j) ω
      (B := CN * Partials19b.wEnv (γ j) ω) (fun e' he' =>
      (hH.bd_th y hy e' he' j ω).trans (by
        have := mul_le_mul_of_nonneg_right hw1 hwj0
        nlinarith))
    have h2 := ((hC0 y hy ω).1 j)
    have h3 : |pd (L e) y (eTh j) ω| ≤ |pd (L η0) y (eTh j) ω| + |pd (L e) y (eTh j) ω - pd (L η0) y (eTh j) ω| := by
      have := abs_add_le (pd (L η0) y (eTh j) ω) (pd (L e) y (eTh j) ω - pd (L η0) y (eTh j) ω)
      rwa [add_sub_cancel] at this
    have h4 := mul_le_mul_of_nonneg_left (hDη e he) (mul_nonneg hCN hwj0)
    have h5 : C0 * Partials19b.wEnv (γ j) ω ≤ max C0 0 * Partials19b.wEnv (γ j) ω :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hwj0
    simp only [C]; nlinarith
  · have hw1 := Partials19b.wEnv_le_one hγ' ω
    have h1 := hH.abs_pd_sub_le hy (hH.H_sub he) (hH.H_sub hH.η0_mem) eBe ω (B := CN) (fun e' he' =>
      (hH.bd_be y hy e' he' ω).trans (mul_le_of_le_one_right hCN hw1))
    have h2 := (hC0 y hy ω).2
    have h3 : |pd (L e) y eBe ω + Real.log (1 + nsq ω)| ≤
        |pd (L η0) y eBe ω + Real.log (1 + nsq ω)| + |pd (L e) y eBe ω - pd (L η0) y eBe ω| := by
      have := abs_add_le (pd (L η0) y eBe ω + Real.log (1 + nsq ω)) (pd (L e) y eBe ω - pd (L η0) y eBe ω)
      calc _ = |pd (L η0) y eBe ω + Real.log (1 + nsq ω) + (pd (L e) y eBe ω - pd (L η0) y eBe ω)| := by
            ring_nf
        _ ≤ _ := this
    have h4 := mul_le_mul_of_nonneg_left (hDη e he) hCN
    simp only [C]
    have := le_max_left C0 0
    linarith

/-! ## Evaluating the summed derivative on a coordinate direction -/

/-- Auxiliary statement. -/
theorem tsum_scoreTermY_comp_single {e : P3Vec r} {x : Jet p} {hb : ℝ} (ω : Fin d → ℝ)
    (hsum : Summable fun q : Fin d → ℤ => scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q))
    (Δn : Fin (p + 2) → ℝ) (a : Fin (p + 2)) :
    (∑' q : Fin d → ℤ, scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q)).comp
        ((centLinCLM hb).comp (diagCLM Δn)) (Pi.single a 1) =
      Δn a • ∑' q : Fin d → ℤ,
        scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q) (centLinCLM hb (Pi.single a 1)) := by
  have hd : diagCLM Δn (Pi.single a 1) = Δn a • (Pi.single a 1 : Fin (p + 2) → ℝ) := by
    rw [diagCLM_apply_50n]; funext b
    by_cases hb' : b = a
    · subst hb'; simp
    · simp [hb']
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hd, map_smul, map_smul]
  congr 1
  exact (ContinuousLinearMap.apply ℝ (P3Vec r →L[ℝ] ℝ) (centLinCLM hb (Pi.single a 1))).map_tsum hsum

/-- Summability from a summable norm bound, in a complete normed group given explicitly. -/
lemma summable_of_norm_le_50n {ι F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {f : ι → F} {g : ι → ℝ}
    (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : Summable f := Summable.of_norm_bounded hg h

/-- **Summability of the termwise `y`-derivatives** (operator norm) at `η ∈ H`, `x ∈ U` with `β_x > d/2`. -/
theorem AssHS.summable_scoreTermY (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    {e : P3Vec r} (he : e ∈ H) {x : Jet p} (hx : x ∈ U) (hxβ : (d : ℝ) / 2 < x.2.2)
    {hb : ℝ} (hhb : 0 < hb) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q) := by
  obtain ⟨δ, hδ, hsub, g, hg, hdom⟩ := hH.foldDom hU hUc hx₀ he hx hxβ hhb ω
  obtain ⟨C, hC⟩ := (hH.F e he).first
  have hγ : ∀ j, 0 ≤ γ j := fun j => ((hH.F e he).order j).1
  have hCN := hH.CN_nonneg
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx ω).2
  have hK : 1 ≤ 2 + C + p * (1 + C) := by
    have : (0 : ℝ) ≤ p * (1 + C) := by positivity
    linarith
  have key : ∀ ζ : Fin d → ℝ, ‖scoreTermY L dηL e x ζ‖ ≤
      CN * (2 + C + p * (1 + C)) * (Real.exp (L e x ζ) * (1 + Real.log (1 + nsq ζ))) := by
    intro ζ
    have h1 := hH.norm_scoreTermY_le hU hHc hHi hx he ζ hγ (hC x hx ζ).1 (hC x hx ζ).2
    have hlog : 0 ≤ Real.log (1 + nsq ζ) := Real.log_nonneg (by linarith [nsq_nonneg ζ])
    have hw1 := Partials19b.wEnv_le_one hγ' ζ
    have hE := (Real.exp_pos (L e x ζ)).le
    refine h1.trans ?_
    have a1 : CN * Partials19b.wEnv γ' ζ ≤ CN := mul_le_of_le_one_right hCN hw1
    have a2 : (2 + C + p * (1 + C)) + Real.log (1 + nsq ζ) ≤
        (2 + C + p * (1 + C)) * (1 + Real.log (1 + nsq ζ)) := by nlinarith
    have a3 : 0 ≤ (2 + C + p * (1 + C)) + Real.log (1 + nsq ζ) := by linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 a3 hCN) hE
    calc Real.exp (L e x ζ) * (CN * Partials19b.wEnv γ' ζ) * ((2 + C + p * (1 + C)) + Real.log (1 + nsq ζ))
        = Real.exp (L e x ζ) * (CN * Partials19b.wEnv γ' ζ *
            ((2 + C + p * (1 + C)) + Real.log (1 + nsq ζ))) := by ring
      _ ≤ Real.exp (L e x ζ) * (CN * ((2 + C + p * (1 + C)) * (1 + Real.log (1 + nsq ζ)))) := this
      _ = _ := by ring
  have hCK : 0 ≤ CN * (2 + C + p * (1 + C)) := mul_nonneg hCN (by linarith)
  exact summable_of_norm_le_50n (F := Jet p →L[ℝ] P3Vec r →L[ℝ] ℝ)
    (hg.mul_left (CN * (2 + C + p * (1 + C))))
    (fun q => (key _).trans (mul_le_mul_of_nonneg_left (hdom x (Metric.mem_ball_self hδ) q) hCK))

/-- **The summed derivative in the centred `β` direction, with the `τ` cancellation**:
`(∑_q T_q)(A_h(Δ_β e_β)) = Δ_β ∑_q e^{L_η}(∂_η∂_βL_η + (∂_βL_η + 2log(1/h))∂_ηL_η)(x, ω_q)` at `η ∈ H`
(`H` convex with nonempty interior), `x ∈ U` with `β_x > d/2`. -/
theorem AssHS.tsum_scoreTermY_comp_beta (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    {e : P3Vec r} (he : e ∈ H) {x : Jet p} (hx : x ∈ U) (hxβ : (d : ℝ) / 2 < x.2.2)
    {hb : ℝ} (hhb : 0 < hb) (ω : Fin d → ℝ) (Δn : Fin (p + 2) → ℝ) :
    (∑' q : Fin d → ℤ, scoreTermY L dηL e x (ω + (2 * π / hb) • intVec q)).comp
        ((centLinCLM hb).comp (diagCLM Δn)) (Pi.single (Fin.succ (Fin.last p)) 1) =
      Δn (Fin.succ (Fin.last p)) • ∑' q : Fin d → ℤ,
        Real.exp (L e x (ω + (2 * π / hb) • intVec q)) •
          (dηpd e x eBe (ω + (2 * π / hb) • intVec q) +
            (pd (L e) x eBe (ω + (2 * π / hb) • intVec q) + 2 * Real.log (1 / hb)) •
              dηL e x (ω + (2 * π / hb) • intVec q)) := by
  rw [tsum_scoreTermY_comp_single ω (hH.summable_scoreTermY hU hUc hx₀ hHc hHi he hx hxβ hhb ω),
    centLinCLM_single_beta]
  congr 1
  exact tsum_congr fun q => hH.scoreTermY_centBeta hU hHc hHi hx he _ _

/-! ## The `τ` direction of the mixed bound -/

section cnLηtau

open MeasureTheory GaussianLean.L2Compression

local notation "E" => EuclideanSpace ℝ (Fin d)

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The `τ` direction of the `u`-derivative of `cnLη`** (from `cnLη_hasFDerivWithinAt_u`):
`Lm(e_τ) = Δₙ_τ · cnLη n u η x` on the near set, `η ∈ H` (`∂_η∂_τL = 0`, `∂_τL = 1`). -/
theorem cnLη_deriv_tau (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hmem : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    ((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
        (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single 0 1) =
      Δ n 0 • cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set ω := WithLp.ofLp x.1
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  have hv : S0.pt n (WithLp.toLp 2 u) ∈ cmTheta d x₀ U (h n) := hmem
  set y := cent x₀.2.2 (h n) (S0.pt n (WithLp.toLp 2 u))
  have hyU : y ∈ U := hv.1.1
  have hyβ : (d : ℝ) / 2 < y.2.2 := by
    have hdec := (hH.E η0 hH.η0_mem).decay
    have h1 := hv.2
    have : y.2.2 = (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 := rfl
    rw [this]
    have := (abs_lt.1 h1).1
    unfold cmEps at this
    linarith
  have hsm := hH.summable_scoreTermY hU hUc hx₀ hHc hHi hη hyU hyβ (hh n) ω
  have e1 : (Z⁻¹ • (∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single 0 1) =
      Z⁻¹ • ((∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n))) (Pi.single 0 1)) := rfl
  rw [e1, tsum_scoreTermY_comp_single ω hsm, centLinCLM_single_tau,
    tsum_congr fun q => hH.scoreTermY_tau hU hHc hHi hyU hη _]
  unfold cnLη
  rw [P3FoldModelN.ptS, ite_eq_left hmem, smul_comm]

lemma centEnv_nonneg_50n (γ : Fin p → ℝ) (hb : ℝ) (a : Fin (p + 2)) (ω : Fin d → ℝ) : 0 ≤ centEnv γ hb a ω := by
  refine Fin.cases ?_ (fun b => ?_) a
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [centEnv_beta]; linarith [one_le_LambdaBar hb (dualLattice hb) ω]
    · rw [centEnv_theta]; exact mEnv_nonneg _ _ _

lemma cnMe_mono_50n (hΔ' : ∀ n a, 0 < Δ n a) {C C' : ℝ} (hCC : C ≤ C') (n : ℕ) (a : Fin (p + 2))
    (x : E × Fin 2) :
    cnMe (γ := γ) Δ h C n a x ≤ cnMe (γ := γ) Δ h C' n a x := by
  unfold cnMe
  exact mul_le_mul_of_nonneg_right hCC (mul_nonneg (hΔ' n a).le (centEnv_nonneg_50n γ (h n) a _))

end cnLηtau

end MLEJets.Bridge
