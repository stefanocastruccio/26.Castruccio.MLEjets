import MLEJets.Bridge.GridCentNuisRep50h

/-!
# The rebasing factor `κ_η` of the centred nuisance representation is bounded above and below on `H`

* `foldSum_ratio_bounds` (general): `c f ≤ g ≤ C f` pointwise (`f > 0` with summable folds) gives
  `c (f)_h ≤ (g)_h ≤ C (f)_h`.
* `AssHS.abs_L_sub_le`: `|L_η(x₀,ω) - L_{η₀}(x₀,ω)| ≤ C_N ‖η - η₀‖` on `H` (Assumption H(i), mean value in `η` on the
  convex `H'`, `w_{γ'} ≤ 1`).
* **`centNuisKappa_bounds`**: `κ_η = F(0,η)/F(0,η₀) ∈ [e^{-K}, e^{K}]` for all `n`, all `η ∈ H`, all `x`
  (`K = C_N sup_{η∈H}‖η-η₀‖`) — the uniform factor needed to transfer the slice-wise (E) (`L2Rep.ept_of_rebase`) and
  the range (F1) to the joint representation `centNuisRep`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Fold sums preserve two-sided pointwise ratio bounds. -/
lemma foldSum_ratio_bounds {h : ℝ} {f g : (Fin d → ℝ) → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (hf0 : ∀ v, 0 ≤ f v) (hfs : ∀ ω, Summable fun q : Fin d → ℤ => f (ω + (2 * π / h) • intVec q))
    (hg : ∀ v, c * f v ≤ g v ∧ g v ≤ C * f v) (ω : Fin d → ℝ) :
    c * foldSum h f ω ≤ foldSum h g ω ∧ foldSum h g ω ≤ C * foldSum h f ω := by
  have hg0 : ∀ v, 0 ≤ g v := fun v => (mul_nonneg hc (hf0 v)).trans (hg v).1
  have hgs : Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) :=
    Summable.of_nonneg_of_le (fun q => hg0 _) (fun q => (hg _).2) ((hfs ω).mul_left C)
  unfold foldSum
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ⟨Summable.tsum_le_tsum (fun q => (hg _).1) ((hfs ω).mul_left c) hgs,
    Summable.tsum_le_tsum (fun q => (hg _).2) hgs ((hfs ω).mul_left C)⟩

section centNuis

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `|L_η(x,ω) - L_{η'}(x,ω)| ≤ C_N‖η - η'‖` for `x ∈ U`, `η, η' ∈ H'` (Assumption H(i)). -/
lemma AssHS.abs_L_sub_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {x : Jet p} (hx : x ∈ U)
    {η η' : P3Vec r} (hη : η ∈ H') (hη' : η' ∈ H') (ω : Fin d → ℝ) :
    |L η x ω - L η' x ω| ≤ CN * ‖η - η'‖ := by
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hw : Partials19b.wEnv γ' ω ≤ 1 := by
    unfold Partials19b.wEnv
    exact Real.rpow_le_one_of_one_le_of_nonpos (by
      have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _
      linarith) (by linarith)
  have h := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => L e x ω)
    (f' := fun e => dηL e x ω) (C := CN)
    (fun e he => (hH.hasDeriv_L x hx e he ω).hasFDerivWithinAt)
    (fun e he => (hH.bd_L x hx e he ω).trans (by
      calc CN * Partials19b.wEnv γ' ω ≤ CN * 1 := mul_le_mul_of_nonneg_left hw hH.CN_nonneg
        _ = CN := mul_one _)) hη' hη
  simpa [Real.norm_eq_abs] using h

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The base density of the slice at `η ∈ H`: `F(0,η) = (e^{L_η(x₀,·)})_h`. -/
lemma centSlice_F_zero {η : P3Vec r} (hη : η ∈ H) (n : ℕ) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η =
      foldE (h n) (fun ω => Real.exp (L η x₀ ω)) := by
  have e := P3FoldModelN.toFoldCov_F_zero (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η) n η
  rw [e]
  have e2 : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ n
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ϑ0 =
      fun ω => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) (ofJet x₀)) ω) := rfl
  have e3 : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).h n = h n := rfl
  rw [e2, e3, cent_ofJet, cnH_of_mem hη]

/-- **`κ_η` is bounded above and below, uniformly in `n`, `η ∈ H` and `x`.** -/
theorem centNuisKappa_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ η ∈ H, ∀ x : E × Fin 2,
    Real.exp (-K) ≤ centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x ∧
      centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x ≤ Real.exp K := by
  obtain ⟨R, hR⟩ := hH.H_compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hH.η0_mem)
  refine ⟨CN * (R + ‖η0‖), mul_nonneg hH.CN_nonneg (by positivity), fun n η hη x => ?_⟩
  set K := CN * (R + ‖η0‖)
  have hD : ‖η - η0‖ ≤ R + ‖η0‖ := (norm_sub_le _ _).trans (add_le_add (hR η hη) le_rfl)
  have hLd : ∀ ω, |L η x₀ ω - L η0 x₀ ω| ≤ K := fun ω =>
    (hH.abs_L_sub_le hx₀ (hH.H_sub hη) (hH.H_sub hH.η0_mem) ω).trans
      (mul_le_mul_of_nonneg_left hD hH.CN_nonneg)
  have hpt : ∀ ω, Real.exp (-K) * Real.exp (L η0 x₀ ω) ≤ Real.exp (L η x₀ ω) ∧
      Real.exp (L η x₀ ω) ≤ Real.exp K * Real.exp (L η0 x₀ ω) := fun ω => by
    rw [← Real.exp_add, ← Real.exp_add]
    have := abs_le.1 (hLd ω)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  -- summability of the folds of `e^{L_{η₀}(x₀,·)}`
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hfs : ∀ ω, Summable fun q : Fin d → ℤ =>
      Real.exp (L η0 x₀ (ω + (2 * π / h n) • intVec q)) := fun ω => by
    have hi : ∀ v, S0.fθ n S0.ϑ0 v ≤ S0.B n * (1 + ‖v‖) ^ (-S0.s n) := S0.hi n _ (S0.mem0 n)
    have e2 : S0.fθ n S0.ϑ0 = fun ω => Real.exp (L η0 x₀ ω) := by
      show (fun ω => Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) (ofJet x₀)) ω)) = _
      rw [cent_ofJet, cnH_of_mem hH.η0_mem]
    rw [e2] at hi
    exact summable_fold_of_le (hh n) (S0.s_gt n) (fun v => (Real.exp_pos _).le) hi ω
  have hb := foldSum_ratio_bounds (h := h n) (Real.exp_pos (-K)).le (fun v => (Real.exp_pos _).le) hfs hpt
    (WithLp.ofLp x.1)
  have hpos0 : 0 < foldSum (h n) (fun ω => Real.exp (L η0 x₀ ω)) (WithLp.ofLp x.1) := by
    have := S0.F_zero_pos n x.1
    rw [centSlice_η0, centSlice_F_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem] at this
    exact this
  unfold centNuisKappa
  rw [centSlice_F_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη,
    centSlice_F_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem]
  unfold foldE
  exact ⟨(le_div_iff₀ hpos0).2 hb.1, (div_le_iff₀ hpos0).2 hb.2⟩

/-- A uniform constant `K` with `|L_η(y,ω) - L_{η₀}(y,ω)| ≤ K` for all `η ∈ H`, `y ∈ U`, `ω`. -/
lemma AssHS.exists_L_sub_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ η ∈ H, ∀ y ∈ U, ∀ ω : Fin d → ℝ, |L η y ω - L η0 y ω| ≤ K := by
  obtain ⟨R, hR⟩ := hH.H_compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hH.η0_mem)
  refine ⟨CN * (R + ‖η0‖), mul_nonneg hH.CN_nonneg (by positivity), fun η hη y hy ω => ?_⟩
  have hD : ‖η - η0‖ ≤ R + ‖η0‖ := (norm_sub_le _ _).trans (add_le_add (hR η hη) le_rfl)
  exact (hH.abs_L_sub_le hy (hH.H_sub hη) (hH.H_sub hH.η0_mem) ω).trans
    (mul_le_mul_of_nonneg_left hD hH.CN_nonneg)

/-- The density of the slice at `η ∈ H`: `F(u,η) = (e^{L_η(y_u,·)})_h`, `y_u = A_h(ptS u)` (the clipped parameter,
common to all slices). -/
lemma centSlice_F {η : P3Vec r} (hη : η ∈ H) (n : ℕ) (u : P3Vec (p + 2)) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η =
      foldE (h n) (fun ω => Real.exp (L η (cent x₀.2.2 (h n)
        ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n u)) ω)) := by
  have e : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η =
      foldE (h n) (fun ω => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n)
        ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n u)) ω)) := rfl
  rw [e, cnH_of_mem hη]

/-- **Two-sided comparison of the slices**: `e^{-K}F(u,η₀) ≤ F(u,η) ≤ e^{K}F(u,η₀)` for `η ∈ H`, all `n`, `u`. -/
theorem centNuisCov_F_ratio : ∃ K : ℝ, 0 ≤ K ∧ ∀ n (u : P3Vec (p + 2)), ∀ η ∈ H, ∀ ω : E,
    Real.exp (-K) * (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 ω ≤
        (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η ω ∧
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η ω ≤
        Real.exp K * (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 ω := by
  obtain ⟨K, hK0, hK⟩ := hH.exists_L_sub_le
  refine ⟨K, hK0, fun n u η hη ω => ?_⟩
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set y := cent x₀.2.2 (h n) (S0.ptS n u)
  have hyU : y ∈ U := (S0.ptS_mem n u).1.1
  have e1 : (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η =
      foldE (h n) (fun ω => Real.exp (L η y ω)) := centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη n u
  have e0 : (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 =
      foldE (h n) (fun ω => Real.exp (L η0 y ω)) :=
    centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem n u
  have hpt : ∀ ω, Real.exp (-K) * Real.exp (L η0 y ω) ≤ Real.exp (L η y ω) ∧
      Real.exp (L η y ω) ≤ Real.exp K * Real.exp (L η0 y ω) := fun ω => by
    rw [← Real.exp_add, ← Real.exp_add]
    have := abs_le.1 (hK η hη y hyU ω)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hfs : ∀ ω, Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / h n) • intVec q)) := fun ω => by
    have hi : ∀ v, S0.fθ n (S0.ptS n u) v ≤ S0.B n * (1 + ‖v‖) ^ (-S0.s n) := S0.hi n _ (S0.ptS_mem n u)
    have e2 : S0.fθ n (S0.ptS n u) = fun ω => Real.exp (L η0 y ω) := by
      show (fun ω => Real.exp (L (cnH H η0 η0) y ω)) = _
      rw [cnH_of_mem hH.η0_mem]
    rw [e2] at hi
    exact summable_fold_of_le (hh n) (S0.s_gt n) (fun v => (Real.exp_pos _).le) hi ω
  rw [e1, e0]
  unfold foldE
  exact foldSum_ratio_bounds (Real.exp_pos (-K)).le (fun v => (Real.exp_pos _).le) hfs hpt _

/-- **(F1) on `{all u} × H` for `centNuisRep` from (F1) at `η₀`**: if `c ≤ 1 + r_{u,η₀} ≤ C` for all `n, u, x`, then
`e^{-K}c ≤ 1 + r_{u,η} ≤ e^{K}C` for all `η ∈ H` (on any set of `(n,u)` where the bound at `η₀` holds). -/
theorem centNuisRep_range_of
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} {c C : ℝ}
    {P : ℕ → (Fin (p + 2) → ℝ) → Prop}
    (h0 : ∀ n u, P n u → ∀ x, c ≤ 1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ∧
      1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n u, P n u → ∀ η ∈ H, ∀ x,
      Real.exp (-K) * c ≤ 1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ∧
      1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ≤ Real.exp K * C := by
  obtain ⟨K, hK0, hK⟩ := centNuisCov_F_ratio hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  refine ⟨K, hK0, fun n u hPu η hη x => ?_⟩
  have hpos := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n x.1
  rw [centSlice_η0] at hpos
  have hr : ∀ e, 1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u e x =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 u) e x.1 /
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1 := fun e => by
    rw [centNuisRep_r, add_sub_cancel]; rfl
  have h0' := h0 n u hPu x
  rw [hr] at h0' ⊢
  obtain ⟨hk1, hk2⟩ := hK n (WithLp.toLp 2 u) η hη x.1
  have hep := Real.exp_pos K
  have hem := Real.exp_pos (-K)
  constructor
  · rw [le_div_iff₀ hpos] at h0' ⊢
    nlinarith [h0'.1]
  · rw [div_le_iff₀ hpos] at h0' ⊢
    nlinarith [h0'.2]

/-- Measurability of the symbol of `centNuisRep`. -/
lemma centNuisRep_r_meas
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (v : Fin (p + 2) → ℝ)
    (η : P3Vec r) :
    AEStronglyMeasurable ((centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n v η)
      ((centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).ν n) := by
  set Se := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have e : (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n v η = fun x : E × Fin 2 =>
      foldE (Se.h n) (Se.fθ n (Se.ptS n (WithLp.toLp 2 v))) x.1 /
        foldE (S0.h n) (S0.fθ n (S0.ptS n 0)) x.1 - 1 := rfl
  rw [e]
  have h1 : Measurable (foldE (d := d) (Se.h n) (Se.fθ n (Se.ptS n (WithLp.toLp 2 v)))) :=
    P3FoldModelN.foldE_meas (Se.fθ_meas n _ (Se.ptS_mem n _)) _
  have h2 : Measurable (foldE (d := d) (S0.h n) (S0.fθ n (S0.ptS n 0))) :=
    P3FoldModelN.foldE_meas (S0.fθ_meas n _ (S0.ptS_mem n _)) _
  exact (((h1.comp measurable_fst).div (h2.comp measurable_fst)).sub_const 1).aestronglyMeasurable

/-- **(F1) on `𝒮ₙ × H` for the centred model with nuisance and `L²`-spectral atoms**, from the range of the symbol
at `η₀` (`centNuisRep_range_of`): the model `D.toModel ((A.withL2Spec R).withL2Local R dl Sig)` of the covariance data
`D = centNuisCov` with `R = centNuisRep` satisfies `HypF1 S H`. -/
theorem centNuis_hypF1
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (hN : ∀ n, 0 < N n) {c C : ℝ} (hc : 0 < c)
    {P : ℕ → (Fin (p + 2) → ℝ) → Prop}
    (h0 : ∀ n u, P n u → ∀ x, c ≤ 1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ∧
      1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ≤ C)
    (A : P3Atoms (p + 2) r N) (dl : ℕ) (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (S : ℕ → Set (P3Vec (p + 2))) (hS : ∀ᶠ n in atTop, ∀ u ∈ S n, P n u.ofLp) (hcC : c ≤ C) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ)).withL2Local
        (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ) dl Sig)).HypF1 S H := by
  set R := centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ
  obtain ⟨K, hK0, hK⟩ := centNuisRep_range_of hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm h0
  have hcC' : Real.exp (-K) * c ≤ Real.exp K * C := by
    have : Real.exp (-K) ≤ Real.exp K := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-K) * c ≤ Real.exp K * c := mul_le_mul_of_nonneg_right this hc.le
      _ ≤ Real.exp K * C := mul_le_mul_of_nonneg_left hcC (Real.exp_pos K).le
  obtain ⟨hspec, hnorm⟩ := R.specOn_of_range (𝒰 := fun n => {u | P n u}) (H := H) hcC'
    (fun n u η => centNuisRep_r_meas hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η)
    (Eventually.of_forall fun n u hu η hη x => hK n u hu η hη x)
  refine ⟨Real.exp (-K) * c, max (Real.exp K * C) (max (Real.exp K * C - 1) (1 - Real.exp (-K) * c)),
    mul_pos (Real.exp_pos _) hc, ?_⟩
  filter_upwards [hspec, hnorm, hS] with n hs hn hSn u hu η hη
  have : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  have hs' := hs u.ofLp (hSn u hu) η hη
  exact ⟨le_ciInf fun i => (hs' i).1, ciSup_le fun i => (hs' i).2.trans (le_max_left _ _),
    (hn u.ofLp (hSn u hu) η hη).trans (le_max_right _ _)⟩

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **(F1) for the centred nuisance representation on the near region `|Δ_ββu_β|log(1/h) ≤ K₀` and all `η ∈ H`**,
from the paper's assumptions (Assumptions E, F at `η₀` through `centModel_l2Rep_range_K`, Assumption H(i) through
`centNuisCov_F_ratio`). -/
theorem centNuisRep_range_near_K (Knear : ℝ) (hKnear : 0 ≤ Knear)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} :
    ∃ c C K : ℝ, 0 < c ∧ c ≤ C ∧ 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear → ∀ η ∈ H, ∀ x,
      Real.exp (-K) * c ≤ 1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ∧
      1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ≤ Real.exp K * C := by
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range_K (hH.E _ (cnH_mem hH.η0_mem η0))
    (hH.F _ (cnH_mem hH.η0_mem η0)) hU hUc hx₀ (hH.logScale _ (cnH_mem hH.η0_mem η0)) N η0 Δ noise h m hΔ hh hh1 hm Knear hKnear
  obtain ⟨K, hK0, hK⟩ := centNuisRep_range_of hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (DrJ := DrJ) (D2rJ := D2rJ)
    (MeJ := MeJ) (ρJ := ρJ)
    (P := fun n u => |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear)
    (fun n u hu x => hr n u hu DrJ D2rJ MeJ ρJ η0 x)
  exact ⟨c, C, K, hc, hcC, hK0, hK⟩

/-- **(F1) for the centred nuisance representation on the near region `|Δ_ββu_β|log(1/h) ≤ 1` and all `η ∈ H`**,
from the paper's assumptions (Assumptions E, F at `η₀` through `centModel_l2Rep_range`, Assumption H(i) through
`centNuisCov_F_ratio`). -/
theorem centNuisRep_range_near
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} :
    ∃ c C K : ℝ, 0 < c ∧ c ≤ C ∧ 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 → ∀ η ∈ H, ∀ x,
      Real.exp (-K) * c ≤ 1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ∧
      1 + (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ≤ Real.exp K * C := by
  apply centNuisRep_range_near_K (Knear := 1) (hKnear := zero_le_one)

end centNuis

end MLEJets.Bridge
