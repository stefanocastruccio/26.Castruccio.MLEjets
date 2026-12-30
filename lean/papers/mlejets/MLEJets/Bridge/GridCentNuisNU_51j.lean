import MLEJets.Bridge.GridCentNuisEtaU_51j
import MLEJets.Bridge.GridCentNuisDom_K51d

/-!
# G1' groundwork: (N) on the near set of `A_h⁻¹U` for the UNCLIPPED centred nuisance model

Re-run on `centNuisCovU` (near set `cnNearU_K K₀`) of `GridCentNuisEta_K51d` (`centNuisRep_HN1on_near_K`,
`centNuisRep_HN2on_near_K`, `cnRepJ_HN2on_near_K`, `centNuisRep_bddOn_near_K`, `cnRepJ_nuisPack_K`) and
`GridCentNuisDom_K51d` (`cnLη_norm_le_near_K`, `cnLη_deriv_{tau,th,beta}_norm_le_K`, `cnRepJ_HNmixOn_near_K`), names
suffixed `U`. Changes: the log-ratio bound at `η₀` from K(i) (`abs_log_centRatio_le_U`) instead of the distance;
`β > d/2` at the point from K(i); the `β`-clip `|β-β₀| < ε₀/2` read from the near set; `U` convex (`hUc`) explicit
where the domination `AssHS.foldDom` is used.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section nU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **First-order bounds of (N) on the near set × `H`** (`lem:pc-nuis`(i), `L²` form `HN1on`) for the joint
representation `centNuisRepU` (any derivative fields and envelopes, radius `dist(ω,Λ_h^*)`), with `w' = wN γ'`:
`η ↦ r_{u,η}(x)` is differentiable within `H` with `‖∂_ηr_{u,η}(x)‖ ≤ C_n m_{γ'}(ω)`. Only Assumption H(i) and
Assumptions E–F at `η₀` are used. -/
theorem centNuisRep_HN1on_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).HN1on (wN γ')
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H := by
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
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U Knear (hKη η0 hH.η0_mem) hx₀
  set Cn := CN * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀))
  refine ⟨Cn, Eventually.of_forall fun n u hu x => ?_⟩
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.ptS n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ S0.Θ' n := S0.ptS_mem n _
  have hy : y ∈ U := hv
  have hvpt : v = S0.pt n (WithLp.toLp 2 u) := by simp only [v, P3FoldModelN.ptS]; exact ite_eq_left hu.1
  have e : (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
        Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
    centModelU_beta_sub (hH.E _ (cnH_mem hη0 η0)) (hH.F _ (cnH_mem hη0 η0)) hU hx₀ (hH.logScale _ (cnH_mem hη0 η0)) (hKη _ (cnH_mem hη0 η0)) N η0 Δ noise h m hΔ hh hh1 hm n u
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by rw [hvpt, e]; exact hu.2.2
  have hβv : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by rw [hvpt, e]; exact hu.2.1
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
    · show (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n (WithLp.toLp 2 u) e x.1 /
        S0.toFoldCov.F n 0 η0 x.1 - 1 = _
      rw [centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm he,
        show S0.toFoldCov.F n 0 η0 x.1 = cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eqU,
        div_eq_mul_inv]
      rfl
    · show (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
        S0.toFoldCov.F n 0 η0 x.1 - 1 = _
      rw [centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη,
        show S0.toFoldCov.F n 0 η0 x.1 = cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eqU,
        div_eq_mul_inv]
      rfl
  · -- the bound
    have h1 := hH.norm_foldSum_eta_deriv_le hy (hH.H_sub hη) (h n) ω hs
    have hlog := hC₀ (h n) (hh n) (hh1 n) v hy (by linarith [hβv]) hδ
    have hδε : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hβv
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


/-- **Second-order bound of (N) on the near set × `H`** (`lem:pc-nuis`(iii), `L²` form `HN2on`) for the joint
representation `centNuisRepU` (any derivative fields and envelopes, radius `dist(ω,Λ_h^*)`), with `w' = wN γ'` and
the field `cnLηU`: `‖∂²_η r_{u,η}(x)‖ ≤ C_n m_{γ'}(ω)`. Inputs: Assumption H(i), Assumptions E–F at `η₀`, and
thm:jointbeta's hypothesis `|∂²_η log f| ≤ C w_{γ'}` (`AssH2S`). -/
theorem centNuisRep_HN2on_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).HN2on (wN γ')
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H
      (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) := by
  have hη0 := hH.η0_mem
  have hE := hH.E η0 hη0
  have hF := hH.F η0 hη0
  have hLS := hH.logScale η0 hη0
  have hCN := hH.CN_nonneg
  have hC := add_nonneg h2.C2_nonneg (sq_nonneg CN)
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
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U Knear (hKη η0 hH.η0_mem) hx₀
  set Cn := (C2 + CN ^ 2) * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀))
  refine ⟨Cn, Eventually.of_forall fun n u hu η hη x => ?_⟩
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.ptS n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ S0.Θ' n := S0.ptS_mem n _
  have hy : y ∈ U := hv
  have hvpt : v = S0.pt n (WithLp.toLp 2 u) := by simp only [v, P3FoldModelN.ptS]; exact ite_eq_left hu.1
  have e : (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
        Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
    centModelU_beta_sub (hH.E _ (cnH_mem hη0 η0)) (hH.F _ (cnH_mem hη0 η0)) hU hx₀ (hH.logScale _ (cnH_mem hη0 η0)) (hKη _ (cnH_mem hη0 η0)) N η0 Δ noise h m hΔ hh hh1 hm n u
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by rw [hvpt, e]; exact hu.2.2
  have hβv : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by rw [hvpt, e]; exact hu.2.1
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
  set D2 := ∑' q : Fin d → ℤ, eta2Term L dηL d2ηL η y (ω + (2 * π / h n) • intVec q)
  refine ⟨Z⁻¹ • D2, ?_, ?_⟩
  · exact ((h2.hasFDerivAt_foldSum_eta2 hH hy (hH.H_sub hη) (h n) ω hs).const_smul Z⁻¹).hasFDerivWithinAt
  · have h1 := h2.norm_foldSum_eta2_deriv_le hH hy (hH.H_sub hη) (h n) ω hs
    have hlog := hC₀ (h n) (hh n) (hh1 n) v hy (by linarith [hβv]) hδ
    have hδε : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hβv
    have he : 0 ≤ 2 * |(jetOf v).2.2 - x₀.2.2| := by positivity
    have hee : 2 * |(jetOf v).2.2 - x₀.2.2| ≤ cmEps d x₀ := by linarith
    have heK : 2 * |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 2 * Knear := by linarith
    have h2r := hR 0 (by norm_num) (h n) (hh n) (hh1 n) _ he hee heK 1 γ' C₀ zero_le_one hγ
      (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ))
      (fun ξ => Real.exp_pos _) hlog (fun ξ => by
        rw [abs_of_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le), pow_zero, mul_one,
          one_mul]) ω
    rw [pow_zero, mul_one] at h2r
    have hF0 : 0 ≤ foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω :=
      tsum_nonneg fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le
    rw [abs_of_nonneg (div_nonneg hF0 hZ.le)] at h2r
    have hρ : wN γ' (l2RhoD h n x) = mEnv (h n) γ' ω := wN_l2RhoD γ' h n x
    show ‖Z⁻¹ • D2‖ ≤ Cn * wN γ' (l2RhoD h n x)
    rw [hρ]
    have hsm : ‖Z⁻¹ • D2‖ ≤ ‖Z⁻¹‖ * ‖D2‖ := ContinuousLinearMap.opNorm_smul_le Z⁻¹ D2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hZ)] at hsm
    refine hsm.trans ?_
    have h3 : Real.exp (CN * ‖η - η0‖) ≤ Real.exp (CN * D0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hDη η hη) hCN)
    have hA : 0 ≤ (C2 + CN ^ 2) * Real.exp (CN * D0) := by positivity
    calc Z⁻¹ * ‖D2‖ ≤ Z⁻¹ * ((C2 + CN ^ 2) * Real.exp (CN * ‖η - η0‖) *
          foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hZ).le
      _ ≤ Z⁻¹ * ((C2 + CN ^ 2) * Real.exp (CN * D0) *
          foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω) := by gcongr
      _ = (C2 + CN ^ 2) * Real.exp (CN * D0) *
          (foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω / Z) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (C2 + CN ^ 2) * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀) * mEnv (h n) γ' ω) :=
          mul_le_mul_of_nonneg_left h2r hA
      _ = Cn * mEnv (h n) γ' ω := by simp only [Cn]; ring


/-- **Second-order (N) for `cnRepJU`** on the near set × `H` (`lem:pc-nuis`(iii) with thm:jointbeta's hypothesis
`|∂²_η log f| ≤ C w_{γ'}`, `AssH2S`). -/
theorem cnRepJ_HN2on_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (Cs : ℝ) :
    (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HN2on (wN γ')
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H
      (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) :=
  centNuisRep_HN2on_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear h2


/-- **`BddOn`** for the joint representation `centNuisRepU` on the near region × `H`. -/
theorem centNuisRep_bddOn_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)}
    (h𝒰 : ∀ n, ∀ u ∈ 𝒰 n, |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear) :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).BddOn 𝒰 H := by
  obtain ⟨c, C, K, hc, hcC, hK0, hr⟩ := centNuisRep_range_nearU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear
    (DrJ := DrJ) (D2rJ := D2rJ) (MeJ := MeJ) (ρJ := ρJ)
  refine Eventually.of_forall fun n u hu η hη => ⟨|Real.exp K * C| + |Real.exp (-K) * c| + 1,
    ⟨centNuisRep_r_measU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η, ae_of_all _ fun x => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hr n u (h𝒰 n u hu).1 (h𝒰 n u hu).2 η hη x
  rw [abs_le]
  constructor <;> cases abs_cases (Real.exp K * C) <;> cases abs_cases (Real.exp (-K) * c) <;> linarith


/-- **The (N)-package of `cnRepJU` on the near set × `H`** (the conclusion of `P3AllMatchesL2.nuis`). -/
theorem cnRepJ_nuisPack_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs : ℝ) :
    ∃ C₀ : ℝ, (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF5 C₀ d ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HW (wN γ') ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegEnv (wN γ') ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).BddOn
        (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H ∧
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HN1on (wN γ')
        (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H := by
  set R := cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs
  have hν : R.ν = fun n => csMeas (volume.restrict (Ch (h n) : Set E)) := rfl
  have hρ : R.ρ = l2RhoD h := rfl
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨C₁, hC₁, hchr⟩ := centModelU_chrW (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid
  obtain ⟨C₀, h5⟩ := l2Std_hF5 hh hν hρ hC₁ fun n x => by
    show chrW ((cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)).φ n) x ≤ C₁
    unfold cnRepSU centSliceU
    exact hchr _ _ _ _ n x
  have hγ2 : (d : ℝ) < 2 * γ' := by have := hH.γ'_gt; linarith
  refine ⟨C₀, h5, l2Std_hW hh hν hρ hγ2, ?_, ?_, ?_⟩
  · have hρm : ∀ n, Measurable (R.ρ n) := fun n => measurable_l2RhoD h n
    have hF := hH.F _ he
    refine ⟨hρm, fun n => ((measurable_const.add (hρm n).abs).pow_const (-γ')).aestronglyMeasurable,
      fun n a => (measurable_const.mul (measurable_const.mul ((continuous_centEnv (hh n) a).measurable.comp
        ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable,
      Eventually.of_forall fun n a => ?_⟩
    obtain ⟨B, hB⟩ := centEnv_bdd (d := d) (fun j => (hF.order j).1) (hh n) (hh1 n)
    refine ⟨|Cs| * (Δ n a * B), fun x => ?_⟩
    show Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) ≤ _
    have hΔ0 := (hΔ n a).le
    have h0 := centEnv_nonneg (γ := γ) (h n) a (WithLp.ofLp x.1)
    calc Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))
        ≤ |Cs| * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hΔ0 h0)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB a _) hΔ0) (abs_nonneg _)
  · exact centNuisRep_bddOn_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear fun n u hu => hu.2
  · exact centNuisRep_HN1on_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear


/-- **`‖cnLηU‖ ≤ C_n m_{γ'}`** on the near set × `H` (from `centNuisRep_HN1on_near_KU` and unique derivatives within
the convex `H` with nonempty interior). -/
theorem cnLη_norm_le_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n,
      ∀ η ∈ H, ∀ x : E × Fin 2,
        ‖cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x‖ ≤ Cn * wN γ' (l2RhoD h n x) := by
  obtain ⟨Cn, hev⟩ := centNuisRep_HN1on_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear
    (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h 0)
  refine ⟨Cn, hev.mono fun n hn u hu η hη x => ?_⟩
  obtain ⟨Lf, hL⟩ := hn u hu x
  have h2 := centNuisRep_cnLη_hasFDerivWithinAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
    (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h 0) n u hu.1 hη x
  have hq := (uniqueDiffOn_convex hHc hHi η hη).eq (hL η hη).1 h2
  rw [← hq]
  exact (hL η hη).2


/-- **The `τ` clause of the mixed bound**: `‖Lm(e_τ)‖ ≤ cnMe C n τ x · m_{γ'}(ω)` on the near set × `H`
(`cnMe C n τ x = C Δₙ_τ`, `centEnv` at `τ` is `1`), with the constant of `cnLη_norm_le_near_KU`. -/
theorem cnLη_deriv_tau_norm_le_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n,
      ∀ η ∈ H, ∀ x : E × Fin 2,
        ‖((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
          (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single 0 1)‖ ≤
          cnMe (γ := γ) Δ h Cn n 0 x * wN γ' (l2RhoD h n x) := by
  obtain ⟨Cn, hev⟩ := cnLη_norm_le_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hUc hHc hHi
  refine ⟨Cn, hev.mono fun n hn u hu η hη x => ?_⟩
  rw [cnLη_deriv_tauU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi n hu.1 hη x, norm_smul,
    Real.norm_eq_abs, abs_of_pos (hΔ n 0)]
  have h1 := hn u hu η hη x
  have e : cnMe (γ := γ) Δ h Cn n 0 x = Cn * Δ n 0 := by
    simp [cnMe, P3FoldCov.l2EnvG]
  rw [e]
  calc Δ n 0 * ‖cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x‖
      ≤ Δ n 0 * (Cn * wN γ' (l2RhoD h n x)) := mul_le_mul_of_nonneg_left h1 (hΔ n 0).le
    _ = Cn * Δ n 0 * wN γ' (l2RhoD h n x) := by ring


/-- **The `θ_j` clause of the mixed bound**: `‖Lm(e_{θ_j})‖ ≤ cnMe C n θ_j x · m_{γ'}(ω)` on the near set × `H`
(`cnMe C n θ_j x = CΔₙ_{θ_j} m_{γ_j}(ω)`), via the folding ratio (`foldRatio_bound`) with weight `w_{γ'+γ_j}`. -/
theorem cnLη_deriv_th_norm_le_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n,
      ∀ η ∈ H, ∀ x : E × Fin 2, ∀ j : Fin p,
        ‖((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
          (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single (Fin.succ (Fin.castSucc j)) 1)‖ ≤
          cnMe (γ := γ) Δ h Cn n (Fin.succ (Fin.castSucc j)) x * wN γ' (l2RhoD h n x) := by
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
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U Knear (hKη η0 hH.η0_mem) hx₀
  obtain ⟨CF, hCF0, hCF⟩ := hH.first_unif
  set Cn := CN * (1 + CF) * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀))
  refine ⟨Cn, Eventually.of_forall fun n u hu η hη x j => ?_⟩
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.pt n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ S0.Θ' n := hu.1
  have hy : y ∈ U := hv
  have hyβ : (d : ℝ) / 2 < y.2.2 := by
    obtain ⟨⟨βm, hβm, hβU⟩, -⟩ := hKη η0 hH.η0_mem
    exact lt_of_lt_of_le hβm (hβU y hy)
  have e : (jetOf v).2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
    centModelU_beta_sub (hH.E _ (cnH_mem hη0 η0)) (hH.F _ (cnH_mem hη0 η0)) hU hx₀ (hH.logScale _ (cnH_mem hη0 η0)) (hKη _ (cnH_mem hη0 η0)) N η0 Δ noise h m hΔ hh hh1 hm n u
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by rw [e]; exact hu.2.2
  have hβv : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by rw [e]; exact hu.2.1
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
  have hγj : 0 ≤ γ j := (hF.order j).1
  have hsm := hH.summable_scoreTermY hU hUc hx₀ hHc hHi hη hy hyβ (hh n) ω
  have e1 : (Z⁻¹ • (∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single (Fin.succ (Fin.castSucc j)) 1) =
      Z⁻¹ • ((∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n))) (Pi.single (Fin.succ (Fin.castSucc j)) 1)) := rfl
  rw [e1, tsum_scoreTermY_comp_single ω hsm, centLinCLM_single_th]
  -- termwise bound
  set W : (Fin d → ℝ) → ℝ := fun ξ => GaussianLean.wEnv (γ' + γ j) ξ * Real.exp (L η0 y ξ)
  set K1 := CN * (1 + CF) * Real.exp (CN * D0)
  have hK1 : 0 ≤ K1 := by positivity
  have hterm : ∀ ξ, ‖scoreTermY L dηL η y ξ (eTh j)‖ ≤ K1 * W ξ := by
    intro ξ
    have h1 := hH.norm_scoreTermY_th_le hU hy (hH.H_sub hη) ξ j ((hCF η hη y hy ξ).1 j)
    have h2 := hH.exp_L_le hy (hH.H_sub hη) ξ
    have h3 : Real.exp (CN * ‖η - η0‖) ≤ Real.exp (CN * D0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hDη η hη) hCN)
    have w1 := wEnvE_le_wEnv hγ ξ
    have w2 := wEnvE_le_wEnv hγj ξ
    have hw : GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (γ j) ξ = GaussianLean.wEnv (γ' + γ j) ξ := by
      unfold GaussianLean.wEnv
      rw [← Real.rpow_add (by positivity), neg_add]
    have p1 := Partials19b.wEnv_nonneg γ' ξ
    have p2 := Partials19b.wEnv_nonneg (γ j) ξ
    have hPw : Partials19b.wEnv γ' ξ * Partials19b.wEnv (γ j) ξ ≤ GaussianLean.wEnv (γ' + γ j) ξ := by
      rw [← hw]; exact mul_le_mul w1 w2 p2 (GaussianLean.wEnv_nonneg _ _)
    have hE1 : Real.exp (L η y ξ) ≤ Real.exp (CN * D0) * Real.exp (L η0 y ξ) :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
    have hc1 : 0 ≤ CN * (1 + CF) := by positivity
    refine h1.trans ?_
    calc Real.exp (L η y ξ) * (CN * (1 + CF) * (Partials19b.wEnv γ' ξ * Partials19b.wEnv (γ j) ξ))
        ≤ (Real.exp (CN * D0) * Real.exp (L η0 y ξ)) *
            (CN * (1 + CF) * GaussianLean.wEnv (γ' + γ j) ξ) :=
          mul_le_mul hE1 (mul_le_mul_of_nonneg_left hPw hc1) (by positivity) (by positivity)
      _ = K1 * W ξ := by simp only [K1, W]; ring
  have hWs : Summable fun q : Fin d → ℤ => W (ω + (2 * π / h n) • intVec q) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le)
      (fun q => mul_le_of_le_one_left (Real.exp_pos _).le (GaussianLean.wEnv_le_one (by linarith) _)) hs
  have hsum : ‖∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q) (eTh j)‖ ≤
      K1 * foldSum (h n) W ω := by
    unfold foldSum
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hWs.mul_left K1).hasSum fun q => hterm _
  -- the folding ratio
  have hlog := hC₀ (h n) (hh n) (hh1 n) v hy (by linarith [hβv]) hδ
  have hδε : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hβv
  have he : 0 ≤ 2 * |(jetOf v).2.2 - x₀.2.2| := by positivity
  have hee : 2 * |(jetOf v).2.2 - x₀.2.2| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 2 * Knear := by linarith
  have h2 := hR 0 (by norm_num) (h n) (hh n) (hh1 n) _ he hee heK 1 (γ' + γ j) C₀ zero_le_one (by linarith)
    (fun ξ => Real.exp (L η0 y ξ)) W (fun ξ => Real.exp_pos _) hlog (fun ξ => by
      rw [abs_of_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le), pow_zero, mul_one,
        one_mul]) ω
  rw [pow_zero, mul_one] at h2
  have hF0 : 0 ≤ foldSum (h n) W ω :=
    tsum_nonneg fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le
  rw [abs_of_nonneg (div_nonneg hF0 hZ.le)] at h2
  have hm : mEnv (h n) (γ' + γ j) ω = mEnv (h n) γ' ω * mEnv (h n) (γ j) ω := by
    unfold mEnv
    rw [← Real.rpow_add (by have := Metric.infDist_nonneg (x := ω) (s := dualLattice (h n)); linarith),
      neg_add]
  have hρ : wN γ' (l2RhoD h n x) = mEnv (h n) γ' ω := wN_l2RhoD γ' h n x
  have hMe : cnMe (γ := γ) Δ h Cn n (Fin.succ (Fin.castSucc j)) x =
      Cn * (Δ n (Fin.succ (Fin.castSucc j)) * mEnv (h n) (γ j) ω) := by
    simp [cnMe, P3FoldCov.l2EnvG, ω]
  rw [hMe, hρ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hZ),
    abs_of_pos (hΔ n _)]
  have hΔ0 := (hΔ n (Fin.succ (Fin.castSucc j))).le
  calc Z⁻¹ * (Δ n (Fin.succ (Fin.castSucc j)) *
        ‖∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q) (eTh j)‖)
      ≤ Z⁻¹ * (Δ n (Fin.succ (Fin.castSucc j)) * (K1 * foldSum (h n) W ω)) := by gcongr
    _ = Δ n (Fin.succ (Fin.castSucc j)) * K1 * (foldSum (h n) W ω / Z) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ Δ n (Fin.succ (Fin.castSucc j)) * K1 * (K' * (1 * Real.exp C₀) * mEnv (h n) (γ' + γ j) ω) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hΔ0 hK1)
    _ = Cn * (Δ n (Fin.succ (Fin.castSucc j)) * mEnv (h n) (γ j) ω) * mEnv (h n) γ' ω := by
        rw [hm]; simp only [Cn, K1]; ring


/-- **The centred `β` clause of the mixed bound**: `‖Lm(e_β)‖ ≤ cnMe C n β x · m_{γ'}(ω)` on the near set × `H`
(`cnMe C n β x = CΔₙ_β Λ̄_h(ω)`): the `τ` cancellation (`AssHS.norm_scoreTerm_cent_beta_le`) leaves
`|log(h²(1+|ω_q|²))| ≤ (2 + c_d)Λ_h(ω_q)`, folded with `foldRatio_bound` (`k = 1`). -/
theorem cnLη_deriv_beta_norm_le_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n,
      ∀ η ∈ H, ∀ x : E × Fin 2,
        ‖((foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
          (∑' q : Fin d → ℤ, scoreTermY L dηL η
            (cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n
              (WithLp.toLp 2 u)))
            (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)).comp
          ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single (Fin.succ (Fin.last p)) 1)‖ ≤
          cnMe (γ := γ) Δ h Cn n (Fin.succ (Fin.last p)) x * wN γ' (l2RhoD h n x) := by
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
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U Knear (hKη η0 hH.η0_mem) hx₀
  obtain ⟨CF, hCF0, hCF⟩ := hH.first_unif
  set cd : ℝ := Real.log 2 + Real.log (d + 1)
  have hcd : 0 ≤ cd := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1:ℝ) ≤ d + 1 by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    simp only [cd]; linarith
  set Cn := CN * Real.exp (CN * D0) * (3 + CF + cd) * (K' * (1 * Real.exp C₀))
  refine ⟨Cn, Eventually.of_forall fun n u hu η hη x => ?_⟩
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.pt n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ S0.Θ' n := hu.1
  have hy : y ∈ U := hv
  have hyβ : (d : ℝ) / 2 < y.2.2 := by
    obtain ⟨⟨βm, hβm, hβU⟩, -⟩ := hKη η0 hH.η0_mem
    exact lt_of_lt_of_le hβm (hβU y hy)
  have e : (jetOf v).2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
    centModelU_beta_sub (hH.E _ (cnH_mem hη0 η0)) (hH.F _ (cnH_mem hη0 η0)) hU hx₀ (hH.logScale _ (cnH_mem hη0 η0)) (hKη _ (cnH_mem hη0 η0)) N η0 Δ noise h m hΔ hh hh1 hm n u
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by rw [e]; exact hu.2.2
  have hβv : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by rw [e]; exact hu.2.1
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
  have hsm := hH.summable_scoreTermY hU hUc hx₀ hHc hHi hη hy hyβ (hh n) ω
  have e1 : (Z⁻¹ • (∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n)))) (Pi.single (Fin.succ (Fin.last p)) 1) =
      Z⁻¹ • ((∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)).comp
      ((centLinCLM (h n)).comp (diagCLM (Δ n))) (Pi.single (Fin.succ (Fin.last p)) 1)) := rfl
  rw [e1, tsum_scoreTermY_comp_single ω hsm]
  have hhn := hh n
  set G : (Fin d → ℝ) → ℝ := fun ξ => GaussianLean.wEnv γ' ξ * lamH (h n) ξ * Real.exp (L η0 y ξ)
  set K2 := CN * Real.exp (CN * D0) * (3 + CF + cd)
  have hK2 : 0 ≤ K2 := by positivity
  have hloglam : ∀ ξ : Fin d → ℝ, |Real.log (h n ^ 2 * (1 + nsq ξ))| ≤ (2 + cd) * lamH (h n) ξ := by
    intro ξ
    have hn' : 0 < 1 + nsq ξ := by linarith [nsq_nonneg ξ]
    have hn2 : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have hA := abs_log_nsq_sub_le ξ
    have e2 : Real.log (h n ^ 2 * (1 + nsq ξ)) = 2 * Real.log (h n * (1 + ‖ξ‖)) +
        (Real.log (1 + nsq ξ) - 2 * Real.log (1 + ‖ξ‖)) := by
      rw [Real.log_mul (by positivity) hn'.ne', Real.log_mul hhn.ne' hn2.ne', Real.log_pow]; push_cast; ring
    have hl1 := one_le_lamH (h n) ξ
    have hlam : |Real.log (h n * (1 + ‖ξ‖))| = lamH (h n) ξ - 1 := by unfold lamH; ring
    rw [e2]
    calc |2 * Real.log (h n * (1 + ‖ξ‖)) + (Real.log (1 + nsq ξ) - 2 * Real.log (1 + ‖ξ‖))|
        ≤ |2 * Real.log (h n * (1 + ‖ξ‖))| + |Real.log (1 + nsq ξ) - 2 * Real.log (1 + ‖ξ‖)| := abs_add_le _ _
      _ ≤ 2 * (lamH (h n) ξ - 1) + cd := by
          rw [abs_mul, abs_two, hlam]; linarith
      _ ≤ (2 + cd) * lamH (h n) ξ := by nlinarith
  have hterm : ∀ ξ, ‖scoreTermY L dηL η y ξ (centLinCLM (h n) (Pi.single (Fin.succ (Fin.last p)) 1))‖ ≤
      K2 * G ξ := by
    intro ξ
    have h1 := hH.norm_scoreTerm_cent_beta_le hU hHc hHi hy hη ξ hhn ((hCF η hη y hy ξ).2)
    have h2 := hH.exp_L_le hy (hH.H_sub hη) ξ
    have h3 : Real.exp (CN * ‖η - η0‖) ≤ Real.exp (CN * D0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hDη η hη) hCN)
    have w1 := wEnvE_le_wEnv hγ ξ
    have p1 := Partials19b.wEnv_nonneg γ' ξ
    have hE1 : Real.exp (L η y ξ) ≤ Real.exp (CN * D0) * Real.exp (L η0 y ξ) :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
    have hl1 := one_le_lamH (h n) ξ
    have hll := hloglam ξ
    have hb1 : 1 + CF + |Real.log (h n ^ 2 * (1 + nsq ξ))| ≤ (3 + CF + cd) * lamH (h n) ξ := by nlinarith
    have hb0 : 0 ≤ 1 + CF + |Real.log (h n ^ 2 * (1 + nsq ξ))| := by positivity
    have hEp := (Real.exp_pos (L η y ξ)).le
    refine h1.trans ?_
    calc Real.exp (L η y ξ) * (CN * Partials19b.wEnv γ' ξ) * (1 + CF + |Real.log (h n ^ 2 * (1 + nsq ξ))|)
        ≤ (Real.exp (CN * D0) * Real.exp (L η0 y ξ)) * (CN * GaussianLean.wEnv γ' ξ) *
            ((3 + CF + cd) * lamH (h n) ξ) := by
          have hA2 : CN * Partials19b.wEnv γ' ξ ≤ CN * GaussianLean.wEnv γ' ξ :=
            mul_le_mul_of_nonneg_left w1 hCN
          have hB1 : 0 ≤ Real.exp (CN * D0) * Real.exp (L η0 y ξ) := by positivity
          have hB2 : 0 ≤ CN * GaussianLean.wEnv γ' ξ := mul_nonneg hCN (GaussianLean.wEnv_nonneg _ _)
          exact mul_le_mul (mul_le_mul hE1 hA2 (mul_nonneg hCN p1) hB1) hb1 hb0 (mul_nonneg hB1 hB2)
      _ = K2 * G ξ := by simp only [K2, G]; ring
  -- summability of the bound, via the folding domination at `η₀`
  obtain ⟨δ', hδ', -, g, hg, hdom⟩ := hH.foldDom hU hUc hx₀ hη0 hy hyβ hhn ω
  set B := 1 + |Real.log (h n)| + cd
  have hG0' : ∀ ξ, 0 ≤ G ξ := fun ξ => by
    have := one_le_lamH (h n) ξ
    exact mul_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _) (by linarith)) (Real.exp_pos _).le
  have hGs : Summable fun q : Fin d → ℤ => G (ω + (2 * π / h n) • intVec q) := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hg.mul_left B)
    · exact hG0' _
    · set ξ := ω + (2 * π / h n) • intVec q
      have hd := hdom y (Metric.mem_ball_self hδ') q
      have hA := abs_log_nsq_sub_le ξ
      have hn2 : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      have hlg : 0 ≤ Real.log (1 + ‖ξ‖) := Real.log_nonneg (by linarith [norm_nonneg ξ])
      have hlg2 : 0 ≤ Real.log (1 + nsq ξ) := Real.log_nonneg (by linarith [nsq_nonneg ξ])
      have hlam : lamH (h n) ξ ≤ B * (1 + Real.log (1 + nsq ξ)) := by
        unfold lamH
        rw [Real.log_mul hhn.ne' hn2.ne']
        have := abs_add_le (Real.log (h n)) (Real.log (1 + ‖ξ‖))
        rw [abs_of_nonneg hlg] at this
        have := (abs_le.1 hA).1
        have hB1 : 0 ≤ |Real.log (h n)| + cd := by positivity
        have hBl : Real.log (1 + nsq ξ) ≤ B * Real.log (1 + nsq ξ) :=
          le_mul_of_one_le_left hlg2 (by simp only [B]; linarith)
        have : B = 1 + |Real.log (h n)| + cd := rfl
        nlinarith
      have hw1 := GaussianLean.wEnv_le_one hγ ξ
      have hw0 := GaussianLean.wEnv_nonneg γ' ξ
      have hE := (Real.exp_pos (L η0 y ξ)).le
      have hl1 := one_le_lamH (h n) ξ
      calc G ξ = GaussianLean.wEnv γ' ξ * lamH (h n) ξ * Real.exp (L η0 y ξ) := rfl
        _ ≤ 1 * (B * (1 + Real.log (1 + nsq ξ))) * Real.exp (L η0 y ξ) := by gcongr
        _ = B * (Real.exp (L η0 y ξ) * (1 + Real.log (1 + nsq ξ))) := by ring
        _ ≤ B * g q := mul_le_mul_of_nonneg_left hd (by positivity)
  have hsum : ‖∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)
      (centLinCLM (h n) (Pi.single (Fin.succ (Fin.last p)) 1))‖ ≤ K2 * foldSum (h n) G ω := by
    unfold foldSum
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hGs.mul_left K2).hasSum fun q => hterm _
  -- the folding ratio, `k = 1`
  have hlog := hC₀ (h n) (hh n) (hh1 n) v hy (by linarith [hβv]) hδ
  have hδε : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hβv
  have he : 0 ≤ 2 * |(jetOf v).2.2 - x₀.2.2| := by positivity
  have hee : 2 * |(jetOf v).2.2 - x₀.2.2| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 2 * Knear := by linarith
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => mul_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _)
    (by linarith [one_le_lamH (h n) ξ])) (Real.exp_pos _).le
  have h2 := hR 1 (by norm_num) (h n) (hh n) (hh1 n) _ he hee heK 1 γ' C₀ zero_le_one hγ
    (fun ξ => Real.exp (L η0 y ξ)) G (fun ξ => Real.exp_pos _) hlog (fun ξ => by
      rw [abs_of_nonneg (hG0 ξ), pow_one, one_mul]) ω
  rw [pow_one] at h2
  have hF0 : 0 ≤ foldSum (h n) G ω := tsum_nonneg fun q => hG0 _
  rw [abs_of_nonneg (div_nonneg hF0 hZ.le)] at h2
  have hρ : wN γ' (l2RhoD h n x) = mEnv (h n) γ' ω := wN_l2RhoD γ' h n x
  have hMe : cnMe (γ := γ) Δ h Cn n (Fin.succ (Fin.last p)) x =
      Cn * (Δ n (Fin.succ (Fin.last p)) * LambdaBar (h n) (dualLattice (h n)) ω) := by
    have := centEnv_beta (d := d) γ (h n) ω
    simp only [cnMe, P3FoldCov.l2EnvG]
    rw [this]
  rw [hMe, hρ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hZ),
    abs_of_pos (hΔ n _)]
  have hΔ0 := (hΔ n (Fin.succ (Fin.last p))).le
  calc Z⁻¹ * (Δ n (Fin.succ (Fin.last p)) *
        ‖∑' q : Fin d → ℤ, scoreTermY L dηL η y (ω + (2 * π / h n) • intVec q)
          (centLinCLM (h n) (Pi.single (Fin.succ (Fin.last p)) 1))‖)
      ≤ Z⁻¹ * (Δ n (Fin.succ (Fin.last p)) * (K2 * foldSum (h n) G ω)) := by gcongr
    _ = Δ n (Fin.succ (Fin.last p)) * K2 * (foldSum (h n) G ω / Z) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ Δ n (Fin.succ (Fin.last p)) * K2 *
          (K' * (1 * Real.exp C₀) * (mEnv (h n) γ' ω * LambdaBar (h n) (dualLattice (h n)) ω)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hΔ0 hK2)
    _ = Cn * (Δ n (Fin.succ (Fin.last p)) * LambdaBar (h n) (dualLattice (h n)) ω) * mEnv (h n) γ' ω := by
        simp only [Cn, K2]; ring


/-- **`HNmixOn` for `cnRepJU`** on the near set × `H` (`lem:pc-nuis`(ii), the mixed bound of (N)), with the field
`cnLηU` and `w' = wN γ'`: for every `Cs` at least a constant `C₀`. Inputs: Assumption H (`AssHS`: H(i), E–F at
every `η ∈ H`, the log-scale structure), `U` open convex with `ϑ₀ ∈ U`, and thm:jointbeta's `H` convex with
nonempty interior. -/
theorem cnRepJ_HNmixOn_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) :
    ∃ C₀ : ℝ, ∀ Cs : ℝ, C₀ ≤ Cs →
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HNmixOn (wN γ')
        (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H
        (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) := by
  obtain ⟨C1, hev1⟩ := cnLη_deriv_tau_norm_le_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hUc hHc hHi
  obtain ⟨C2, hev2⟩ := cnLη_deriv_th_norm_le_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hUc hHc hHi
  obtain ⟨C3, hev3⟩ := cnLη_deriv_beta_norm_le_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hUc hHc hHi
  refine ⟨max C1 (max C2 C3), fun Cs hCs => ?_⟩
  have h1 : C1 ≤ Cs := (le_max_left _ _).trans hCs
  have h2 : C2 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCs
  have h3 : C3 ≤ Cs := ((le_max_right _ _).trans (le_max_right _ _)).trans hCs
  have hw : ∀ (n : ℕ) (x : E × Fin 2), 0 ≤ wN γ' (l2RhoD h n x) := fun n x => by
    unfold wN; exact Real.rpow_nonneg (by positivity) _
  refine ((hev1.and hev2).and hev3).mono fun n hn u hu η hη x => ⟨?_, ?_⟩
  · exact cnRepJ_cnLη_hasFDerivWithinAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs n u hu.1 hη x
  · refine ⟨_, cnLη_hasFDerivWithinAt_uU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi n
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n)
      (fun v hv => hv.1) hu hη x, fun a => ?_⟩
    show _ ≤ cnMe (γ := γ) Δ h Cs n a x * wN γ' (l2RhoD h n x)
    refine Fin.cases ?_ (fun b => ?_) a
    · exact (hn.1.1 u hu η hη x).trans
        (mul_le_mul_of_nonneg_right (cnMe_mono_50n Δ h hΔ h1 n 0 x) (hw n x))
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · exact (hn.2 u hu η hη x).trans
          (mul_le_mul_of_nonneg_right (cnMe_mono_50n Δ h hΔ h3 n _ x) (hw n x))
      · exact (hn.1.2 u hu η hη x j).trans
          (mul_le_mul_of_nonneg_right (cnMe_mono_50n Δ h hΔ h2 n _ x) (hw n x))


end nU

end MLEJets.Bridge
