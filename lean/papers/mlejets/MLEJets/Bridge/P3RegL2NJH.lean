import MLEJets.Bridge.P3AssNJH
import MLEJets.Bridge.P3L2RepNSide
import GaussianLean.Lattice.FoldSumV

/-!
# Joint `C¹`, mixed (N) and measurable derivative fields for `l2RepN`, from the paper's form of (H)

For the model of Assumptions A–B (`P3FoldModelAB`) and its `L²(C_h)` representation `l2RepN C_s`, under `P3AssNJH`
(`ass:H` as in the paper), on the region `NRegionH` of (N):

* `Df`, `D2f`: the first and second derivatives of `p ↦ f_p(ξ)` on the open `U × H'` (from the field `C2`);
  `Df_single` (`∂_{ϑ_a}f = d_af`), `Df_inr` (`∂_ηf = dηfJ`), `D2f_single_inr` (`∂_{ϑ_a}∂_ηf = ∂_η∂_{ϑ_a}f = dηdJ`,
  symmetry of the second derivative), `norm_Df_le` (`‖Df‖ ≤ (qA + C_N)f` on `Θ'`);
* `chart`, `chartL`: the affine chart `(u,η) ↦ (ϑ₀ + Δₙu, η)` and its derivative;
* `DjN`, `LηN`: the derivative fields `∂_{(u,η)}r = Z⁻¹∑_q Df∘chartL` and `∂_ηr = Z⁻¹∑_q Df∘inr`;
* `l2RepN_HC1on_JH`: **`HC1on`** (termwise joint differentiation, continuity, measurability, bound);
* `l2RepN_HNmixOn_JH`: **`HNmixOn w' … LηN`** when `C_NC₁/c' ≤ C_s`;
* `l2RepN_RegDer_JH`: **`RegDer … LηN`**;
* `l2RepN_regMatchesL2H`: **`P3RegMatchesL2`** for `l2RepN` with the nuisance atoms `nuisAtomsH`;
* `l2RepN_lk_d_JH`: `P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` for `l2RepN` given only `P3AllMatchesL2`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `D_pf(ξ)`, the derivative of `p ↦ f_p(ξ)`. -/
noncomputable def Df (M : P3FoldModelAB q r d) (p : P3Vec q × P3Vec r) (ξ : Fin d → ℝ) :
    (P3Vec q × P3Vec r) →L[ℝ] ℝ :=
  fderiv ℝ (fun p' => M.fθ p' ξ) p

/-- `D²_pf(ξ)`. -/
noncomputable def D2f (M : P3FoldModelAB q r d) (p : P3Vec q × P3Vec r) (ξ : Fin d → ℝ) :
    (P3Vec q × P3Vec r) →L[ℝ] (P3Vec q × P3Vec r) →L[ℝ] ℝ :=
  fderiv ℝ (fun p' => M.Df p' ξ) p

/-- The open region `(U × H') ∩ Θ'`. -/
def ORegion (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H' : Set (P3Vec r)) : Set (P3Vec q × P3Vec r) :=
  (U ×ˢ H') ∩ M.Θ'

section Deriv

variable (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ)
include hJ

lemma isOpen_ORegion : IsOpen (M.ORegion U H') := (hJ.U_open.prod hJ.isOpen).inter M.isOpen

lemma hasFDerivAt_Df {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    HasFDerivAt (fun p' => M.fθ p' ξ) (M.Df p ξ) p :=
  (((hJ.C2 ξ).contDiffAt ((hJ.U_open.prod hJ.isOpen).mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt

lemma hasFDerivAt_D2f {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    HasFDerivAt (fun p' => M.Df p' ξ) (M.D2f p ξ) p := by
  have h := (hJ.C2 ξ).contDiffAt ((hJ.U_open.prod hJ.isOpen).mem_nhds hp)
  exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

lemma continuousOn_Df (ξ : Fin d → ℝ) : ContinuousOn (fun p => M.Df p ξ) (U ×ˢ H') :=
  (hJ.C2 ξ).continuousOn_fderiv_of_isOpen (hJ.U_open.prod hJ.isOpen) (by norm_num)

/-- `∂_{ϑ_a}f = d_af` on `U × H'`. -/
lemma Df_single {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) :
    M.Df (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) = M.dθ (θ, e) a ξ := by
  set v : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have h1 : HasDerivAt (fun τ : ℝ => (θ, e) + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (θ, e)
  exact ((hasFDerivAt_Df hJ hp ξ).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique
    (hJ.hasDeriv_a θ hp.1 e hp.2 a ξ)

/-- `∂_ηf = dηfJ` on `U × H'`. -/
lemma Df_inr {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    (M.Df (θ, e) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)) = dηfJ (θ, e) ξ :=
  ((hasFDerivAt_Df hJ hp ξ).comp e (hasFDerivAt_prodMk_right θ e)).unique (hJ.hasDeriv_fJ θ hp.1 e hp.2 ξ)

/-- `∂_η∂_{ϑ_a}f = dηdJ` on `U × H'` (the order `D²f((0,w),(e_a,0))`). -/
lemma D2f_mixed {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) (w : P3Vec r) :
    M.D2f (θ, e) ξ (0, w) ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) = dηdJ (θ, e) a ξ w := by
  set v : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have hφ : HasFDerivAt (fun p' => M.Df p' ξ v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (M.D2f (θ, e) ξ)) (θ, e) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (θ, e) (hasFDerivAt_D2f hJ hp ξ)
  have h2 := hφ.comp e (hasFDerivAt_prodMk_right θ e)
  have hev : (fun e' => M.Df (θ, e') ξ v) =ᶠ[𝓝 e] fun e' => M.dθ (θ, e') a ξ := by
    filter_upwards [hJ.isOpen.mem_nhds hp.2] with e' he'
    exact Df_single hJ (θ := θ) (e := e') ⟨hp.1, he'⟩ a ξ
  have h3 := (hJ.hasDeriv_dJ θ hp.1 e hp.2 a ξ).congr_of_eventuallyEq hev
  have := congrArg (fun T => T w) (h2.unique h3)
  simpa using this

/-- Symmetry of `D²f` (`C²` on the open `U × H'`). -/
lemma D2f_symm {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) (v w : P3Vec q × P3Vec r) :
    M.D2f p ξ v w = M.D2f p ξ w v :=
  second_derivative_symmetric_of_eventually (f := fun p' => M.fθ p' ξ) (f' := fun p' => M.Df p' ξ)
    (Filter.mem_of_superset ((hJ.U_open.prod hJ.isOpen).mem_nhds hp) fun _ hy => hasFDerivAt_Df hJ hy ξ)
    (hasFDerivAt_D2f hJ hp ξ) v w

/-- `∂_{ϑ_a}∂_ηf = dηdJ` on `U × H'`. -/
lemma D2f_single_inr {θ : P3Vec q} {e : P3Vec r} (hp : (θ, e) ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) :
    (M.D2f (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))).comp
      (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)) = dηdJ (θ, e) a ξ := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, D2f_symm hJ hp]
  exact D2f_mixed hJ hp a ξ w

lemma fJ_nonneg {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) : 0 ≤ M.fθ p ξ :=
  (hJ.pos p.1 hp.1 p.2 hp.2 ξ).le

lemma euclidW_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ξ : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))])
    (by linarith)

lemma γ'_nonneg : 0 ≤ γ' := by linarith [hJ.γ'_gt, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- `‖dηfJ‖ ≤ C_N f` on `U × H'`. -/
lemma norm_dηfJ_le {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    ‖dηfJ p ξ‖ ≤ CN * M.fθ p ξ := by
  obtain ⟨θ, e⟩ := p
  refine (hJ.bd_fJ θ hp.1 e hp.2 ξ).trans ?_
  have := mul_le_mul_of_nonneg_left (euclidW_le_one hJ (γ'_nonneg hJ) ξ) hJ.CN_nonneg
  exact mul_le_mul_of_nonneg_right (by simpa using this) (fJ_nonneg hJ hp ξ)

/-- `‖dηdJ_a‖ ≤ C_N f` on `U × H'`. -/
lemma norm_dηdJ_le {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H') (a : Fin q) (ξ : Fin d → ℝ) :
    ‖dηdJ p a ξ‖ ≤ CN * M.fθ p ξ := by
  obtain ⟨θ, e⟩ := p
  refine (hJ.bd_dJ θ hp.1 e hp.2 a ξ).trans ?_
  have h1 := (mul_le_mul (euclidW_le_one hJ (γ'_nonneg hJ) ξ) (euclidW_le_one hJ (M.hAB.γ_nonneg a) ξ)
    (by positivity) zero_le_one).trans (le_of_eq (one_mul 1))
  have := mul_le_mul_of_nonneg_left h1 hJ.CN_nonneg
  exact mul_le_mul_of_nonneg_right (by simpa using this) (fJ_nonneg hJ hp ξ)

/-- `‖Df‖ ≤ (qA + C_N) f` on `(U × H') ∩ Θ'`. -/
lemma norm_Df_le {p : P3Vec q × P3Vec r} (hp : p ∈ M.ORegion U H') (ξ : Fin d → ℝ) :
    ‖M.Df p ξ‖ ≤ (q * M.A + CN) * M.fθ p ξ := by
  obtain ⟨θ, e⟩ := p
  have hf := fJ_nonneg hJ hp.1 ξ
  refine (norm_clm_euclid_prod_le _).trans ?_
  rw [Df_inr hJ hp.1]
  have h1 : ∀ a, ‖M.Df (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))‖ ≤ M.A * M.fθ (θ, e) ξ :=
    fun a => by
      rw [Df_single hJ hp.1, Real.norm_eq_abs]
      refine (M.hAB.d1 _ hp.2 a ξ).trans ?_
      have := mul_le_mul_of_nonneg_left (euclidW_le_one hJ (M.hAB.γ_nonneg a) ξ) M.hAB.A_nonneg
      exact mul_le_mul_of_nonneg_right (by simpa using this) hf
  have h2 := norm_dηfJ_le hJ hp.1 ξ
  calc ∑ a, ‖M.Df (θ, e) ξ ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))‖ + ‖dηfJ (θ, e) ξ‖
      ≤ ∑ _a : Fin q, M.A * M.fθ (θ, e) ξ + CN * M.fθ (θ, e) ξ :=
        add_le_add (Finset.sum_le_sum fun a _ => h1 a) h2
    _ = (q * M.A + CN) * M.fθ (θ, e) ξ := by simp; ring

/-- `ξ ↦ D_pf(ξ) v` is measurable on `(U × H') ∩ Θ'`. -/
lemma measurable_Df_apply {p : P3Vec q × P3Vec r} (hp : p ∈ M.ORegion U H') (v : P3Vec q × P3Vec r) :
    Measurable fun ξ => M.Df p ξ v :=
  measurable_apply_of_hasFDerivAt (fun ξ => hasFDerivAt_Df hJ hp.1 ξ)
    (Filter.mem_of_superset ((isOpen_ORegion hJ).mem_nhds hp) fun p' hp' => M.fθ_meas p' hp'.2) v

end Deriv

/-! ### The chart `(u,η) ↦ (ϑ₀ + Δₙu, η)` -/

/-- The chart `(u,η) ↦ (ϑ₀ + Δₙu, η)`. -/
noncomputable def chart (M : P3FoldModelAB q r d) (n : ℕ) (w : (Fin q → ℝ) × P3Vec r) : P3Vec q × P3Vec r :=
  (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) w.1), w.2)

/-- Its derivative. -/
noncomputable def chartL (M : P3FoldModelAB q r d) (n : ℕ) : ((Fin q → ℝ) × P3Vec r) →L[ℝ] P3Vec q × P3Vec r :=
  (((EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp (diagCLM (M.Δ n))).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

lemma hasFDerivAt_chart (n : ℕ) (w : (Fin q → ℝ) × P3Vec r) : HasFDerivAt (M.chart n) (M.chartL n) w := by
  have h1 := ((EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp w.1
    (hasFDerivAt_p3Loc M.θc (M.Δ n) w.1)
  exact (h1.comp w hasFDerivAt_fst).prodMk hasFDerivAt_snd

lemma continuous_chart (n : ℕ) : Continuous (M.chart n) :=
  continuous_iff_continuousAt.2 fun w => (hasFDerivAt_chart n w).continuousAt

lemma chartL_single (n : ℕ) (b : Fin q) :
    M.chartL n (Pi.single b 1, 0) = M.Δ n b • ((EuclideanSpace.single b 1 : P3Vec q), (0 : P3Vec r)) := by
  ext c
  · by_cases hc : c = b
    · subst hc; simp [chartL, diagCLM]
    · simp [chartL, diagCLM, hc, PiLp.single_apply]
  · simp [chartL]

lemma chart_mem {n : ℕ} {u : Fin q → ℝ} {η : P3Vec r} (h : M.NRegionH U H' n u η) :
    M.chart n (u, η) ∈ M.ORegion U H' :=
  ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩

lemma l2RepN_r_chart (Cs : ℝ) {n : ℕ} {u : Fin q → ℝ} {η : P3Vec r} (h : M.NRegionH U H' n u η) (x : E × Fin 2) :
    (M.l2RepN Cs).r n u η x =
      foldSumV (M.h n) (M.fθ (M.chart n (u, η))) (WithLp.ofLp x.1) * (M.Zc n (WithLp.ofLp x.1))⁻¹ - 1 := by
  rw [l2RepN_r, ptS_eta h.2 h.1.2.2, div_eq_mul_inv]; rfl

/-! ### The derivative fields -/

/-- `∂_{(u,η)}r_{u,η}(x) = Z⁻¹ ∑_q D_{chart}f(ω_q) ∘ chartL`. -/
noncomputable def DjN (M : P3FoldModelAB q r d) (n : ℕ) (w : (Fin q → ℝ) × P3Vec r) (x : E × Fin 2) :
    ((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ :=
  (M.Zc n (WithLp.ofLp x.1))⁻¹ •
    foldSumV (M.h n) (fun ξ => (M.Df (M.chart n w) ξ).comp (M.chartL n)) (WithLp.ofLp x.1)

/-- `∂_ηr_{u,η}(x) = Z⁻¹ ∑_q D_{chart}f(ω_q) ∘ inr`. -/
noncomputable def LηN (M : P3FoldModelAB q r d) (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    P3Vec r →L[ℝ] ℝ :=
  (M.Zc n (WithLp.ofLp x.1))⁻¹ • foldSumV (M.h n)
    (fun ξ => (M.Df (M.chart n (u, η)) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))) (WithLp.ofLp x.1)

lemma measurable_Zc (n : ℕ) : Measurable fun x : E × Fin 2 => M.Zc n (WithLp.ofLp x.1) :=
  (measurable_foldSum (M.fθ_meas _ M.mem0) _).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)

lemma Zc_pos (n : ℕ) (ω : Fin d → ℝ) : 0 < M.Zc n ω := by
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hbase := M.sup_bounds M.mem0
  exact (fold_ratio_bounds hcS hbase.1 hbase.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).1

lemma foldSum_const_mul (h c : ℝ) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    foldSum h (fun ξ => c * g ξ) ω = c * foldSum h g ω := by
  unfold foldSum; exact tsum_mul_left

section Fields

variable (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ)
include hJ

/-- **Joint `C¹` of `r` on `𝒰ₙ × H₀`** for `l2RepN`, paper's form of (H), on the region of (N). -/
theorem l2RepN_HC1on_JH (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H' n u η) :
    (M.l2RepN Cs).HC1on 𝒰 H₀ := by
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hC0 := M.C_nonneg
  have hK0 : 0 ≤ (q : ℝ) * M.A + CN :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg q) M.hAB.A_nonneg) hJ.CN_nonneg
  have hbase := M.sup_bounds M.mem0
  filter_upwards [h𝒰] with n hn
  set S := M.chart n ⁻¹' M.ORegion U H'
  have hSo : IsOpen S := (isOpen_ORegion hJ).preimage (continuous_chart n)
  have hsub : 𝒰 n ×ˢ H₀ ⊆ S := fun w hw => chart_mem (hn w.1 hw.1 w.2 hw.2)
  set K := ((q : ℝ) * M.A + CN) * ‖M.chartL n‖
  have hK : 0 ≤ K := mul_nonneg hK0 (norm_nonneg _)
  have hG'k : ∀ t ∈ S, ∀ ξ, ‖(M.Df (M.chart n t) ξ).comp (M.chartL n)‖ ≤ K * M.fθ (M.chart n t) ξ :=
    fun t ht ξ => (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := mul_le_mul_of_nonneg_right (norm_Df_le hJ ht ξ) (norm_nonneg (M.chartL n))
      calc _ ≤ _ := this
        _ = K * M.fθ (M.chart n t) ξ := by ring)
  have hfb : ∀ t ∈ S, ∀ ξ, M.fθ (M.chart n t) ξ ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := fun t ht ξ =>
    (M.sup_bounds ht.2).2 ξ
  have hGb : ∀ t ∈ S, ∀ ξ, ‖M.fθ (M.chart n t) ξ‖ ≤ (K + 1) * M.C * (1 + ‖ξ‖) ^ (-M.s) := fun t ht ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fJ_nonneg hJ ht.1 ξ)]
    have := hfb t ht ξ
    have : 0 ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by positivity
    nlinarith
  have hG'b : ∀ t ∈ S, ∀ ξ, ‖(M.Df (M.chart n t) ξ).comp (M.chartL n)‖ ≤ (K + 1) * M.C * (1 + ‖ξ‖) ^ (-M.s) :=
    fun t ht ξ => by
      refine (hG'k t ht ξ).trans ?_
      have h1 := hfb t ht ξ
      have h2 := fJ_nonneg hJ ht.1 ξ
      have : 0 ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hK]
  refine ⟨M.DjN n, K * (foldOneConst M.C M.s d / M.cS), fun x w hw => ?_, fun x => ?_, fun w hw => ?_,
    fun x w hw => ?_⟩
  · set ω := WithLp.ofLp x.1
    have hd := hasFDerivAt_foldSumV_param hSo (G := fun t => M.fθ (M.chart n t))
      (G' := fun t ξ => (M.Df (M.chart n t) ξ).comp (M.chartL n)) M.hAB.s_gt (M.hh n)
      (fun t ht ξ => (hasFDerivAt_Df hJ ht.1 ξ).comp t (hasFDerivAt_chart n t)) hGb hG'b (hsub hw) ω
    have core := (hd.mul_const (M.Zc n ω)⁻¹).sub_const 1
    have eD : M.DjN n w x = (M.Zc n ω)⁻¹ •
        foldSumV (M.h n) (fun ξ => (M.Df (M.chart n w) ξ).comp (M.chartL n)) ω := rfl
    rw [eD]
    refine core.hasFDerivWithinAt.congr (fun v hv => ?_) ?_
    · exact l2RepN_r_chart Cs (hn v.1 hv.1 v.2 hv.2) x
    · exact l2RepN_r_chart Cs (hn w.1 hw.1 w.2 hw.2) x
  · have eD : (fun w => M.DjN n w x) = fun w => (M.Zc n (WithLp.ofLp x.1))⁻¹ •
        foldSumV (M.h n) (fun ξ => (M.Df (M.chart n w) ξ).comp (M.chartL n)) (WithLp.ofLp x.1) := rfl
    rw [eD]
    have hc := continuousOn_foldSumV_param (S := S) (h := M.h n) M.hAB.s_gt (M.hh n)
      (G := fun t ξ => (M.Df (M.chart n t) ξ).comp (M.chartL n)) (fun ξ => ?_) hG'b (WithLp.ofLp x.1)
    · exact (ContinuousOn.const_smul hc ((M.Zc n (WithLp.ofLp x.1))⁻¹)).mono hsub
    have h1 : ContinuousOn (fun t => M.Df (M.chart n t) ξ) S :=
      (continuousOn_Df hJ ξ).comp (continuous_chart n).continuousOn (fun t ht => ht.1)
    exact ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × P3Vec r) (P3Vec q × P3Vec r) ℝ).flip
      (M.chartL n)).continuous.comp_continuousOn h1
  · have hp := hsub hw
    refine aestronglyMeasurable_clm_of_apply fun v => ?_
    have e : (fun x : E × Fin 2 => M.DjN n w x v) = fun x => (M.Zc n (WithLp.ofLp x.1))⁻¹ *
        foldSum (M.h n) (fun ξ => M.Df (M.chart n w) ξ (M.chartL n v)) (WithLp.ofLp x.1) := by
      funext x
      rw [DjN, smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (hG'b w hp), smul_eq_mul]
      rfl
    rw [e]
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (measurable_Df_apply hJ hp _) _).comp
      ((WithLp.measurable_ofLp _ _).comp measurable_fst))).aestronglyMeasurable
  · have hp := hsub hw
    set ω := WithLp.ofLp x.1
    have hZ := Zc_pos (M := M) n ω
    have hpe := M.sup_bounds hp.2
    have hv := norm_foldSumV_le (M.hh n) M.hAB.s_gt (hG'k w hp) (fun ξ => by
      have := mul_le_mul_of_nonneg_left (hfb w hp ξ) hK
      calc _ ≤ _ := this
        _ = K * M.C * (1 + ‖ξ‖) ^ (-M.s) := by ring) ω
    rw [foldSum_const_mul] at hv
    have hr := (fold_ratio_bounds hcS hpe.1 hpe.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).2.2
    rw [DjN, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hZ]
    calc (M.Zc n ω)⁻¹ * ‖foldSumV (M.h n) (fun ξ => (M.Df (M.chart n w) ξ).comp (M.chartL n)) ω‖
        ≤ (M.Zc n ω)⁻¹ * (K * foldSum (M.h n) (M.fθ (M.chart n w)) ω) :=
          mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hZ.le)
      _ = K * (foldSum (M.h n) (M.fθ (M.chart n w)) ω / M.Zc n ω) := by rw [div_eq_mul_inv]; ring
      _ ≤ K * (foldOneConst M.C M.s d / M.cS) := mul_le_mul_of_nonneg_left hr hK

/-- `‖Df ∘ inr‖ = ‖∂_ηf‖ ≤ C_N C(1+|ξ|)^{-s}` on `(U × H') ∩ Θ'`. -/
lemma norm_Df_inr_le {p : P3Vec q × P3Vec r} (hp : p ∈ M.ORegion U H') (ξ : Fin d → ℝ) :
    ‖(M.Df p ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))‖ ≤ CN * M.C * (1 + ‖ξ‖) ^ (-M.s) := by
  obtain ⟨θ, e⟩ := p
  rw [Df_inr hJ hp.1, mul_assoc]
  exact (norm_dηfJ_le hJ hp.1 ξ).trans (mul_le_mul_of_nonneg_left ((M.sup_bounds hp.2).2 ξ) hJ.CN_nonneg)

/-- **Measurable derivative fields** (`RegDer`) for `l2RepN` with `Lη = LηN`, paper's form of (H). -/
theorem l2RepN_RegDer_JH (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H' n u η) :
    (M.l2RepN Cs).RegDer 𝒰 H₀ M.LηN := by
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  filter_upwards [h𝒰] with n hn u hu η hη
  have hp := chart_mem (hn u hu η hη)
  refine ⟨aestronglyMeasurable_clm_of_apply fun v => ?_, aestronglyMeasurable_clm_of_apply fun v => ?_⟩
  · have e : (fun x => (M.l2RepN Cs).Dr n u η x v) = fun x : E × Fin 2 => ∑ a,
        M.Δ n a * foldSum (M.h n) (M.dθ (M.ptS n (WithLp.toLp 2 u) η) a) (WithLp.ofLp x.1) /
          M.Zc n (WithLp.ofLp x.1) * v a := by
      funext x; show M.DrC n u η x v = _; simp [DrC]
    rw [e]
    exact (Finset.measurable_fun_sum _ fun a _ => (((measurable_const.mul
      ((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ η) a) _).comp hof)).div (measurable_Zc n)).mul_const
      _)).aestronglyMeasurable
  · have e : (fun x => M.LηN n u η x v) = fun x : E × Fin 2 => (M.Zc n (WithLp.ofLp x.1))⁻¹ *
        foldSum (M.h n) (fun ξ => M.Df (M.chart n (u, η)) ξ (0, v)) (WithLp.ofLp x.1) := by
      funext x
      rw [LηN, smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (norm_Df_inr_le hJ hp), smul_eq_mul]
      rfl
    rw [e]
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (measurable_Df_apply hJ hp _) _).comp
      hof)).aestronglyMeasurable

/-- **Mixed (N) on `𝒰ₙ × H₀`** for `l2RepN C_s` with `Lη = LηN`, paper's form of (H), when `C_NC₁/c' ≤ C_s`:
`∂_η r = Z⁻¹∑_q ∂_ηf`, and its `u`-derivative is `Z⁻¹∑_q Δₙₐ ∂_{ϑ_a}∂_ηf = Z⁻¹∑_q Δₙₐ dηdJ` (symmetry of `D²f`),
bounded by `Δₙₐ C_NC₁/c' m_{γ_a}m_{γ'} ≤ Mₐ w'(ρ)` (`fold_value_div_le`). -/
theorem l2RepN_HNmixOn_JH {Cs : ℝ} (hCs : M.KN CN ≤ Cs) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H' n u η) :
    (M.l2RepN Cs).HNmixOn (wN γ') 𝒰 H₀ M.LηN := by
  set R := M.l2RepN Cs
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hK := M.foldOneConst_pos
  have hC0 := M.C_nonneg
  have hCN := hJ.CN_nonneg
  have hγ0 := γ'_nonneg hJ
  have hKN : 0 ≤ M.KN CN := mul_nonneg hCN (div_nonneg hK.le hcS.le)
  have hbase := M.sup_bounds M.mem0
  set Pinr : ((P3Vec q × P3Vec r) →L[ℝ] ℝ) →L[ℝ] (P3Vec r →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (P3Vec r) (P3Vec q × P3Vec r) ℝ).flip
      (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))
  have hP : ∀ T, Pinr T = T.comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)) := fun T => rfl
  filter_upwards [h𝒰] with n hn u hu η hη x
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hZ : 0 < Z := Zc_pos n ω
  have hpη := chart_mem (hn u hu η hη)
  constructor
  · set S := {e | M.chart n (u, e) ∈ M.ORegion U H'}
    have hSo : IsOpen S := (isOpen_ORegion hJ).preimage
      ((continuous_chart n).comp (continuous_const.prodMk continuous_id))
    have hd := hasFDerivAt_foldSumV_param hSo (G := fun e => M.fθ (M.chart n (u, e)))
      (G' := fun e ξ => (M.Df (M.chart n (u, e)) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r)))
      (B := M.C * (1 + CN)) M.hAB.s_gt (M.hh n)
      (fun e he ξ => (hasFDerivAt_Df hJ he.1 ξ).comp e
        (hasFDerivAt_prodMk_right (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u)) e))
      (fun e he ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fJ_nonneg hJ he.1 ξ)]
        refine ((M.sup_bounds he.2).2 ξ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        nlinarith [mul_nonneg hC0 hCN])
      (fun e he ξ => (norm_Df_inr_le hJ he ξ).trans (mul_le_mul_of_nonneg_right (by nlinarith)
        (by positivity))) hpη ω
    have core := (hd.mul_const Z⁻¹).sub_const 1
    have eL : M.LηN n u η x = Z⁻¹ • foldSumV (M.h n)
        (fun ξ => (M.Df (M.chart n (u, η)) ξ).comp (ContinuousLinearMap.inr ℝ (P3Vec q) (P3Vec r))) ω := rfl
    rw [eL]
    exact core.hasFDerivWithinAt.congr (fun e he => l2RepN_r_chart Cs (hn u hu e he) x)
      (l2RepN_r_chart Cs (hn u hu η hη) x)
  · set S := {v | M.chart n (v, η) ∈ M.ORegion U H'}
    have hSo : IsOpen S := (isOpen_ORegion hJ).preimage
      ((continuous_chart n).comp (continuous_id.prodMk continuous_const))
    set G : (Fin q → ℝ) → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ := fun v ξ => Pinr (M.Df (M.chart n (v, η)) ξ)
    set G' : (Fin q → ℝ) → (Fin d → ℝ) → (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ := fun v ξ =>
      Pinr.comp ((M.D2f (M.chart n (v, η)) ξ).comp
        ((M.chartL n).comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))))
    have hG : ∀ v ∈ S, ∀ ξ, HasFDerivAt (fun v => G v ξ) (G' v ξ) v := fun v hv ξ =>
      Pinr.hasFDerivAt.comp v ((hasFDerivAt_D2f hJ hv.1 ξ).comp v
        (HasFDerivAt.comp (g := M.chart n) (f := fun e : Fin q → ℝ => (e, η)) v (hasFDerivAt_chart n (v, η))
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) v η)))
    have hG'1 : ∀ v ∈ S, ∀ ξ b, G' v ξ (Pi.single b 1) = M.Δ n b • dηdJ (M.chart n (v, η)) b ξ := by
      intro v hv ξ b
      show Pinr (M.D2f (M.chart n (v, η)) ξ (M.chartL n (Pi.single b 1, 0))) = _
      rw [chartL_single, map_smul, map_smul, hP]
      exact congrArg _ (D2f_single_inr hJ hv.1 b ξ)
    set B := CN * M.C * (1 + ∑ b, M.Δ n b)
    have hSum : 0 ≤ ∑ b, M.Δ n b := Finset.sum_nonneg fun b _ => (M.Δ_pos n b).le
    have hGb : ∀ v ∈ S, ∀ ξ, ‖G v ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) := fun v hv ξ => by
      show ‖Pinr (M.Df (M.chart n (v, η)) ξ)‖ ≤ _
      rw [hP]
      refine (norm_Df_inr_le hJ hv ξ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := mul_nonneg hCN hC0
      nlinarith
    have hG'b : ∀ v ∈ S, ∀ ξ, ‖G' v ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) := fun v hv ξ => by
      refine (norm_clm_pi_le _).trans ?_
      have hf := (M.sup_bounds hv.2).2 ξ
      have hw : 0 ≤ (1 + ‖ξ‖) ^ (-M.s) := by positivity
      have h1 : ∀ b, ‖G' v ξ (Pi.single b 1)‖ ≤ M.Δ n b * (CN * M.C * (1 + ‖ξ‖) ^ (-M.s)) := fun b => by
        rw [hG'1 v hv ξ b, norm_smul, Real.norm_of_nonneg (M.Δ_pos n b).le]
        refine mul_le_mul_of_nonneg_left ((norm_dηdJ_le hJ hv.1 b ξ).trans ?_) (M.Δ_pos n b).le
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf hCN
      refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
      rw [← Finset.sum_mul]
      have := mul_nonneg (mul_nonneg hCN hC0) hw
      calc (∑ b, M.Δ n b) * (CN * M.C * (1 + ‖ξ‖) ^ (-M.s))
          ≤ (1 + ∑ b, M.Δ n b) * (CN * M.C * (1 + ‖ξ‖) ^ (-M.s)) := by nlinarith
        _ = B * (1 + ‖ξ‖) ^ (-M.s) := by ring
    have hu' : u ∈ S := hpη
    have hd := hasFDerivAt_foldSumV_param hSo M.hAB.s_gt (M.hh n) hG hGb hG'b hu' ω
    refine ⟨Z⁻¹ • foldSumV (M.h n) (G' u) ω, ?_, fun a => ?_⟩
    · have eL : (fun v => M.LηN n v η x) = fun v => Z⁻¹ • foldSumV (M.h n) (G v) ω := rfl
      rw [eL]; exact (hd.const_smul Z⁻¹).hasFDerivWithinAt
    · set p := M.chart n (u, η)
      have hpe := M.sup_bounds hpη.2
      have hΔ := (M.Δ_pos n a).le
      have hm0 := mEnv_nonneg (M.h n) (M.γ a) ω
      have hm1 := mEnv_nonneg (M.h n) γ' ω
      have hρ : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
      have hda : ∀ ξ, ‖M.Δ n a • dηdJ p a ξ‖ ≤ (M.Δ n a * CN * M.C) * (1 + ‖ξ‖) ^ (-M.s) := fun ξ => by
        rw [norm_smul, Real.norm_of_nonneg hΔ, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_dηdJ_le hJ hpη.1 a ξ).trans ?_) hΔ
        exact mul_le_mul_of_nonneg_left (hpe.2 ξ) hCN
      have e1 : (Z⁻¹ • foldSumV (M.h n) (G' u) ω) (Pi.single a 1) =
          Z⁻¹ • foldSumV (M.h n) (fun ξ => M.Δ n a • dηdJ p a ξ) ω := by
        rw [smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (hG'b u hu') ω]
        congr 2; funext ξ; exact hG'1 u hu' ξ a
      rw [e1, hρ]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (le_trans hKN hCs)
        (mul_nonneg hΔ hm0)) hm1) fun w => ?_
      rw [smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt hda ω, smul_eq_mul, Real.norm_eq_abs]
      have e2 : foldSumV (M.h n) (fun ξ => (M.Δ n a • dηdJ p a ξ) w) ω =
          M.Δ n a * foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω := by
        rw [← foldSum_const_mul]; rfl
      rw [e2]
      have hv := fold_value_div_le (g := fun ξ => dηdJ p a ξ w) (A := CN * ‖w‖) (γ := γ' + M.γ a) hcS
        hpe.1 hpe.2 hbase.1 hbase.2 M.hAB.s_gt (add_nonneg hγ0 (M.hAB.γ_nonneg a)) (M.hh n) (M.hh1 n)
        (mul_nonneg hCN (norm_nonneg w)) (fun ξ => by
          rw [← Real.norm_eq_abs]; refine ((dηdJ p a ξ).le_opNorm w).trans ?_
          have := hJ.bd_dJ _ hpη.1.1 _ hpη.1.2 a ξ
          have hw1 := euclidW_le_wEnv hγ0 ξ
          have hw2 := euclidW_le_wEnv (M.hAB.γ_nonneg a) ξ
          have h3 := fJ_nonneg hJ hpη.1 ξ
          rw [wEnv_add]
          calc ‖dηdJ p a ξ‖ * ‖w‖ ≤ CN * ((1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
                (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ p ξ * ‖w‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg w)
            _ ≤ CN * (wEnv γ' ξ * wEnv (M.γ a) ξ) * M.fθ p ξ * ‖w‖ := by
                gcongr
                exact wEnv_nonneg _ _
            _ = CN * ‖w‖ * (wEnv γ' ξ * wEnv (M.γ a) ξ) * M.fθ p ξ := by ring) ω
      rw [mEnv_add] at hv
      show |Z⁻¹ * (M.Δ n a * foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω)| ≤
        Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) * mEnv (M.h n) γ' ω * ‖w‖
      have e3 : Z⁻¹ * (M.Δ n a * foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω) =
          M.Δ n a * (foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω / Z) := by rw [div_eq_inv_mul]; ring
      rw [e3, abs_mul, abs_of_nonneg hΔ]
      have hmm := mul_nonneg (mul_nonneg hm1 hm0) (norm_nonneg w)
      calc M.Δ n a * |foldSum (M.h n) (fun ξ => dηdJ p a ξ w) ω / Z|
          ≤ M.Δ n a * (CN * ‖w‖ * (foldOneConst M.C M.s d / M.cS) *
              (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω)) := mul_le_mul_of_nonneg_left hv hΔ
        _ = M.Δ n a * (M.KN CN * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω * ‖w‖)) := by unfold KN; ring
        _ ≤ M.Δ n a * (Cs * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCs hmm) hΔ
        _ = _ := by ring

/-- **`P3RegMatchesL2` for `l2RepN` with the nuisance atoms `nuisAtomsH`, from the paper's form of (H)**: for
`C_s ≥ max(C_b, 1)` and `C_s ≥ C_NC₁/c'`, (F5), `HW`, `RegEnv`, `BddOn`, (N) first order (`l2RepN_HN1on_JH`), (E)
(`l2RepN_HE_JH`), joint `C¹` (`l2RepN_HC1on_JH`), mixed (N) and `RegDer` with `Lη = LηN`. -/
theorem l2RepN_regMatchesL2H (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (A : P3Atoms q r M.N) :
    P3RegMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H' (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))) (M.l2RepN Cs) where
  reg := fun calU H₀ h5 _ hN => by
    obtain ⟨C₀, hC₀⟩ := h5
    obtain ⟨n₀, hn₀⟩ := hC₀.exists
    have h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}, ∀ η ∈ H₀,
        M.NRegionH U H' n u η := hN.mono fun n hn u hu η hη => (hn _ hu η hη).1
    exact ⟨wN γ', C₀, d, M.LηN, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩, l2RepN_hW hJ.γ'_gt Cs,
      l2RepN_regEnv Cs γ', l2RepN_bddOn Cs _ H₀, l2RepN_HN1on_JH hJ Cs h𝒰, l2RepN_HE_JH hB hCs h𝒰,
      l2RepN_HC1on_JH hJ Cs h𝒰, l2RepN_HNmixOn_JH hJ hCsN h𝒰, l2RepN_RegDer_JH hJ Cs h𝒰⟩

/-- **(d3), (d1) Step 1 and Step 2 of (d) for `l2RepN`, paper's form of (H)**: `P3RepMatchesL2`
(`l2RepN_repMatchesL2H`) and `P3RegMatchesL2` (`l2RepN_regMatchesL2H`) discharged; only `P3AllMatchesL2` (spectral
atoms and the Gaussian KL identity) remains as input. -/
theorem l2RepN_lk_d_JH (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N) (nobs : ℕ → ℝ)
    (hA : P3AllMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H' (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs)) :
    let P := M.toFoldCov.toCovData.toModel
      (M.nuisAtomsH U H' (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  p3Lk_d_of_l2 (l2RepN_repMatchesL2H hL A U H' nobs) hA (l2RepN_regMatchesL2H hJ hB hCs hCsN A)

end Fields

end P3FoldModelAB

end MLEJets.Bridge
