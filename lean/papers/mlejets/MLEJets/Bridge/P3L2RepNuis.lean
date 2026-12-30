import MLEJets.Bridge.P3L2RepSymb
import GaussianLean.Elementary.TailOneAddNorm

/-!
# Hypotheses of `thm:lk-main`(c) for the concrete `L²(C_h)` representation (FinRep fix, steps 3c–4)

For the model of Assumptions A–B (`P3FoldModelAB`), with the nuisance assumption (`ass:H`(i), `P3AssN`):

* `l2RepN Cs`: the representation `l2RepEnv DrC D2rC Δ γ C_s` with radius `ρ = dist(ω, Λ_h^*)` (equal to `|ω|_∞`
  on `C_h`, hence `ν`-a.e.), so that `w'(ρ) = m_{γ'}` with `w'(t) = (1+|t|)^{-γ'}`; its matrices are those of
  `l2RepEnv` (the radius enters only (F5) and (N));
* `l2RepN_hW`: **`HW`** for `w'`, `2γ' > d`: `τ(A) = 2∫_{|ω|_∞>A}(1+|ω|_∞)^{-2γ'}` (`tendsto_integral_tail_one_add_norm`);
* `l2RepN_hSpec`: **`HSpec η`** (any `η`): `1 + r_{0,η} = f_{ϑ₀,η,h}/f_{0,h} ∈ [c'/C₁, C₁/c']` (`fold_ratio_bounds`,
  `eigen_of_range`);
* `l2RepN_hN1seg`: **`HN1seg w' η`** for `η ∈ H'` from `P3AssN` (termwise differentiation of the folding in `η`,
  `hasFDerivAt_foldSum_param`; `fold_value_div_le`, `mEnv_add`);
* `repMatConcl_of_paper`: **step 4**, `RepMatConcl` for the concrete matrices on `H'` from Assumptions A–B (with the
  `C²` clause), the grid design, (A3') and Assumption (H)(i); no `FinRep`, no `P3FoldSample`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The radius `ρₙ(ω,ε) = dist(ω, Λ_{hₙ}^*)` (`= |ω|_∞` on `C_h`). -/
noncomputable def l2RhoD (h : ℕ → ℝ) : ℕ → E × Fin 2 → ℝ :=
  fun n x => Metric.infDist (WithLp.ofLp x.1) (dualLattice (h n))

/-- The nuisance weight `w'(t) = (1+|t|)^{-γ'}`. -/
noncomputable def wN (γ' : ℝ) (t : ℝ) : ℝ := (1 + |t|) ^ (-γ')

lemma measurable_l2RhoD (h : ℕ → ℝ) (n : ℕ) : Measurable (l2RhoD (d := d) h n) :=
  (Metric.continuous_infDist_pt _).measurable.comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)

/-- `w'(dist(ω,Λ_h^*)) = m_{γ'}(ω)`. -/
lemma wN_l2RhoD (γ' : ℝ) (h : ℕ → ℝ) (n : ℕ) (x : E × Fin 2) :
    wN γ' (l2RhoD h n x) = mEnv (h n) γ' (WithLp.ofLp x.1) := by
  unfold wN l2RhoD mEnv; rw [abs_of_nonneg Metric.infDist_nonneg]

/-- On `C_h`, `dist(ω,Λ_h^*) = |ω|_∞`. -/
lemma infDist_eq_norm_of_mem_Ch {h : ℝ} (hh : 0 < h) {ω : E} (hω : ω ∈ Ch h) :
    Metric.infDist (WithLp.ofLp ω) (dualLattice h) = ‖WithLp.ofLp ω‖ := by
  have hn : ‖WithLp.ofLp ω‖ ≤ π / h :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by rw [Real.norm_eq_abs]; exact hω i
  have := infDist_dualLattice_eq hh (WithLp.ofLp ω) 0 (by simpa using hn)
  simpa using this

lemma wN_nonneg (γ' t : ℝ) : 0 ≤ wN γ' t := rpow_nonneg (by positivity) _

lemma wN_le_one {γ' : ℝ} (hγ : 0 ≤ γ') (t : ℝ) : wN γ' t ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith)

/-- **Assumption (H)(i) (`ass:H`, nuisance) at `ϑ₀`, for the model of Assumptions A–B**: the nuisance ranges over an
open convex `H' ∋ η₀` with `{ϑ₀} × H' ⊆ Θ'`, `γ' > d/2`, and `η ↦ f_{ϑ₀,η}(ω)`, `η ↦ ∂_af_{ϑ₀,η}(ω)` are differentiable
on `H'` with `|∂_ηf| ≤ C w_{γ'} f`, `|∂_η∂_af| ≤ C w_{γ'}w_{γ_a} f` (Euclidean weights `w_γ = (1+|ω|₂)^{-γ}`). These are
the bounds of (H)(i), `|∂_η log f| ≤ Cw_{γ'}`, `|∂_η∂_a log f| ≤ Cw_{γ'}w_a`, multiplied out by `f` (equivalent under
Assumption B, `|∂_a log f| ≤ Aw_a`), at `ϑ = ϑ₀`. -/
structure P3AssN (M : P3FoldModelAB q r d) (H' : Set (P3Vec r)) (γ' CN : ℝ)
    (dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) :
    Prop where
  isOpen : IsOpen H'
  convex : Convex ℝ H'
  η0_mem : M.η0 ∈ H'
  slice : ∀ e ∈ H', (M.ϑ0, e) ∈ M.Θ'
  γ'_gt : (d : ℝ) < 2 * γ'
  CN_nonneg : 0 ≤ CN
  hasDeriv_f : ∀ e ∈ H', ∀ ω, HasFDerivAt (fun e' => M.fθ (M.ϑ0, e') ω) (dηf e ω) e
  hasDeriv_d : ∀ e ∈ H', ∀ a ω, HasFDerivAt (fun e' => M.dθ (M.ϑ0, e') a ω) (dηd e a ω) e
  bd_f : ∀ e ∈ H', ∀ ω, ‖dηf e ω‖ ≤
    CN * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * M.fθ (M.ϑ0, e) ω
  bd_d : ∀ e ∈ H', ∀ a ω, ‖dηd e a ω‖ ≤
    CN * ((1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ (M.ϑ0, e) ω

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- **The concrete `L²(C_h)` representation with radius `dist(ω,Λ_h^*)`** (matrices as for `l2RepEnv`). -/
noncomputable def l2RepN (Cs : ℝ) : L2Rep q (P3Vec r) M.N (E × Fin 2) :=
  M.l2RepStd M.DrC M.D2rC (fun n a x => Cs * (M.Δ n a * M.l2Env M.γ n a x)) (l2RhoD M.h)

variable {M}

/-- `ρ = |ω|_∞` `νₙ`-a.e. -/
lemma l2RepN_rho_ae (Cs : ℝ) (n : ℕ) :
    ∀ᵐ x ∂(M.l2RepN Cs).ν n, (M.l2RepN Cs).ρ n x = ‖WithLp.ofLp x.1‖ := by
  show ∀ᵐ x ∂csMeas (volume.restrict (Ch (M.h n) : Set E)), l2RhoD M.h n x = ‖WithLp.ofLp x.1‖
  have hS : MeasurableSet {x : E × Fin 2 | l2RhoD M.h n x = ‖WithLp.ofLp x.1‖} :=
    measurableSet_eq_fun (measurable_l2RhoD M.h n)
      ((WithLp.measurable_ofLp _ _).comp measurable_fst).norm
  have hone : ∀ i : Fin 2, ∀ᵐ x ∂(volume.restrict (Ch (M.h n) : Set E)).map (fun ω : E => (ω, i)),
      l2RhoD M.h n x = ‖WithLp.ofLp x.1‖ := fun i => by
    rw [ae_map_iff (emb i).measurable.aemeasurable hS]
    exact ae_restrict_of_forall_mem (measurableSet_Ch _) fun ω hω =>
      infDist_eq_norm_of_mem_Ch (M.hh n) hω
  unfold csMeas
  exact ae_add_measure_iff.2 ⟨hone 0, hone 1⟩

/-- `LocalM` transfers from `l2RepEnv` (the radius enters only `sup_{ρ≤A} Mₐ → 0`, which holds for any radius
since `Mₐ ≤ |C_s|Δ_aa → 0`). -/
lemma l2RepN_localM {Cs : ℝ} (h : (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).LocalM)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) : (M.l2RepN Cs).LocalM := by
  refine ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, fun a A ε hε => ?_⟩, h.2.2⟩
  have hC : 0 < |Cs| + 1 := by positivity
  filter_upwards [hΔ a (ε / (|Cs| + 1)) (div_pos hε hC)] with n hn x _
  show Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) ≤ ε
  have h1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp x.1)
  have h0 := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp x.1)
  have hΔ0 := (M.Δ_pos n a).le
  have e1 : M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1) ≤ ε / (|Cs| + 1) :=
    (mul_le_of_le_one_right hΔ0 h1).trans hn
  have e2 : 0 ≤ M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1) := mul_nonneg hΔ0 h0
  calc Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1))
      ≤ |Cs| * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) e2
    _ ≤ (|Cs| + 1) * (ε / (|Cs| + 1)) :=
        mul_le_mul (by linarith) e1 e2 hC.le
    _ = ε := by field_simp

lemma l2RepN_reg (Cs : ℝ) : (M.l2RepN Cs).Reg := M.l2RepEnvC_reg Cs

lemma l2RepN_regC (Cs : ℝ) (η : P3Vec r) : (M.l2RepN Cs).RegC η :=
  ⟨measurable_l2RhoD M.h, (M.l2RepEnvC_regC Cs η).2⟩

/-- **(F5)** for `l2RepN` (`νₙ{ρ ≤ A} = νₙ{|ω|_∞ ≤ A}`, `ρ = |ω|_∞` a.e.). -/
theorem l2RepN_hF5 {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) (Cs : ℝ) :
    ∃ C₀, (M.l2RepN Cs).HF5 C₀ d := by
  set R := M.l2RepN Cs
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2RepStd_chrW_bounded hDd hDd0 hgrid hAω hfω hfω'
  refine ⟨_, R.hF5_of_chrW (Cv := 2 * 2 ^ d) hC₀ d (measurable_l2RhoD M.h) (Eventually.of_forall fun n x => hchr _ _ _ _ n x)
    (Eventually.of_forall fun n A hA => ?_)⟩
  have hset : {x | R.ρ n x ≤ A} =ᵐ[R.ν n] {x | (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).ρ n x ≤ A} :=
    (l2RepN_rho_ae Cs n).mono fun x hx => by
      show R.ρ n x ≤ A ↔ ‖WithLp.ofLp x.1‖ ≤ A; rw [hx]
  rw [measure_congr hset]
  exact M.l2RepEnvC_vol Cs n (zero_le_one.trans hA)

/-- **`HW` for `w' = (1+t)^{-γ'}`, `2γ' > d`**: `∫_{ρ>A} w'(ρ)² dνₙ ≤ τ(A) = 2∫_{|ω|_∞>A}(1+|ω|_∞)^{-2γ'} → 0`. -/
theorem l2RepN_hW {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') (Cs : ℝ) : (M.l2RepN Cs).HW (wN γ') := by
  set R := M.l2RepN Cs
  have hd0 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hpos : 0 < γ' := by linarith
  have hr : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < 2 * γ' := by simpa [Module.finrank_fin_fun] using hγ'
  have hwc : Continuous (wN γ') := (continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by positivity : (0 : ℝ) < 1 + |t|).ne'
  set G : ℝ → (Fin d → ℝ) → ℝ := fun A => Set.indicator {ω : Fin d → ℝ | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ')))
    with hG
  refine ⟨fun t => ⟨wN_nonneg γ' t, wN_le_one hpos.le t⟩, (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop), fun A => 2 * ∫ ω, G A ω, ?_,
      Eventually.of_forall fun n A _ => ?_⟩
  · simpa using (tendsto_integral_tail_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) hr).const_mul 2
  have hh := M.hh n
  set Λ := dualLattice (d := d) (M.h n)
  have hdc : Continuous fun ω : Fin d → ℝ => Metric.infDist ω Λ := Metric.continuous_infDist_pt _
  set g : (Fin d → ℝ) → ℝ := Set.indicator {ω | A < Metric.infDist ω Λ} (fun ω => wN γ' (Metric.infDist ω Λ) ^ 2)
    with hg
  have hgm : Measurable g := ((hwc.measurable.comp hdc.measurable).pow_const 2).indicator
    (measurableSet_lt measurable_const hdc.measurable)
  have hw01 : ∀ t, 0 ≤ wN γ' t ^ 2 ∧ wN γ' t ^ 2 ≤ 1 := fun t =>
    ⟨sq_nonneg _, by have := wN_nonneg γ' t; have := wN_le_one hpos.le t; nlinarith⟩
  have hgB : ∀ ω, |g ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ {ω | A < Metric.infDist ω Λ}
    · rw [hg, Set.indicator_of_mem hω, abs_of_nonneg (hw01 _).1]; exact (hw01 _).2
    · rw [hg, Set.indicator_of_notMem hω]; simp
  have hfin : IsFiniteMeasure (volume.restrict (Ch (M.h n) : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top _).lt_top⟩
  have hS : MeasurableSet {x | A < R.ρ n x} := measurableSet_lt measurable_const (measurable_l2RhoD M.h n)
  have hiw : Integrable (fun ω : E => wN γ' (Metric.infDist (WithLp.ofLp ω) Λ) ^ 2)
      (volume.restrict (Ch (M.h n) : Set E)) :=
    Integrable.of_bound (((hwc.measurable.comp hdc.measurable).pow_const 2).comp
      (WithLp.measurable_ofLp _ _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hw01 _).1]; exact (hw01 _).2)
  refine ⟨(integrable_csMeas (f := fun x : E × Fin 2 => wN γ' (R.ρ n x) ^ 2) hiw hiw).restrict, ?_⟩
  rw [← integral_indicator hS]
  have e : Set.indicator {x | A < R.ρ n x} (fun x => wN γ' (R.ρ n x) ^ 2) = fun x => g (WithLp.ofLp x.1) := rfl
  rw [e]
  show ∫ x, g (WithLp.ofLp (x : E × Fin 2).1) ∂csMeas (volume.restrict (Ch (M.h n) : Set E)) ≤ _
  rw [integral_csMeas_fst hh hgm hgB]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hGi : Integrable (G A) := (integrable_one_add_norm hr).indicator
    (measurableSet_lt measurable_const measurable_norm)
  calc ∫ ω in gridCube (d := d) (M.h n) 0, g ω = ∫ ω in gridCube (d := d) (M.h n) 0, G A ω :=
        setIntegral_congr_fun measurableSet_Icc fun ω hω => by
          have hn : ‖ω‖ ≤ π / M.h n := by
            have := (mem_gridCube (by rw [sub_zero, one_mul]; positivity)).1 hω
            simpa using this
          have hinf : Metric.infDist ω Λ = ‖ω‖ := by
            have := infDist_dualLattice_eq hh ω 0 (by simpa using hn)
            simpa using this
          have hpow : wN γ' ‖ω‖ ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
            unfold wN
            rw [abs_of_nonneg (norm_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          simp only [hg, hG, Set.indicator, Set.mem_ofPred_eq, hinf, hpow]
    _ ≤ ∫ ω, G A ω := setIntegral_le_integral hGi (ae_of_all _ fun ω => by
          simp only [hG, Set.indicator]; split_ifs <;> positivity)

/-- the symbol `r_{u,η}` of `l2RepN`, read off -/
lemma l2RepN_r (Cs : ℝ) (n : ℕ) (v : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (M.l2RepN Cs).r n v η x =
      foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 v) η)) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) - 1 := by
  show M.toFoldCov.F n _ _ x.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 - 1 = _
  rw [M.F_zero_eq]; rfl

/-- `C₁ = foldOneConst C s d ≥ C > 0`. -/
lemma foldOneConst_pos : 0 < foldOneConst M.C M.s d := by
  have hlo := M.hAB.lo _ M.mem0 0
  have hhi := M.hAB.hi _ M.mem0 0
  have hc := M.hAB.c_pos
  simp only [WithLp.toLp_zero, norm_zero, add_zero, one_rpow, mul_one] at hlo hhi
  have hC : 0 < M.C := by linarith
  unfold foldOneConst
  have : 0 ≤ M.C * π ^ (-M.s) * (1 + π) ^ M.s * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-M.s) :=
    mul_nonneg (by have := pi_pos; positivity) (tsum_nonneg fun q => by positivity)
  linarith

variable (M) in
/-- The lower constant `c' = c(max 1 √d)^{-s}` of the sup-norm bounds. -/
noncomputable def cS : ℝ := M.c * (max 1 √d) ^ (-M.s)

/-- **`HSpec η`** for every `η`: `1 + r_{0,η} = f_{ϑ₀,ηs,h}/f_{0,h} ∈ [c'/C₁, C₁/c']` (`fold_ratio_bounds`), hence the
spectrum of `I + E_{0,η}` lies in `[c'/C₁, C₁/c']` (`eigen_of_range`). -/
theorem l2RepN_hSpec (Cs : ℝ) (η : P3Vec r) : (M.l2RepN Cs).HSpec η := by
  set R := M.l2RepN Cs
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  have hK := M.foldOneConst_pos
  have hc := hD.c_pos
  refine ⟨M.cS / foldOneConst M.C M.s d, foldOneConst M.C M.s d / M.cS, div_pos hc hK,
    Eventually.of_forall fun n i => ?_⟩
  have hr : ∀ x, M.cS / foldOneConst M.C M.s d ≤ 1 + R.r n 0 η x ∧
      1 + R.r n 0 η x ≤ foldOneConst M.C M.s d / M.cS := fun x => by
    obtain ⟨-, hl, hu⟩ := fold_ratio_bounds hD.c_pos (hD.lo n 0 trivial η trivial) (hD.hi n 0 trivial η trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) (WithLp.ofLp x.1)
    rw [l2RepN_r, add_sub_cancel]
    exact ⟨hl, hu⟩
  have hb : BddSymb (R.ν n) (R.r n 0 η) (foldOneConst M.C M.s d / M.cS + 1) :=
    ⟨(M.l2RepN_regC Cs η).2.1 n, ae_of_all _ fun x => by
      have h1 := hr x
      have : 0 < M.cS / foldOneConst M.C M.s d := div_pos hc hK
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]⟩
  exact R.eigen_of_range hb (ae_of_all _ hr) i

lemma ptS_slice {e : P3Vec r} (he : (M.ϑ0, e) ∈ M.Θ') (n : ℕ) :
    M.ptS n (WithLp.toLp 2 (0 : Fin q → ℝ)) e = (M.ϑ0, e) := by
  have hηs : M.ηs e = e := by unfold P3FoldModelAB.ηs; rw [ite_eq_left he]
  rw [WithLp.toLp_zero]; unfold ptS; rw [hηs, M.pt_zero, ite_eq_left he]

variable (M) in
/-- The constant of (N): `C_N·C₁/c'`. -/
noncomputable def KN (CN : ℝ) : ℝ := CN * (foldOneConst M.C M.s d / M.cS)

/-- **`HN1seg w' η`** for `η ∈ H'` from Assumption (H)(i) (`P3AssN`), when `C_s ≥ C_N·C₁/c'`: on `[η₀,η] ⊆ H'`,
`r_{0,e} = f_{ϑ₀,e,h}/f_{0,h} - 1` and `∂ₐr_{0,e} = Δ_aa(∂_af_{ϑ₀,e})_h/f_{0,h}`; termwise differentiation in `e`
(`hasFDerivAt_foldSum_param`) and `fold_value_div_le` give `‖∂_e r‖ ≤ C_NC₁/c'·m_{γ'}`,
`‖∂_e∂ₐr‖ ≤ Δ_aa C_NC₁/c'·m_{γ'+γ_a} = Δ_aa C_NC₁/c'·m_{γ_a}m_{γ'}`, and `m_{γ'} = w'(ρ)`. -/
theorem l2RepN_hN1seg {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hN : P3AssN M H' γ' CN dηf dηd) {Cs : ℝ}
    (hCs : M.KN CN ≤ Cs) {η : P3Vec r} (hη : η ∈ H') : (M.l2RepN Cs).HN1seg (wN γ') η := by
  set R := M.l2RepN Cs
  have hD := p3DensU_of_assAB M.hAB (fun _ _ e => (M.ϑ0, e)) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) H' (fun _ _ _ e he => hN.slice e he)
  have hK := M.foldOneConst_pos
  have hc := hD.c_pos
  have hd0 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hγ0 : 0 ≤ γ' := by linarith [hN.γ'_gt]
  have hs0 : 0 ≤ M.s := by linarith [M.hAB.s_gt]
  have hC0 : 0 ≤ M.C := by
    have h0 := M.hAB.hi _ M.mem0 0; have h1 := M.hAB.lo _ M.mem0 0; have := M.hAB.c_pos
    simp only [WithLp.toLp_zero, norm_zero, add_zero, one_rpow, mul_one] at h0 h1
    linarith
  have hseg : segment ℝ M.η0 η ⊆ H' := hN.convex.segment_subset hN.η0_mem hη
  have hf0 : ∀ e ∈ H', ∀ ω, 0 ≤ M.fθ (M.ϑ0, e) ω := fun e he ω =>
    le_trans (by have := hD.c_pos; positivity) (hD.lo 0 0 trivial e he ω)
  have heu : ∀ (γ : ℝ) (ω : Fin d → ℝ), 0 ≤ γ →
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ) ≤ 1 := fun γ ω hγ =>
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))])
      (by linarith)
  have hwS : ∀ ω : Fin d → ℝ, 0 ≤ (1 + ‖ω‖) ^ (-M.s) := fun ω => by positivity
  have hKN : 0 ≤ M.KN CN := mul_nonneg hN.CN_nonneg (div_nonneg hK.le hc.le)
  refine ⟨M.KN CN, Eventually.of_forall fun n x => ?_⟩
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hZ : 0 < Z := (fold_ratio_bounds hD.c_pos (hD.base_lo n) (hD.base_hi n) (hD.base_lo n) (hD.base_hi n)
    hD.s_gt (M.hh n) (M.hh1 n) ω).1
  have hpt : ∀ e ∈ H', M.ptS n (WithLp.toLp 2 (0 : Fin q → ℝ)) e = (M.ϑ0, e) := fun e he =>
    M.ptS_slice (hN.slice e he) n
  have hρ : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
  -- the derivative in `e` of the folded density
  have keyf : ∀ e ∈ H', ∃ L : P3Vec r →L[ℝ] ℝ,
      HasFDerivAt (fun v => foldSum (M.h n) (M.fθ (M.ϑ0, v)) ω) L e ∧
        ∀ w, L w = foldSum (M.h n) (fun ξ => dηf e ξ w) ω := fun e he =>
    hasFDerivAt_foldSum_param (G := fun t => M.fθ (M.ϑ0, t)) (G' := dηf) (B := M.C * (1 + CN)) hN.isOpen
      hD.s_gt (M.hh n) (fun t ht ξ => hN.hasDeriv_f t ht ξ)
      (fun t ht ξ => by
        rw [abs_of_nonneg (hf0 t ht ξ)]
        refine (hD.hi 0 0 trivial t ht ξ).trans (mul_le_mul_of_nonneg_right ?_ (hwS ξ))
        nlinarith [hN.CN_nonneg])
      (fun t ht ξ => by
        refine (hN.bd_f t ht ξ).trans ?_
        have h1 := heu γ' ξ hγ0
        have h2 := hD.hi 0 0 trivial t ht ξ
        have h3 := hf0 t ht ξ
        calc CN * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * M.fθ (M.ϑ0, t) ξ
            ≤ CN * 1 * (M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hN.CN_nonneg) h2 h3 (by linarith [hN.CN_nonneg])
          _ ≤ M.C * (1 + CN) * (1 + ‖ξ‖) ^ (-M.s) := by nlinarith [hwS ξ, mul_nonneg hC0 (hwS ξ)])
      he ω
  have keyd : ∀ a, ∀ e ∈ H', ∃ L : P3Vec r →L[ℝ] ℝ,
      HasFDerivAt (fun v => foldSum (M.h n) (M.dθ (M.ϑ0, v) a) ω) L e ∧
        ∀ w, L w = foldSum (M.h n) (fun ξ => dηd e a ξ w) ω := fun a e he =>
    hasFDerivAt_foldSum_param (G := fun t => M.dθ (M.ϑ0, t) a) (G' := fun t ξ => dηd t a ξ)
      (B := M.C * (M.A + CN)) hN.isOpen hD.s_gt (M.hh n) (fun t ht ξ => hN.hasDeriv_d t ht a ξ)
      (fun t ht ξ => by
        refine (hD.d1 0 0 trivial t ht a ξ).trans ?_
        have h1 := wEnv_le_one (M.hAB.γ_nonneg a) ξ
        have h0 := wEnv_nonneg (M.γ a) ξ
        have h2 := hD.hi 0 0 trivial t ht ξ
        have h3 := hf0 t ht ξ
        calc M.A * wEnv (M.γ a) ξ * M.fθ (M.ϑ0, t) ξ ≤ M.A * 1 * (M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 M.hAB.A_nonneg) h2 h3 (by linarith [M.hAB.A_nonneg])
          _ ≤ M.C * (M.A + CN) * (1 + ‖ξ‖) ^ (-M.s) := by
              nlinarith [hwS ξ, mul_nonneg hC0 (hwS ξ), hN.CN_nonneg, mul_nonneg (mul_nonneg hC0 (hwS ξ)) hN.CN_nonneg])
      (fun t ht ξ => by
        refine (hN.bd_d t ht a ξ).trans ?_
        have h1 := mul_le_one₀ (heu γ' ξ hγ0) (by positivity) (heu (M.γ a) ξ (M.hAB.γ_nonneg a))
        have h2 := hD.hi 0 0 trivial t ht ξ
        have h3 := hf0 t ht ξ
        calc CN * ((1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
              (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ (M.ϑ0, t) ξ
            ≤ CN * 1 * (M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hN.CN_nonneg) h2 h3 (by linarith [hN.CN_nonneg])
          _ ≤ M.C * (M.A + CN) * (1 + ‖ξ‖) ^ (-M.s) := by
              nlinarith [hwS ξ, mul_nonneg hC0 (hwS ξ), M.hAB.A_nonneg,
                mul_nonneg (mul_nonneg hC0 (hwS ξ)) M.hAB.A_nonneg])
      he ω
  choose! Lf hLf using keyf
  choose! Ld hLd using keyd
  refine ⟨⟨fun e => Z⁻¹ • Lf e, fun e he => ⟨?_, ?_⟩⟩, fun a => ⟨fun e => Z⁻¹ • (M.Δ n a • Ld a e),
    fun e he => ⟨?_, ?_⟩⟩⟩
  · have he' := hseg he
    have core := ((hLf e he').1.mul_const Z⁻¹).sub_const 1
    refine (core.congr_of_eventuallyEq (Filter.mem_of_superset (hN.isOpen.mem_nhds he') fun v hv => ?_)).hasFDerivWithinAt
    show R.r n 0 v x = _
    rw [l2RepN_r, hpt v hv, div_eq_mul_inv]
  · have he' := hseg he
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKN (wN_nonneg _ _)) fun w => ?_
    change ‖Z⁻¹ • (Lf e w)‖ ≤ _
    rw [(hLf e he').2 w, smul_eq_mul, Real.norm_eq_abs, ← div_eq_inv_mul, hρ]
    have hv := fold_value_div_le (g := fun ξ => dηf e ξ w) (A := CN * ‖w‖) hD.c_pos (hD.lo n 0 trivial e he')
      (hD.hi n 0 trivial e he') (hD.base_lo n) (hD.base_hi n) hD.s_gt hγ0 (M.hh n) (M.hh1 n)
      (mul_nonneg hN.CN_nonneg (norm_nonneg w)) (fun ξ => by
        rw [← Real.norm_eq_abs]; refine ((dηf e ξ).le_opNorm w).trans ?_
        have := hN.bd_f e he' ξ
        have hw := euclidW_le_wEnv hγ0 ξ
        have h3 := hf0 e he' ξ
        calc ‖dηf e ξ‖ * ‖w‖ ≤ CN * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
              M.fθ (M.ϑ0, e) ξ * ‖w‖ := mul_le_mul_of_nonneg_right this (norm_nonneg w)
          _ ≤ CN * wEnv γ' ξ * M.fθ (M.ϑ0, e) ξ * ‖w‖ := by gcongr; exact hN.CN_nonneg
          _ = CN * ‖w‖ * wEnv γ' ξ * M.fθ (M.ϑ0, e) ξ := by ring) ω
    refine hv.trans (le_of_eq ?_)
    unfold KN cS; ring
  · have he' := hseg he
    have core := ((hLd a e he').1.const_mul (M.Δ n a)).mul_const Z⁻¹
    refine (core.congr_of_eventuallyEq (Filter.mem_of_superset (hN.isOpen.mem_nhds he') fun v hv => ?_)).hasFDerivWithinAt
    show M.DrC n 0 v x (Pi.single a 1) = _
    rw [DrC_single, hpt v hv, div_eq_mul_inv]
  · have he' := hseg he
    have hΔ := (M.Δ_pos n a).le
    have hm0 := mEnv_nonneg (M.h n) (M.γ a) ω
    have hm1 := mEnv_nonneg (M.h n) γ' ω
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (le_trans hKN hCs)
      (mul_nonneg hΔ hm0)) (wN_nonneg _ _)) fun w => ?_
    change ‖Z⁻¹ • (M.Δ n a • Ld a e w)‖ ≤ _
    rw [(hLd a e he').2 w, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, hρ]
    have hv := fold_value_div_le (g := fun ξ => dηd e a ξ w) (A := CN * ‖w‖) (γ := γ' + M.γ a) hD.c_pos
      (hD.lo n 0 trivial e he') (hD.hi n 0 trivial e he') (hD.base_lo n) (hD.base_hi n) hD.s_gt
      (add_nonneg hγ0 (M.hAB.γ_nonneg a)) (M.hh n) (M.hh1 n)
      (mul_nonneg hN.CN_nonneg (norm_nonneg w)) (fun ξ => by
        rw [← Real.norm_eq_abs]; refine ((dηd e a ξ).le_opNorm w).trans ?_
        have := hN.bd_d e he' a ξ
        have hw1 := euclidW_le_wEnv hγ0 ξ
        have hw2 := euclidW_le_wEnv (M.hAB.γ_nonneg a) ξ
        have h3 := hf0 e he' ξ
        rw [wEnv_add]
        calc ‖dηd e a ξ‖ * ‖w‖ ≤ CN * ((1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
              (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ (M.ϑ0, e) ξ * ‖w‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg w)
          _ ≤ CN * (wEnv γ' ξ * wEnv (M.γ a) ξ) * M.fθ (M.ϑ0, e) ξ * ‖w‖ := by
              gcongr
              · exact hN.CN_nonneg
              · exact wEnv_nonneg _ _
          _ = CN * ‖w‖ * (wEnv γ' ξ * wEnv (M.γ a) ξ) * M.fθ (M.ϑ0, e) ξ := by ring) ω
    rw [mEnv_add] at hv
    show |Z⁻¹ * (M.Δ n a * foldSum (M.h n) (fun ξ => dηd e a ξ w) ω)| ≤
      Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) * mEnv (M.h n) γ' ω * ‖w‖
    have e1 : Z⁻¹ * (M.Δ n a * foldSum (M.h n) (fun ξ => dηd e a ξ w) ω) =
        M.Δ n a * (foldSum (M.h n) (fun ξ => dηd e a ξ w) ω / Z) := by rw [div_eq_inv_mul]; ring
    rw [e1, abs_mul, abs_of_nonneg hΔ]
    have hmm := mul_nonneg (mul_nonneg hm1 hm0) (norm_nonneg w)
    calc M.Δ n a * |foldSum (M.h n) (fun ξ => dηd e a ξ w) ω / Z|
        ≤ M.Δ n a * (CN * ‖w‖ * (foldOneConst M.C M.s d / M.cS) * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω)) :=
          mul_le_mul_of_nonneg_left hv hΔ
      _ = M.Δ n a * (M.KN CN * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω * ‖w‖)) := by unfold KN cS; ring
      _ ≤ M.Δ n a * (Cs * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCs hmm) hΔ
      _ = _ := by ring

/-- **Step 4: `RepMatConcl` for the concrete model from the paper's assumptions.** For the model of Assumptions A–B
with the `C²` clause of B (`AssBC2`), the grid design in a bounded `D` (`hgrid`, `hDd0`), the smoothness (A3') of
`f_{θ₀}` in `ω` (`hfω`, `hfω'`), the grid envelope systems (`hES`) and Assumption (H)(i) on `H'` (`P3AssN`): the
matrix-level conclusions of `thm:lk-main`(a) and (c) (at every `η ∈ H'`) hold for `Eₙ(u) = ΠR_uΠ`, `Dₙₐ`,
`E_{0,η}`, `B_a(η)` of the `L²(C_h)` representation (`L2Rep.repMatConcl` applied to `l2RepN C_s`, `C_s` large; the
matrices do not depend on `C_s` or the radius). No `FinRep`, no `P3FoldSample`. -/
theorem repMatConcl_of_paper (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hN : P3AssN M H' γ' CN dηf dηd) :
    RepMatConcl (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).E (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).D
      (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).Eeta (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).Beta H' := by
  set Cs := max (max M.CbAB 1) (M.KN CN)
  have hCs1 : max M.CbAB 1 ≤ Cs := le_max_left _ _
  have hCs2 : M.KN CN ≤ Cs := le_max_right _ _
  have hL : (M.l2RepN Cs).LocalM :=
    l2RepN_localM (M.l2RepEnvC_localM hB hDd hDd0 hgrid hAω hfω hfω' hCs1 hES) (Δ_small hES)
  have hR := l2RepN_reg (M := M) Cs
  obtain ⟨C₀, h5⟩ := l2RepN_hF5 hDd hDd0 hgrid hAω hfω hfω' Cs
  have hC : ∀ η ∈ H', (M.l2RepN Cs).HypCM (wN γ') C₀ d η := fun η hη =>
    ⟨hL, hR, l2RepN_regC Cs η, h5, l2RepN_hW hN.γ'_gt Cs, l2RepN_hSpec Cs η, l2RepN_hN1seg hN hCs2 hη⟩
  exact L2Rep.repMatConcl (M.l2RepN Cs) hL hR hC

end P3FoldModelAB

end MLEJets.Bridge
