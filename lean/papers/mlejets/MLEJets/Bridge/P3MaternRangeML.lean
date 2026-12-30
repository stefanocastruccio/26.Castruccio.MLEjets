import MLEJets.Bridge.P3MaternRangeSharp
import MLEJets.Bridge.P3MleL2Paper
import GaussianLean.Elementary.WAvgLog
import GaussianLean.Lattice.FoldRatioTwoSided

/-!
# `cor:matern`(b), ML part (`d = 4`, known smoothness): the ML estimator of `(log(C_νφ), α²)` is efficient

Paper: `paper/sections/part1.tex`, `cor:matern`(b): in `d = 4` the range is consistently estimable at rate
`(log(1/h))^{-1/2}` and ML attains the bound. The theorem used is `P3_thm_mle_ML_paper` (no `hac`, no `hcont`).
Its hypotheses on `f` are derived here for the range-as-jet Matérn model `RangeParams 4`:

* `assB2On`: (B2) on all of `Θ'` (the `ω`-gradients of `f` and `∂_ϑf`);
* `fold_ratio_log_bounds` (pointwise, on the cell `C_h`): with `θ = (ϑ₁, t)` and
  `r = f_{θ,h}/f_{θ₀,h}`, `log r - (ϑ₁ - ϑ₁⁰) = ℓ` satisfies `c|t-t₀|/(t₀+|ω|²) ≤ |ℓ| ≤ C|t-t₀|/(t₀+|ω|²)`
  (`tsum_wavg_bounds`: `r` is a weighted average of `((t+ρ_q)/(t₀+ρ_q))^{-p}`, which all lie between `1` and the
  `q = 0` value; the weight of `q = 0` is bounded below by `fold_one`);
* **`hAssD`** (two coordinates): `∫_{C_h}(f_{θ_u,h}/f_{θ₀,h} - 1)² ≥ c|u|²` for all large `n`. With `δ₁ = Δ₁u₁`,
  `δ₂ = Δ₂u₂`, `∫(δ₁ + ℓ)² ≥ δ₁²|C_h|/2 + δ₂²(c²B_h - 2C²A_h²/|C_h|)`, `A_h = ∫(t₀+|ω|²)^{-1} = O(h^{-2})`,
  `B_h = ∫(t₀+|ω|²)^{-2} ≥ 2J_{h,22}/(c_Dp²) → ∞`;
* **`range_mle_d4`**: the ML estimator (maximised over a box around `θ₀`) satisfies the efficient expansion and
  `⇒ N(0, 1)` in the scale `Δ_h = diag(J_h)^{-1/2}`.

All class 1.
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## (B2) on `Θ'` -/

/-- the `ω`-gradient of `f` at `p` -/
noncomputable def fω (p : P3Vec 2 × P3Vec 0) (η : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  exp (p.1.ofLp 0) • maternKernelDω P.pw (√(p.1.ofLp 1)) η

/-- the `ω`-gradients of `∂_ϑf` at `p` -/
noncomputable def gω (p : P3Vec 2 × P3Vec 0) (a : Fin 2) (η : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  if a = 0 then P.fω p η else (-P.pw * exp (p.1.ofLp 0)) • maternKernelDω (P.pw + 1) (√(p.1.ofLp 1)) η

lemma sqrt_ne {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') : √(p.1.ofLp 1) ≠ 0 :=
  (sqrt_pos.2 (P.pos_of_mem hp)).ne'

lemma dθ_eq (p : P3Vec 2 × P3Vec 0) (a : Fin 2) : P.model.dθ p a = dc P.pw p.1.ofLp a := rfl

lemma dθ1_eq' {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') : P.model.dθ p 1 =
    fun η => -P.pw * (exp (p.1.ofLp 0) * maternKernel (P.pw + 1) (√(p.1.ofLp 1)) η) := by
  funext η
  show dc P.pw p.1.ofLp 1 η = _
  simp only [dc, one_ne_zero, ite_false, Gc]
  rw [maternKernelT_eq _ (P.pos_of_mem hp).le]

lemma hfω_on {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (η : Fin d → ℝ) :
    HasFDerivAt (P.model.fθ p) (P.fω p η) η := by
  show HasFDerivAt (P.fθ p) _ η
  rw [P.fθ_eq _ hp]
  exact (hasFDerivAt_maternKernel_ω P.pw (P.sqrt_ne hp) η).const_mul _

lemma hfω'_on {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (η : Fin d → ℝ) :
    ‖P.fω p η‖ ≤ P.Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.model.fθ p η := by
  show _ ≤ _ * _ * P.fθ p η
  have hb := P.sqrt_bounds hp
  have hk := norm_maternKernelDω_le P.pw_pos.le (sqrt_pos.2 P.L2_pos) hb.1 η
  have h1 : ‖P.fω p η‖ ≤ 3 * P.pw * d / P.mL * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.fθ p η := by
    rw [fω, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), P.fθ_eq _ hp]
    calc exp (p.1.ofLp 0) * ‖maternKernelDω P.pw (√(p.1.ofLp 1)) η‖
        ≤ exp (p.1.ofLp 0) * (3 * P.pw * d / min (√P.L2 ^ 2) 1 * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ *
          maternKernel P.pw (√(p.1.ofLp 1)) η) := mul_le_mul_of_nonneg_left hk (exp_pos _).le
      _ = _ := by unfold mL; ring
  refine h1.trans ?_
  have hf := P.fθ_pos hp η
  have := P.pw_pos; have := P.mL_pos; have := P.K_ge
  have hx : 0 < (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ := by positivity
  gcongr
  unfold Aω
  rw [mul_div_assoc, mul_div_assoc, mul_assoc, mul_assoc]
  have h1 : (d : ℝ) / P.mL ≤ d / P.mL * (P.pw * P.K + 1) :=
    le_mul_of_one_le_right (by positivity) (by nlinarith [mul_pos P.pw_pos (by linarith : (0:ℝ) < P.K)])
  have h2 : 3 * P.pw ≤ 3 * (P.pw + 1) := by linarith
  nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]

lemma dθ0_eq' (p : P3Vec 2 × P3Vec 0) : P.model.dθ p 0 = P.model.fθ p := by
  funext η; show dc P.pw p.1.ofLp 0 η = Gc P.pw p.1.ofLp η; simp [dc]

lemma hgω_on {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (a : Fin 2) (η : Fin d → ℝ) :
    HasFDerivAt (P.model.dθ p a) (P.gω p a η) η := by
  fin_cases a
  · simp only [Fin.zero_eta, P.dθ0_eq', gω, ite_true]; exact P.hfω_on hp η
  · simp only [Fin.mk_one, P.dθ1_eq' hp, gω, one_ne_zero, ite_false]
    have h := ((hasFDerivAt_maternKernel_ω (P.pw + 1) (P.sqrt_ne hp) η).const_mul
      (exp (p.1.ofLp 0))).const_mul (-P.pw)
    refine h.congr_fderiv ?_
    rw [smul_smul]

lemma hgω'_on {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (a : Fin 2) (η : Fin d → ℝ) :
    ‖P.gω p a η‖ ≤ P.Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.model.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.model.fθ p η := by
  fin_cases a
  · simp only [Fin.zero_eta, gω, ite_true]
    show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
    rw [neg_zero, rpow_zero, mul_one]; exact P.hfω'_on hp η
  · simp only [Fin.mk_one, gω, one_ne_zero, ite_false]
    show _ ≤ _ * (1 + _) ^ (-(2:ℝ)) * _ * P.fθ p η
    set x := ‖(WithLp.toLp 2 η : E)‖
    have hx : 0 < 1 + x := by positivity
    have := P.pw_pos; have := P.mL_pos; have := P.K_ge
    have ht := P.pos_of_mem hp
    have hb := P.sqrt_bounds hp
    have hk := norm_maternKernelDω_le (P.pw_pos.le.trans (by linarith : P.pw ≤ P.pw + 1))
      (sqrt_pos.2 P.L2_pos) hb.1 η
    have hkt : maternKernel (P.pw + 1) (√(p.1.ofLp 1)) η = Gc (P.pw + 1) p.1.ofLp η / exp (p.1.ofLp 0) := by
      unfold Gc; rw [maternKernelT_eq _ ht.le]; field_simp
    rw [Gc_add_one _ ht] at hkt
    have hi := P.inv_le hp η
    have hi0 : 0 < (p.1.ofLp 1 + MaternKernel.sq η)⁻¹ := inv_pos.2 (baseT_pos ht η)
    have hf : 0 < Gc P.pw p.1.ofLp η := P.fθ_pos hp η
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos P.pw_pos, abs_of_pos (exp_pos _)]
    have hw : 0 < (1 + x) ^ (-(2:ℝ)) := rpow_pos_of_pos hx _
    calc P.pw * exp (p.1.ofLp 0) * ‖maternKernelDω (P.pw + 1) (√(p.1.ofLp 1)) η‖
        ≤ P.pw * exp (p.1.ofLp 0) * (3 * (P.pw + 1) * d / min (√P.L2 ^ 2) 1 * (1 + x)⁻¹ *
          maternKernel (P.pw + 1) (√(p.1.ofLp 1)) η) := by gcongr
      _ = P.pw * (3 * (P.pw + 1) * d / P.mL) * (1 + x)⁻¹ * Gc P.pw p.1.ofLp η *
          (p.1.ofLp 1 + MaternKernel.sq η)⁻¹ := by
          rw [hkt]; unfold mL; field_simp
      _ ≤ P.pw * (3 * (P.pw + 1) * d / P.mL) * (1 + x)⁻¹ * Gc P.pw p.1.ofLp η *
          (P.K * (1 + x) ^ (-(2:ℝ))) := by gcongr
      _ = (3 * (P.pw + 1) * d / P.mL * (P.pw * P.K)) * (1 + x) ^ (-(2:ℝ)) * (1 + x)⁻¹ *
          P.fθ p η := by unfold fθ; ring
      _ ≤ _ := by
          unfold Aω
          have hf' : 0 < P.fθ p η := hf
          gcongr
          linarith

/-- **(B2) on `Θ'`** for the range-as-jet Matérn model. -/
theorem assB2On : P.model.P3AssB2On P.fω P.gω P.Aω where
  Aω_nonneg := P.Aω_nonneg
  hf := fun p hp η => P.hfω_on hp η
  hf' := fun p hp η => P.hfω'_on hp η
  hd := fun p hp a η => P.hgω_on hp a η
  hd' := fun p hp a η => P.hgω'_on hp a η

lemma heven_on (p : P3Vec 2 × P3Vec 0) (hp : p ∈ P.model.Θ') (η : Fin d → ℝ) :
    P.model.fθ p (-η) = P.model.fθ p η := Gc_neg _ _ _

/-! ## The fold ratio along the range coordinate -/

/-- `m₁ = min(t_l/t₀, 1)` -/
noncomputable def m1 (tl : ℝ) : ℝ := min (tl / P.ϑ0.ofLp 1) 1
/-- `M₁ = max(t_u/t₀, 1)` -/
noncomputable def M1 (tu : ℝ) : ℝ := max (tu / P.ϑ0.ofLp 1) 1
/-- `Y_lo = min(M₁^{-p}, 1)` -/
noncomputable def Ylo (tu : ℝ) : ℝ := min (P.M1 tu ^ (-P.pw)) 1
/-- `Y_hi = max(m₁^{-p}, 1)` -/
noncomputable def Yhi (tl : ℝ) : ℝ := max (P.m1 tl ^ (-P.pw)) 1
/-- the lower bound `c/C₁` on the weight of the central alias -/
noncomputable def wlo : ℝ := P.cs / foldOneConst P.model.C P.model.s d
/-- the upper constant -/
noncomputable def Cl (tl tu : ℝ) : ℝ := P.Yhi tl * P.pw / (P.Ylo tu * P.m1 tl)
/-- the lower constant -/
noncomputable def cl (tl tu : ℝ) : ℝ := P.wlo * P.Ylo tu * P.pw / (P.Yhi tl * P.M1 tu)

lemma modelC_pos : 0 < P.model.C := by
  show 0 < exp P.R1 * (min (√P.L2 ^ 2) 1 / 2) ^ (-P.pw)
  have : 0 < min (√P.L2 ^ 2) 1 := lt_min (by have := sqrt_pos.2 P.L2_pos; positivity) one_pos
  positivity

lemma m1_pos {tl : ℝ} (htl : 0 < tl) : 0 < P.m1 tl := lt_min (div_pos htl P.t0_pos) one_pos
lemma one_le_M1 (tu : ℝ) : 1 ≤ P.M1 tu := le_max_right _ _
lemma Ylo_pos (tu : ℝ) : 0 < P.Ylo tu :=
  lt_min (rpow_pos_of_pos (zero_lt_one.trans_le (P.one_le_M1 tu)) _) one_pos
lemma one_le_Yhi (tl : ℝ) : 1 ≤ P.Yhi tl := le_max_right _ _
lemma wlo_pos : 0 < P.wlo := div_pos P.cs_pos (foldOneConst_pos P.modelC_pos)
lemma Cl_pos {tl tu : ℝ} (htl : 0 < tl) : 0 < P.Cl tl tu := by
  have := P.Ylo_pos tu; have := P.m1_pos htl; have := P.pw_pos; have := P.one_le_Yhi tl
  unfold Cl; positivity
lemma cl_pos {tl tu : ℝ} : 0 < P.cl tl tu := by
  have := P.Ylo_pos tu; have := P.wlo_pos; have := P.pw_pos; have := P.one_le_Yhi tl
  have := P.one_le_M1 tu
  unfold cl; positivity

/-- **Pointwise bounds on the log fold ratio** along the range coordinate, on the cell `C_h`. -/
theorem fold_ratio_log_bounds (n : ℕ) {ω : Fin d → ℝ} (hω : ω ∈ gridCube (d := d) (P.h n) 0)
    {θ : P3Vec 2} (hθ : (θ, (0 : P3Vec 0)) ∈ P.Θ') {tl tu : ℝ} (htl : 0 < tl)
    (ht1 : tl ≤ θ.ofLp 1) (ht2 : θ.ofLp 1 ≤ tu) :
    let r := foldSum (P.h n) (P.fθ (θ, 0)) ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω
    0 < r ∧
      |Real.log r - (θ.ofLp 0 - P.ϑ0.ofLp 0)| ≤
        P.Cl tl tu * |θ.ofLp 1 - P.ϑ0.ofLp 1| * (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ ∧
      P.cl tl tu * |θ.ofLp 1 - P.ϑ0.ofLp 1| * (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ ≤
        |Real.log r - (θ.ofLp 0 - P.ϑ0.ofLp 0)| := by
  intro r
  have hhn := P.hh n
  have hp := pi_pos
  have hω' : ‖ω‖ ≤ π / P.h n := by
    have := (mem_gridCube (d := d) (h := P.h n) (δ := 0) (by positivity)).1 hω
    simpa using this
  set t := θ.ofLp 1
  set t₀ := P.ϑ0.ofLp 1
  have ht0 := P.t0_pos
  have ht : 0 < t := P.pos_of_mem hθ
  set ωq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => ω + (2 * π / P.h n) • intVec q
  have hωq0 : ωq 0 = ω := by simp [ωq]
  set ρ : (Fin d → ℤ) → ℝ := fun q => MaternKernel.sq (ωq q)
  have hρ : ∀ q, ρ 0 ≤ ρ q := fun q => by
    simp only [ρ, hωq0]; exact GaussianLean.CubeEnv.sq_le_sq_alias hhn hω' q
  have hρ0 : ∀ q, 0 ≤ ρ q := fun q => Finset.sum_nonneg fun i _ => sq_nonneg _
  set a : (Fin d → ℤ) → ℝ := fun q => P.fθ (P.ϑ0, 0) (ωq q)
  set y : (Fin d → ℤ) → ℝ := fun q => ((t + ρ q) / (t₀ + ρ q)) ^ (-P.pw)
  have hfθ : ∀ (θ' : P3Vec 2) η, P.fθ (θ', 0) η = exp (θ'.ofLp 0) * (θ'.ofLp 1 + MaternKernel.sq η) ^ (-P.pw) :=
    fun θ' η => rfl
  -- `f_θ(η) = e^{δ₁} f₀(η) y(η)`
  have hay : ∀ q, P.fθ (θ, 0) (ωq q) = exp (θ.ofLp 0 - P.ϑ0.ofLp 0) * (a q * y q) := fun q => by
    simp only [a, y, hfθ]
    rw [Real.div_rpow (by linarith [hρ0 q]) (by linarith [hρ0 q]), Real.exp_sub]
    have h1 : 0 < (t₀ + ρ q) ^ (-P.pw) := rpow_pos_of_pos (by linarith [hρ0 q]) _
    have h2 := exp_pos (P.ϑ0.ofLp 0)
    field_simp
    exact mul_comm _ _
  have ha : ∀ q, 0 < a q := fun q => P.fθ_pos P.mem0 _
  have hsa : Summable a := summable_fold_of_le hhn P.s_gt (fun η => (P.fθ_pos P.mem0 η).le) P.fsup.2 ω
  have hsθ : Summable fun q => P.fθ (θ, 0) (ωq q) :=
    summable_fold_of_le hhn P.s_gt (fun η => (P.fθ_pos hθ η).le) (P.model.sup_bounds hθ).2 ω
  have hsay : Summable fun q => a q * y q := by
    have := hsθ.mul_left (exp (-(θ.ofLp 0 - P.ϑ0.ofLp 0)))
    refine this.congr fun q => ?_
    rw [hay q, ← mul_assoc, ← Real.exp_add]; simp
  have hS : 0 < ∑' q, a q := hsa.tsum_pos (fun q => (ha q).le) 0 (ha 0)
  have hr : r = exp (θ.ofLp 0 - P.ϑ0.ofLp 0) * ((∑' q, a q * y q) / ∑' q, a q) := by
    show (∑' q, P.fθ (θ, 0) (ωq q)) / (∑' q, a q) = _
    simp_rw [hay]; rw [tsum_mul_left, mul_div_assoc]
  -- the ratios `z_q = (t+ρ_q)/(t₀+ρ_q)` lie between `1` and `z_0`
  set z : (Fin d → ℤ) → ℝ := fun q => (t + ρ q) / (t₀ + ρ q)
  have hz : ∀ q, 0 < z q := fun q => div_pos (by linarith [hρ0 q]) (by linarith [hρ0 q])
  have hzq : ∀ q, z q - 1 = (t - t₀) / (t₀ + ρ q) := fun q => by
    simp only [z]; field_simp [(by linarith [hρ0 q] : t₀ + ρ q ≠ 0)]; ring
  have hy0 : y 0 = z 0 ^ (-P.pw) := rfl
  have hpw := P.pw_pos
  have hsame : ∀ q, 0 ≤ (y q - 1) * (y 0 - 1) ∧ |y q - 1| ≤ |y 0 - 1| := by
    intro q
    have hzq' := hzq q
    have hz0' := hzq 0
    have hq0 : 0 < t₀ + ρ q := by linarith [hρ0 q]
    have h00 : 0 < t₀ + ρ 0 := by linarith [hρ0 0]
    rcases le_or_gt t₀ t with hle | hlt
    · -- `1 ≤ z_q ≤ z_0`, so `y_0 ≤ y_q ≤ 1`
      have h1 : 1 ≤ z q := by
        have : 0 ≤ (t - t₀) / (t₀ + ρ q) := div_nonneg (by linarith) hq0.le
        linarith
      have h2 : z q ≤ z 0 := by
        have : (t - t₀) / (t₀ + ρ q) ≤ (t - t₀) / (t₀ + ρ 0) :=
          div_le_div_of_nonneg_left (by linarith) h00 (by linarith [hρ q])
        linarith
      have hy1 : y q ≤ 1 := by
        show z q ^ (-P.pw) ≤ 1; exact rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      have hy2 : y 0 ≤ y q := by
        show z 0 ^ (-P.pw) ≤ z q ^ (-P.pw); exact rpow_le_rpow_of_nonpos (hz q) h2 (by linarith)
      constructor
      · nlinarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · -- `z_0 ≤ z_q ≤ 1`, so `1 ≤ y_q ≤ y_0`
      have h1 : z q ≤ 1 := by
        have : (t - t₀) / (t₀ + ρ q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
        linarith
      have h2 : z 0 ≤ z q := by
        have : (t - t₀) / (t₀ + ρ 0) ≤ (t - t₀) / (t₀ + ρ q) := by
          rw [div_le_div_iff₀ h00 hq0]; nlinarith [hρ q]
        linarith
      have hy1 : 1 ≤ y q := by
        show 1 ≤ z q ^ (-P.pw); exact one_le_rpow_of_pos_of_le_one_of_nonpos (hz q) h1 (by linarith)
      have hy2 : y q ≤ y 0 := by
        show z q ^ (-P.pw) ≤ z 0 ^ (-P.pw); exact rpow_le_rpow_of_nonpos (hz 0) h2 (by linarith)
      constructor
      · nlinarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hR1, hR2, hR3⟩ := tsum_wavg_bounds (fun q => (ha q).le) hsa hsay 0 hS (fun q => (hsame q).1)
    (fun q => (hsame q).2)
  set R := (∑' q, a q * y q) / ∑' q, a q
  -- bounds on `z_0`, `y_0`
  have hm1 := P.m1_pos htl
  have hM1 := P.one_le_M1 tu
  have hz0lo : P.m1 tl ≤ z 0 := by
    rcases le_or_gt t₀ t with hle | hlt
    · have : 0 ≤ (t - t₀) / (t₀ + ρ 0) := div_nonneg (by linarith) (by linarith [hρ0 0])
      have := hzq 0; exact (min_le_right _ _).trans (by linarith)
    · refine (min_le_left _ _).trans ?_
      show tl / t₀ ≤ (t + ρ 0) / (t₀ + ρ 0)
      rw [div_le_div_iff₀ ht0 (by linarith [hρ0 0])]; nlinarith [hρ0 0]
  have hz0hi : z 0 ≤ P.M1 tu := by
    rcases le_or_gt t₀ t with hle | hlt
    · refine le_trans ?_ (le_max_left _ _)
      show (t + ρ 0) / (t₀ + ρ 0) ≤ tu / t₀
      rw [div_le_div_iff₀ (by linarith [hρ0 0]) ht0]; nlinarith [hρ0 0]
    · have : (t - t₀) / (t₀ + ρ 0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hρ0 0])
      have := hzq 0; exact le_trans (by linarith) hM1
  have hy0pos : 0 < y 0 := rpow_pos_of_pos (hz 0) _
  have hy0lo : P.Ylo tu ≤ min (y 0) 1 := by
    refine min_le_min ?_ le_rfl
    show P.M1 tu ^ (-P.pw) ≤ z 0 ^ (-P.pw); exact rpow_le_rpow_of_nonpos (hz 0) hz0hi (by linarith)
  have hy0hi : max (y 0) 1 ≤ P.Yhi tl := by
    refine max_le_max ?_ le_rfl
    show z 0 ^ (-P.pw) ≤ P.m1 tl ^ (-P.pw); exact rpow_le_rpow_of_nonpos hm1 hz0lo (by linarith)
  -- `R` lies between `1` and `y_0`
  have hRlo : min (y 0) 1 ≤ min R 1 := by
    refine le_min ?_ (min_le_right _ _)
    rcases le_or_gt 1 (y 0) with h | h
    · rw [min_eq_right h]
      by_contra hc; push Not at hc
      have hy1 : y 0 - 1 ≤ 0 := by
        by_contra hc'; push Not at hc'; nlinarith
      have hy : y 0 = 1 := by linarith
      rw [hy, sub_self, abs_zero] at hR2
      have := abs_nonneg (R - 1); have : R - 1 = 0 := abs_eq_zero.1 (le_antisymm hR2 this); linarith
    · rw [min_eq_left h.le]
      have := neg_abs_le (R - 1)
      rw [abs_of_neg (by linarith : y 0 - 1 < 0)] at hR2; linarith
  have hRhi : max R 1 ≤ max (y 0) 1 := by
    refine max_le ?_ (le_max_right _ _)
    rcases le_or_gt 1 (y 0) with h | h
    · rw [max_eq_left h]
      have := le_abs_self (R - 1)
      rw [abs_of_nonneg (by linarith : 0 ≤ y 0 - 1)] at hR2; linarith
    · rw [max_eq_right h.le]
      by_contra hc; push Not at hc; nlinarith
  have hRpos : 0 < R := lt_of_lt_of_le (lt_min hy0pos one_pos) (hRlo.trans (min_le_left _ _))
  have hlogr : Real.log r - (θ.ofLp 0 - P.ϑ0.ofLp 0) = Real.log R := by
    rw [hr, Real.log_mul (exp_pos _).ne' hRpos.ne', Real.log_exp]; ring
  -- the central quantities
  have hz01 : |z 0 - 1| = |t - t₀| * (t₀ + MaternKernel.sq ω)⁻¹ := by
    rw [hzq 0, abs_div, abs_of_pos (by linarith [hρ0 0] : 0 < t₀ + ρ 0)]
    simp only [ρ, hωq0, div_eq_mul_inv]
  have hlogy : |Real.log (y 0)| = P.pw * |Real.log (z 0)| := by
    rw [hy0, Real.log_rpow (hz 0), abs_mul, abs_neg, abs_of_pos hpw]
  have l1 := min_mul_abs_log_le hRpos
  have l2 := abs_sub_one_le_max_mul_abs_log hRpos
  have l3 := min_mul_abs_log_le hy0pos
  have l4 := abs_sub_one_le_max_mul_abs_log hy0pos
  have l5 := min_mul_abs_log_le (hz 0)
  have l6 := abs_sub_one_le_max_mul_abs_log (hz 0)
  have hYlo := P.Ylo_pos tu
  have hYhi := P.one_le_Yhi tl
  have hlR := abs_nonneg (Real.log R)
  have hly := abs_nonneg (Real.log (y 0))
  have hlz := abs_nonneg (Real.log (z 0))
  refine ⟨by rw [hr]; positivity, ?_, ?_⟩
  · -- upper bound
    rw [hlogr, mul_assoc, ← hz01]
    have e1 : P.Ylo tu * |Real.log R| ≤ |y 0 - 1| :=
      (mul_le_mul_of_nonneg_right (hy0lo.trans hRlo) hlR).trans (l1.trans hR2)
    have e2 : |y 0 - 1| ≤ P.Yhi tl * (P.pw * |Real.log (z 0)|) := by
      rw [← hlogy]; exact l4.trans (mul_le_mul_of_nonneg_right hy0hi hly)
    have e3 : P.m1 tl * |Real.log (z 0)| ≤ |z 0 - 1| :=
      (mul_le_mul_of_nonneg_right (le_min hz0lo (min_le_right _ _)) hlz).trans l5
    unfold Cl
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : P.Ylo tu * |Real.log R| * P.m1 tl ≤ P.Yhi tl * P.pw * (P.m1 tl * |Real.log (z 0)|) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ P.Yhi tl * P.pw)]
  · -- lower bound
    rw [hlogr, mul_assoc, ← hz01]
    -- the weight of the central alias
    have hw : P.wlo ≤ a 0 / ∑' q, a q := by
      have hfo := fold_one P.cs_pos P.fsup.1 P.fsup.2 P.s_gt hhn (P.hh1 n) ω
      rw [mEnv_eq_wEnv hhn hω'] at hfo
      have hS' : ∑' q, a q = foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω := rfl
      have ha0 : a 0 = P.fθ (P.ϑ0, 0) ω := by simp only [a, hωq0]
      rw [hS', ha0, wlo, div_le_div_iff₀ (foldOneConst_pos P.modelC_pos) (by rw [← hS']; exact hS)]
      have hlo := P.fsup.1 ω
      have hwe : wEnv P.model.s ω = (1 + ‖ω‖) ^ (-P.model.s) := rfl
      rw [hwe] at hfo
      have hwp : 0 < (1 + ‖ω‖) ^ (-P.model.s) := rpow_pos_of_pos (by positivity) _
      have hC1 := foldOneConst_pos (d := d) (s := P.model.s) P.modelC_pos
      calc P.cs * foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω
          ≤ P.cs * (foldOneConst P.model.C P.model.s d * (1 + ‖ω‖) ^ (-P.model.s)) :=
            mul_le_mul_of_nonneg_left hfo.2 P.cs_pos.le
        _ = foldOneConst P.model.C P.model.s d * (P.cs * (1 + ‖ω‖) ^ (-P.model.s)) := by ring
        _ ≤ foldOneConst P.model.C P.model.s d * P.fθ (P.ϑ0, 0) ω := mul_le_mul_of_nonneg_left hlo hC1.le
        _ = _ := by ring
    have e1 : P.wlo * |y 0 - 1| ≤ P.Yhi tl * |Real.log R| :=
      (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
        (hR3.trans (l2.trans (mul_le_mul_of_nonneg_right (hRhi.trans hy0hi) hlR)))
    have e2 : P.Ylo tu * (P.pw * |Real.log (z 0)|) ≤ |y 0 - 1| := by
      rw [← hlogy]; exact (mul_le_mul_of_nonneg_right hy0lo hly).trans l3
    have e3 : |z 0 - 1| ≤ P.M1 tu * |Real.log (z 0)| :=
      l6.trans (mul_le_mul_of_nonneg_right (max_le hz0hi hM1) hlz)
    have hwl := P.wlo_pos
    unfold cl
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have f1 : P.wlo * P.Ylo tu * P.pw * |z 0 - 1| ≤ P.wlo * P.Ylo tu * P.pw * (P.M1 tu * |Real.log (z 0)|) :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    have f2 : P.wlo * (P.Ylo tu * (P.pw * |Real.log (z 0)|)) ≤ P.wlo * |y 0 - 1| :=
      mul_le_mul_of_nonneg_left e2 hwl.le
    have hM0 : 0 ≤ P.M1 tu := zero_le_one.trans hM1
    calc P.wlo * P.Ylo tu * P.pw * |z 0 - 1|
        ≤ P.wlo * P.Ylo tu * P.pw * (P.M1 tu * |Real.log (z 0)|) := f1
      _ = P.M1 tu * (P.wlo * (P.Ylo tu * (P.pw * |Real.log (z 0)|))) := by ring
      _ ≤ P.M1 tu * (P.wlo * |y 0 - 1|) := mul_le_mul_of_nonneg_left f2 hM0
      _ ≤ P.M1 tu * (P.Yhi tl * |Real.log R|) := mul_le_mul_of_nonneg_left e1 hM0
      _ = |Real.log R| * (P.Yhi tl * P.M1 tu) := by ring

/-! ## Identifiability `hAssD` in `d = 4` -/

lemma inv_le_K_wEnv (x : Fin d → ℝ) : (P.ϑ0.ofLp 1 + MaternKernel.sq x)⁻¹ ≤ P.K * wEnv 2 x := by
  have h1 := P.inv_le P.mem0 x
  have h2 : (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 : ℝ)) ≤ wEnv 2 x := by
    unfold wEnv
    exact rpow_le_rpow_of_nonpos (by positivity)
      (by have := GaussianLean.Poisson.norm_le_norm_toLp x; linarith) (by norm_num)
  have hK : 0 ≤ P.K := le_trans (by norm_num) P.K_ge
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hK)

lemma pt_ofLp {cD : ℝ} (n : ℕ) (u : P3Vec 2) (b : Fin 2) :
    ((P.model.withJNorm cD).pt n u P.model.η0).1.ofLp b = P.ϑ0.ofLp b + P.model.normD cD n b * u.ofLp b := by
  show (P.ϑ0 + WithLp.toLp 2 (fun b => P.model.normD cD n b * u.ofLp b)).ofLp b = _
  simp

end RangeParams

namespace RangeParams

/-- The quadratic-form step of `hAssD` (pure algebra). -/
lemma assD_algebra {δ₁ δ₂ V A B Q Cl cl IG IG2 cD pw u0 u1 : ℝ} (hV : 0 < V) (hcl : 0 < cl)
    (hcD : 0 < cD) (hpw : 0 < pw) (hQ : 0 ≤ Q)
    (hA : |IG| ≤ Cl * |δ₂| * A) (hB : cl ^ 2 * δ₂ ^ 2 * B ≤ IG2) (hAQ : A ^ 2 ≤ Q * V)
    (hBbig : 4 * Cl ^ 2 * Q / cl ^ 2 ≤ B) (hn0 : δ₁ ^ 2 * V = u0 ^ 2 * (2 / cD))
    (hBu : 2 * u1 ^ 2 / (cD * pw ^ 2) ≤ δ₂ ^ 2 * B) :
    min 1 (cl ^ 2 / pw ^ 2) / cD * (u0 ^ 2 + u1 ^ 2) ≤ δ₁ ^ 2 * V + 2 * δ₁ * IG + IG2 := by
  -- the cross term
  have hcross : 2 * |δ₁| * (Cl * |δ₂| * A) ≤ δ₁ ^ 2 * V / 2 + 2 * Cl ^ 2 * δ₂ ^ 2 * Q := by
    have e1 : |δ₁| ^ 2 = δ₁ ^ 2 := sq_abs _
    have e2 : |δ₂| ^ 2 = δ₂ ^ 2 := sq_abs _
    have hAQ' : Cl ^ 2 * δ₂ ^ 2 * A ^ 2 ≤ Cl ^ 2 * δ₂ ^ 2 * (Q * V) :=
      mul_le_mul_of_nonneg_left hAQ (by positivity)
    have key : (δ₁ ^ 2 * V / 2 + 2 * Cl ^ 2 * δ₂ ^ 2 * Q - 2 * |δ₁| * (Cl * |δ₂| * A)) * (2 * V) =
        (|δ₁| * V - 2 * Cl * |δ₂| * A) ^ 2 + 4 * (Cl ^ 2 * δ₂ ^ 2 * (Q * V) - Cl ^ 2 * δ₂ ^ 2 * A ^ 2) := by
      rw [← e1, ← e2]; ring
    have h0 : 0 ≤ (δ₁ ^ 2 * V / 2 + 2 * Cl ^ 2 * δ₂ ^ 2 * Q - 2 * |δ₁| * (Cl * |δ₂| * A)) * (2 * V) := by
      rw [key]; have := sq_nonneg (|δ₁| * V - 2 * Cl * |δ₂| * A); linarith
    have := nonneg_of_mul_nonneg_left h0 (by positivity)
    linarith
  have hcr : -(2 * |δ₁| * (Cl * |δ₂| * A)) ≤ 2 * δ₁ * IG := by
    have h3 : |2 * δ₁ * IG| ≤ 2 * |δ₁| * (Cl * |δ₂| * A) := by
      rw [abs_mul, abs_mul, abs_two, mul_assoc, mul_assoc 2 |δ₁|]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) zero_le_two
    linarith [neg_abs_le (2 * δ₁ * IG)]
  have hδ2B : 2 * Cl ^ 2 * δ₂ ^ 2 * Q ≤ cl ^ 2 * δ₂ ^ 2 * B / 2 := by
    have h2 := hBbig
    rw [div_le_iff₀ (by positivity)] at h2
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg δ₂)
    linarith
  have hlow : δ₁ ^ 2 * V / 2 + cl ^ 2 * δ₂ ^ 2 * B / 2 ≤ δ₁ ^ 2 * V + 2 * δ₁ * IG + IG2 := by linarith
  refine le_trans ?_ hlow
  have hm1 : min 1 (cl ^ 2 / pw ^ 2) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (cl ^ 2 / pw ^ 2) ≤ cl ^ 2 / pw ^ 2 := min_le_right _ _
  have k1 : min 1 (cl ^ 2 / pw ^ 2) / cD * u0 ^ 2 ≤ δ₁ ^ 2 * V / 2 := by
    rw [hn0]
    calc min 1 (cl ^ 2 / pw ^ 2) / cD * u0 ^ 2 ≤ 1 / cD * u0 ^ 2 := by gcongr
      _ = u0 ^ 2 * (2 / cD) / 2 := by ring
  have k2 : min 1 (cl ^ 2 / pw ^ 2) / cD * u1 ^ 2 ≤ cl ^ 2 * δ₂ ^ 2 * B / 2 := by
    calc min 1 (cl ^ 2 / pw ^ 2) / cD * u1 ^ 2 ≤ cl ^ 2 / pw ^ 2 / cD * u1 ^ 2 := by gcongr
      _ = cl ^ 2 / 2 * (2 * u1 ^ 2 / (cD * pw ^ 2)) := by field_simp
      _ ≤ cl ^ 2 / 2 * (δ₂ ^ 2 * B) := mul_le_mul_of_nonneg_left hBu (by positivity)
      _ = _ := by ring
  calc min 1 (cl ^ 2 / pw ^ 2) / cD * (u0 ^ 2 + u1 ^ 2)
      = min 1 (cl ^ 2 / pw ^ 2) / cD * u0 ^ 2 + min 1 (cl ^ 2 / pw ^ 2) / cD * u1 ^ 2 := by ring
    _ ≤ _ := add_le_add k1 k2

/-- **Identifiability `hAssD` for the two jet coordinates `(log(C_νφ), α²)` in `d = 4`**: on any box `[lo, hi]` in
`Θ'` around `θ₀`, for all large `n`, `∫_{C_h}(f_{θ₀+Δ_hu,h}/f_{θ₀,h} - 1)² ≥ c|u|²`. -/
theorem hAssD (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (hh0 : Tendsto P.h atTop (𝓝 0))
    {lo hi : Fin 2 → ℝ} (hlo1 : 0 < lo 1)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → (ϑ, (0 : P3Vec 0)) ∈ P.Θ') :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec 2,
      P3FoldModelAB.InBox lo hi ((P.model.withJNorm cD).pt n u P.model.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (P.model.h n) : Set (EuclideanSpace ℝ (Fin 4))),
        (foldE (P.model.h n) (P.model.fθ ((P.model.withJNorm cD).pt n u P.model.η0)) ω /
          foldE (P.model.h n) (P.model.fθ (P.model.ϑ0, P.model.η0)) ω - 1) ^ 2 := by
  have hp := pi_pos
  have ht0 := P.t0_pos
  have hpw := P.pw_pos
  set t₀ := P.ϑ0.ofLp 1
  set W₁ := max (hi 0 - P.ϑ0.ofLp 0) (P.ϑ0.ofLp 0 - lo 0)
  set W₂ := max (hi 1 - t₀) (t₀ - lo 1)
  set Cl := P.Cl (lo 1) (hi 1)
  set cl := P.cl (lo 1) (hi 1)
  have hCl : 0 < Cl := P.Cl_pos hlo1
  have hcl : 0 < cl := P.cl_pos
  set Kb := W₁ + Cl * W₂ / t₀
  have hK : 0 ≤ P.K := le_trans (by norm_num) P.K_ge
  set Q := (P.K * 256) ^ 2 * ((1 + π) / (2 * π)) ^ 4
  have hQ : 0 ≤ Q := by positivity
  set c := exp (-2 * Kb) * min 1 (cl ^ 2 / P.pw ^ 2) / cD
  have hc : 0 < c := by
    have : 0 < min 1 (cl ^ 2 / P.pw ^ 2) := lt_min one_pos (by positivity)
    positivity
  refine ⟨c, 0, hc, ?_⟩
  have hJ11 := P.J11_tendsto_atTop hcD hh0
  filter_upwards [hJ11.eventually_ge_atTop (cD * P.pw ^ 2 * (2 * Cl ^ 2 * Q / cl ^ 2) + 1)] with n hJn u hbox
  have hhn := P.hh n
  have hhn1 := P.hh1 n
  set h := P.h n
  set S := gridCube (d := 4) h 0
  set V := (2 * π / h) ^ 4
  have hVpos : 0 < V := by positivity
  have hJ11pos : 0 < P.model.Jmat cD n 1 1 := by
    have : 0 ≤ cD * P.pw ^ 2 * (2 * Cl ^ 2 * Q / cl ^ 2) := by positivity
    linarith
  have hJ00 : P.model.Jmat cD n 0 0 = cD / 2 * V := P.Jmat00 cD n
  have hJ00pos : 0 < P.model.Jmat cD n 0 0 := by rw [hJ00]; positivity
  -- the point
  set θ := ((P.model.withJNorm cD).pt n u P.model.η0).1
  set δ₁ := P.model.normD cD n 0 * u.ofLp 0
  set δ₂ := P.model.normD cD n 1 * u.ofLp 1
  have hθ0 : θ.ofLp 0 = P.ϑ0.ofLp 0 + δ₁ := P.pt_ofLp n u 0
  have hθ1 : θ.ofLp 1 = t₀ + δ₂ := P.pt_ofLp n u 1
  have hθΘ : (θ, (0 : P3Vec 0)) ∈ P.Θ' := hΘ θ hbox
  have hb0 := hbox 0
  have hb1 := hbox 1
  rw [hθ0] at hb0
  rw [hθ1] at hb1
  have hδ₁ : |δ₁| ≤ W₁ := by
    rw [abs_le]; constructor
    · have := le_max_right (hi 0 - P.ϑ0.ofLp 0) (P.ϑ0.ofLp 0 - lo 0); linarith [hb0.1]
    · have := le_max_left (hi 0 - P.ϑ0.ofLp 0) (P.ϑ0.ofLp 0 - lo 0); linarith [hb0.2]
  have hδ₂ : |δ₂| ≤ W₂ := by
    rw [abs_le]; constructor
    · have := le_max_right (hi 1 - t₀) (t₀ - lo 1); linarith [hb1.1]
    · have := le_max_left (hi 1 - t₀) (t₀ - lo 1); linarith [hb1.2]
  have hW₁ : 0 ≤ W₁ := (abs_nonneg _).trans hδ₁
  have hW₂ : 0 ≤ W₂ := (abs_nonneg _).trans hδ₂
  -- the integrand on the cell
  set r : (Fin 4 → ℝ) → ℝ := fun x => foldSum h (P.fθ (θ, 0)) x / foldSum h (P.fθ (P.ϑ0, 0)) x
  set G : (Fin 4 → ℝ) → ℝ := fun x => Real.log (r x) - δ₁
  set v : (Fin 4 → ℝ) → ℝ := fun x => (t₀ + MaternKernel.sq x)⁻¹
  have hpt : ∀ x ∈ S, 0 < r x ∧ |G x| ≤ Cl * |δ₂| * v x ∧ cl * |δ₂| * v x ≤ |G x| := by
    intro x hx
    have := P.fold_ratio_log_bounds (tl := lo 1) (tu := hi 1) n hx hθΘ hlo1 (by rw [hθ1]; exact hb1.1)
      (by rw [hθ1]; exact hb1.2)
    rw [hθ0, hθ1, add_sub_cancel_left, add_sub_cancel_left] at this
    exact this
  have hv0 : ∀ x, 0 < v x := fun x => inv_pos.2 (by
    have : 0 ≤ MaternKernel.sq x := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith)
  have hvle : ∀ x, v x ≤ 1 / t₀ := fun x => by
    have : 0 ≤ MaternKernel.sq x := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [one_div]; exact inv_anti₀ ht0 (by linarith)
  have hGle : ∀ x ∈ S, |G x| ≤ Cl * W₂ / t₀ := fun x hx => by
    refine (hpt x hx).2.1.trans ?_
    rw [mul_div_assoc, ← mul_one_div W₂]
    have := hvle x; have := hv0 x
    calc Cl * |δ₂| * v x ≤ Cl * W₂ * (1 / t₀) := by gcongr
      _ = Cl * (W₂ * (1 / t₀)) := by ring
  have hsum : ∀ x ∈ S, |δ₁ + G x| ≤ Kb := fun x hx =>
    (abs_add_le _ _).trans (add_le_add hδ₁ (by rw [mul_div_assoc] at *; exact hGle x hx))
  have hrexp : ∀ x ∈ S, r x = exp (δ₁ + G x) := fun x hx => by
    simp only [G, add_sub_cancel]; rw [Real.exp_log (hpt x hx).1]
  -- measurability and integrability
  have hθ1pos : 0 < θ.ofLp 1 := P.pos_of_mem hθΘ
  have hmr : Measurable r :=
    (measurable_foldSum (continuous_Gc P.pw hθ1pos).measurable h).div
      (measurable_foldSum (continuous_Gc P.pw P.t0_pos).measurable h)
  have hmG : Measurable G := (Real.measurable_log.comp hmr).sub_const _
  have hSfin : volume S ≠ ⊤ := MLEJets.volume_gridCube_ne_top _ _
  have hSm : MeasurableSet S := gridCube_measurable _ _
  have hGint : IntegrableOn G S :=
    Measure.integrableOn_of_bounded hSfin hmG.aestronglyMeasurable
      (ae_restrict_of_forall_mem hSm fun x hx => by rw [Real.norm_eq_abs]; exact hGle x hx)
  have hG2int : IntegrableOn (fun x => G x ^ 2) S :=
    Measure.integrableOn_of_bounded hSfin (hmG.pow_const 2).aestronglyMeasurable (M := (Cl * W₂ / t₀) ^ 2)
      (ae_restrict_of_forall_mem hSm fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hGle x hx) 2)
  have hsint : IntegrableOn (fun x => (δ₁ + G x) ^ 2) S :=
    Measure.integrableOn_of_bounded hSfin ((hmG.const_add δ₁).pow_const 2).aestronglyMeasurable (M := Kb ^ 2)
      (ae_restrict_of_forall_mem hSm fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsum x hx) 2)
  have hrint : IntegrableOn (fun x => (r x - 1) ^ 2) S :=
    Measure.integrableOn_of_bounded hSfin ((hmr.sub_const 1).pow_const 2).aestronglyMeasurable
      (M := (exp Kb + 1) ^ 2)
      (ae_restrict_of_forall_mem hSm fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [hrexp x hx]
        have := Real.exp_le_exp.2 ((le_abs_self _).trans (hsum x hx))
        have := exp_pos (δ₁ + G x)
        rw [abs_le]; constructor <;> linarith)
  have hsqc : Continuous (MaternKernel.sq (d := 4)) := by unfold MaternKernel.sq; fun_prop
  have hvc : Continuous v :=
    (continuous_const.add hsqc).inv₀ fun x => (inv_pos.1 (hv0 x)).ne'
  have hvint : IntegrableOn v S := integrableOn_gridCube hvc _ _
  have hv2int : IntegrableOn (fun x => v x ^ 2) S := integrableOn_gridCube (hvc.pow 2) _ _
  -- the change of variables to the cube
  have hI : ∫ ω in (Ch (P.model.h n) : Set (EuclideanSpace ℝ (Fin 4))),
      (foldE (P.model.h n) (P.model.fθ ((P.model.withJNorm cD).pt n u P.model.η0)) ω /
        foldE (P.model.h n) (P.model.fθ (P.model.ϑ0, P.model.η0)) ω - 1) ^ 2 = ∫ x in S, (r x - 1) ^ 2 := by
    rw [show P.model.h n = h from rfl, MLEJets.PcLower.Ch_eq_preimage hhn]
    exact MLEJets.PcLower.setIntegral_ofLp S (fun x => (r x - 1) ^ 2)
  rw [hI, sub_zero]
  -- step 1: `(r-1)² ≥ e^{-2K}(δ₁+G)²`
  have h1 : exp (-2 * Kb) * ∫ x in S, (δ₁ + G x) ^ 2 ≤ ∫ x in S, (r x - 1) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hsint.const_mul _) hrint hSm fun x hx => ?_
    rw [hrexp x hx]; exact sq_exp_sub_one_ge (hsum x hx)
  -- step 2: expand
  set A := ∫ x in S, v x
  set B := ∫ x in S, v x ^ 2
  have hVS : volume.real S = V := by rw [measureReal_def, MLEJets.volume_gridCube_zero hhn]
  have hexp : ∫ x in S, (δ₁ + G x) ^ 2 = δ₁ ^ 2 * V + (2 * δ₁ * ∫ x in S, G x) + ∫ x in S, G x ^ 2 := by
    have e : (fun x => (δ₁ + G x) ^ 2) = fun x => (δ₁ ^ 2 + 2 * δ₁ * G x) + G x ^ 2 := by
      funext x; ring
    have i0 : IntegrableOn (fun _ : Fin 4 → ℝ => δ₁ ^ 2) S := integrableOn_const hSfin
    have i2 : IntegrableOn (fun x => 2 * δ₁ * G x) S := hGint.const_mul _
    have i1 : IntegrableOn (fun x => δ₁ ^ 2 + 2 * δ₁ * G x) S := i0.add i2
    rw [e, integral_add (f := fun x => δ₁ ^ 2 + 2 * δ₁ * G x) (g := fun x => G x ^ 2) i1 hG2int,
      integral_add (f := fun _ => δ₁ ^ 2) (g := fun x => 2 * δ₁ * G x) i0 i2, integral_const_mul,
      setIntegral_const, smul_eq_mul, hVS]
    ring
  -- step 3: the cross term
  have hA : |∫ x in S, G x| ≤ Cl * |δ₂| * A := by
    have := norm_integral_le_of_norm_le (hvint.const_mul (Cl * |δ₂|))
      (ae_restrict_of_forall_mem hSm fun x hx => by rw [Real.norm_eq_abs]; exact (hpt x hx).2.1)
    rw [Real.norm_eq_abs, integral_const_mul] at this; exact this
  have hB : cl ^ 2 * δ₂ ^ 2 * B ≤ ∫ x in S, G x ^ 2 := by
    have eB : ∫ x in S, (cl * |δ₂| * v x) ^ 2 = cl ^ 2 * δ₂ ^ 2 * B := by
      simp_rw [mul_pow]; rw [integral_const_mul, sq_abs]
    rw [← eB]
    refine setIntegral_mono_on (integrableOn_gridCube ((continuous_const.mul hvc).pow 2) _ _)
      hG2int hSm fun x hx => ?_
    rw [← sq_abs (G x)]
    exact pow_le_pow_left₀ (by have := hv0 x; positivity) (hpt x hx).2.2 2
  -- step 4: `A² ≤ QV`
  have hA0 : 0 ≤ A := setIntegral_nonneg hSm fun x _ => (hv0 x).le
  have hAle : A ≤ P.K * (256 * (1 + π / h) ^ 2) := by
    calc A ≤ ∫ x in S, P.K * wEnv 2 x :=
          setIntegral_mono_on hvint (integrableOn_gridCube (continuous_const.mul continuous_wEnv2) _ _) hSm
            fun x _ => P.inv_le_K_wEnv x
      _ = P.K * ∫ x in S, wEnv 2 x := integral_const_mul _ _
      _ ≤ P.K * (256 * (1 + π / h) ^ 2) := by
          gcongr; rw [← B_eq (by positivity)]; exact integral_wEnv2_le _ hhn
  have hAQ : A ^ 2 ≤ Q * V := by
    have h2 : A ^ 2 ≤ (P.K * (256 * (1 + π / h) ^ 2)) ^ 2 := pow_le_pow_left₀ hA0 hAle 2
    have hle : (h + π) / (2 * π) ≤ (1 + π) / (2 * π) := by gcongr
    calc A ^ 2 ≤ (P.K * (256 * (1 + π / h) ^ 2)) ^ 2 := h2
      _ = (P.K * 256) ^ 2 * ((h + π) / (2 * π)) ^ 4 * V := by simp only [V]; field_simp
      _ ≤ Q * V := by simp only [Q]; gcongr
  -- step 5: `B ≥ 2J₁₁/(c_Dp²)`
  have hBJ : P.model.Jmat cD n 1 1 ≤ cD / 2 * (P.pw ^ 2 * B) := by
    show cD / 2 * ∫ ω in gridCube (d := 4) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω ≤ _
    gcongr
    exact P.integral_sym1_sq_le n
  -- the normalisation
  have hn0 : δ₁ ^ 2 * V = u.ofLp 0 ^ 2 * (2 / cD) := by
    have := normD_mul_normD P.model hJ00pos
    rw [hJ00] at this
    have e : δ₁ ^ 2 = u.ofLp 0 ^ 2 * (P.model.normD cD n 0 * P.model.normD cD n 0) := by simp only [δ₁]; ring
    rw [e, this]; field_simp
  have hn1 : δ₂ ^ 2 * P.model.Jmat cD n 1 1 = u.ofLp 1 ^ 2 := by
    have := normD_mul_normD P.model hJ11pos
    have e : δ₂ ^ 2 = u.ofLp 1 ^ 2 * (P.model.normD cD n 1 * P.model.normD cD n 1) := by simp only [δ₂]; ring
    rw [e, this]; field_simp
  -- step 6: assemble
  have hBbig : 4 * Cl ^ 2 * Q / cl ^ 2 ≤ B := by
    have hcp : 0 < cD * P.pw ^ 2 / 2 := by positivity
    have h1' : cD * P.pw ^ 2 / 2 * (4 * Cl ^ 2 * Q / cl ^ 2) ≤ cD * P.pw ^ 2 / 2 * B := by
      have e1 : cD * P.pw ^ 2 / 2 * (4 * Cl ^ 2 * Q / cl ^ 2) = cD * P.pw ^ 2 * (2 * Cl ^ 2 * Q / cl ^ 2) := by
        ring
      have e2 : cD * P.pw ^ 2 / 2 * B = cD / 2 * (P.pw ^ 2 * B) := by ring
      rw [e1, e2]; linarith only [hJn, hBJ]
    exact le_of_mul_le_mul_left h1' hcp
  have hBu : 2 * u.ofLp 1 ^ 2 / (cD * P.pw ^ 2) ≤ δ₂ ^ 2 * B := by
    rw [div_le_iff₀ (by positivity), ← hn1]
    have := mul_le_mul_of_nonneg_left hBJ (sq_nonneg δ₂)
    have e : δ₂ ^ 2 * B * (cD * P.pw ^ 2) = 2 * (δ₂ ^ 2 * (cD / 2 * (P.pw ^ 2 * B))) := by ring
    rw [e]; linarith only [this]
  have hu : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have halg := assD_algebra hVpos hcl hcD hpw hQ hA hB hAQ hBbig hn0 hBu
  rw [← hexp] at halg
  rw [hu]
  calc c * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
      = exp (-2 * Kb) * (min 1 (cl ^ 2 / P.pw ^ 2) / cD * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) := by
        simp only [c]; ring
    _ ≤ exp (-2 * Kb) * ∫ x in S, (δ₁ + G x) ^ 2 := mul_le_mul_of_nonneg_left halg (exp_pos _).le
    _ ≤ _ := h1

end RangeParams

end MLEJets.Bridge.MaternRange

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

namespace RangeParams

/-- **`cor:matern`(b), ML part (`d = 4`, known `ν`)**: on the Matérn grid model with both `log(C_νφ)` and `α²` as
jet coordinates, the ML estimator maximised over a box `[lo, hi] ⊂ Θ'` around `θ₀` satisfies the efficient
expansion and `ûₙ = Δ_h⁻¹(θ̂ - θ₀) ⇒ N(0, 1)` with `Δ_h = diag(J_h)^{-1/2}`; in particular the ML estimator of `α²`
has variance `J_{h,22}⁻¹(1+o(1)) = 16π²/(|D̄|β²log(1/h))(1+o(1))` (`J11_sharp_paper`). Every hypothesis of
`P3_thm_mle_ML_paper` on `f` (A–D, `Γ = 1`) is derived; no `hac`/`hcont`. -/
theorem range_mle_d4 (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {lo hi : Fin 2 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → (ϑ, (0 : P3Vec 0)) ∈ P.Θ') :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    ∀ (uh : ℕ → Pm.Ω → P3Vec 2) (eh : ℕ → Pm.Ω → P3Vec 0), Pm.IsMax Pm.L (M'.boxU lo hi) {Pm.η0} uh eh →
      Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ 4 := div_pos hDd0 (pow_pos (by positivity) _)
  -- `lo₁ > 0`: the box contains `(ϑ₀₁, lo₁)`, which lies in `Θ'`
  have hlo1 : 0 < lo 1 := by
    set ϑ' : P3Vec 2 := WithLp.toLp 2 ![P.ϑ0.ofLp 0, lo 1]
    have hb : P3FoldModelAB.InBox lo hi ϑ' := fun b => by
      fin_cases b
      · simp only [ϑ', Fin.zero_eta, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        exact ⟨(hlo 0).le, (hhi 0).le⟩
      · simp only [ϑ', Fin.mk_one, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨le_rfl, ((hlo 1).trans (hhi 1)).le⟩
    have := P.pos_of_mem (hΘ ϑ' hb)
    simpa [ϑ'] using this
  have h := P3FoldModelAB.P3_thm_mle_ML_paper P.model (by norm_num) hN A P.assBC2 (by norm_num) P.Θ'_convex
    hDm hDd hDd0 hDf hgrid P.assB2On P.heven_on hlo hhi hΘ hh0 (P.hγd le_rfl) (P.hC1 hcD) rfl nobs
    (P.hC2_d4 hcD hh0) Matrix.PosDef.one (P.hAssD hcD hh0 hlo1 hΘ)
  simp only [inv_one] at h
  exact h

end RangeParams

end MLEJets.Bridge.MaternRange
