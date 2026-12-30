import MLEJets.Bridge.P3MaternRange
import GaussianLean.Lattice.CubeEnvUpper
import GaussianLean.Lattice.LogBallFour

/-!
# Matérn range as a jet coordinate in `d = 4`: `hC2` with `Γ = 1` (`cor:matern`(b))

* `g0_le_env`, `sym1_le_env`: `|s_{h,2}| ≤ pK·w_2` on the cell `C_h`.
* `abs_J01_le`: `|J_{h,12}| ≤ c_D/2·pK·(4√(1+π/h))⁴`.
* `hC2_d4`: `Δ_hJ_hΔ_h → 1` (the normalised Whittle information is asymptotically the identity).
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

/-- `g₀(η) ≤ pK·w₂(η)·f(η)` (sup norm). -/
lemma g0_le_env (η : Fin d → ℝ) : P.g0 η ≤ P.pw * P.K * wEnv 2 η * P.fθ (P.ϑ0, 0) η := by
  have hf := P.fθ_pos P.mem0 η; have := P.pw_pos
  have h1 := P.inv_le P.mem0 η
  have h2 : (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 : ℝ)) ≤ wEnv 2 η := by
    unfold wEnv
    exact rpow_le_rpow_of_nonpos (by positivity)
      (by have := GaussianLean.Poisson.norm_le_norm_toLp η; linarith) (by norm_num)
  have hK : 0 ≤ P.K := le_trans (by norm_num) P.K_ge
  unfold g0
  calc P.pw * P.fθ (P.ϑ0, 0) η * (P.ϑ0.ofLp 1 + MaternKernel.sq η)⁻¹
      ≤ P.pw * P.fθ (P.ϑ0, 0) η * (P.K * wEnv 2 η) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK)) (by positivity)
    _ = _ := by ring

/-- **`|s_{h,2}| ≤ pK·w₂` on the cell `C_h`.** -/
lemma sym1_le_env (n : ℕ) {ω : Fin d → ℝ} (hω : ω ∈ gridCube (d := d) (P.h n) 0) :
    foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω ≤ P.pw * P.K * wEnv 2 ω := by
  have hhn := P.hh n
  have hω' : ‖ω‖ ≤ π / P.h n := by
    have := (mem_gridCube (d := d) (h := P.h n) (δ := 0) (by have := pi_pos; positivity)).1 hω
    simpa using this
  have hF := P.foldF_pos n ω
  rw [div_le_iff₀ hF]
  have hf0 : ∀ η, 0 ≤ P.fθ (P.ϑ0, 0) η := fun η => (P.fθ_pos P.mem0 η).le
  have s1 := summable_fold_of_le hhn P.s_gt P.g0_nonneg P.g0_sup ω
  have s2 := summable_fold_of_le hhn P.s_gt hf0 P.fsup.2 ω
  have := P.pw_pos
  have hK : 0 ≤ P.K := le_trans (by norm_num) P.K_ge
  unfold foldSum
  rw [← tsum_mul_left]
  refine s1.tsum_le_tsum (fun q => ?_) (s2.mul_left _)
  refine (P.g0_le_env _).trans ?_
  have hw : wEnv 2 (ω + (2 * π / P.h n) • intVec q) ≤ wEnv 2 ω := by
    unfold wEnv
    exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_alias hhn hω' q]) (by norm_num)
  have := hf0 (ω + (2 * π / P.h n) • intVec q)
  have : 0 ≤ P.pw * P.K := by positivity
  calc P.pw * P.K * wEnv 2 (ω + (2 * π / P.h n) • intVec q) * P.fθ (P.ϑ0, 0) (ω + (2 * π / P.h n) • intVec q)
      ≤ P.pw * P.K * wEnv 2 ω * P.fθ (P.ϑ0, 0) (ω + (2 * π / P.h n) • intVec q) := by gcongr
    _ = _ := by ring

/-- `∫_{C_h} w₂ ≤ (4√(1+π/h))⁴` in `d = 4`. -/
lemma integral_wEnv2_le (h : ℝ) (hh : 0 < h) :
    ∫ ω in gridCube (d := 4) h 0, wEnv 2 ω ≤ (2 * (1 + π / h) ^ (1 - (2:ℝ) / 4) / (1 - (2:ℝ) / 4)) ^ 4 := by
  have := GaussianLean.CubeEnv.integral_cube_one_add_norm_rpow_neg_le (d := 4) (by norm_num) (γ := 2)
    (by norm_num) (by norm_num) (R := π / h) (by have := pi_pos; positivity)
  have e : gridCube (d := 4) h 0 = Icc (fun _ : Fin 4 => -(π / h)) (fun _ => π / h) := by
    unfold gridCube; simp
  rw [e]; push_cast at this; exact this

lemma B_eq {x : ℝ} (hx : 0 ≤ x) :
    (2 * (1 + x) ^ (1 - (2:ℝ) / 4) / (1 - (2:ℝ) / 4)) ^ 4 = 256 * (1 + x) ^ 2 := by
  have hy : 0 ≤ 1 + x := by linarith
  rw [show (1 - (2:ℝ) / 4) = 1 / 2 by norm_num, div_pow, mul_pow, ← rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)),
    ← rpow_mul hy]
  norm_num
  ring

lemma continuous_wEnv2 : Continuous (wEnv (d := d) 2) := by
  unfold wEnv
  exact (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (by positivity : (0:ℝ) < 1 + ‖x‖).ne'

lemma Jmat00 (cD : ℝ) (n : ℕ) : P.model.Jmat cD n 0 0 = cD / 2 * (2 * π / P.h n) ^ d := by
  simp only [P3FoldModelAB.Jmat, Matrix.of_apply, P.sym0_zero, mul_one, setIntegral_const, smul_eq_mul,
    measureReal_def]
  rw [show P.model.h n = P.h n from rfl, MLEJets.volume_gridCube_zero (P.hh n)]

lemma Jmat01 (cD : ℝ) (n : ℕ) : P.model.Jmat cD n 0 1 = -(cD / 2 *
    ∫ ω in gridCube (d := d) (P.h n) 0, foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω) := by
  simp only [P3FoldModelAB.Jmat, Matrix.of_apply, P.sym0_zero, one_mul, P.sym0_one, integral_neg, mul_neg]
  rfl

lemma Jmat10 (cD : ℝ) (n : ℕ) : P.model.Jmat cD n 1 0 = P.model.Jmat cD n 0 1 := by
  simp only [P3FoldModelAB.Jmat, Matrix.of_apply, mul_comm]

end RangeParams

namespace RangeParams

/-- **`|J_{h,12}| ≤ c_D/2·pK·256(1+π/h)²`** in `d = 4`. -/
lemma abs_J01_le (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (n : ℕ) :
    |P.model.Jmat cD n 0 1| ≤ cD / 2 * (P.pw * P.K * (256 * (1 + π / P.h n) ^ 2)) := by
  have hhn := P.hh n
  have := P.pw_pos
  have hK : 0 ≤ P.K := le_trans (by norm_num) P.K_ge
  rw [P.Jmat01, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < cD / 2)]
  gcongr
  have hint : IntegrableOn (fun ω => P.pw * P.K * wEnv 2 ω) (gridCube (d := 4) (P.h n) 0) :=
    integrableOn_gridCube (continuous_const.mul continuous_wEnv2) _ _
  have h1 := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' (gridCube_measurable _ _)).2 (Eventually.of_forall fun ω hω => by
      have h0 : 0 ≤ foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω :=
        div_nonneg (tsum_nonneg fun q => P.g0_nonneg _) (P.foldF_pos n ω).le
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact P.sym1_le_env n hω))
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  refine h1.trans ?_
  gcongr
  rw [← B_eq (by have := pi_pos; positivity)]
  exact integral_wEnv2_le _ hhn

end RangeParams

lemma normD_mul_normD {q r d : ℕ} (M : P3FoldModelAB q r d) {cD : ℝ} {n : ℕ} {a : Fin q}
    (h : 0 < M.Jmat cD n a a) : M.normD cD n a * M.normD cD n a = (M.Jmat cD n a a)⁻¹ := by
  unfold P3FoldModelAB.normD
  rw [ite_eq_left h, ← rpow_add h, show (-(1:ℝ) / 2 + -1 / 2) = -1 by norm_num, rpow_neg_one]

namespace RangeParams

/-- **`hC2` in `d = 4`, with `Γ = 1`**: `Δ_hJ_hΔ_h → 1` (`Δ_h = diag(J_h)^{-1/2}`): the diagonal entries are `1`,
and the off-diagonal entry `J_{h,12}/√(J_{h,11}J_{h,22}) = O(J_{h,22}^{-1/2}) → 0`. -/
theorem hC2_d4 (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P3norm ((P.model.withJNorm cD).Δ n) (P.model.Jmat cD n)) atTop (𝓝 1) := by
  have hJ11 := P.J11_tendsto_atTop hcD hh0
  have hpos : ∀ᶠ n in atTop, 0 < P.model.Jmat cD n 1 1 := hJ11.eventually_gt_atTop 0
  have hp := pi_pos
  have hJ00 : ∀ n, 0 < P.model.Jmat cD n 0 0 := fun n => by
    rw [P.Jmat00]; have := P.hh n; positivity
  have := P.pw_pos
  have hK : 0 ≤ P.K := le_trans (by norm_num) P.K_ge
  set C0 := cD / 2 * (P.pw * P.K * 256) ^ 2 * ((1 + π) / (2 * π)) ^ 4 with hC0
  -- the off-diagonal entry
  have hoff : ∀ n, 0 < P.model.Jmat cD n 1 1 →
      (P.model.normD cD n 0 * P.model.Jmat cD n 0 1 * P.model.normD cD n 1) ^ 2 ≤
        C0 / P.model.Jmat cD n 1 1 := by
    intro n h11
    have hhn := P.hh n; have hhn1 := P.hh1 n
    have e : (P.model.normD cD n 0 * P.model.Jmat cD n 0 1 * P.model.normD cD n 1) ^ 2 =
        P.model.Jmat cD n 0 1 ^ 2 * (P.model.normD cD n 0 * P.model.normD cD n 0) *
          (P.model.normD cD n 1 * P.model.normD cD n 1) := by ring
    rw [e, normD_mul_normD _ (hJ00 n), normD_mul_normD _ h11, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ h11.le
    have hab := P.abs_J01_le hcD n
    have hsq : P.model.Jmat cD n 0 1 ^ 2 ≤ (cD / 2 * (P.pw * P.K * (256 * (1 + π / P.h n) ^ 2))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hJ0 := hJ00 n
    rw [mul_inv_le_iff₀ hJ0]
    have e2 : (cD / 2 * (P.pw * P.K * (256 * (1 + π / P.h n) ^ 2))) ^ 2 =
        cD / 2 * (P.pw * P.K * 256) ^ 2 * ((P.h n + π) / (2 * π)) ^ 4 * P.model.Jmat cD n 0 0 := by
      rw [P.Jmat00]; field_simp
    refine hsq.trans (e2.le.trans ?_)
    rw [hC0]; gcongr
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  simp only [P3norm_apply]
  show Tendsto (fun n => P.model.normD cD n a * P.model.Jmat cD n a b * P.model.normD cD n b) atTop _
  fin_cases a <;> fin_cases b
  · refine tendsto_const_nhds.congr fun n => ?_
    simp only [Fin.zero_eta, Matrix.one_apply_eq]
    rw [mul_comm, ← mul_assoc, normD_mul_normD _ (hJ00 n), inv_mul_cancel₀ (hJ00 n).ne']
  · simp only [Fin.zero_eta, Fin.mk_one]
    have hb : Tendsto (fun n => √(C0 / P.model.Jmat cD n 1 1)) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero.comp hJ11).const_mul C0).sqrt
      simpa [div_eq_mul_inv] using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hpos] with n hn
    rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (hoff n hn)
  · simp only [Fin.zero_eta, Fin.mk_one]
    have hb : Tendsto (fun n => √(C0 / P.model.Jmat cD n 1 1)) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero.comp hJ11).const_mul C0).sqrt
      simpa [div_eq_mul_inv] using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hpos] with n hn
    rw [Real.norm_eq_abs, P.Jmat10, show P.model.normD cD n 1 * P.model.Jmat cD n 0 1 * P.model.normD cD n 0 =
      P.model.normD cD n 0 * P.model.Jmat cD n 0 1 * P.model.normD cD n 1 by ring]
    exact Real.abs_le_sqrt (hoff n hn)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hn
    simp only [Fin.mk_one, Matrix.one_apply_eq]
    rw [mul_comm, ← mul_assoc, normD_mul_normD _ hn, inv_mul_cancel₀ hn.ne']

end RangeParams

namespace RangeParams

/-- **`cor:matern`(b), one-step part (`d = 4`, known `ν`)**: on the Matérn grid model with `ϑ = (log(C_νφ), α²)`
both jet coordinates, for a pilot `ũ = Δₙ⁻¹(θ̃-θ₀) = O_P(1)` (the spectral moment estimator in the paper; stated as
the input `P3OP`), with the exact or Whittle information at the pilot, the one-step estimator satisfies the efficient
expansion and `T ⇒ N(0, 1)` in the scale `Δ_h = diag(J_h)^{-1/2}`; in particular the variance of the one-step
estimator of `α²` is `J_{h,22}⁻¹(1+o(1))`, `J_{h,22} ≥ c log(1/h)` (`J11_ge_log`). Every hypothesis of
`P3_thm_onestep_noNuis_paper` on `f` (A–C, with `Γ = 1`) is derived. -/
theorem range_onestep_d4 (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    ∀ (ut : ℕ → Pm.Ω → P3Vec 2) (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      P3OP (Pm.QM Pm.η0) ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ 4 := div_pos hDd0 (pow_pos (by positivity) _)
  have h := P3FoldModelAB.P3_thm_onestep_noNuis_paper P.model (by norm_num) hN A P.assBC2 (by norm_num)
    hDm hDd hDd0 hDf hgrid P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde P.hgω P.hgω' hh0 (P.hγd le_rfl) (P.hC1 hcD)
    rfl nobs P.Θ'_convex (P.hC2_d4 hcD hh0) Matrix.PosDef.one
  simp only [inv_one] at h
  exact h

end RangeParams

namespace RangeParams

/-- **`cor:closedform`(a) for the Matérn range in `d = 4`**: the efficient bound for `α²` is
`bnd_h = Δ_{h,22}²(Γ⁻¹)_{22} = J_{h,22}⁻¹` (`Γ = 1`, `hC2_d4`). If the spectral moment estimator's variance satisfies
`var_h · eff·J'_h → 1` and its frequency integral `J'_h` differs from `J_{h,22}` by `O(1)` (the inputs about the
spectral moment estimator of Castruccio (2026): its CLT and its band), then `bnd_h/var_h → eff`: the taper is the
only loss. `J_{h,22} → ∞` is `J11_tendsto_atTop`. -/
theorem closedform_a_d4 (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (hh0 : Tendsto P.h atTop (𝓝 0))
    {var Jp : ℕ → ℝ} {eff B : ℝ} (heff : 0 < eff)
    (hvar : Tendsto (fun n => var n * (eff * Jp n)) atTop (𝓝 1))
    (hdiff : ∀ n, |Jp n - P.model.Jmat cD n 1 1| ≤ B) :
    Tendsto (fun n => (P.model.withJNorm cD).Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / var n) atTop
      (𝓝 eff) := by
  have hJ := P.J11_tendsto_atTop hcD hh0
  refine P3_closedform_boundary heff hvar ?_ hJ hdiff
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hJ.eventually_gt_atTop 0] with n hn
  show (1 : ℝ) = P.model.normD cD n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 * P.model.Jmat cD n 1 1
  rw [inv_one, Matrix.one_apply_eq, mul_one, _root_.sq, normD_mul_normD _ hn, inv_mul_cancel₀ hn.ne']

end RangeParams

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

/-- **`|s_{h,2}(ω)| ≤ p/(t₀+|ω|₂²)` on the cell** (`t₀ = α₀²`): aliases are no shorter in the Euclidean norm. -/
lemma sym1_le_inv (n : ℕ) {ω : Fin d → ℝ} (hω : ω ∈ gridCube (d := d) (P.h n) 0) :
    foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω ≤
      P.pw * (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ := by
  have hhn := P.hh n
  have hω' : ‖ω‖ ≤ π / P.h n := by
    have := (mem_gridCube (d := d) (h := P.h n) (δ := 0) (by have := pi_pos; positivity)).1 hω
    simpa using this
  have hF := P.foldF_pos n ω
  rw [div_le_iff₀ hF]
  have hf0 : ∀ η, 0 ≤ P.fθ (P.ϑ0, 0) η := fun η => (P.fθ_pos P.mem0 η).le
  have s1 := summable_fold_of_le hhn P.s_gt P.g0_nonneg P.g0_sup ω
  have s2 := summable_fold_of_le hhn P.s_gt hf0 P.fsup.2 ω
  have := P.pw_pos
  unfold foldSum
  rw [← tsum_mul_left]
  refine s1.tsum_le_tsum (fun q => ?_) (s2.mul_left _)
  have hb := baseT_pos P.t0_pos ω
  have hi : (P.ϑ0.ofLp 1 + MaternKernel.sq (ω + (2 * π / P.h n) • intVec q))⁻¹ ≤
      (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ :=
    inv_anti₀ hb (by linarith [GaussianLean.CubeEnv.sq_le_sq_alias hhn hω' q])
  have := hf0 (ω + (2 * π / P.h n) • intVec q)
  unfold g0
  calc P.pw * P.fθ (P.ϑ0, 0) (ω + (2 * π / P.h n) • intVec q) *
        (P.ϑ0.ofLp 1 + MaternKernel.sq (ω + (2 * π / P.h n) • intVec q))⁻¹
      ≤ P.pw * P.fθ (P.ϑ0, 0) (ω + (2 * π / P.h n) • intVec q) * (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ := by
        gcongr
    _ = _ := by ring

/-- `∫_{C_h} s_{h,2}² ≤ p² ∫_{C_h} (t₀+|ω|₂²)^{-2}`. -/
lemma integral_sym1_sq_le (n : ℕ) :
    ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω ≤
      P.pw ^ 2 * ∫ ω in gridCube (d := d) (P.h n) 0, ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 := by
  have hs : Continuous (MaternKernel.sq (d := d)) := by unfold MaternKernel.sq; fun_prop
  have hc : Continuous fun ω : Fin d → ℝ => ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 :=
    ((continuous_const.add hs).inv₀ fun ω => (baseT_pos P.t0_pos ω).ne').pow 2
  rw [← integral_const_mul]
  refine setIntegral_mono_on (P.sym1_sq_integrableOn n) (integrableOn_gridCube (hc.const_mul _) _ _)
    (gridCube_measurable _ _) fun ω hω => ?_
  rw [P.sym0_one, neg_mul_neg, ← _root_.sq]
  have h0 : 0 ≤ foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω :=
    div_nonneg (tsum_nonneg fun q => P.g0_nonneg _) (P.foldF_pos n ω).le
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 (P.sym1_le_inv n hω) 2

end RangeParams

namespace RangeParams

/-- `∫_{C_h}(t+|ω|₂²)^{-2} ≤ ∫_{|x|<R}(t+|x|²)^{-2}` in `ℝ⁴` for `R > 2π/h`. -/
lemma integral_cube_le_ball (h t R : ℝ) (hh : 0 < h) (ht : 0 < t) (hR : 2 * π / h < R) :
    ∫ ω in gridCube (d := 4) h 0, ((t + MaternKernel.sq ω)⁻¹) ^ 2 ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R, (t + ‖x‖ ^ 2) ^ (-(2 : ℝ)) := by
  set G : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => (t + ‖x‖ ^ 2) ^ (-(2 : ℝ))
  have hpres := PiLp.volume_preserving_toLp (Fin 4)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) :=
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
  have e := hpres.setIntegral_preimage_emb hemb G (Metric.ball 0 R)
  have hpt : ∀ ω : Fin 4 → ℝ, ((t + MaternKernel.sq ω)⁻¹) ^ 2 = G (WithLp.toLp 2 ω) := fun ω => by
    simp only [G]
    have h0 : 0 ≤ t + MaternKernel.sq ω := (baseT_pos ht ω).le
    rw [← MaternKernel.sq_eq_norm, rpow_neg h0, rpow_two, inv_pow]
  simp_rw [hpt]
  rw [← e]
  have hsub : gridCube (d := 4) h 0 ⊆ WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R := by
    intro ω hω
    have hω' : ‖ω‖ ≤ π / h := by
      have := (mem_gridCube (d := 4) (h := h) (δ := 0) (by have := pi_pos; positivity)).1 hω
      simpa using this
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have h2 : ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ (2 * ‖ω‖) ^ 2 := by
      rw [← MaternKernel.sq_eq_norm]
      unfold MaternKernel.sq
      calc ∑ i, ω i ^ 2 ≤ ∑ _i : Fin 4, ‖ω‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm ω i) 2
        _ = (2 * ‖ω‖) ^ 2 := by simp; ring
    have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    have : 2 * ‖ω‖ ≤ 2 * π / h := by rw [mul_div_assoc]; linarith
    linarith
  have hG0 : ∀ x, 0 ≤ G x := fun x => rpow_nonneg (by positivity) _
  have hGm : Measurable G := by
    simp only [G]; exact ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun x => Or.inl (by positivity : (0:ℝ) < t + ‖x‖ ^ 2).ne').measurable
  have hfin : volume (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R) ≠ ⊤ := by
    rw [hpres.measure_preimage measurableSet_ball.nullMeasurableSet]; exact measure_ball_lt_top.ne
  have hint : IntegrableOn (fun ω : Fin 4 → ℝ => G (WithLp.toLp 2 ω))
      (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R) := by
    refine Measure.integrableOn_of_bounded (M := (t ^ 2)⁻¹) hfin
      (hGm.comp (MeasurableEquiv.toLp 2 _).measurable).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hG0 _)]
    simp only [G]
    rw [rpow_neg (by positivity), rpow_two]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ht.le (by have := norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin 4)); nlinarith) 2)
  exact setIntegral_mono_set hint (Eventually.of_forall fun ω => hG0 _) (Eventually.of_forall hsub)

/-- **Upper bound with the paper's constant (`d = 4`)**: for `0 < h ≤ 1`,
`J_{h,22} ≤ c_D/2 · p²(2π² log(1/h) + K)`, `K = π² log((2π+√t₀+1)²/t₀) + 17π²/2`. With `c_D = |D̄|/(2π)⁴` this is
`J_{h,22} ≤ |D̄|β² log(1/h)/(16π²) + O(1)` (`β = p`), the upper half of `J_{h,22} ∼ |D|β²log(1/h)/(16π²)`. -/
theorem J11_le_log (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (n : ℕ) :
    P.model.Jmat cD n 1 1 ≤ cD / 2 * (P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) +
      (π ^ 2 * Real.log ((2 * π + √(P.ϑ0.ofLp 1) + 1) ^ 2 / P.ϑ0.ofLp 1) + 17 * π ^ 2 / 2))) := by
  have hhn := P.hh n; have hhn1 := P.hh1 n
  have ht := P.t0_pos
  have hp := pi_pos
  set t := P.ϑ0.ofLp 1
  set a := 2 * π + √t + 1
  have ha : 0 < a := by positivity
  set R := a / P.h n
  have hR : 2 * π / P.h n < R := by
    simp only [R, a]; rw [div_lt_div_iff_of_pos_right hhn]; have := sqrt_nonneg t; linarith
  have hRpos : 0 < R := by positivity
  have htR : t ≤ R ^ 2 := by
    have h1 : √t ≤ R := by
      simp only [R, a]; rw [le_div_iff₀ hhn]
      have := sqrt_nonneg t
      nlinarith
    calc t = √t ^ 2 := (sq_sqrt ht.le).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
  have hball := GaussianLean.abs_integral_ball_four_sub_log_le ht hRpos htR
  have hcube := integral_cube_le_ball (P.h n) t R hhn ht hR
  have hsym := P.integral_sym1_sq_le n
  have hlog : Real.log (R ^ 2 / t) = 2 * Real.log (1 / P.h n) + Real.log (a ^ 2 / t) := by
    have : R ^ 2 / t = (1 / P.h n) ^ 2 * (a ^ 2 / t) := by simp only [R]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hJ : P.model.Jmat cD n 1 1 = cD / 2 *
      ∫ ω in gridCube (d := 4) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω := rfl
  rw [hJ]
  gcongr
  refine hsym.trans ?_
  gcongr
  have := (abs_le.1 hball).2
  rw [hlog] at this
  linarith

end RangeParams

end MLEJets.Bridge.MaternRange
