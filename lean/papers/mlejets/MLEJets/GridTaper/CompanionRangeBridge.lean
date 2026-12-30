import MLEJets.GridTaper.CompanionBoundaryJ
import MLEJets.GridTaper.CompanionRiemannJ
import MLEJets.GridTaper.CompanionBridgeJ0
import MLEJets.Bridge.P3MaternRangeD5

/-!
# The companion's two-function pilot as the pilot of the range one-step estimator (`d = 4` and `5 ≤ d ≤ 7`)

`range_onestep_d4` / `range_onestep_d5` (`cor:matern`(b)/(c), one-step part, on the range-as-jet Matérn model
`RangeParams`, coordinates `ϑ = (log(C_νφ), α²)`) take a pilot `ũₙ = Δₙ⁻¹(ϑ̃ₙ - ϑ₀)` with `ũₙ = O_P(1)` under
`P_{ϑ₀}` (`P3OP`). Here the pilot is the companion's gridded spectral-moment estimator with two basis functions
`b_j = (α_r² + |ω|²)^{-(p+j)}` (a known reference range `0 < α_r < α₀`), `ϑ̃ = (log μ̂₀, α_r² - μ̂₁/(pμ̂₀))`
(`pilot2`), and `P3OP` is proved from the unconditional companion pilots
(`matern_logC_pilot_J1_uncond`, `matern_range_pilot_d4_uncond`, `matern_range_pilot_d5_uncond`).

* `IsBigOP.mul_one_of_le` (general): `X = O_P(r)`, `|cₙ|·|rₙ| ≤ C` eventually ⇒ `cX = O_P(1)`.
* `toMatern`: the `MaternParams` with the same `ν`, grid, `log(C_νφ)`, range `α₀ = √ϑ₀₂`, and `H'` with lower end
  `a' = α_r` (`toMatern_a'`, `toMatern_α0_sq`).
* `maternF_toMatern`: the two Matérn densities agree.
* **`sig_eq_compDesign1`**, **`hasLaw_stage_range`**: under `P_{ϑ₀}` of `RangeParams` (any atoms), the stage-`n` data
  vector has law `N(0, D.S f n)` with `D = compDesign1`, the law of the companion's data.
* `normD_inv_sq`: `Δₙ,ₐ⁻² = J_{h,aa}`; `Jmat11_le_rpow`: `J_{h,22} ≤ C h^{4-d}` for `d ≥ 5`.
* `rangePilot`: `ũₙ = Δₙ⁻¹(ϑ̃ₙ - ϑ₀)`; **`rangePilot_OP_d4`**, **`rangePilot_OP_d5`**.
* **`range_onestep_d4_companion`**, **`range_onestep_d5_companion`**: `range_onestep_d4/d5` with the companion
  pilot; no pilot hypothesis remains.
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton
open scoped ENNReal

noncomputable section

namespace AsymptoticStats

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {l : Filter ι}

/-- **Deterministic rescaling to `O_P(1)`**: `X = O_P(r)` and `|cᵢ|·|rᵢ| ≤ C` eventually give `cX = O_P(1)`. -/
theorem IsBigOP.mul_one_of_le {X : ∀ i, Ω i → ℝ} {r c : ι → ℝ} (h : IsBigOP P l X r) (C : ℝ)
    (hc : ∀ᶠ i in l, |c i| * |r i| ≤ C) : IsBigOP P l (fun i ω => c i * X i ω) 1 := by
  intro δ hδ
  obtain ⟨M, hM⟩ := h δ hδ
  refine ⟨max C 0 * max M 0, ?_⟩
  filter_upwards [hM, hc] with i hi hci
  refine le_trans (measure_mono fun ω hω => ?_) hi
  simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_mul] at hω ⊢
  by_contra hcon
  push Not at hcon
  have h1 : |c i| * |X i ω| ≤ |c i| * (max M 0 * |r i|) :=
    mul_le_mul_of_nonneg_left (hcon.trans (by gcongr; exact le_max_left _ _)) (abs_nonneg _)
  have h2 : |c i| * (max M 0 * |r i|) = max M 0 * (|c i| * |r i|) := by ring
  have h3 : max M 0 * (|c i| * |r i|) ≤ max M 0 * max C 0 :=
    mul_le_mul_of_nonneg_left (hci.trans (le_max_left _ _)) (le_max_right _ _)
  linarith

end AsymptoticStats

namespace MLEJets.Bridge.MaternRange

open MLEJets.Bridge.MaternGrid

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

/-- The Matérn grid parameters (`MaternParams`, range `α` as nuisance) of the range-as-jet model, with the lower
end of `H'` at a known reference range `α_r`, `0 < α_r < α₀ = √ϑ₀₂`. Only `ν`, the grid, `α_r` (through `a'`) and the
true density enter the companion pilot. -/
def toMatern (ar : ℝ) (har : 0 < ar) (hlt : ar < √(P.ϑ0.ofLp 1)) : MaternParams d where
  ν := P.ν
  ν_pos := P.ν_pos
  ϑ0 := WithLp.toLp 2 ![P.ϑ0.ofLp 0]
  η0 := WithLp.toLp 2 ![√(P.ϑ0.ofLp 1)]
  c := WithLp.toLp 2 ![√(P.ϑ0.ofLp 1)]
  ρ := (√(P.ϑ0.ofLp 1) - ar) / 2
  ρ' := √(P.ϑ0.ofLp 1) - ar
  ρ_pos := by linarith
  ρ_lt := by linarith
  ρ'_lt := by simp; linarith
  η0_mem := by rw [Metric.mem_closedBall, dist_self]; linarith
  L := P.ϑ0.ofLp 0 - 1
  R := P.ϑ0.ofLp 0 + 1
  L_lt := by simp
  lt_R := by simp
  N := P.N
  h := P.h
  m := P.m
  Δ := fun _ _ => 1
  Δ_pos := fun _ _ => one_pos
  hh := P.hh
  hh1 := P.hh1
  hm := P.hm

variable {ar : ℝ} (har : 0 < ar) (hlt : ar < √(P.ϑ0.ofLp 1))

lemma toMatern_a' : (P.toMatern ar har hlt).a' = ar := by
  simp [MaternParams.a', toMatern]

lemma toMatern_α0_sq : (P.toMatern ar har hlt).α0 ^ 2 = P.ϑ0.ofLp 1 := by
  simp only [MaternParams.α0, toMatern]
  simp [Real.sq_sqrt P.t0_pos.le]

lemma toMatern_ϑ0 : (P.toMatern ar har hlt).ϑ0.ofLp 0 = P.ϑ0.ofLp 0 := by simp [toMatern]

/-- The two Matérn densities agree: `f_{ϑ₀,α₀}` of `MaternParams` is `f_{ϑ₀}` of `RangeParams`. -/
lemma maternF_toMatern :
    maternF (P.toMatern ar har hlt).ν ((P.toMatern ar har hlt).ϑ0, (P.toMatern ar har hlt).η0) =
      P.fθ (P.ϑ0, 0) := by
  rw [P.fθ_eq _ P.mem0]
  funext ω
  simp [maternF, toMatern, pw]

variable {P har hlt} {L K₀ c : ℝ} {χ : Freq d → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ}

/-- **The stage-`n` covariance of the range-as-jet Matérn model is the companion's grid covariance** for the
two-function design `compDesign1`. -/
theorem sig_eq_compDesign1
    (M : GridModelPaper ((P.toMatern ar har hlt).compDesign1 L K₀ c χ) (P.toMatern ar har hlt).fC μ e β γ γR)
    (cD : ℝ) (n : ℕ) :
    (P.model.withJNorm cD).toFoldCov.toCovData.Sig n 0 (P.model.withJNorm cD).toFoldCov.toCovData.η0 =
      ((P.toMatern ar har hlt).compDesign1 L K₀ c χ).S (P.toMatern ar har hlt).fC n := by
  set Q := P.toMatern ar har hlt
  set M' := P.model.withJNorm cD
  have hF : M'.F n 0 M'.η0 = foldE (P.h n) (CompanionLoc.gE Q.fC) := by
    rw [Q.gE_fC, P.maternF_toMatern har hlt]
    show foldE (M'.h n) (M'.fθ (M'.ptS n 0 M'.η0)) = _
    rw [M'.ptS_zero_eta0]
    rfl
  show specCov volume (fun j => M'.h n • zE (M'.m n j)) ((Ch (M'.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (M'.F n 0 M'.η0)) = _
  rw [hF]
  show specCov volume (fun j => P.h n • zE (P.m n j)) ((Ch (P.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (foldE (P.h n) (CompanionLoc.gE Q.fC))) = _
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (P.hh n) CompanionLoc.dotB_apply (P.m n)
    (M.foldDens_gE (P.hh n) (P.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (M.density.integrable M.two_beta) (P.h n) (P.m n)).symm

/-- **Stage-`n` marginal**: under `P_{ϑ₀}` of the range-as-jet Matérn model (any atoms), the stage-`n` data vector
has law `N(0, D.S f n)`, `D = compDesign1`, the law of the companion's data. -/
theorem hasLaw_stage_range
    (M : GridModelPaper ((P.toMatern ar har hlt).compDesign1 L K₀ c χ) (P.toMatern ar har hlt).fC μ e β γ γR)
    (cD : ℝ) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (P.model.withJNorm cD).toFoldCov.toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (((P.toMatern ar har hlt).compDesign1 L K₀ c χ).n n))))
      (multivariateGaussian 0 (((P.toMatern ar har hlt).compDesign1 L K₀ c χ).S (P.toMatern ar har hlt).fC n))
      (((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) := by
  set Dc := (P.model.withJNorm cD).toFoldCov.toCovData
  have hmeas : Measurable (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  show (Measure.infinitePi fun n => Dc.law n 0 Dc.η0).map
    (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) = _
  have e : (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) =
      (WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ fun ω : Dc.Ω => ω n := rfl
  rw [e, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]
  unfold P3CovData.law
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  have e2 : ((WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ WithLp.ofLp) = id := by
    funext x; simp
  rw [e2, Measure.map_id]
  exact congrArg _ (sig_eq_compDesign1 M cD n)

end RangeParams

end MLEJets.Bridge.MaternRange

namespace MLEJets.Bridge.MaternRange

/-- `Δₙ,ₐ⁻² = J_{h,aa}` for the norming `Δ = diag(J)^{-1/2}`. -/
lemma normD_inv_sq {q r d : ℕ} (M : P3FoldModelAB q r d) {cD : ℝ} {n : ℕ} {a : Fin q}
    (h : 0 < M.Jmat cD n a a) : (M.normD cD n a)⁻¹ ^ 2 = M.Jmat cD n a a := by
  rw [inv_pow, sq, normD_mul_normD M h, inv_inv]

/-- `‖v‖ ≤ |v₀| + |v₁|` in `ℝ²`. -/
lemma norm_le_abs_add_abs (v : P3Vec 2) : ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  nlinarith [abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1)]

/-- **`P3OP` from the two coordinates**: if both coordinates are `O_P(1)`, so is the vector. -/
lemma p3OP_of_coords {Ω' : Type*} [MeasurableSpace Ω'] {Pr : Measure Ω'} {X : ℕ → Ω' → P3Vec 2}
    (h0 : IsBigOP (fun _ : ℕ => Pr) atTop (fun n ω => (X n ω).ofLp 0) 1)
    (h1 : IsBigOP (fun _ : ℕ => Pr) atTop (fun n ω => (X n ω).ofLp 1) 1) : P3OP Pr X := by
  have ha0 : IsBigOP (fun _ : ℕ => Pr) atTop (fun n ω => |(X n ω).ofLp 0|) 1 :=
    h0.congr_norm (Eventually.of_forall fun _ _ => by simp)
  have ha1 : IsBigOP (fun _ : ℕ => Pr) atTop (fun n ω => |(X n ω).ofLp 1|) 1 :=
    h1.congr_norm (Eventually.of_forall fun _ _ => by simp)
  have hX : IsBigOP (fun _ : ℕ => Pr) atTop X 1 :=
    (ha0.add ha1).of_norm_le 1 (Eventually.of_forall fun n ω => by
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact norm_le_abs_add_abs _)
  intro ε hε
  obtain ⟨M, hM⟩ := hX (ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨M, hM.mono fun n hn => le_trans (le_of_eq ?_) hn⟩
  simp

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

/-- `(Δₙ,₀⁻¹ h^{d/2})² = c_D/2 · (2π)^d`. -/
lemma normD0_inv_mul_sq {cD : ℝ} (hcD : 0 < cD) (n : ℕ) :
    ((P.model.normD cD n 0)⁻¹ * P.h n ^ ((d : ℝ) / 2)) ^ 2 = cD / 2 * (2 * π) ^ d := by
  have hh := P.hh n
  rw [mul_pow, normD_inv_sq _ (P.Jmat_diag_pos hcD n 0), P.Jmat00, ← Real.rpow_natCast (P.h n ^ _) 2,
    ← Real.rpow_mul hh.le, show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) by push_cast; ring, Real.rpow_natCast,
    div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]

/-- **`J_{h,22} h^{d-4} ≤ C` for `d ≥ 5`**: `|s_{h,2}| ≤ pK(1+|ω|_∞)^{-2}` on the cell and
`∫_{[-R,R]^d}(1+|ω|_∞)^{-4} ≤ (2/(1-4/d))^d (1+R)^{d-4}` (`integral_cube_one_add_norm_rpow_neg_le`). -/
lemma Jmat11_mul_rpow_le (hd5 : 5 ≤ d) {cD : ℝ} (hcD : 0 < cD) (n : ℕ) :
    P.model.Jmat cD n 1 1 * P.h n ^ ((d : ℝ) - 4) ≤
      cD / 2 * P.pw ^ 2 * (P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d * (1 + π) ^ ((d : ℝ) - 4))) := by
  have hh := P.hh n; have hh1 := P.hh1 n
  have hp := pi_pos
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hK : 0 < P.K := by linarith [P.K_ge]
  set R := π / P.h n with hR
  have hR0 : 0 ≤ R := by positivity
  have hJ : P.model.Jmat cD n 1 1 = cD / 2 *
      ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω := rfl
  have hcube : gridCube (d := d) (P.h n) 0 = Set.Icc (fun _ : Fin d => -R) (fun _ => R) := by
    simp [gridCube, hR]
  have hcont : Continuous fun ω : Fin d → ℝ => (1 + ‖ω‖) ^ (-(4 : ℝ)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω =>
      Or.inl (by have := norm_nonneg ω; linarith : (0:ℝ) < 1 + ‖ω‖).ne'
  -- pointwise bound
  have hpt : ∀ ω : Fin d → ℝ, ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 ≤ P.K ^ 2 * (1 + ‖ω‖) ^ (-(4 : ℝ)) := by
    intro ω
    have h1 := P.inv_le P.mem0 ω
    have hn : ‖ω‖ ≤ ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      have := PiLp.norm_apply_le (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d)) i
      simpa using this
    have h2 : (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ω‖) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h0 : 0 ≤ (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ := (inv_pos.2 (MaternKernel.baseT_pos P.t0_pos ω)).le
    have h3 : (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ ≤ P.K * (1 + ‖ω‖) ^ (-(2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hK.le)
    calc ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 ≤ (P.K * (1 + ‖ω‖) ^ (-(2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h0 h3 2
      _ = P.K ^ 2 * (1 + ‖ω‖) ^ (-(4 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-(2 : ℝ))) 2, ← Real.rpow_mul (by positivity)]
          norm_num
  have hint : ∫ ω in gridCube (d := d) (P.h n) 0, ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 ≤
      P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d * (1 + R) ^ ((d : ℝ) - 4)) := by
    have hs : Continuous (MaternKernel.sq (d := d)) := by unfold MaternKernel.sq; fun_prop
    have hc : Continuous fun ω : Fin d → ℝ => ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 :=
      ((continuous_const.add hs).inv₀ fun ω => (MaternKernel.baseT_pos P.t0_pos ω).ne').pow 2
    refine (setIntegral_mono_on (integrableOn_gridCube hc _ _)
      (integrableOn_gridCube (hcont.const_mul _) _ _) (gridCube_measurable _ _) fun ω _ => hpt ω).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hcube]
    have hI := GaussianLean.CubeEnv.integral_cube_one_add_norm_rpow_neg_le (d := d) (by omega) (γ := 4)
      (by norm_num) (by linarith) hR0
    refine hI.trans (le_of_eq ?_)
    have h4 : 0 < 1 - 4 / (d : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [div_pow, mul_pow, div_pow, ← Real.rpow_natCast ((1 + R) ^ (1 - 4 / (d : ℝ))) d,
      ← Real.rpow_mul (by positivity), show (1 - 4 / (d : ℝ)) * ((d : ℕ) : ℝ) = (d : ℝ) - 4 by
        field_simp]
    ring
  have hRh : (1 + R) ^ ((d : ℝ) - 4) * P.h n ^ ((d : ℝ) - 4) ≤ (1 + π) ^ ((d : ℝ) - 4) := by
    rw [← Real.mul_rpow (by positivity) hh.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [hR, add_mul, one_mul, div_mul_cancel₀ _ hh.ne']
    linarith
  have hsym := P.integral_sym1_sq_le n
  have hJ' : P.model.Jmat cD n 1 1 ≤ cD / 2 * P.pw ^ 2 *
      (P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d * (1 + R) ^ ((d : ℝ) - 4))) := by
    rw [hJ, mul_assoc]
    gcongr
    exact hsym.trans (mul_le_mul_of_nonneg_left hint (sq_nonneg _))
  have hpos : 0 ≤ P.h n ^ ((d : ℝ) - 4) := by positivity
  calc P.model.Jmat cD n 1 1 * P.h n ^ ((d : ℝ) - 4)
      ≤ cD / 2 * P.pw ^ 2 * (P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d * (1 + R) ^ ((d : ℝ) - 4))) *
          P.h n ^ ((d : ℝ) - 4) := mul_le_mul_of_nonneg_right hJ' hpos
    _ = cD / 2 * P.pw ^ 2 * (P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d *
          ((1 + R) ^ ((d : ℝ) - 4) * P.h n ^ ((d : ℝ) - 4)))) := by ring
    _ ≤ _ := by
        have h4 : 0 < 1 - 4 / (d : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
        gcongr

end RangeParams

end MLEJets.Bridge.MaternRange

namespace MLEJets.Bridge.MaternRange

open MLEJets.Bridge.MaternGrid

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

/-- **The companion pilot in the local scale of `ϑ = (log(C_νφ), α²)`**: `ũₙ = Δₙ⁻¹(ϑ̃ₙ - ϑ₀)` with
`ϑ̃ₙ = (log μ̂₀, α_r² - μ̂₁/(pμ̂₀))` the two-function companion estimator on the stage-`n` data. -/
def rangePilot (ar : ℝ) (har : 0 < ar) (hlt : ar < √(P.ϑ0.ofLp 1)) (L K₀ c : ℝ) (χ : Freq d → ℝ) (cD : ℝ) :
    ℕ → (∀ n, Fin (P.N n) → ℝ) → P3Vec 2 := fun n ω =>
  WithLp.toLp 2 ![(P.model.normD cD n 0)⁻¹ *
      (((P.toMatern ar har hlt).pilot2 (((P.toMatern ar har hlt).compDesign1 L K₀ c χ).est n (ω n))).1 -
        P.ϑ0.ofLp 0),
    (P.model.normD cD n 1)⁻¹ *
      (((P.toMatern ar har hlt).pilot2 (((P.toMatern ar har hlt).compDesign1 L K₀ c χ).est n (ω n))).2 -
        P.ϑ0.ofLp 1)]

variable {P} {ar : ℝ} {har : 0 < ar} {hlt : ar < √(P.ϑ0.ofLp 1)} {L K₀ c : ℝ} {χ : Freq d → ℝ}
  {Dd : Set (Freq d)}

/-- **The `log(C_νφ)` coordinate of the pilot is `O_P(1)`** (`4 ≤ d ≤ 7`), from `matern_logC_pilot_J1_uncond`
and `Δₙ,₀⁻¹ h^{d/2} = √(c_D/2)(2π)^{d/2}`. -/
theorem rangePilot_OP0 (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {cD : ℝ} (hcD : 0 < cD) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) :
    IsBigOP (fun _ : ℕ => ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) atTop
      (fun n ω => (P.rangePilot ar har hlt L K₀ c χ cD n ω).ofLp 0) 1 := by
  set Q := P.toMatern ar har hlt
  set Pm := (P.model.withJNorm cD).toFoldCov.toCovData.toModel A
  have M := Q.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have H := Q.matern_logC_pilot_J1_uncond hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (Ω := fun _ => Pm.Ω) (Pr := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((Q.compDesign1 L K₀ c χ).n N))))
    (fun N => hasLaw_stage_range M cD A N)
  refine (H.mul_one_of_le (c := fun n => (P.model.normD cD n 0)⁻¹ * P.h n ^ ((d : ℝ) / 2))
    (√(cD / 2 * (2 * π) ^ d)) (Eventually.of_forall fun n => ?_)).congr_norm
    (Eventually.of_forall fun n ω => ?_)
  · rw [Pi.one_apply, abs_one, mul_one]
    exact Real.abs_le_sqrt (le_of_eq (P.normD0_inv_mul_sq hcD n))
  · have hp : P.h n ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (P.hh n) _).ne'
    congr 1
    simp only [rangePilot, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [show Q.h n = P.h n from rfl, P.toMatern_ϑ0 har hlt, mul_assoc, ← mul_assoc (P.h n ^ ((d : ℝ) / 2)), mul_inv_cancel₀ hp, one_mul]

/-- **The `α²` coordinate of the pilot is `O_P(1)`, `d = 4`**, from `matern_range_pilot_d4_uncond`
(`α̂² - α₀² = O_P(log(1/h)^{-1/2})`) and `J_{h,22} ≤ C log(1/h)` (`J11_le_log`). -/
theorem rangePilot_OP1_d4 {P : RangeParams 4} {har : 0 < ar} {hlt : ar < √(P.ϑ0.ofLp 1)}
    {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {cD : ℝ} (hcD : 0 < cD) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) :
    IsBigOP (fun _ : ℕ => ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) atTop
      (fun n ω => (P.rangePilot ar har hlt L K₀ c χ cD n ω).ofLp 1) 1 := by
  set Q := P.toMatern ar har hlt
  set Pm := (P.model.withJNorm cD).toFoldCov.toCovData.toModel A
  have M := Q.gridModel_matern_J1 le_rfl (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have H := Q.matern_range_pilot_d4_uncond rfl hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (Ω := fun _ => Pm.Ω) (Pr := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((Q.compDesign1 L K₀ c χ).n N))))
    (fun N => hasLaw_stage_range M cD A N)
  set K0 := π ^ 2 * Real.log ((2 * π + √(P.ϑ0.ofLp 1) + 1) ^ 2 / P.ϑ0.ofLp 1) + 17 * π ^ 2 / 2
  have hev : ∀ᶠ n in atTop, P.h n ≤ Real.exp (-1) := hh0.eventually (Iic_mem_nhds (Real.exp_pos _))
  refine (H.mul_one_of_le (c := fun n => (P.model.normD cD n 1)⁻¹)
    (√(cD / 2 * (P.pw ^ 2 * (2 * π ^ 2 + |K0|)))) (hev.mono fun n hn => ?_)).congr_norm
    (Eventually.of_forall fun n ω => ?_)
  · have hhn := P.hh n
    have hℓ : 1 ≤ Real.log (1 / P.h n) := by
      rw [one_div, Real.log_inv]
      have := (Real.log_le_iff_le_exp hhn).2 hn
      linarith
    have hℓ0 : 0 < Real.log (1 / P.h n) := by linarith
    have hJpos := P.Jmat_diag_pos hcD n 1
    have hJ := P.J11_le_log hcD n
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [show Q.h n = P.h n from rfl, mul_pow, sq_abs, sq_abs, normD_inv_sq _ hJpos, inv_pow, Real.sq_sqrt hℓ0.le, ← div_eq_mul_inv,
      div_le_iff₀ hℓ0]
    have hK : K0 ≤ |K0| * Real.log (1 / P.h n) :=
      (le_abs_self K0).trans (le_mul_of_one_le_right (abs_nonneg _) hℓ)
    have hp2 : 0 ≤ cD / 2 * P.pw ^ 2 := by positivity
    calc P.model.Jmat cD n 1 1 ≤ cD / 2 * (P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) + K0)) := hJ
      _ = cD / 2 * P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) + K0) := by ring
      _ ≤ cD / 2 * P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) + |K0| * Real.log (1 / P.h n)) := by
          gcongr
      _ = _ := by ring
  · congr 1
    simp only [rangePilot, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [P.toMatern_α0_sq har hlt]

/-- **The `α²` coordinate of the pilot is `O_P(1)`, `5 ≤ d ≤ 7`**, from `matern_range_pilot_d5_uncond`
(`α̂² - α₀² = O_P(h^{d/2-2})`) and `J_{h,22} h^{d-4} ≤ C` (`Jmat11_mul_rpow_le`). -/
theorem rangePilot_OP1_d5 (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {cD : ℝ} (hcD : 0 < cD) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) :
    IsBigOP (fun _ : ℕ => ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) atTop
      (fun n ω => (P.rangePilot ar har hlt L K₀ c χ cD n ω).ofLp 1) 1 := by
  set Q := P.toMatern ar har hlt
  set Pm := (P.model.withJNorm cD).toFoldCov.toCovData.toModel A
  have M := Q.gridModel_matern_J1 (by omega) hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have H := Q.matern_range_pilot_d5_uncond hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (Ω := fun _ => Pm.Ω) (Pr := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((Q.compDesign1 L K₀ c χ).n N))))
    (fun N => hasLaw_stage_range M cD A N)
  refine (H.mul_one_of_le (c := fun n => (P.model.normD cD n 1)⁻¹)
    (√(cD / 2 * P.pw ^ 2 * (P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d * (1 + π) ^ ((d : ℝ) - 4)))))
    (Eventually.of_forall fun n => ?_)).congr_norm (Eventually.of_forall fun n ω => ?_)
  · have hhn := P.hh n
    have hJpos := P.Jmat_diag_pos hcD n 1
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [show Q.h n = P.h n from rfl, mul_pow, sq_abs, sq_abs, normD_inv_sq _ hJpos, ← Real.rpow_natCast (P.h n ^ _) 2,
      ← Real.rpow_mul hhn.le, show ((d : ℝ) / 2 - 2) * ((2 : ℕ) : ℝ) = (d : ℝ) - 4 by push_cast; ring]
    exact P.Jmat11_mul_rpow_le hd5 hcD n
  · congr 1
    simp only [rangePilot, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [P.toMatern_α0_sq har hlt]

end RangeParams

end MLEJets.Bridge.MaternRange

namespace MLEJets.Bridge.MaternRange

open MLEJets.Bridge.MaternGrid

namespace RangeParams

/-- **`cor:matern`(b), one-step part, `d = 4`, known `ν`, with the companion pilot.** On the Matérn grid model with
`ϑ = (log(C_νφ), α²)` both jet coordinates, the one-step estimator from the companion's two-function spectral-moment
estimator (reference range `0 < α_r < α₀`, `rangePilot`), with the exact or the Whittle information at the pilot,
satisfies the efficient expansion and `T ⇒ N(0, 1)` in the scale `Δ_h = diag(J_h)^{-1/2}`
(`J_{h,22} ≥ c log(1/h)`). `range_onestep_d4` needed `P3OP` of its pilot; here it is proved
(`rangePilot_OP0`, `rangePilot_OP1_d4`). What remains are the design conditions on the taper `χ` and the grid. -/
theorem range_onestep_d4_companion (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {ar : ℝ} (har : 0 < ar) (hlt : ar < √(P.ϑ0.ofLp 1)) {L K₀ c : ℝ} {χ : Freq 4 → ℝ}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := P.rangePilot ar har hlt L K₀ c χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro cD M' Pm ut Ihat T hI hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hOP : P3OP (Pm.QM Pm.η0) ut := p3OP_of_coords
    (rangePilot_OP0 le_rfl (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid hcD _)
    (rangePilot_OP1_d4 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid hcD _)
  exact P.range_onestep_d4 hN A hDm hDd hDd0 hDf hgrid hh0 nobs ut Ihat T hOP hI hT

/-- **`cor:matern`(c), one-step part, `5 ≤ d ≤ 7`, known `ν`, with the companion pilot**: the one-step estimator
from the companion's two-function spectral-moment estimator is efficient, `⇒ N(0, Γ₂⁻¹)` with `Γ₂` the `(τ, a)`
block of the normalised Gram matrix `gramLim d β`; in particular `α²` is learned at rate `Δ_{h,22} ≍ h^{d/2-2}`.
No pilot hypothesis remains (`rangePilot_OP0`, `rangePilot_OP1_d5`). -/
theorem range_onestep_d5_companion {d : ℕ} (P : RangeParams d) (hd5 : 5 ≤ d) (hd7 : d ≤ 7) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {ar : ℝ} (har : 0 < ar) (hlt : ar < √(P.ϑ0.ofLp 1)) {L K₀ c : ℝ} {χ : Freq d → ℝ}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := P.rangePilot ar har hlt L K₀ c χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (gram2 d P.pw)⁻¹)) := by
  intro cD M' Pm ut Ihat T hI hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hOP : P3OP (Pm.QM Pm.η0) ut := p3OP_of_coords
    (rangePilot_OP0 (by omega) hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid hcD _)
    (rangePilot_OP1_d5 hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid hcD _)
  exact P.range_onestep_d5 hd5 hN A hDm hDd hDd0 hDf hgrid hh0 nobs ut Ihat T hOP hI hT

end RangeParams

end MLEJets.Bridge.MaternRange
