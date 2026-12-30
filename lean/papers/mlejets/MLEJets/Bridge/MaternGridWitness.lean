import MLEJets.Bridge.P3ProfGridL2
import MLEJets.Bridge.P3BvmGridL2
import MLEJets.Bridge.P3BvmRemlGridL2
import MLEJets.Bridge.P1MainWitness

/-!
# A satisfiability witness for the Matérn grid statements

Concrete data on which **every hypothesis** of `MaternParams.matern_grid_b`, `matern_grid_reml`, `matern_grid_prof`,
`matern_grid_bvm` and `matern_grid_bvm_reml` holds, for every `1 ≤ d ≤ 3`:

* `gridParams d`: `ν = 1` (known), `ϑ₀ = 0`, `U = (-1,1)`, nuisance (range) ball `H = [1,3]` around `α₀ = 2`
  (as `maternParams_nonempty`), and the **full grid design** `T_h = D ∩ hℤ^d` of `D = [0,1]^d` with `h = 1/(n+1)`
  (`(n+2)^d` points, enumerated through `Fintype.piFinset`);
* `cubeD d = [0,1]^d`: measurable, bounded, `|D̄| > 0`, `|∂D| = 0` (`Convex.addHaar_frontier`);
* an unknown constant mean: `Xₙ = 1` (one regressor), contrasts `e_j - e_last` (`constContr`), spanning `{v : 1ᵀv = 0}`;
* the box `[-1/2, 1/2] ∋ ϑ₀` inside `U`.

`gridWitness_hyps` collects all the hypotheses.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open MaternGrid

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Constant mean: regressors and contrasts -/

lemma constContr_transpose_mul (K : ℕ) :
    (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin (K + 1)) (Fin 1) ℝ)ᵀ * constContr K = 0 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
  rw [Fin.sum_univ_castSucc]
  simp [constContr_castSucc, constContr_last]

/-- The contrasts `e_j - e_last` span `{v : 1ᵀv = 0}`. -/
lemma constContr_span (K : ℕ) :
    LinearMap.range (constContr K).mulVecLin =
      LinearMap.ker (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin (K + 1)) (Fin 1) ℝ)ᵀ.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    rw [mulVec_mulVec, constContr_transpose_mul, zero_mulVec]
  · intro hv
    have h0 := congrFun hv 0
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, one_mul, Pi.zero_apply] at h0
    rw [Fin.sum_univ_castSucc] at h0
    refine ⟨fun j => v j.castSucc, funext fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [mulVec, dotProduct, constContr_last, neg_one_mul, Finset.sum_neg_distrib]
      linarith
    | cast i =>
      simp [mulVec, dotProduct, constContr_castSucc]

lemma constReg_injective (K : ℕ) :
    Function.Injective (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin (K + 1)) (Fin 1) ℝ).mulVec := by
  intro v w h
  funext i
  rw [Subsingleton.elim i 0]
  have := congrFun h 0
  simpa [Matrix.mulVec, dotProduct] using this

/-! ### The cube `[0,1]^d` -/

/-- `D = [0,1]^d`. -/
def cubeD (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x.ofLp i ∈ Icc (0 : ℝ) 1}

lemma cubeD_eq : cubeD d = ⋂ i, (fun x : E => x.ofLp i) ⁻¹' Icc 0 1 := by
  ext x; simp [cubeD]

lemma cubeD_isClosed : IsClosed (cubeD d) := by
  rw [cubeD_eq]
  exact isClosed_iInter fun i => isClosed_Icc.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

lemma cubeD_convex : Convex ℝ (cubeD d) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [mem_Icc] at hxi hyi ⊢
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

lemma cubeD_bounded : Bornology.IsBounded (cubeD d) := by
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := Real.sqrt d)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have := hx i
        rw [Real.norm_eq_abs, sq_abs]
        simp only [mem_Icc] at this
        nlinarith
    _ = d := by simp

lemma cubeD_vol_pos : 0 < (volume (closure (cubeD d))).toReal := by
  rw [cubeD_isClosed.closure_eq]
  set c : E := WithLp.toLp 2 (fun _ => 1 / 2)
  have hball : Metric.ball c (1 / 2) ⊆ cubeD d := fun y hy i => by
    have h := (norm_le_pi_norm (y - c).ofLp i).trans (by simpa using norm_le_norm_toLp (y - c).ofLp)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h' : |y.ofLp i - 1 / 2| < 1 / 2 := by
      have := h.trans_lt hy
      simpa [c, Real.norm_eq_abs] using this
    rw [abs_lt] at h'
    exact ⟨by linarith, by linarith⟩
  refine ENNReal.toReal_pos ?_ cubeD_bounded.measure_lt_top.ne
  exact ((Metric.measure_ball_pos volume c (by norm_num)).trans_le (measure_mono hball)).ne'

lemma cubeD_frontier : volume (frontier (cubeD d)) = 0 := cubeD_convex.addHaar_frontier volume

/-! ### The full grid design of `[0,1]^d` -/

/-- The integer points `k ∈ {0,…,n+1}^d` (`h k ∈ [0,1]^d` for `h = 1/(n+1)`). -/
def gridIdx (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (n + 1)

lemma gridIdx_card_pos (n : ℕ) : 0 < (gridIdx d n).card :=
  Finset.card_pos.2 ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩⟩

/-- `Nₙ - 1`. -/
def gridK (d n : ℕ) : ℕ := (gridIdx d n).card - 1

lemma gridK_succ (n : ℕ) : gridK d n + 1 = (gridIdx d n).card :=
  Nat.sub_add_cancel (gridIdx_card_pos n)

/-- The enumeration of the grid indices. -/
noncomputable def gridM (d n : ℕ) (j : Fin (gridK d n + 1)) : Fin d → ℤ :=
  ((gridIdx d n).equivFin.symm (Fin.cast (gridK_succ n) j)).1

lemma gridM_mem (n : ℕ) (j : Fin (gridK d n + 1)) : gridM d n j ∈ gridIdx d n :=
  ((gridIdx d n).equivFin.symm (Fin.cast (gridK_succ n) j)).2

lemma gridM_injective (n : ℕ) : Function.Injective (gridM d n) := fun i j h =>
  Fin.cast_injective _ ((gridIdx d n).equivFin.symm.injective (Subtype.val_injective h))

lemma gridM_surj (n : ℕ) {k : Fin d → ℤ} (hk : k ∈ gridIdx d n) : ∃ j, gridM d n j = k :=
  ⟨Fin.cast (gridK_succ n).symm ((gridIdx d n).equivFin ⟨k, hk⟩), by simp [gridM]⟩

/-- **The Matérn grid parameters of the witness**: those of `maternParams_nonempty` (`ν = 1`, `ϑ₀ = 0`,
`U = (-1,1)`, `H = [1,3]`, `α₀ = 2`) with the full grid of `[0,1]^d`, `h = 1/(n+1)`. -/
noncomputable def gridParams (d : ℕ) : MaternParams d :=
  { ν := 1, ν_pos := one_pos, ϑ0 := 0, η0 := WithLp.toLp 2 (fun _ => 2), c := WithLp.toLp 2 (fun _ => 2),
    ρ := 1, ρ' := 3 / 2, ρ_pos := one_pos, ρ_lt := by norm_num, ρ'_lt := by simp; norm_num,
    η0_mem := Metric.mem_closedBall_self zero_le_one, L := -1, R := 1, L_lt := by simp, lt_R := by simp,
    N := fun n => gridK d n + 1, h := fun n => 1 / ((n : ℝ) + 1), m := gridM d, Δ := fun _ _ => 1,
    Δ_pos := fun _ _ => one_pos, hh := fun n => by positivity,
    hh1 := fun n => by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith,
    hm := gridM_injective }

lemma gridParams_hgrid (n : ℕ) (k : Fin d → ℤ) :
    (gridParams d).h n • zE k ∈ cubeD d ↔ ∃ j, (gridParams d).m n j = k := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show (1 / ((n : ℝ) + 1)) • zE k ∈ cubeD d ↔ ∃ j, gridM d n j = k
  have e : ∀ i, ((1 / ((n : ℝ) + 1)) • zE k).ofLp i = (k i : ℝ) / ((n : ℝ) + 1) := fun i => by
    simp [zE, div_eq_inv_mul]
  constructor
  · intro h
    refine gridM_surj n (Fintype.mem_piFinset.2 fun i => ?_)
    have hi := h i
    rw [e i, mem_Icc, le_div_iff₀ hn, div_le_one hn] at hi
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · exact_mod_cast (show (0 : ℝ) ≤ k i by linarith)
    · exact_mod_cast (show (k i : ℝ) ≤ (n : ℝ) + 1 by linarith)
  · rintro ⟨j, rfl⟩ i
    have hm := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (gridM_mem n j) i)
    rw [e i, mem_Icc, le_div_iff₀ hn, div_le_one hn]
    have h1 : (0 : ℝ) ≤ gridM d n j i := by exact_mod_cast hm.1
    have h2 : (gridM d n j i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm.2
    constructor <;> linarith

lemma gridParams_h0 : Tendsto (gridParams d).h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Trivial atoms (the Matérn statements overwrite them by the `L²` atoms). -/
def trivAtoms (q r : ℕ) (N : ℕ → ℕ) : P3Atoms q r N :=
  { Lreml := fun _ _ _ _ => 0, specLo := fun _ _ _ => 0, specHi := fun _ _ _ => 0, sigR := fun _ _ _ => 0,
    sigD := fun _ _ _ _ => 0, bessel := fun _ => True, envL2 := fun _ _ => 0, envL4 := fun _ _ => 0,
    envSup := fun _ _ _ => 0, lowFreq := fun _ _ => True, envE := fun _ _ _ => True, nuis1 := fun _ _ _ => True,
    nuis2 := fun _ _ _ => True, baseB := fun _ => True }

/-- **Every hypothesis of the Matérn grid statements holds on the witness** (`1 ≤ d ≤ 3` is the only condition on
`d`, the one of the statements): `Nₙ > 0`; `D = [0,1]^d` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`; the grid
identity `hₙk ∈ D ↔ k ∈ range mₙ`; the box `(-1/2, 1/2)` around `ϑ₀ = 0` strictly inside `U = (-1,1)`; `hₙ → 0`;
the constant-mean regressor `Xₙ = 1` injective, the contrasts spanning `{v : Xₙᵀv = 0}`, `kₙ + 1 = Nₙ`. With
`A := trivAtoms 1 1 (gridParams d).N` and any `nobs`, these are all the hypotheses of `matern_grid_b`,
`matern_grid_reml`, `matern_grid_prof`, `matern_grid_bvm`, `matern_grid_bvm_reml` (see `gridWitness_apply`). -/
theorem gridWitness_hyps :
    let P := gridParams d
    (∀ n, 0 < P.N n) ∧ MeasurableSet (cubeD d) ∧ Bornology.IsBounded (cubeD d) ∧
    0 < (volume (closure (cubeD d))).toReal ∧ volume (frontier (cubeD d)) = 0 ∧
    (∀ n (k : Fin d → ℤ), P.h n • zE k ∈ cubeD d ↔ ∃ j, P.m n j = k) ∧
    (∀ b, (fun _ => (-1 / 2 : ℝ)) b < P.ϑ0.ofLp b) ∧ (∀ b, P.ϑ0.ofLp b < (fun _ => (1 / 2 : ℝ)) b) ∧
    P.L < (fun _ : Fin 1 => (-1 / 2 : ℝ)) 0 ∧ (fun _ : Fin 1 => (1 / 2 : ℝ)) 0 < P.R ∧ Tendsto P.h atTop (𝓝 0) ∧
    (∀ n, Function.Injective (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin (P.N n)) (Fin 1) ℝ).mulVec) ∧
    (∀ n, LinearMap.range (constContr (gridK d n)).mulVecLin =
      LinearMap.ker (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin (P.N n)) (Fin 1) ℝ)ᵀ.mulVecLin) ∧
    (∀ n, gridK d n + 1 = P.N n) := by
  intro P
  refine ⟨fun n => Nat.succ_pos _, cubeD_isClosed.measurableSet, cubeD_bounded, cubeD_vol_pos, cubeD_frontier,
    gridParams_hgrid, fun b => ?_, fun b => ?_, ?_, ?_, gridParams_h0, fun n => constReg_injective _,
    fun n => constContr_span _, fun n => rfl⟩
  · show (-1 / 2 : ℝ) < (0 : P3Vec 1).ofLp b; simp; norm_num
  · show (0 : P3Vec 1).ofLp b < 1 / 2; simp
  · show (-1 : ℝ) < -1 / 2; norm_num
  · show (1 / 2 : ℝ) < 1; norm_num

end MLEJets.Bridge
