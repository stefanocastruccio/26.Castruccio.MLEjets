import MLEJets.LowerPaper

/-!
# A concrete witness for `gd-cor:universal`: the Matérn family in `d = 4` on the unit cube

* `maternFam α β u ω = e^{u₁}(α e^{u₀/α} + |ω|²)^{-β}`: the Matérn spectral family with log-scale `τ = u₁` and range
  parameter `α(u₀) = α e^{u₀/α}` (a chart of `α ∈ (0,∞)` with `α'(0) = 1`), so `∂_{u₀}log f|₀ = -β/(α+|ω|²) = s_a`,
  `∂_{u₁}log f = 1 = s_τ` (`maternScore α β`, the same `β` as the exponent of `f₀`).
* `cubeDesign`: `n` distinct points in `D = [0,1]^d`: the centred grid `((g+½)/m)_g` of the largest `m` with
  `m^d ≤ n` plus `n − m^d` points on the diagonal below `1/(2m)`; fill distance `≤ √d/(2m) ≤ √d n^{-1/d}`
  (`assDesign_cube`).
* `maternP1`: the `P1CovData` (`d = 4`, `q = 2`, `N = ℝ` unused) with `f₀ = (α+|ω|²)^{-β}`, `β > 2`.
* `gd_cor_universal_matern_witness`: every hypothesis of `gd_cor_universal_paper` discharged;
  `(I_n)_aa/log n`, `I^eff_n/log n` → `β²/(64π²)` (`|D| = 1`, `|S³| = Vd 4 = 2π²`), also for the Fisher information
  field.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean

/-! ### The Matérn family -/

local notation "E4" => EuclideanSpace ℝ (Fin 4)

lemma maternDens_pos {d : ℕ} {α : ℝ} (hα : 0 < α) (ν : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    0 < maternDens α ν ω := Real.rpow_pos_of_pos (by positivity) _

lemma maternDens_continuous {d : ℕ} {α : ℝ} (hα : 0 < α) (ν : ℝ) :
    Continuous (maternDens (d := d) α ν) := by
  unfold maternDens
  refine (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω => Or.inl ?_
  have : 0 < α + ‖ω‖ ^ 2 := by positivity
  exact this.ne'

lemma maternDens_integrable {d : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : (d : ℝ) < 2 * ν) :
    Integrable (maternDens (d := d) α ν) := by
  obtain ⟨c, C, -, hb⟩ := (maternBoundaryDensity hα hν).bounds
  have hi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(2 * ν))) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hν)
  refine (hi.const_mul C).mono' (maternDens_continuous hα ν).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (maternDens_pos hα ν ω)]
  exact (hb ω).2

/-- The Matérn spectral family in local coordinates `u = (u₀, u₁)`: `e^{u₁}(α e^{u₀/α} + |ω|²)^{-β}`. -/
def maternFam (α β : ℝ) (u : Fin 2 → ℝ) (ω : E4) : ℝ :=
  Real.exp (u 1) * maternDens (α * Real.exp (u 0 / α)) β ω

lemma maternFam_zero (α β : ℝ) : maternFam α β 0 = maternDens α β := by
  funext ω; simp [maternFam]

lemma maternFam_pos {α : ℝ} (hα : 0 < α) (β : ℝ) (u : Fin 2 → ℝ) (ω : E4) : 0 < maternFam α β u ω :=
  mul_pos (Real.exp_pos _) (maternDens_pos (by positivity) _ _)

/-- **The Matérn Part 1 covariance data on a design** (`d = 4`, `N = ℝ` unused). -/
def maternP1 {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E4) :
    Bridge.P1CovData 2 ℝ 4 where
  K := K
  x := x
  η0 := 0
  F _ u _ := maternFam α β u
  f0 := maternDens α β
  F_zero _ := maternFam_zero α β
  f0_pos := maternDens_pos hα β
  f0_meas := (maternDens_continuous hα β).measurable
  F_int _ u _ := (maternDens_integrable (α := α * Real.exp (u 0 / α)) (by positivity)
    (by push_cast; linarith)).const_mul _
  F_meas _ u _ := (maternDens_continuous (α := α * Real.exp (u 0 / α)) (by positivity) β).measurable.const_mul _

/-! ### The derivative symbols of the Matérn family -/

/-- `r_u(ω) = f_u(ω)/f₀(ω) − 1`. -/
def maternG (α β : ℝ) (ω : E4) (v : Fin 2 → ℝ) : ℝ := maternFam α β v ω / maternDens α β ω - 1

/-- The derivative symbols `DrE(u)(ω) = ∂_u r_u(ω)` (Fréchet derivative). -/
def maternDrE (α β : ℝ) : ℕ → (Fin 2 → ℝ) → ℝ → E4 → ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  fun _ u _ ω => fderiv ℝ (maternG α β ω) u

lemma maternG_diff {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : E4) : Differentiable ℝ (maternG α β ω) := by
  intro v
  have hb : 0 < α * Real.exp (v 0 / α) + ‖ω‖ ^ 2 := by positivity
  unfold maternG maternFam maternDens
  fun_prop (disch := exact Or.inl hb.ne')

lemma maternDrE_line {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : E4) (a : Fin 2) (t : ℝ) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => maternG α β ω (s • Pi.single a 1)) D t) :
    fderiv ℝ (maternG α β ω) (t • Pi.single a 1) (Pi.single a 1) = D := by
  have h1 := (maternG_diff hα β ω (t • Pi.single a 1)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const (Pi.single a (1 : ℝ) : Fin 2 → ℝ))
  simp only [id, one_smul] at h1
  exact h1.unique hD

/-- The `u₀`-line: `∂_t r_{te₀} = e^{t/α}(−β)(αe^{t/α}+|ω|²)^{-β-1}/f₀`. -/
lemma maternG_line0 {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => maternG α β ω (s • Pi.single 0 1))
      (Real.exp (t / α) * (-β) * (α * Real.exp (t / α) + ‖ω‖ ^ 2) ^ (-β - 1) / maternDens α β ω) t := by
  have hh : HasDerivAt (fun s : ℝ => α * Real.exp (s / α) + ‖ω‖ ^ 2) (Real.exp (t / α)) t := by
    have := (((hasDerivAt_id t).div_const α).exp.const_mul α).add_const (‖ω‖ ^ 2)
    simp only [id] at this
    convert this using 1
    field_simp
  have hp := hh.rpow_const (p := -β) (Or.inl (by positivity))
  have hq := (hp.div_const (maternDens α β ω)).sub_const 1
  convert hq using 1
  · funext s
    simp [maternG, maternFam, maternDens]

/-- The `u₁`-line: `r_{te₁} = e^t − 1`. -/
lemma maternG_line1 {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => maternG α β ω (s • Pi.single 1 1)) (Real.exp t) t := by
  have hf := maternDens_pos (d := 4) hα β ω
  convert (Real.hasDerivAt_exp t).sub_const 1 using 1
  funext s
  simp [maternG, maternFam, hf.ne']

lemma maternDrE_zero {α : ℝ} (hα : 0 < α) (β : ℝ) (n : ℕ) (η : ℝ) (b : Fin 2) (ω : E4) :
    maternDrE α β n 0 η ω (Pi.single b 1) = maternScore α β b ω := by
  have hf := maternDens_pos (d := 4) hα β ω
  have e0 : (0 : Fin 2 → ℝ) = (0 : ℝ) • Pi.single b 1 := by simp
  simp only [maternDrE]
  rw [e0]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · rw [maternDrE_line hα β ω 0 0 (maternG_line0 hα β ω 0)]
    have hx : 0 < α + ‖ω‖ ^ 2 := by positivity
    simp only [zero_div, Real.exp_zero, mul_one, one_mul, maternDens] at hf ⊢
    rw [Real.rpow_sub hx, Real.rpow_one]
    show -β * ((α + ‖ω‖ ^ 2) ^ (-β) / (α + ‖ω‖ ^ 2)) / (α + ‖ω‖ ^ 2) ^ (-β) = -β / (α + ‖ω‖ ^ 2)
    field_simp
  · rw [maternDrE_line hα β ω 1 0 (maternG_line1 hα β ω 0)]
    simp [maternScore]

lemma maternScore_measurable (α β : ℝ) (b : Fin 2) : Measurable (maternScore α β b) := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · show Measurable fun ω : E4 => -β / (α + ‖ω‖ ^ 2)
    fun_prop
  · exact measurable_const

/-- **Domination** of `|∂_{u_a}r_{teₐ}|f₀` for `|t| < 1` by an integrable function. -/
lemma maternDrE_dom {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) (n : ℕ) (η : ℝ) (a : Fin 2) :
    ∃ ε > 0, ∃ b : E4 → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |maternDrE α β n (t • Pi.single a 1) η ω (Pi.single a 1)| * maternDens α β ω ≤ b ω := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · set c : ℝ := β * Real.exp (1 / α) * Real.exp (-1 / α) ^ (-β - 1)
    refine ⟨1, one_pos, fun ω => c * maternDens α (β + 1) ω,
      (maternDens_integrable hα (by push_cast; linarith)).const_mul c, fun ω t ht => ?_⟩
    have hf := maternDens_pos (d := 4) hα β ω
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    simp only [maternDrE]
    rw [maternDrE_line hα β ω 0 t (maternG_line0 hα β ω t)]
    set r := ‖ω‖ ^ 2
    have hr : 0 ≤ r := by positivity
    have hh : 0 < α * Real.exp (t / α) + r := by positivity
    have e1 : |Real.exp (t / α) * (-β) * (α * Real.exp (t / α) + r) ^ (-β - 1) / maternDens α β ω| *
        maternDens α β ω = β * Real.exp (t / α) * (α * Real.exp (t / α) + r) ^ (-β - 1) := by
      rw [abs_div, abs_of_pos hf, div_mul_cancel₀ _ hf.ne', abs_mul, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : (0 : ℝ) < β),
        abs_of_pos (Real.rpow_pos_of_pos hh _)]
      ring
    rw [e1]
    have hexp1 : Real.exp (t / α) ≤ Real.exp (1 / α) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht.2.le hα.le)
    have hexp2 : Real.exp (-1 / α) ≤ Real.exp (t / α) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht.1.le hα.le)
    have hle1 : Real.exp (-1 / α) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le
    have hlo : Real.exp (-1 / α) * (α + r) ≤ α * Real.exp (t / α) + r := by
      nlinarith [Real.exp_pos (-1 / α)]
    have hpow : (α * Real.exp (t / α) + r) ^ (-β - 1) ≤ (Real.exp (-1 / α) * (α + r)) ^ (-β - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity)] at hpow
    have hm : maternDens (d := 4) α (β + 1) ω = (α + r) ^ (-β - 1) := by
      simp only [maternDens, r]; congr 1; ring
    rw [hm]
    have hb0 : (0 : ℝ) ≤ β := by linarith
    calc β * Real.exp (t / α) * (α * Real.exp (t / α) + r) ^ (-β - 1)
        ≤ β * Real.exp (1 / α) * (Real.exp (-1 / α) ^ (-β - 1) * (α + r) ^ (-β - 1)) := by
          gcongr
      _ = c * (α + r) ^ (-β - 1) := by simp only [c]; ring
  · refine ⟨1, one_pos, fun ω => Real.exp 1 * maternDens α β ω,
      (maternDens_integrable hα (by push_cast; linarith)).const_mul _, fun ω t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    simp only [maternDrE]
    rw [maternDrE_line hα β ω 1 t (maternG_line1 hα β ω t), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht.2.le) (maternDens_pos hα β ω).le

/-! ### A design on the unit cube satisfying `ass:design` -/

section Cube

variable {d : ℕ}

/-- The closed unit cube `[0,1]^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- The largest `m ≤ n` with `m^d ≤ n`. -/
def cubeM (d n : ℕ) : ℕ := Nat.findGreatest (fun m => m ^ d ≤ n) n

lemma cubeM_pow_le (hd : 0 < d) (n : ℕ) : cubeM d n ^ d ≤ n :=
  Nat.findGreatest_spec (P := fun m => m ^ d ≤ n) (Nat.zero_le n) (by simp [zero_pow hd.ne'])

lemma cubeM_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cubeM d n :=
  Nat.le_findGreatest (P := fun m => m ^ d ≤ n) hn (by simpa using hn)

lemma lt_cubeM_succ_pow (hd : 0 < d) (n : ℕ) : n < (cubeM d n + 1) ^ d := by
  by_cases h : cubeM d n + 1 ≤ n
  · have := Nat.findGreatest_is_greatest (P := fun m => m ^ d ≤ n) (Nat.lt_succ_self _) h
    exact Nat.lt_of_not_le this
  · push Not at h
    exact lt_of_lt_of_le h (Nat.le_self_pow hd.ne' _)

/-- The cube design: the centred grid `((g+½)/m)_g`, `g ∈ {0,…,m−1}^d`, then `n − m^d` points
`(k/(2m(n+1)))(1,…,1)` on the diagonal below the grid. -/
def cubePt (d n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if h : (j : ℕ) < cubeM d n ^ d then
    WithLp.toLp 2 fun i => (((finFunctionFinEquiv.symm ⟨j, h⟩ : Fin d → Fin (cubeM d n)) i : ℝ) + 1 / 2) /
      cubeM d n
  else WithLp.toLp 2 fun _ => ((j : ℝ) - (cubeM d n : ℝ) ^ d) / (2 * cubeM d n * (n + 1))

lemma cubePt_grid {n : ℕ} (j : Fin n) (h : (j : ℕ) < cubeM d n ^ d) (i : Fin d) :
    cubePt d n j i = (((finFunctionFinEquiv.symm ⟨j, h⟩ : Fin d → Fin (cubeM d n)) i : ℝ) + 1 / 2) /
      cubeM d n := by
  simp [cubePt, h]

lemma cubePt_extra {n : ℕ} (j : Fin n) (h : ¬ (j : ℕ) < cubeM d n ^ d) (i : Fin d) :
    cubePt d n j i = ((j : ℝ) - (cubeM d n : ℝ) ^ d) / (2 * cubeM d n * (n + 1)) := by
  simp [cubePt, h]

lemma grid_coord_ge {m : ℕ} (hm : 0 < m) (g : Fin m) : 1 / (2 * (m : ℝ)) ≤ ((g : ℝ) + 1 / 2) / m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) this]
  nlinarith [(by positivity : (0 : ℝ) ≤ g)]

lemma extra_coord_bounds {n : ℕ} (j : Fin n) (h : ¬ (j : ℕ) < cubeM d n ^ d) :
    0 ≤ ((j : ℝ) - (cubeM d n : ℝ) ^ d) / (2 * cubeM d n * (n + 1)) ∧
      ((j : ℝ) - (cubeM d n : ℝ) ^ d) / (2 * cubeM d n * (n + 1)) < 1 / (2 * (cubeM d n : ℝ)) := by
  have hn : 1 ≤ n := by have := j.2; omega
  have hm : (1 : ℝ) ≤ cubeM d n := by exact_mod_cast cubeM_pos hn
  have hj : ((cubeM d n : ℝ)) ^ d ≤ (j : ℝ) := by exact_mod_cast (not_lt.1 h)
  have hjn : (j : ℝ) < n := by exact_mod_cast j.2
  have hp : (0 : ℝ) ≤ (cubeM d n : ℝ) ^ d := by positivity
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma cubePt_injective (hd : 0 < d) (n : ℕ) : Function.Injective (cubePt d n) := by
  intro j k hjk
  have hc : ∀ i, cubePt d n j i = cubePt d n k i := fun i => by rw [hjk]
  set i0 : Fin d := ⟨0, hd⟩
  have hn : 1 ≤ n := by have := j.2; omega
  have hm0 : 0 < cubeM d n := cubeM_pos hn
  have hm : (0 : ℝ) < cubeM d n := by exact_mod_cast hm0
  by_cases hj : (j : ℕ) < cubeM d n ^ d <;> by_cases hk : (k : ℕ) < cubeM d n ^ d
  · have hg : (finFunctionFinEquiv.symm ⟨j, hj⟩ : Fin d → Fin (cubeM d n)) =
        finFunctionFinEquiv.symm ⟨k, hk⟩ := by
      funext i
      have := hc i
      rw [cubePt_grid j hj, cubePt_grid k hk, div_left_inj₀ hm.ne', add_left_inj] at this
      exact Fin.ext (by exact_mod_cast this)
    have := congrArg Fin.val (finFunctionFinEquiv.symm.injective hg)
    exact Fin.ext this
  · have h1 := hc i0
    rw [cubePt_grid j hj, cubePt_extra k hk] at h1
    have := grid_coord_ge hm0 ((finFunctionFinEquiv.symm ⟨j, hj⟩ : Fin d → Fin (cubeM d n)) i0)
    linarith [(extra_coord_bounds k hk).2]
  · have h1 := hc i0
    rw [cubePt_grid k hk, cubePt_extra j hj] at h1
    have := grid_coord_ge hm0 ((finFunctionFinEquiv.symm ⟨k, hk⟩ : Fin d → Fin (cubeM d n)) i0)
    linarith [(extra_coord_bounds j hj).2]
  · have h1 := hc i0
    rw [cubePt_extra j hj, cubePt_extra k hk, div_left_inj₀ (by positivity), sub_left_inj] at h1
    exact Fin.ext (by exact_mod_cast h1)

lemma cubePt_mem {n : ℕ} (j : Fin n) : cubePt d n j ∈ unitCube d := by
  intro i
  have hn : 1 ≤ n := by have := j.2; omega
  have hm0 : 0 < cubeM d n := cubeM_pos hn
  have hm : (1 : ℝ) ≤ cubeM d n := by exact_mod_cast hm0
  by_cases hj : (j : ℕ) < cubeM d n ^ d
  · rw [cubePt_grid j hj]
    set g := (finFunctionFinEquiv.symm ⟨j, hj⟩ : Fin d → Fin (cubeM d n)) i
    have hg : (g : ℝ) + 1 ≤ cubeM d n := by exact_mod_cast g.2
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith
  · rw [cubePt_extra j hj]
    obtain ⟨h0, h1⟩ := extra_coord_bounds j hj
    refine ⟨h0, h1.le.trans ?_⟩
    rw [div_le_one (by positivity)]; linarith

/-- Every point of the cube is within `√d/(2m)` of a grid point. -/
lemma exists_cubePt_near (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCube d) :
    ∃ j : Fin n, dist z (cubePt d n j) ≤ √d / (2 * cubeM d n) := by
  set m := cubeM d n
  have hm0 : 0 < m := cubeM_pos hn
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  let g : Fin d → Fin m := fun i => ⟨min ⌊z i * m⌋₊ (m - 1), by omega⟩
  have hgz : ∀ i, |z i - ((g i : ℝ) + 1 / 2) / m| ≤ 1 / (2 * m) := by
    intro i
    obtain ⟨hz0, hz1⟩ := hz i
    set y := z i * m
    have hy0 : 0 ≤ y := by positivity
    have hym : y ≤ m := by simpa [y] using mul_le_mul_of_nonneg_right hz1 hm.le
    have hlo : ((g i : ℕ) : ℝ) ≤ y := by
      show ((min ⌊y⌋₊ (m - 1) : ℕ) : ℝ) ≤ y
      exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hy0)
    have hhi : y ≤ ((g i : ℕ) : ℝ) + 1 := by
      show y ≤ ((min ⌊y⌋₊ (m - 1) : ℕ) : ℝ) + 1
      rcases le_total ⌊y⌋₊ (m - 1) with h | h
      · rw [min_eq_left h]; exact (Nat.lt_floor_add_one y).le
      · rw [min_eq_right h, Nat.cast_sub (by omega)]; push_cast; linarith
    have e : z i - ((g i : ℝ) + 1 / 2) / m = (y - ((g i : ℝ) + 1 / 2)) / m := by
      simp only [y]; field_simp
    rw [e, abs_div, abs_of_pos hm, div_le_div_iff₀ hm (by positivity)]
    have h := abs_le.2 (⟨by linarith, by linarith⟩ : -(1 / 2 : ℝ) ≤ y - ((g i : ℝ) + 1 / 2) ∧
      y - ((g i : ℝ) + 1 / 2) ≤ 1 / 2)
    nlinarith
  have hjlt : ((finFunctionFinEquiv g : Fin (m ^ d)) : ℕ) < n :=
    lt_of_lt_of_le (finFunctionFinEquiv g).2 (cubeM_pow_le hd n)
  refine ⟨⟨_, hjlt⟩, ?_⟩
  have hjg : ((⟨_, hjlt⟩ : Fin n) : ℕ) < m ^ d := (finFunctionFinEquiv g).2
  have hpt : ∀ i, cubePt d n ⟨_, hjlt⟩ i = ((g i : ℝ) + 1 / 2) / m := fun i => by
    rw [cubePt_grid _ hjg]
    have : (⟨((⟨_, hjlt⟩ : Fin n) : ℕ), hjg⟩ : Fin (m ^ d)) = finFunctionFinEquiv g := Fin.ext rfl
    rw [this, Equiv.symm_apply_apply]
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i, dist (z i) (cubePt d n ⟨_, hjlt⟩ i) ^ 2 ≤ ∑ _i : Fin d, (1 / (2 * (m : ℝ))) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hpt, Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgz i) 2
  calc √(∑ i, dist (z i) (cubePt d n ⟨_, hjlt⟩ i) ^ 2) ≤ √(∑ _i : Fin d, (1 / (2 * (m : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = √d / (2 * m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring

lemma fillDist_cube_le (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ⊆ unitCube d) : fillDist K (cubePt d n) ≤ √d / (2 * cubeM d n) := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, hj⟩ := exists_cubePt_near hd hn (hK hz)
  exact (ciInf_le (Finite.bddBelow_range _) j).trans hj

/-- `n^{1/d} ≤ 2m`. -/
lemma rpow_inv_le_two_cubeM (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * cubeM d n := by
  have hm : (1 : ℝ) ≤ cubeM d n := by exact_mod_cast cubeM_pos (d := d) hn
  have hlt : (n : ℝ) ^ (1 / (d : ℝ)) < cubeM d n + 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ((cubeM d n : ℝ) + 1) ^ d ≤ ((n : ℝ) ^ (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) hcon d
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hd.ne'] at h1
    have h2 : (n : ℝ) < ((cubeM d n : ℝ) + 1) ^ d := by exact_mod_cast lt_cubeM_succ_pow hd n
    linarith
  linarith

/-- **`ass:design` for the cube design**: `h_n(K) ≤ √d n^{-1/d} = n^{-1/d + log√d/log n}`. -/
theorem assDesign_cube (hd : 0 < d) : AssDesign (unitCube d) (cubePt d) := by
  intro K _ hK
  refine ⟨fun n => Real.log √d / Real.log n,
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hnr
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine (fillDist_cube_le hd hn1 (hK.trans interior_subset)).trans ?_
  rw [Real.rpow_add (by positivity), Real.rpow_neg (by positivity)]
  have e : (n : ℝ) ^ (Real.log √d / Real.log n) = √d := by
    rw [Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hlog.ne', Real.exp_log hsd]
  rw [e, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hsd.le (by positivity) (rpow_inv_le_two_cubeM hd hn1)

lemma unitCube_convex : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  obtain ⟨hx0, hx1⟩ := hx i
  obtain ⟨hy0, hy1⟩ := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · positivity
  · nlinarith

lemma unitCube_eq : unitCube d = (WithLp.ofLp) ⁻¹' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
  ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]

lemma unitCube_closed : IsClosed (unitCube d) := by
  rw [unitCube_eq]
  exact (isClosed_set_pi fun _ _ => isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)

lemma unitCube_bounded : Bornology.IsBounded (unitCube d) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√d, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        obtain ⟨h0, h1⟩ := hx i
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
    _ = d := by simp

lemma unitCube_volume : (volume (closure (unitCube d))).toReal = 1 := by
  rw [unitCube_closed.closure_eq, unitCube_eq,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp

end Cube

/-! ### The witness -/

/-- `|S³| = Vd 4 = 2π²`. -/
lemma Vd_four : Vd 4 = 2 * Real.pi ^ 2 := by
  simp only [Vd, Measure.real]
  rw [EuclideanSpace.volume_ball (Fin 4) 0 1]
  have hG : Real.Gamma ((Fintype.card (Fin 4) : ℝ) / 2 + 1) = 2 := by
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have : √Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [this]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **`gd-cor:universal` for the Matérn model in `d = 4` on the unit cube, every hypothesis discharged.**
`f_u = e^{u₁}(α e^{u₀/α} + |ω|²)^{-β}` (`α > 0`, `β > 2`; `θ_J = u₀` the range coordinate, `u₁ = τ` the
log-scale), the cube design `cubePt 4` (`n` distinct points of `[0,1]⁴`, `ass:design`), `DrE = ∂_u(f_u/f₀ − 1)`.
Then `(I_n)_JJ/log n → β²/(64π²)` and `I^eff_n/log n → β²/(64π²)`, for `Iₙ = ½tr(Σ⁻¹Σ'Σ⁻¹Σ')` and for the
Fisher information field `Iₙ(0,η₀) = E[sc scᵀ]`; in particular `liminf I^eff_n/log n ≥ β²/(64π²)` (the paper's
`|D|β² log n/(64π²)` with `|D| = 1`). -/
theorem gd_cor_universal_matern_witness {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    let κ := β ^ 2 / (64 * Real.pi ^ 2)
    Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => I.infoField n 0 C.η0 0 0 / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) 0 / Real.log n) atTop
        (𝓝 κ) ∧
      κ ≤ liminf (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) 0 / Real.log n) atTop := by
  intro C I κ
  have hβ0 : 0 < β := by linarith
  have H := gd_cor_universal_paper (d := 4) (by norm_num) 0 (maternBoundaryScore hα hβ0) (by positivity)
    (maternScore_even α β) C (maternBoundaryDensity (d := 4) hα (by push_cast; linarith))
    (maternDens_even α β) (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
    (DrE := maternDrE α β) (fun n u η ω => (maternG_diff hα β ω u).hasFDerivAt)
    (fun n η a => by
      have : (fun ω => maternDrE α β n 0 η ω (Pi.single a 1)) = maternScore α β a :=
        funext fun ω => maternDrE_zero hα β n η a ω
      rw [this]; exact maternScore_measurable α β a)
    (fun n η a => maternDrE_dom hα hβ n η a) (fun n b ω => maternDrE_zero hα β n C.η0 b ω)
    unitCube_bounded (unitCube_convex.addHaar_frontier volume) (by rw [unitCube_volume]; norm_num)
    (fun n => rfl) (fun n j => cubePt_mem j) (assDesign_cube (by norm_num))
  have hκ : (volume (closure (unitCube 4))).toReal * β ^ 2 * Vd 4 / (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4) =
      κ := by
    rw [unitCube_volume, Vd_four]
    simp only [κ]
    field_simp
    ring
  simp only [hκ] at H
  exact H

end MLEJets.Part1Lower
