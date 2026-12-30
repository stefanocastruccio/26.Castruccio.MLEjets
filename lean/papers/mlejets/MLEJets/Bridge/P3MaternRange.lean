import MLEJets.Bridge.P3InfoABClosed
import MLEJets.Bridge.P3OneStepL2Paper
import MLEJets.Bridge.P3FoldCovN
import GaussianLean.Elementary.MaternKernelT
import GaussianLean.Lattice.FoldScoreLower
import MLEJets.GridEnvLambda
import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# The Matérn model on grids with the range as a jet coordinate (`d ≥ 4`), known smoothness

`cor:matern`(b),(c) (`paper/sections/part1.tex`): `f = e^{ϑ₁}(ϑ₂ + |ω|²)^{-p}`, `p = ν + d/2`, with `ϑ₁ = log(C_νφ)`
and `ϑ₂ = α²` (the squared range), both jet coordinates (`q = 2`, no nuisance), `γ = (0, 2)` (`∂_{ϑ₂} log f =
-p/(ϑ₂+|ω|²)`). The parameter set is `Θ' = (L₁,R₁) × (L₂,R₂)`, `L₂ > 0`. `2γ₂ = 4 ≤ d`: the boundary order in
`d = 4`, an interior order in `d ≥ 5`.

* `RangeParams`, `RangeParams.model : P3FoldModelAB 2 0 d` (Assumptions A–B on `Θ'`, `s = 2p`).
* `assBC2` (the `C²` clause), `hfω`/`hfω'`, `hgω`/`hgω'` ((A3'), (B2) at `θ₀`), evenness.
* `hC1`: the first part of Assumption C at the boundary order, from the pointwise bound
  `|s_{h,2}(ω)| ≥ κ⁻¹ m_2(ω)` on the cell (`GaussianLean.foldSum_div_ge_cell`).
* **`range_grid_a`**: `thm:grid`(a) on this model for every `d ≥ 4`: `Δ_h(I_h - J_h)Δ_h → 0`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `G_q(y, ω) = e^{y₀}(y₁ + |ω|²)^{-q}` in the coordinates `y ∈ ℝ²`. -/
noncomputable def Gc (q : ℝ) (y : Fin 2 → ℝ) (ω : Fin d → ℝ) : ℝ := exp (y 0) * maternKernelT q (y 1) ω

/-- The `y`-gradient of `G_q`: `∂₀G_q = G_q`, `∂₁G_q = -q G_{q+1}`. -/
lemma hasFDerivAt_Gc (q : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => Gc q y ω)
      (∑ a : Fin 2, (if a = 0 then Gc q y ω else -q * Gc (q + 1) y ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a) y := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).exp
  have h1 := (hasDerivAt_maternKernelT_t q hy ω).comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y)
  have h := h0.mul h1
  unfold Gc
  refine h.congr_fderiv ?_
  ext v
  simp [Fin.sum_univ_two, Gc]
  ring

/-- the derivative along `τ ↦ y + τ e_a` -/
lemma hasDerivAt_Gc_dir (q : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (a : Fin 2) (ω : Fin d → ℝ) :
    HasDerivAt (fun τ : ℝ => Gc q (y + τ • Pi.single a 1) ω)
      (if a = 0 then Gc q y ω else -q * Gc (q + 1) y ω) 0 := by
  have hl : HasDerivAt (fun τ : ℝ => y + τ • (Pi.single a 1 : Fin 2 → ℝ)) (Pi.single a 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Fin 2 → ℝ)).const_add y
  have h := (hasFDerivAt_Gc q hy ω).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
  refine h.congr_deriv ?_
  fin_cases a <;> simp [Fin.sum_univ_two]

lemma Gc_pos (q : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (ω : Fin d → ℝ) : 0 < Gc q y ω :=
  mul_pos (exp_pos _) (maternKernelT_pos q hy ω)

lemma Gc_add_one (q : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (ω : Fin d → ℝ) :
    Gc (q + 1) y ω = Gc q y ω * (y 1 + MaternKernel.sq ω)⁻¹ := by
  unfold Gc; rw [maternKernelT_add_one q hy]; ring

lemma continuousOn_Gc (q : ℝ) (ω : Fin d → ℝ) : ContinuousOn (fun y : Fin 2 → ℝ => Gc q y ω) {y | 0 < y 1} := by
  unfold Gc maternKernelT
  refine (continuous_exp.comp (continuous_apply 0)).continuousOn.mul ?_
  refine ContinuousOn.rpow_const ((continuous_apply 1).add continuous_const).continuousOn fun y hy => Or.inl ?_
  exact (baseT_pos hy ω).ne'

lemma Gc_neg (q : ℝ) (y : Fin 2 → ℝ) (ω : Fin d → ℝ) : Gc q y (-ω) = Gc q y ω := by
  unfold Gc; rw [maternKernelT_neg]

/-- the density `f` and its first and second `ϑ`-derivatives, in the coordinates `ℝ²` -/
noncomputable def dc (p : ℝ) (y : Fin 2 → ℝ) (a : Fin 2) (ω : Fin d → ℝ) : ℝ :=
  if a = 0 then Gc p y ω else -p * Gc (p + 1) y ω

noncomputable def d2c (p : ℝ) (y : Fin 2 → ℝ) (a b : Fin 2) (ω : Fin d → ℝ) : ℝ :=
  if a = 0 then dc p y b ω else -p * (if b = 0 then Gc (p + 1) y ω else -(p + 1) * Gc (p + 1 + 1) y ω)

lemma hasFDerivAt_dc (p : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (a : Fin 2) (ω : Fin d → ℝ) :
    HasFDerivAt (fun y => dc p y a ω)
      (∑ b : Fin 2, d2c p y a b ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) b) y := by
  fin_cases a
  · simpa [dc, d2c] using hasFDerivAt_Gc p hy ω
  · have h := (hasFDerivAt_Gc (p + 1) hy ω).const_mul (-p)
    simp only [dc, d2c, Fin.mk_one, one_ne_zero, ite_false]
    refine h.congr_fderiv ?_
    ext v; simp [Fin.sum_univ_two]; ring


lemma dc_one (p : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (ω : Fin d → ℝ) :
    dc p y 1 ω = -(p * Gc p y ω * (y 1 + MaternKernel.sq ω)⁻¹) := by
  simp only [dc, one_ne_zero, ite_false]; rw [Gc_add_one p hy]; ring

lemma d2c_one_one (p : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) (ω : Fin d → ℝ) :
    d2c p y 1 1 ω = p * (p + 1) * Gc p y ω * (y 1 + MaternKernel.sq ω)⁻¹ * (y 1 + MaternKernel.sq ω)⁻¹ := by
  simp only [d2c, one_ne_zero, ite_false]; rw [Gc_add_one (p + 1) hy, Gc_add_one p hy]; ring

/-- the coordinate projections of `ℝ² × ℝ⁰` -/
noncomputable def prj (i : Fin 2) : P3Vec 2 × P3Vec 0 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : P3Vec 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The parameters of the Matérn grid model with the squared range as a jet coordinate. -/
structure RangeParams (d : ℕ) where
  ν : ℝ
  ν_pos : 0 < ν
  ϑ0 : P3Vec 2
  L1 : ℝ
  R1 : ℝ
  L2 : ℝ
  R2 : ℝ
  L2_pos : 0 < L2
  mem1 : ϑ0.ofLp 0 ∈ Ioo L1 R1
  mem2 : ϑ0.ofLp 1 ∈ Ioo L2 R2
  N : ℕ → ℕ
  h : ℕ → ℝ
  m : ∀ n, Fin (N n) → (Fin d → ℤ)
  Δ : ℕ → Fin 2 → ℝ
  Δ_pos : ∀ n a, 0 < Δ n a
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  hm : ∀ n, Function.Injective (m n)

/-- The hypotheses are satisfiable. -/
lemma rangeParams_nonempty : Nonempty (RangeParams d) :=
  ⟨{ ν := 1, ν_pos := one_pos, ϑ0 := WithLp.toLp 2 ![0, 1], L1 := -1, R1 := 1, L2 := 1 / 2, R2 := 2,
     L2_pos := by norm_num, mem1 := by simp, mem2 := by norm_num,
     N := fun _ => 1, h := fun _ => 1, m := fun _ _ => 0, Δ := fun _ _ => 1, Δ_pos := fun _ _ => one_pos,
     hh := fun _ => one_pos, hh1 := fun _ => le_rfl, hm := fun _ => Function.injective_of_subsingleton _ }⟩

namespace RangeParams

variable (P : RangeParams d)

/-- `p = ν + d/2`. -/
noncomputable def pw : ℝ := P.ν + d / 2

lemma pw_pos : 0 < P.pw := by unfold pw; have := P.ν_pos; positivity

/-- `Θ' = (L₁,R₁) × (L₂,R₂)`. -/
noncomputable def Θ' : Set (P3Vec 2 × P3Vec 0) := prj 0 ⁻¹' Ioo P.L1 P.R1 ∩ prj 1 ⁻¹' Ioo P.L2 P.R2

lemma mem_Θ' {p : P3Vec 2 × P3Vec 0} : p ∈ P.Θ' ↔ p.1.ofLp 0 ∈ Ioo P.L1 P.R1 ∧ p.1.ofLp 1 ∈ Ioo P.L2 P.R2 := by
  simp [Θ', prj]

lemma Θ'_open : IsOpen P.Θ' :=
  (isOpen_Ioo.preimage (prj 0).continuous).inter (isOpen_Ioo.preimage (prj 1).continuous)

lemma Θ'_convex : Convex ℝ P.Θ' :=
  ((convex_Ioo _ _).linear_preimage (prj 0).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage (prj 1).toLinearMap)

lemma pos_of_mem {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') : 0 < p.1.ofLp 1 :=
  P.L2_pos.trans hp.2.1

/-- `K = 2/min(L₂,1)`: `(ϑ₂+|ω|²)⁻¹ ≤ K(1+|ω|₂)^{-2}`. -/
noncomputable def K : ℝ := 2 / min P.L2 1

lemma K_ge : 2 ≤ P.K := by
  unfold K; rw [le_div_iff₀ (lt_min P.L2_pos one_pos)]; nlinarith [min_le_right P.L2 1]

/-- `A = (p+1)²K² + 1`. -/
noncomputable def A : ℝ := (P.pw + 1) ^ 2 * P.K ^ 2 + 1

lemma one_le_A : 1 ≤ P.A := by unfold A; nlinarith [sq_nonneg ((P.pw + 1) * P.K)]

lemma pK_le_A : P.pw * P.K ≤ P.A := by
  have := P.pw_pos; have := P.K_ge
  unfold A; nlinarith [mul_pos P.pw_pos (by linarith : (0:ℝ) < P.K)]

lemma ppK_le_A : P.pw * (P.pw + 1) * (P.K * P.K) ≤ P.A := by
  have := P.pw_pos; have := P.K_ge
  unfold A; nlinarith [mul_pos (mul_pos P.pw_pos (by linarith : (0:ℝ) < P.K)) (by linarith : (0:ℝ) < P.K)]

lemma inv_le {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (ω : Fin d → ℝ) :
    (p.1.ofLp 1 + MaternKernel.sq ω)⁻¹ ≤ P.K * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ)) :=
  inv_base_le P.L2_pos hp.2.1.le ω

/-- `f = G_p(ϑ)` -/
noncomputable def fθ (p : P3Vec 2 × P3Vec 0) (ω : Fin d → ℝ) : ℝ := Gc P.pw p.1.ofLp ω

lemma fθ_pos {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (ω : Fin d → ℝ) : 0 < P.fθ p ω :=
  Gc_pos _ (P.pos_of_mem hp) ω

lemma abs_dc_le {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (a : Fin 2) (ω : Fin d → ℝ) :
    |dc P.pw p.1.ofLp a ω| ≤ P.A * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(![0, 2] : Fin 2 → ℝ) a) * P.fθ p ω := by
  have hf := P.fθ_pos hp ω
  have hy := P.pos_of_mem hp
  have hx : 0 < 1 + ‖(WithLp.toLp 2 ω : E)‖ := by positivity
  fin_cases a
  · simp only [dc, Fin.zero_eta, ite_true, Matrix.cons_val_zero, neg_zero, rpow_zero, mul_one]
    show |P.fθ p ω| ≤ _
    rw [abs_of_pos hf]; exact le_mul_of_one_le_left hf.le P.one_le_A
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [dc_one _ hy, abs_neg]
    have hi := P.inv_le hp ω
    have hi0 : 0 < (p.1.ofLp 1 + MaternKernel.sq ω)⁻¹ := inv_pos.2 (baseT_pos hy ω)
    have hG : 0 < Gc P.pw p.1.ofLp ω := hf
    have := P.pw_pos
    rw [abs_of_pos (by positivity)]
    have hw : 0 < (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2:ℝ)) := rpow_pos_of_pos hx _
    calc P.pw * Gc P.pw p.1.ofLp ω * (p.1.ofLp 1 + MaternKernel.sq ω)⁻¹
        ≤ P.pw * Gc P.pw p.1.ofLp ω * (P.K * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (P.pw * P.K) * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ)) * P.fθ p ω := by unfold fθ; ring
      _ ≤ _ := by gcongr; exact P.pK_le_A

lemma abs_d2c_le {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') (a b : Fin 2) (ω : Fin d → ℝ) :
    |d2c P.pw p.1.ofLp a b ω| ≤ P.A * ((1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(![0, 2] : Fin 2 → ℝ) a) *
      (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(![0, 2] : Fin 2 → ℝ) b)) * P.fθ p ω := by
  have hf := P.fθ_pos hp ω
  have hy := P.pos_of_mem hp
  have hx : 0 < 1 + ‖(WithLp.toLp 2 ω : E)‖ := by positivity
  fin_cases a
  · have := P.abs_dc_le hp b ω
    simpa [d2c] using this
  · fin_cases b
    · have := P.abs_dc_le hp 1 ω
      have e : d2c P.pw p.1.ofLp 1 0 ω = dc P.pw p.1.ofLp 1 ω := by simp [d2c, dc]
      simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        neg_zero, rpow_zero, mul_one] at this ⊢
      rw [e]; exact this
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [d2c_one_one _ hy]
      have hi := P.inv_le hp ω
      have hi0 : 0 < (p.1.ofLp 1 + MaternKernel.sq ω)⁻¹ := inv_pos.2 (baseT_pos hy ω)
      have hG : 0 < Gc P.pw p.1.ofLp ω := hf
      have := P.pw_pos
      have hw : 0 < (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2:ℝ)) := rpow_pos_of_pos hx _
      have hK : 0 < P.K := by linarith [P.K_ge]
      rw [abs_of_pos (by positivity)]
      calc P.pw * (P.pw + 1) * Gc P.pw p.1.ofLp ω * (p.1.ofLp 1 + MaternKernel.sq ω)⁻¹ *
            (p.1.ofLp 1 + MaternKernel.sq ω)⁻¹
          ≤ P.pw * (P.pw + 1) * Gc P.pw p.1.ofLp ω * (P.K * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ))) *
            (P.K * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ))) := by gcongr
        _ = (P.pw * (P.pw + 1) * (P.K * P.K)) * ((1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ)) *
            (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-(2 : ℝ))) * P.fθ p ω := by unfold fθ; ring
        _ ≤ _ := by gcongr; exact P.ppK_le_A

lemma sqrt_bounds {p : P3Vec 2 × P3Vec 0} (hp : p ∈ P.Θ') :
    √P.L2 ≤ |√(p.1.ofLp 1)| ∧ |√(p.1.ofLp 1)| ≤ √P.R2 := by
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact ⟨sqrt_le_sqrt hp.2.1.le, sqrt_le_sqrt hp.2.2.le⟩

lemma fθ_eq (p : P3Vec 2 × P3Vec 0) (hp : p ∈ P.Θ') :
    P.fθ p = fun ω => exp (p.1.ofLp 0) * maternKernel P.pw (√(p.1.ofLp 1)) ω := by
  funext ω; unfold fθ Gc; rw [maternKernelT_eq _ (P.pos_of_mem hp).le]

lemma continuous_Gc (q : ℝ) {y : Fin 2 → ℝ} (hy : 0 < y 1) : Continuous (Gc (d := d) q y) :=
  (continuous_maternKernelT q hy).const_mul _

/-- **The Matérn grid model with the squared range as a jet coordinate** as a `P3FoldModelAB 2 0 d`. -/
noncomputable def model : P3FoldModelAB 2 0 d where
  N := P.N
  ϑ0 := P.ϑ0
  η0 := 0
  Δ := P.Δ
  noise := none
  h := P.h
  m := P.m
  Θ' := P.Θ'
  fθ := P.fθ
  dθ p := dc P.pw p.1.ofLp
  d2θ p := d2c P.pw p.1.ofLp
  γ := ![0, 2]
  c := exp P.L1 * max (√P.R2 ^ 2) 1 ^ (-P.pw)
  C := exp P.R1 * (min (√P.L2 ^ 2) 1 / 2) ^ (-P.pw)
  A := P.A
  s := 2 * P.pw
  hAB :=
    { c_pos := mul_pos (exp_pos _) (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _)
      A_nonneg := zero_le_one.trans P.one_le_A
      s_gt := by unfold pw; have := P.ν_pos; linarith
      γ_nonneg := fun a => by fin_cases a <;> simp
      lo := fun θ hθ ω => by
        have hb := P.sqrt_bounds hθ
        have h1 := maternKernel_lo (d := d) P.pw_pos.le (sqrt_pos.2 P.L2_pos) hb.1 hb.2 ω
        have h2 : exp P.L1 ≤ exp (θ.1.ofLp 0) := exp_le_exp.2 hθ.1.1.le
        rw [P.fθ_eq θ hθ, mul_assoc]
        exact mul_le_mul h2 h1 (by positivity) (exp_pos _).le
      hi := fun θ hθ ω => by
        have hb := P.sqrt_bounds hθ
        have h1 := maternKernel_hi (d := d) P.pw_pos.le (sqrt_pos.2 P.L2_pos) hb.1 ω
        have h2 : exp (θ.1.ofLp 0) ≤ exp P.R1 := exp_le_exp.2 hθ.1.2.le
        rw [P.fθ_eq θ hθ, mul_assoc]
        exact mul_le_mul h2 h1 (maternKernel_pos _ (sqrt_pos.2 (P.pos_of_mem hθ)).ne' ω).le (exp_pos _).le
      d1 := fun θ hθ a ω => P.abs_dc_le hθ a ω
      d2 := fun θ hθ a b ω => P.abs_d2c_le hθ a b ω }
  isOpen := P.Θ'_open
  mem0 := (P.mem_Θ').2 ⟨P.mem1, P.mem2⟩
  hdiff := fun p hp a ω => by
    have e : (fun τ : ℝ => P.fθ (p + τ • ((EuclideanSpace.single a 1 : P3Vec 2), (0 : P3Vec 0))) ω) =
        fun τ => Gc P.pw (p.1.ofLp + τ • Pi.single a 1) ω := by
      funext τ; simp [fθ]
    rw [e]
    exact hasDerivAt_Gc_dir P.pw (P.pos_of_mem hp) a ω
  fθ_meas := fun p hp => (continuous_Gc _ (P.pos_of_mem hp)).measurable
  dθ_meas := fun p hp a => by
    fin_cases a
    · exact (continuous_Gc _ (P.pos_of_mem hp)).measurable
    · exact ((continuous_Gc _ (P.pos_of_mem hp)).const_mul _).measurable
  Δ_pos := P.Δ_pos
  hh := P.hh
  hh1 := P.hh1
  hm := P.hm

lemma mem0 : (P.ϑ0, (0 : P3Vec 0)) ∈ P.Θ' := (P.mem_Θ').2 ⟨P.mem1, P.mem2⟩

lemma t0_pos : 0 < P.ϑ0.ofLp 1 := P.pos_of_mem P.mem0

/-- **The `C²`-in-`ϑ` clause of Assumption B.** -/
theorem assBC2 : P.model.AssBC2 where
  open_slice e := by
    have : {t : Fin 2 → ℝ | (t, e) ∈ P.model.Θc} = {t | t 0 ∈ Ioo P.L1 P.R1} ∩ {t | t 1 ∈ Ioo P.L2 P.R2} := by
      ext t
      show (WithLp.toLp 2 t, e) ∈ P.Θ' ↔ _
      rw [P.mem_Θ']; rfl
    rw [this]
    exact (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  d1 p hp ω := hasFDerivAt_Gc P.pw (P.pos_of_mem hp) ω
  d2 p hp a ω := hasFDerivAt_dc P.pw (P.pos_of_mem hp) a ω
  cont2 e a b ω := by
    have hsub : {t : Fin 2 → ℝ | (t, e) ∈ P.model.Θc} ⊆ {y | 0 < y 1} := fun t ht => P.pos_of_mem ht
    have h0 := (continuousOn_Gc (d := d) P.pw ω).mono hsub
    have h1 := (continuousOn_Gc (d := d) (P.pw + 1) ω).mono hsub
    have h2 := (continuousOn_Gc (d := d) (P.pw + 1 + 1) ω).mono hsub
    show ContinuousOn (fun t => d2c P.pw t a b ω) _
    fin_cases a <;> fin_cases b <;> simp only [d2c, dc, Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero,
      ite_false]
    · exact h0
    · exact h1.const_smul (-P.pw)
    · exact h1.const_smul (-P.pw)
    · exact (h2.const_smul (-(P.pw + 1))).const_smul (-P.pw)

/-- `m = min(L₂,1)` (written `min(√L₂²,1)`) -/
noncomputable def mL : ℝ := min (√P.L2 ^ 2) 1

lemma mL_pos : 0 < P.mL := lt_min (by have := sqrt_pos.2 P.L2_pos; positivity) one_pos

/-- `A_ω = 3(p+1)d/m · (pK+1)` -/
noncomputable def Aω : ℝ := 3 * (P.pw + 1) * d / P.mL * (P.pw * P.K + 1)

lemma Aω_nonneg : 0 ≤ P.Aω := by
  have := P.pw_pos; have := P.mL_pos; have := P.K_ge
  unfold Aω; positivity

/-- the `ω`-gradients at `θ₀` -/
noncomputable def f' (η : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  exp (P.ϑ0.ofLp 0) • maternKernelDω P.pw (√(P.ϑ0.ofLp 1)) η

noncomputable def g' (a : Fin 2) (η : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  if a = 0 then P.f' η else (-P.pw * exp (P.ϑ0.ofLp 0)) • maternKernelDω (P.pw + 1) (√(P.ϑ0.ofLp 1)) η

lemma sqrt_t0 : √P.L2 ≤ |√(P.ϑ0.ofLp 1)| := (P.sqrt_bounds P.mem0).1

lemma sqrt_t0_ne : √(P.ϑ0.ofLp 1) ≠ 0 := (sqrt_pos.2 P.t0_pos).ne'

lemma hfω (η : Fin d → ℝ) : HasFDerivAt (P.model.fθ (P.model.ϑ0, P.model.η0)) (P.f' η) η := by
  show HasFDerivAt (P.fθ (P.ϑ0, 0)) _ η
  rw [P.fθ_eq _ P.mem0]
  exact (hasFDerivAt_maternKernel_ω P.pw P.sqrt_t0_ne η).const_mul _

lemma norm_f'_le (η : Fin d → ℝ) :
    ‖P.f' η‖ ≤ 3 * P.pw * d / P.mL * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.fθ (P.ϑ0, 0) η := by
  rw [f', norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), P.fθ_eq _ P.mem0]
  have := norm_maternKernelDω_le P.pw_pos.le (sqrt_pos.2 P.L2_pos) P.sqrt_t0 η
  calc exp (P.ϑ0.ofLp 0) * ‖maternKernelDω P.pw (√(P.ϑ0.ofLp 1)) η‖
      ≤ exp (P.ϑ0.ofLp 0) * (3 * P.pw * d / min (√P.L2 ^ 2) 1 * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ *
        maternKernel P.pw (√(P.ϑ0.ofLp 1)) η) := mul_le_mul_of_nonneg_left this (exp_pos _).le
    _ = _ := by unfold mL; ring

lemma hfω' (η : Fin d → ℝ) : ‖P.f' η‖ ≤ P.Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ *
    P.model.fθ (P.model.ϑ0, P.model.η0) η := by
  refine (P.norm_f'_le η).trans ?_
  show _ ≤ _ * _ * P.fθ (P.ϑ0, 0) η
  have hf := P.fθ_pos P.mem0 η
  have := P.pw_pos; have := P.mL_pos; have := P.K_ge
  have hx : 0 < (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ := by positivity
  gcongr
  unfold Aω
  rw [mul_div_assoc, mul_div_assoc, mul_assoc, mul_assoc]
  have h1 : (d : ℝ) / P.mL ≤ d / P.mL * (P.pw * P.K + 1) :=
    le_mul_of_one_le_right (by positivity) (by nlinarith [mul_pos P.pw_pos (by linarith : (0:ℝ) < P.K)])
  have h2 : 3 * P.pw ≤ 3 * (P.pw + 1) := by linarith
  nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]

lemma dθ1_eq : P.model.dθ (P.model.ϑ0, P.model.η0) 1 =
    fun η => -P.pw * (exp (P.ϑ0.ofLp 0) * maternKernel (P.pw + 1) (√(P.ϑ0.ofLp 1)) η) := by
  funext η
  show dc P.pw P.ϑ0.ofLp 1 η = _
  simp only [dc, one_ne_zero, ite_false, Gc]
  rw [maternKernelT_eq _ P.t0_pos.le]

lemma dθ0_eq : P.model.dθ (P.model.ϑ0, P.model.η0) 0 = P.model.fθ (P.model.ϑ0, P.model.η0) := by
  funext η; show dc P.pw P.ϑ0.ofLp 0 η = Gc P.pw P.ϑ0.ofLp η; simp [dc]

lemma hgω (a : Fin 2) (η : Fin d → ℝ) (hη : η ≠ 0) :
    HasFDerivAt (P.model.dθ (P.model.ϑ0, P.model.η0) a) (P.g' a η) η := by
  fin_cases a
  · simp only [Fin.zero_eta, P.dθ0_eq, g', ite_true]; exact P.hfω η
  · simp only [Fin.mk_one, P.dθ1_eq, g', one_ne_zero, ite_false]
    have h := ((hasFDerivAt_maternKernel_ω (P.pw + 1) P.sqrt_t0_ne η).const_mul (exp (P.ϑ0.ofLp 0))).const_mul
      (-P.pw)
    refine h.congr_fderiv ?_
    rw [smul_smul]

lemma hgω' (a : Fin 2) (η : Fin d → ℝ) (hη : η ≠ 0) :
    ‖P.g' a η‖ ≤ P.Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.model.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.model.fθ (P.model.ϑ0, P.model.η0) η := by
  fin_cases a
  · simp only [Fin.zero_eta, g', ite_true]
    show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
    rw [neg_zero, rpow_zero, mul_one]; exact P.hfω' η
  · simp only [Fin.mk_one, g', one_ne_zero, ite_false]
    show _ ≤ _ * (1 + _) ^ (-(2:ℝ)) * _ * P.fθ (P.ϑ0, 0) η
    set x := ‖(WithLp.toLp 2 η : E)‖
    have hx : 0 < 1 + x := by positivity
    have := P.pw_pos; have := P.mL_pos; have := P.K_ge
    have hk := norm_maternKernelDω_le (P.pw_pos.le.trans (by linarith : P.pw ≤ P.pw + 1))
      (sqrt_pos.2 P.L2_pos) P.sqrt_t0 η
    have hkt : maternKernel (P.pw + 1) (√(P.ϑ0.ofLp 1)) η = Gc (P.pw + 1) P.ϑ0.ofLp η / exp (P.ϑ0.ofLp 0) := by
      unfold Gc; rw [maternKernelT_eq _ P.t0_pos.le]; field_simp
    rw [Gc_add_one _ P.t0_pos] at hkt
    have hi := P.inv_le P.mem0 η
    have hi0 : 0 < (P.ϑ0.ofLp 1 + MaternKernel.sq η)⁻¹ := inv_pos.2 (baseT_pos P.t0_pos η)
    have hf : 0 < Gc P.pw P.ϑ0.ofLp η := P.fθ_pos P.mem0 η
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos P.pw_pos, abs_of_pos (exp_pos _)]
    have hw : 0 < (1 + x) ^ (-(2:ℝ)) := rpow_pos_of_pos hx _
    calc P.pw * exp (P.ϑ0.ofLp 0) * ‖maternKernelDω (P.pw + 1) (√(P.ϑ0.ofLp 1)) η‖
        ≤ P.pw * exp (P.ϑ0.ofLp 0) * (3 * (P.pw + 1) * d / min (√P.L2 ^ 2) 1 * (1 + x)⁻¹ *
          maternKernel (P.pw + 1) (√(P.ϑ0.ofLp 1)) η) := by gcongr
      _ = P.pw * (3 * (P.pw + 1) * d / P.mL) * (1 + x)⁻¹ * Gc P.pw P.ϑ0.ofLp η *
          (P.ϑ0.ofLp 1 + MaternKernel.sq η)⁻¹ := by
          rw [hkt]; unfold mL; field_simp
      _ ≤ P.pw * (3 * (P.pw + 1) * d / P.mL) * (1 + x)⁻¹ * Gc P.pw P.ϑ0.ofLp η *
          (P.K * (1 + x) ^ (-(2:ℝ))) := by gcongr
      _ = (3 * (P.pw + 1) * d / P.mL * (P.pw * P.K)) * (1 + x) ^ (-(2:ℝ)) * (1 + x)⁻¹ *
          P.fθ (P.ϑ0, 0) η := by unfold fθ; ring
      _ ≤ _ := by
          unfold Aω
          have hf' : 0 < P.fθ (P.ϑ0, 0) η := hf
          gcongr
          linarith

lemma hfe (η : Fin d → ℝ) : P.model.fθ (P.model.ϑ0, P.model.η0) (-η) = P.model.fθ (P.model.ϑ0, P.model.η0) η :=
  Gc_neg _ _ _

lemma hde (a : Fin 2) (η : Fin d → ℝ) :
    P.model.dθ (P.model.ϑ0, P.model.η0) a (-η) = P.model.dθ (P.model.ϑ0, P.model.η0) a η := by
  show dc P.pw P.ϑ0.ofLp a (-η) = dc P.pw P.ϑ0.ofLp a η
  unfold dc; rw [Gc_neg, Gc_neg]

/-! ## The first part of Assumption C at the boundary order -/

/-- `g = -∂_{ϑ₂}f = p f (ϑ₂+|ω|²)⁻¹ ≥ 0` at `θ₀` -/
noncomputable def g0 (η : Fin d → ℝ) : ℝ := P.pw * P.fθ (P.ϑ0, 0) η * (P.ϑ0.ofLp 1 + MaternKernel.sq η)⁻¹

lemma dθ1_eq_neg : P.model.dθ (P.model.ϑ0, P.model.η0) 1 = fun η => -P.g0 η := by
  funext η; show dc P.pw P.ϑ0.ofLp 1 η = _; rw [dc_one _ P.t0_pos]; rfl

lemma g0_nonneg (η : Fin d → ℝ) : 0 ≤ P.g0 η := by
  have := P.fθ_pos P.mem0 η; have := P.pw_pos
  have := inv_pos.2 (baseT_pos P.t0_pos η)
  unfold g0; positivity

lemma g0_le (η : Fin d → ℝ) : P.g0 η ≤ P.pw / P.L2 * P.fθ (P.ϑ0, 0) η := by
  have hf := P.fθ_pos P.mem0 η; have := P.pw_pos
  have hi : (P.ϑ0.ofLp 1 + MaternKernel.sq η)⁻¹ ≤ P.L2⁻¹ := by
    rw [inv_le_inv₀ (baseT_pos P.t0_pos η) P.L2_pos]
    have := MaternKernel.sq_nonneg' η; linarith [P.mem2.1]
  unfold g0
  calc P.pw * P.fθ (P.ϑ0, 0) η * (P.ϑ0.ofLp 1 + MaternKernel.sq η)⁻¹ ≤ P.pw * P.fθ (P.ϑ0, 0) η * P.L2⁻¹ := by
        gcongr
    _ = _ := by ring

/-- sup-norm two-sided bounds on `f_{θ₀}` -/
noncomputable def cs : ℝ := P.model.c * (max 1 √d) ^ (-P.model.s)

lemma cs_pos : 0 < P.cs :=
  mul_pos P.model.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)

lemma s_gt : (d : ℝ) < P.model.s := P.model.hAB.s_gt

lemma fsup : (∀ η, P.cs * (1 + ‖η‖) ^ (-P.model.s) ≤ P.fθ (P.ϑ0, 0) η) ∧
    (∀ η, P.fθ (P.ϑ0, 0) η ≤ P.model.C * (1 + ‖η‖) ^ (-P.model.s)) :=
  supBounds_of_euclid P.model.hAB.c_pos.le ((Nat.cast_nonneg d).trans P.s_gt.le)
    (P.model.hAB.lo _ P.model.mem0) (P.model.hAB.hi _ P.model.mem0)

lemma g0_sup (η : Fin d → ℝ) : P.g0 η ≤ P.pw / P.L2 * P.model.C * (1 + ‖η‖) ^ (-P.model.s) := by
  have := P.pw_pos
  calc P.g0 η ≤ P.pw / P.L2 * P.fθ (P.ϑ0, 0) η := P.g0_le η
    _ ≤ P.pw / P.L2 * (P.model.C * (1 + ‖η‖) ^ (-P.model.s)) :=
        mul_le_mul_of_nonneg_left (P.fsup.2 η) (div_nonneg P.pw_pos.le P.L2_pos.le)
    _ = _ := by ring

lemma foldSum_neg' (h : ℝ) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    foldSum h (fun η => -g η) ω = -foldSum h g ω := by
  unfold foldSum; exact tsum_neg

lemma foldF_pos (n : ℕ) (ω : Fin d → ℝ) : 0 < foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω :=
  foldSum_pos_of_pos (fun η => P.fθ_pos P.mem0 η) P.fsup.2 P.s_gt (P.hh n) ω

lemma sym0_zero (n : ℕ) (ω : Fin d → ℝ) : P.model.sym0 n 0 ω = 1 := by
  unfold P3FoldModelAB.sym0 p3Sym
  show foldSum (P.model.h n) (P.model.dθ (P.model.ϑ0, P.model.η0) 0) ω /
    foldSum (P.model.h n) (P.model.fθ (P.model.ϑ0, P.model.η0)) ω = 1
  rw [P.dθ0_eq]; exact div_self (P.foldF_pos n ω).ne'

lemma sym0_one (n : ℕ) (ω : Fin d → ℝ) :
    P.model.sym0 n 1 ω = -(foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω) := by
  unfold P3FoldModelAB.sym0 p3Sym
  show foldSum (P.model.h n) (P.model.dθ (P.model.ϑ0, P.model.η0) 1) ω /
    foldSum (P.model.h n) (P.model.fθ (P.model.ϑ0, P.model.η0)) ω = _
  rw [P.dθ1_eq_neg, foldSum_neg', neg_div]; rfl

/-- `|s_{h,2}| ≤ p/L₂` -/
lemma sym1_le (n : ℕ) (ω : Fin d → ℝ) :
    foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω ≤ P.pw / P.L2 := by
  have hF := P.foldF_pos n ω
  rw [div_le_iff₀ hF]
  have hf0 : ∀ η, 0 ≤ P.fθ (P.ϑ0, 0) η := fun η => (P.fθ_pos P.mem0 η).le
  have s1 := summable_fold_of_le (P.hh n) P.s_gt P.g0_nonneg P.g0_sup ω
  have s2 := summable_fold_of_le (P.hh n) P.s_gt hf0 P.fsup.2 ω
  unfold foldSum
  rw [← tsum_mul_left]
  exact s1.tsum_le_tsum (fun q => P.g0_le _) (s2.mul_left _)

/-- `κ` of the pointwise bound `m_2 ≤ κ|s_{h,2}|` on the cell -/
noncomputable def κ : ℝ := foldOneConst P.model.C P.model.s d * (P.R2 + d) / (P.pw * P.cs)

/-- **The pointwise bound at the boundary order**: `κ⁻¹ m_2(ω) ≤ |s_{h,2}(ω)|` on the cell `C_h`. -/
lemma sym1_ge (n : ℕ) {ω : Fin d → ℝ} (hω : ω ∈ gridCube (d := d) (P.h n) 0) :
    P.κ⁻¹ * mEnv (P.h n) 2 ω ≤ foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω := by
  have hhn := P.hh n
  have hω' : ‖ω‖ ≤ π / P.h n := by
    have := (mem_gridCube (d := d) (h := P.h n) (δ := 0) (by have := pi_pos; positivity)).1 hω
    simpa using this
  have key := foldSum_div_ge_cell P.cs_pos P.fsup.1 P.fsup.2 P.s_gt hhn (P.hh1 n) P.g0_nonneg P.g0_sup hω'
  refine le_trans ?_ key
  set C1 := foldOneConst P.model.C P.model.s d
  set w := wEnv P.model.s ω
  have hw : 0 < w := rpow_pos_of_pos (by positivity) _
  have hfl := P.fsup.1 ω
  have hfC : P.fθ (P.ϑ0, 0) ω ≤ C1 * w := by
    have := (fold_one P.cs_pos P.fsup.1 P.fsup.2 P.s_gt hhn (P.hh1 n) ω).2
    rw [mEnv_eq_wEnv hhn hω'] at this
    exact (le_foldSum_self hhn P.s_gt (fun η => (P.fθ_pos P.mem0 η).le) P.fsup.2 ω).trans this
  have hC1 : 0 < C1 * w := lt_of_lt_of_le (P.fθ_pos P.mem0 ω) hfC
  have hC1' : 0 < C1 := pos_of_mul_pos_left hC1 hw.le
  rw [mEnv_eq_wEnv hhn hω']
  have := P.pw_pos; have := P.cs_pos
  have hb := baseT_pos P.t0_pos ω
  -- `t + |ω|² ≤ (R₂ + d)(1+|ω|_∞)²`
  have hsq : MaternKernel.sq ω ≤ d * ‖ω‖ ^ 2 := by
    unfold MaternKernel.sq
    calc ∑ i, ω i ^ 2 ≤ ∑ _i : Fin d, ‖ω‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm ω i) 2
      _ = d * ‖ω‖ ^ 2 := by simp
  have hR2 : 0 < P.R2 := by linarith [P.mem2.1, P.mem2.2, P.L2_pos]
  have hbase : P.ϑ0.ofLp 1 + MaternKernel.sq ω ≤ (P.R2 + d) * (1 + ‖ω‖) ^ 2 := by
    have h0 := P.mem2.2; have := norm_nonneg ω
    have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : 1 ≤ (1 + ‖ω‖) ^ 2 := by nlinarith
    have h2 : P.R2 ≤ P.R2 * (1 + ‖ω‖) ^ 2 := le_mul_of_one_le_right hR2.le h1
    have h3 : (d:ℝ) * ‖ω‖ ^ 2 ≤ d * (1 + ‖ω‖) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hd0
    nlinarith
  have hR : 0 < P.R2 + d := by have : (0:ℝ) ≤ d := Nat.cast_nonneg d
                               linarith
  have hw2 : wEnv 2 ω = ((1 + ‖ω‖) ^ 2)⁻¹ := by
    unfold wEnv; rw [rpow_neg (by positivity), rpow_two]
  rw [hw2]
  unfold κ g0
  rw [le_div_iff₀ hC1]
  have hx : 0 < (1 + ‖ω‖) ^ 2 := by positivity
  -- reduce to `p c w /(R₂+d)(1+x)² ≤ p f (t+sq)⁻¹`
  have h1 : P.pw * (P.cs * w) * ((P.R2 + d) * (1 + ‖ω‖) ^ 2)⁻¹ ≤
      P.pw * P.fθ (P.ϑ0, 0) ω * (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ := by
    have hi : ((P.R2 + d) * (1 + ‖ω‖) ^ 2)⁻¹ ≤ (P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹ :=
      inv_anti₀ hb hbase
    have hcw : P.cs * w ≤ P.fθ (P.ϑ0, 0) ω := hfl
    have : 0 < P.cs * w := mul_pos P.cs_pos hw
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcw P.pw_pos.le) hi (by positivity)
      (mul_pos P.pw_pos (P.fθ_pos P.mem0 ω)).le
  calc (C1 * (P.R2 + d) / (P.pw * P.cs))⁻¹ * ((1 + ‖ω‖) ^ 2)⁻¹ * (C1 * w)
      = P.pw * (P.cs * w) * ((P.R2 + d) * (1 + ‖ω‖) ^ 2)⁻¹ := by
        field_simp
    _ ≤ _ := h1

lemma volume_gridCube_ne_top (h : ℝ) : volume (gridCube (d := d) h 0) ≠ ⊤ :=
  (isCompact_Icc.measure_lt_top).ne

lemma sym1_sq_integrableOn (n : ℕ) :
    IntegrableOn (fun ω => P.model.sym0 n 1 ω * P.model.sym0 n 1 ω) (gridCube (d := d) (P.h n) 0) := by
  refine Measure.integrableOn_of_bounded (M := (P.pw / P.L2) ^ 2) (volume_gridCube_ne_top _) ?_ ?_
  · have hm1 : Measurable P.g0 := by
      unfold g0
      have hs : Continuous (MaternKernel.sq (d := d)) := by unfold MaternKernel.sq; fun_prop
      exact ((continuous_Gc _ P.t0_pos).const_mul _).measurable.mul
        (Measurable.inv (measurable_const.add hs.measurable))
    have hm2 : Measurable (P.fθ (P.ϑ0, 0)) := (continuous_Gc _ P.t0_pos).measurable
    have : Measurable (fun ω => P.model.sym0 n 1 ω) := by
      simp only [P.sym0_one]
      exact ((measurable_foldSum hm1 _).div (measurable_foldSum hm2 _)).neg
    exact (this.mul this).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [P.sym0_one, neg_mul_neg, Real.norm_eq_abs, ← _root_.sq, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω :=
      div_nonneg (tsum_nonneg fun q => P.g0_nonneg _) (P.foldF_pos n ω).le
    exact pow_le_pow_left₀ h0 (P.sym1_le n ω) 2

lemma κ_pos : 0 < P.κ := by
  have hR : 0 < P.R2 + d := by have : (0:ℝ) ≤ d := Nat.cast_nonneg d
                               linarith [P.mem2.1, P.mem2.2, P.L2_pos]
  have hC1 : 0 < foldOneConst P.model.C P.model.s d := by
    have := (fold_one P.cs_pos P.fsup.1 P.fsup.2 P.s_gt one_pos le_rfl 0).2
    have h0 := P.foldF_pos 0 0
    have hm := mEnv_pos (d := d) 1 P.model.s 0
    have h1 := le_foldSum_self (h := 1) one_pos P.s_gt (fun η => (P.fθ_pos P.mem0 η).le) P.fsup.2 0
    have hf := P.fθ_pos P.mem0 0
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hm.le]
  have := P.pw_pos; have := P.cs_pos
  unfold κ; positivity

/-- `∫_{C_h} m_2² ≤ κ² ∫_{C_h} s_{h,2}²` -/
lemma integral_mEnv2_le (n : ℕ) :
    ∫ ω in gridCube (d := d) (P.h n) 0, mEnv (P.h n) 2 ω ^ 2 ≤
      P.κ ^ 2 * ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω := by
  have hκ := P.κ_pos
  have hpt : ∀ ω ∈ gridCube (d := d) (P.h n) 0,
      mEnv (P.h n) 2 ω ^ 2 ≤ P.κ ^ 2 * (P.model.sym0 n 1 ω * P.model.sym0 n 1 ω) := by
    intro ω hω
    have h1 := P.sym1_ge n hω
    have h0 := (mEnv_pos (d := d) (P.h n) 2 ω).le
    rw [P.sym0_one, neg_mul_neg, ← _root_.sq]
    have h2 : mEnv (P.h n) 2 ω ≤ P.κ * (foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω) := by
      rw [← inv_mul_le_iff₀ hκ]; exact h1
    calc mEnv (P.h n) 2 ω ^ 2 ≤ (P.κ * (foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω)) ^ 2 :=
          pow_le_pow_left₀ h0 h2 2
      _ = _ := by ring
  have hint := setIntegral_mono_on
    (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)
    ((P.sym1_sq_integrableOn n).const_mul (P.κ ^ 2)) (gridCube_measurable _ _) hpt
  rw [integral_const_mul] at hint
  exact hint

/-- **`hC1` at the boundary order**: `∫_{C_h} m_{γ_a}² ≤ C J_{h,aa}` for `γ = (0, 2)`. -/
theorem hC1 {cD : ℝ} (hcD : 0 < cD) :
    ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (P.model.h n) 0, mEnv (P.model.h n) (P.model.γ a) ω ^ 2 ≤
      C * P.model.Jmat cD n a a := by
  refine ⟨max (2 / cD) (P.κ ^ 2 * (2 / cD)), fun n a => ?_⟩
  have hκ := P.κ_pos
  fin_cases a
  · have h1 : ∀ ω : Fin d → ℝ, mEnv (P.model.h n) (P.model.γ 0) ω ^ 2 = 1 := fun ω => by
      show mEnv _ ((![0, 2] : Fin 2 → ℝ) 0) ω ^ 2 = 1
      unfold mEnv; simp
    have hJ : P.model.Jmat cD n 0 0 = cD / 2 * (2 * π / P.h n) ^ d := by
      simp only [P3FoldModelAB.Jmat, Matrix.of_apply, P.sym0_zero, mul_one, setIntegral_const, smul_eq_mul,
        measureReal_def]
      rw [show P.model.h n = P.h n from rfl, MLEJets.volume_gridCube_zero (P.hh n)]
    simp only [Fin.zero_eta, h1, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [show P.model.h n = P.h n from rfl, MLEJets.volume_gridCube_zero (P.hh n), hJ]
    have : 0 < (2 * π / P.h n) ^ d := by have := P.hh n; have := pi_pos; positivity
    calc (2 * π / P.h n) ^ d = 2 / cD * (cD / 2 * (2 * π / P.h n) ^ d) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hγ : P.model.γ 1 = 2 := rfl
    simp only [Fin.mk_one, hγ]
    show ∫ ω in gridCube (d := d) (P.h n) 0, mEnv (P.h n) 2 ω ^ 2 ≤ _ * (cD / 2 *
      ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω)
    have hint := P.integral_mEnv2_le n
    have hI0 : 0 ≤ ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω :=
      setIntegral_nonneg (gridCube_measurable _ _) fun ω _ => mul_self_nonneg _
    calc _ ≤ P.κ ^ 2 * ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω := hint
      _ = P.κ ^ 2 * (2 / cD) * (cD / 2 *
          ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω) := by
          field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

lemma hγd (hd4 : 4 ≤ d) (a : Fin 2) : 2 * P.model.γ a ≤ d := by
  have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  fin_cases a
  · show 2 * (![0, 2] : Fin 2 → ℝ) 0 ≤ d; simp
  · show 2 * (![0, 2] : Fin 2 → ℝ) 1 ≤ d; simp; linarith

/-- **`thm:grid`(a) on the Matérn grid model with the squared range as a jet coordinate, `d ≥ 4`**
(`cor:matern`(b),(c)): with `c_D = |D̄|/(2π)^d` and `Δ_h = diag(J_h)^{-1/2}`, `Δ_h(I_h - J_h)Δ_h → 0`, where `I_h` is
the Fisher information of `(log(C_νφ), α²)` from the grid data `D ∩ hℤ^d` and `J_h` the Whittle information. -/
theorem range_grid_a (hd4 : 4 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (Aₜ : P3Atoms 2 0 P.N) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := P.model.withJNorm cD
    Tendsto (fun n => P3norm ((M'.toFoldCov.toCovData.toModel Aₜ).Δ n)
      ((M'.toFoldCov.toCovData.toModel Aₜ).Info n 0 (M'.toFoldCov.toCovData.toModel Aₜ).η0 -
        P.model.Jmat cD n)) atTop (𝓝 0) := by
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  exact P3_thm_info_AB_closed P.model (by omega) hDm hDd hDd0 hDf hgrid Aₜ P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde
    P.hgω P.hgω' hh0 (P.hγd hd4) (P.hC1 hcD)

end RangeParams

/-! ## `d = 4`: the Whittle information about `α²` grows like `log(1/h)` -/

namespace RangeParams

/-- **Log lower bound at the boundary order (`d = 4`)**: for `π/h ≥ 1`,
`c_D/(2κ²) · (|B₁|/4) log(π/h) ≤ J_{h,22}` (`|B₁|` the volume of the unit ball of `ℝ⁴` in the sup norm). -/
theorem J11_ge_log (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (n : ℕ) (hR : 1 ≤ π / P.h n) :
    cD / (2 * P.κ ^ 2) * (4 * volume.real (Metric.ball (0 : Fin 4 → ℝ) 1) / 2 ^ 4 * Real.log (π / P.h n)) ≤
      P.model.Jmat cD n 1 1 := by
  have hκ := P.κ_pos
  have hhn := P.hh n
  have hann := log_le_integral_annulus_wpow (volume : Measure (Fin 4 → ℝ)) hR
  rw [Module.finrank_fin_fun] at hann
  push_cast at hann
  have hsub : (annulus 1 (π / P.h n) : Set (Fin 4 → ℝ)) ⊆ gridCube (d := 4) (P.h n) 0 := fun x hx => by
    rw [mem_gridCube (by have := pi_pos; positivity)]
    have : ‖x‖ < π / P.h n := hx.2
    rw [sub_zero, one_mul]; linarith
  have hcube : ∀ x ∈ gridCube (d := 4) (P.h n) 0, mEnv (P.h n) 2 x ^ 2 = (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    intro x hx
    have hx' : ‖x‖ ≤ π / P.h n := by
      have := (mem_gridCube (d := 4) (h := P.h n) (δ := 0) (by have := pi_pos; positivity)).1 hx
      simpa using this
    rw [mEnv_eq_wEnv hhn hx', wEnv, ← rpow_natCast, ← rpow_mul (by positivity)]
    norm_num
  have h1 : ∫ x in annulus 1 (π / P.h n), (1 + ‖x‖) ^ (-(4 : ℝ)) =
      ∫ x in annulus 1 (π / P.h n), mEnv (P.h n) 2 x ^ 2 :=
    setIntegral_congr_fun (measurableSet_annulus _ _) fun x hx => (hcube x (hsub hx)).symm
  have h2 : ∫ x in annulus 1 (π / P.h n), mEnv (P.h n) 2 x ^ 2 ≤
      ∫ x in gridCube (d := 4) (P.h n) 0, mEnv (P.h n) 2 x ^ 2 :=
    setIntegral_mono_set (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have h3 := P.integral_mEnv2_le n
  have hJ : P.model.Jmat cD n 1 1 = cD / 2 *
      ∫ ω in gridCube (d := 4) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω := rfl
  rw [hJ]
  have hchain : 4 * volume.real (Metric.ball (0 : Fin 4 → ℝ) 1) / 2 ^ 4 * Real.log (π / P.h n) ≤
      P.κ ^ 2 * ∫ ω in gridCube (d := 4) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω := by
    have := hann.trans (h1.le.trans (h2.trans h3))
    simpa using this
  calc cD / (2 * P.κ ^ 2) * (4 * volume.real (Metric.ball (0 : Fin 4 → ℝ) 1) / 2 ^ 4 * Real.log (π / P.h n))
      ≤ cD / (2 * P.κ ^ 2) * (P.κ ^ 2 *
          ∫ ω in gridCube (d := 4) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω) := by
        gcongr
    _ = _ := by field_simp

/-- **`J_{h,22} → ∞` in `d = 4`** (`h → 0`): the range coordinate is consistently estimable, at rate
`(log(1/h))^{-1/2}` or faster. -/
theorem J11_tendsto_atTop (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P.model.Jmat cD n 1 1) atTop atTop := by
  have hκ := P.κ_pos
  have hV : 0 < volume.real (Metric.ball (0 : Fin 4 → ℝ) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Fin 4 → ℝ) one_pos).ne' measure_ball_lt_top.ne
  have hinv : Tendsto (fun n => π / P.h n) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun n => P.hh n⟩)).const_mul_atTop
      pi_pos |>.congr fun n => by simp [div_eq_mul_inv]
  have hlog := (Real.tendsto_log_atTop.comp hinv).const_mul_atTop
    (show 0 < cD / (2 * P.κ ^ 2) * (4 * volume.real (Metric.ball (0 : Fin 4 → ℝ) 1) / 2 ^ 4) by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [hinv.eventually_ge_atTop 1] with n hn
  have := P.J11_ge_log hcD n hn
  simp only [Function.comp] at this ⊢
  linarith

end RangeParams

end MLEJets.Bridge.MaternRange
