import MLEJets.Bridge.P1CorVerifyGridFold
import MLEJets.Bridge.P3InfoABClosed
import GaussianLean.Lattice.GridDesignCard
import GaussianLean.Elementary.PiLpTransfer

/-!
# `cor:verify`(c): `ass:info` for the Part 1 model on grids

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.243-262): on grids, under the conditions of `M-thm:main2`,
`Γₙ` converges to the normalised Whittle information and `ass:info` holds.

The Part 1 family `P` (with `ϑ₀ = θ₀`) on a full grid `x_j = h m_j` is matched with a Part 3 folded grid model
(`P3FoldModelAB`), so that `P3_thm_info_AB_closed` (`thm:info`: `Δ_h(I_h - J_h)Δ_h → 0`) applies to the Part 1
information.

General:
* `setIntegral_ball_scale`: `∫_{B(λR)} w_γ² ≤ λ^d ∫_{B(R)} w_γ²` for `λ ≥ 1` (scaling, `w_γ` radially decreasing).
* `setIntegral_ball_le_cube`: `∫_{B(π/h)} w_γ² ≤ ∫_{C_h} m_γ²` (on `C_h`, `m_γ = w_γ(|·|_∞) ≥ w_γ(|·|₂)`).

Paper-specific (`P1ScoreFamily`):
* `tiltF`, `gridModel`: the Part 3 model `f_p = f₀ exp(Σ_a p_a s_a)` on `Θ' = B(0,1)`. It is a device: it has the
  same `f` and `∂_af = s_af₀` at the base point as `P`, which is all the information at the truth depends on. All
  fields (Assumptions A–B on `Θ'`, `(B1)`, measurability) are proved from `ass:ellip` and `ass:score`(a) of `P`.
* `gridModel_Info`: the Part 3 information at the truth is the Part 1 information `Iθ` (`Iθ_grid_fold'`).
* `gridModel_Jmat`: its Whittle matrix is `whJ`, `c_D/2 ∫_{C_h} s_{h,a}s_{h,b}` with the folded symbols of `P`.
* `Jm_le_cube`: `J_{n,a} = ∫_{|ω|<N^{1/d}} m_a² ≤ C ∫_{C_h} m_{γ_a}²` for a grid in a bounded set
  (`N ≤ (2R+3)^d h^{-d}`).
* **`cor_verify_c_info`**: `Δ_h I_n Δ_h → Γ` (`Δ_h = J_h^{-1/2}`) and **`ass:info`** for the Part 1 model on grids,
  from the conditions of `thm:info`/`thm:main2` (the `ω`-gradient bounds of Assumption B at the truth, the first part
  of Assumption C, `h → 0`, `γ_a ≤ d/2`) and the Whittle limit `Γ_h → Γ ≻ 0`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson Metric
open GaussianLean.Skeleton GaussianLean.Christoffel GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### General: envelope integrals over balls and cubes -/

lemma wN_sq_antitone {γ : ℝ} (hγ : 0 ≤ γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : wN γ t ^ 2 ≤ wN γ s ^ 2 := by
  unfold wN
  rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)]
  have h1 : (1 + t) ^ (-γ) ≤ (1 + s) ^ (-γ) := rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  exact pow_le_pow_left₀ (rpow_nonneg (by linarith) _) h1 2

lemma wN_sq_le_one {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) : wN γ t ^ 2 ≤ 1 := by
  have h0 : 0 ≤ wN γ t := wN_nonneg γ t
  have h1 := wN_le_one hγ t
  nlinarith

lemma integrableOn_wN_sq_ball (γ : ℝ) (hγ : 0 ≤ γ) (R : ℝ) :
    IntegrableOn (fun ω : E => wN γ ‖ω‖ ^ 2) (ball 0 R) := by
  refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne ?_ (Eventually.of_forall fun ω => ?_)
  · exact (by unfold wN; fun_prop : Measurable fun ω : E => wN γ ‖ω‖ ^ 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact wN_sq_le_one hγ _

/-- **Scaling**: `∫_{B(λR)} w_γ(|ω|)² ≤ λ^d ∫_{B(R)} w_γ(|ω|)²` for `λ ≥ 1`. -/
theorem setIntegral_ball_scale {γ : ℝ} (hγ : 0 ≤ γ) {R l : ℝ} (hl : 1 ≤ l) :
    ∫ ω in ball (0 : E) (l * R), wN γ ‖ω‖ ^ 2 ≤ l ^ d * ∫ ω in ball (0 : E) R, wN γ ‖ω‖ ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hs := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E)) (fun ω : E => wN γ ‖ω‖ ^ 2)
    (ball (0 : E) R) hl0
  rw [smul_ball hl0.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hl0, finrank_euclideanSpace_fin,
    smul_eq_mul] at hs
  have hld : 0 < l ^ d := pow_pos hl0 d
  have e : ∫ ω in ball (0 : E) (l * R), wN γ ‖ω‖ ^ 2 = l ^ d * ∫ ω in ball (0 : E) R, wN γ ‖l • ω‖ ^ 2 := by
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hld.ne', one_mul]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hld.le
  refine setIntegral_mono_on ?_ (integrableOn_wN_sq_ball γ hγ R) measurableSet_ball fun ω _ => ?_
  · refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne ?_ (Eventually.of_forall fun ω => ?_)
    · exact (by unfold wN; fun_prop : Measurable fun ω : E => wN γ ‖l • ω‖ ^ 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact wN_sq_le_one hγ _
  · refine wN_sq_antitone hγ (norm_nonneg _) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
    nlinarith [norm_nonneg ω]

/-- **Ball to cube**: `∫_{B(π/h)} w_γ(|ω|₂)² ≤ ∫_{C_h} m_γ²`. -/
theorem setIntegral_ball_le_cube {γ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) :
    ∫ ω in ball (0 : E) (π / h), wN γ ‖ω‖ ^ 2 ≤ ∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2 := by
  have hr : (0 : ℝ) ≤ (1 - 0) * π / h := by rw [sub_zero, one_mul]; positivity
  have hpre : (ball (0 : E) (π / h)) = WithLp.ofLp ⁻¹' (WithLp.toLp 2 ⁻¹' ball (0 : E) (π / h)) := by
    ext ω; simp
  have hT := MLEJets.PcLower.setIntegral_ofLp (d := d) (WithLp.toLp 2 ⁻¹' ball (0 : E) (π / h))
    (fun v => mEnv h γ v ^ 2)
  have hmeasS : MeasurableSet (WithLp.toLp 2 ⁻¹' ball (0 : E) (π / h) : Set (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 _).measurable measurableSet_ball
  calc ∫ ω in ball (0 : E) (π / h), wN γ ‖ω‖ ^ 2
      ≤ ∫ ω in ball (0 : E) (π / h), mEnv h γ (WithLp.ofLp ω) ^ 2 := by
        refine setIntegral_mono_on (integrableOn_wN_sq_ball γ hγ _) ?_ measurableSet_ball fun ω hω => ?_
        · refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne ?_
            (Eventually.of_forall fun ω => ?_)
          · exact (((continuous_mEnv h γ).comp (PiLp.continuous_ofLp 2 _)).pow 2).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h0 := mEnv_nonneg (d := d) h γ (WithLp.ofLp ω)
            have h1 := mEnv_le_one (d := d) (h := h) hγ (WithLp.ofLp ω)
            nlinarith
        · have hn : ‖ω‖ < π / h := by simpa using hω
          have hs : ‖(WithLp.ofLp ω : Fin d → ℝ)‖ ≤ π / h := (MLEJets.PcLower.norm_ofLp_le ω).trans hn.le
          rw [mEnv_eq_wEnv hh hs]
          unfold wN wEnv
          rw [abs_of_nonneg (norm_nonneg ω)]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [MLEJets.PcLower.norm_ofLp_le ω])
            (by linarith)
    _ = ∫ v in (WithLp.toLp 2 ⁻¹' ball (0 : E) (π / h) : Set (Fin d → ℝ)), mEnv h γ v ^ 2 := by
        rw [← hT, ← hpre]
    _ ≤ ∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2 := by
        refine setIntegral_mono_set (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)
          (Eventually.of_forall fun v => sq_nonneg _) (Eventually.of_forall fun v hv => ?_)
        rw [mem_gridCube hr, sub_zero, one_mul]
        have hn : ‖(WithLp.toLp 2 v : E)‖ < π / h := by simpa using hv
        exact (norm_le_norm_toLp v).trans hn.le

/-! ### The Part 1 family as a folded Part 3 grid model -/

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

/-- the tilt exponent `Σ_a p_a s_a(ω)` -/
noncomputable def tiltE (p : P3Vec q × P3Vec 0) (v : Fin d → ℝ) : ℝ :=
  ∑ a, WithLp.ofLp p.1 a * P.sc a (WithLp.toLp 2 v)

/-- the tilted density `f_p = f₀ exp(Σ_a p_a s_a)` -/
noncomputable def tiltF (p : P3Vec q × P3Vec 0) (v : Fin d → ℝ) : ℝ := P.f0R v * Real.exp (P.tiltE p v)

/-- `∂_{p_a} f_p = s_a f_p` -/
noncomputable def tiltD (p : P3Vec q × P3Vec 0) (a : Fin q) (v : Fin d → ℝ) : ℝ :=
  P.sc a (WithLp.toLp 2 v) * P.tiltF p v

/-- `∂_{p_a}∂_{p_b} f_p = s_as_b f_p` -/
noncomputable def tiltD2 (p : P3Vec q × P3Vec 0) (a b : Fin q) (v : Fin d → ℝ) : ℝ :=
  P.sc a (WithLp.toLp 2 v) * P.sc b (WithLp.toLp 2 v) * P.tiltF p v

lemma tiltF_zero : P.tiltF 0 = P.f0R := by
  funext v; simp [tiltF, tiltE]

lemma tiltD_zero (a : Fin q) : P.tiltD 0 a = P.g0R a := by
  funext v; simp only [tiltD, tiltF_zero, g0R]

lemma tiltE_abs_le {p : P3Vec q × P3Vec 0} (hp : p ∈ ball (0 : P3Vec q × P3Vec 0) 1) (v : Fin d → ℝ) :
    |P.tiltE p v| ≤ q * P.Cℓ := by
  have hp1 : ‖p‖ < 1 := by simpa using hp
  have hc : ∀ a, |WithLp.ofLp p.1 a| ≤ 1 := fun a =>
    ((norm_le_pi_norm (WithLp.ofLp p.1) a).trans ((norm_ofLp_le_euclid p.1).trans (norm_fst_le p))).trans hp1.le
  unfold tiltE
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |WithLp.ofLp p.1 a * P.sc a (WithLp.toLp 2 v)| ≤ ∑ _a : Fin q, P.Cℓ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        calc |WithLp.ofLp p.1 a| * |P.sc a (WithLp.toLp 2 v)| ≤ 1 * P.Cℓ :=
              mul_le_mul (hc a) (P.sc_le_Cℓ a _) (abs_nonneg _) zero_le_one
          _ = P.Cℓ := one_mul _
    _ = q * P.Cℓ := by simp

lemma C0_nonneg : 0 ≤ P.C0 := by
  have h0 := (P.lo 0).trans (P.hi 0)
  rw [norm_zero, add_zero, Real.one_rpow, mul_one, mul_one] at h0
  linarith [P.c0_pos]

lemma tiltF_pos (p : P3Vec q × P3Vec 0) (v : Fin d → ℝ) : 0 < P.tiltF p v :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma tiltE_line (p : P3Vec q × P3Vec 0) (a : Fin q) (τ : ℝ) (v : Fin d → ℝ) :
    P.tiltE (p + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec 0))) v =
      P.tiltE p v + τ * P.sc a (WithLp.toLp 2 v) := by
  unfold tiltE
  simp only [Prod.fst_add, Prod.smul_fst, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma measurable_f0R : Measurable P.f0R :=
  Real.measurable_exp.comp ((P.meas _ _).comp (PiLp.continuous_toLp 2 _).measurable)

lemma measurable_scR (a : Fin q) : Measurable fun v : Fin d → ℝ => P.sc a (WithLp.toLp 2 v) :=
  (P.sc_meas a).comp (PiLp.continuous_toLp 2 _).measurable

lemma measurable_tiltF (p : P3Vec q × P3Vec 0) : Measurable (P.tiltF p) :=
  P.measurable_f0R.mul (Real.measurable_exp.comp
    (Finset.measurable_sum _ fun a _ => (P.measurable_scR a).const_mul _))

lemma abs_sc_le_w (a : Fin q) (v : Fin d → ℝ) :
    |P.sc a (WithLp.toLp 2 v)| ≤ P.Cℓ * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ a) := by
  have h := P.sc_abs_le a (WithLp.toLp 2 v)
  unfold wN at h
  rwa [abs_of_nonneg (norm_nonneg _)] at h

/-- **The Part 1 family on a full grid as a `P3FoldModelAB q 0 d`** (`ϑ₀ = 0`, no nuisance, `Θ' = B(0,1)`):
`f_p = f₀ exp(Σ p_a s_a)`. Assumptions A–B on `Θ'` from `ass:ellip` (`c₀w_s ≤ f₀ ≤ C₀w_s`) and the score bound
`|s_a| ≤ C_ℓ w_{γ_a}`. -/
noncomputable def gridModel (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) : P3FoldModelAB q 0 d where
  N := Nn
  ϑ0 := 0
  η0 := 0
  Δ := fun _ _ => 1
  noise := none
  h := h
  m := m
  Θ' := ball 0 1
  fθ := P.tiltF
  dθ := P.tiltD
  d2θ := P.tiltD2
  γ := P.γ
  c := P.c0 * Real.exp (-(q * P.Cℓ))
  C := P.C0 * Real.exp (q * P.Cℓ)
  A := P.Cℓ + P.Cℓ ^ 2
  s := P.s
  hAB :=
    { c_pos := mul_pos P.c0_pos (Real.exp_pos _)
      A_nonneg := by have := P.Cℓ_nonneg; positivity
      s_gt := P.s_gt
      γ_nonneg := P.γ_nonneg
      lo := fun p hp v => by
        have h1 := P.lo (WithLp.toLp 2 v)
        have h2 : Real.exp (-(q * P.Cℓ)) ≤ Real.exp (P.tiltE p v) :=
          Real.exp_le_exp.2 (neg_le_of_abs_le (P.tiltE_abs_le hp v))
        show _ ≤ P.f0R v * Real.exp (P.tiltE p v)
        calc P.c0 * Real.exp (-(q * P.Cℓ)) * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.s)
            = P.c0 * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.s) * Real.exp (-(q * P.Cℓ)) := by ring
          _ ≤ P.f0R v * Real.exp (P.tiltE p v) := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      hi := fun p hp v => by
        have h1 := P.hi (WithLp.toLp 2 v)
        have h2 : Real.exp (P.tiltE p v) ≤ Real.exp (q * P.Cℓ) :=
          Real.exp_le_exp.2 (le_of_abs_le (P.tiltE_abs_le hp v))
        show P.f0R v * Real.exp (P.tiltE p v) ≤ _
        calc P.f0R v * Real.exp (P.tiltE p v) ≤ P.C0 * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.s) * Real.exp (q * P.Cℓ) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg P.C0_nonneg (by positivity))
          _ = _ := by ring
      d1 := fun p hp a v => by
        show |P.sc a (WithLp.toLp 2 v) * P.tiltF p v| ≤ _
        rw [abs_mul, abs_of_pos (P.tiltF_pos p v)]
        refine mul_le_mul_of_nonneg_right ((P.abs_sc_le_w a v).trans ?_) (P.tiltF_pos p v).le
        exact mul_le_mul_of_nonneg_right (by nlinarith [P.Cℓ_nonneg]) (by positivity)
      d2 := fun p hp a b v => by
        show |P.sc a (WithLp.toLp 2 v) * P.sc b (WithLp.toLp 2 v) * P.tiltF p v| ≤ _
        rw [abs_mul, abs_mul, abs_of_pos (P.tiltF_pos p v)]
        refine mul_le_mul_of_nonneg_right ?_ (P.tiltF_pos p v).le
        have ha := P.abs_sc_le_w a v
        have hb := P.abs_sc_le_w b v
        have hwa : 0 ≤ (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ a) := by positivity
        have hwb : 0 ≤ (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ b) := by positivity
        calc |P.sc a (WithLp.toLp 2 v)| * |P.sc b (WithLp.toLp 2 v)|
            ≤ (P.Cℓ * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ a)) * (P.Cℓ * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ b)) :=
              mul_le_mul ha hb (abs_nonneg _) (mul_nonneg P.Cℓ_nonneg hwa)
          _ = P.Cℓ ^ 2 * ((1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ a) * (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.γ b)) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [P.Cℓ_nonneg]) (mul_nonneg hwa hwb) }
  isOpen := isOpen_ball
  mem0 := mem_ball_self one_pos
  hdiff := fun p _ a v => by
    have e : (fun τ : ℝ => P.tiltF (p + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec 0))) v) =
        fun τ => P.f0R v * Real.exp (P.tiltE p v + τ * P.sc a (WithLp.toLp 2 v)) := by
      funext τ; rw [tiltF, P.tiltE_line]
    rw [e]
    have hl : HasDerivAt (fun τ : ℝ => P.tiltE p v + τ * P.sc a (WithLp.toLp 2 v)) (1 * P.sc a (WithLp.toLp 2 v)) 0 :=
      ((hasDerivAt_id 0).mul_const _).const_add _
    have := (hl.exp).const_mul (P.f0R v)
    convert this using 1
    simp only [tiltD, tiltF, zero_mul, add_zero, one_mul]; ring
  fθ_meas := fun p _ => P.measurable_tiltF p
  dθ_meas := fun p _ a => (P.measurable_scR a).mul (P.measurable_tiltF p)
  Δ_pos := fun _ _ => one_pos
  hh := hh
  hh1 := hh1
  hm := hm

/-- The Whittle matrix of `P` on the grid: `J_h = c_D/2 ∫_{C_h} s_{h,a}s_{h,b}`, `s_{h,a} = (s_af₀)_h/(f₀)_h`. -/
noncomputable def whJ (cD : ℝ) (h : ℕ → ℝ) (n : ℕ) (a b : Fin q) : ℝ :=
  cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, p3Sym h P.f0R P.g0R n a ω * p3Sym h P.f0R P.g0R n b ω

section GridModel

variable (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n))

lemma gridModel_base_f : (P.gridModel Nn h m hh hh1 hm).fθ ((P.gridModel Nn h m hh hh1 hm).ϑ0,
    (P.gridModel Nn h m hh hh1 hm).η0) = P.f0R := by
  show P.tiltF (0, 0) = _; rw [Prod.mk_zero_zero, tiltF_zero]

lemma gridModel_base_d : (fun a => (P.gridModel Nn h m hh hh1 hm).dθ ((P.gridModel Nn h m hh hh1 hm).ϑ0,
    (P.gridModel Nn h m hh hh1 hm).η0) a) = P.g0R := by
  funext a; show P.tiltD (0, 0) a = _; rw [Prod.mk_zero_zero, tiltD_zero]

lemma gridModel_Jmat (cD : ℝ) (n : ℕ) (a b : Fin q) :
    (P.gridModel Nn h m hh hh1 hm).Jmat cD n a b = P.whJ cD h n a b := by
  show cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
    p3Sym h ((P.gridModel Nn h m hh hh1 hm).fθ ((P.gridModel Nn h m hh hh1 hm).ϑ0,
      (P.gridModel Nn h m hh hh1 hm).η0)) (fun a => (P.gridModel Nn h m hh hh1 hm).dθ
        ((P.gridModel Nn h m hh hh1 hm).ϑ0, (P.gridModel Nn h m hh hh1 hm).η0) a) n a ω *
    p3Sym h ((P.gridModel Nn h m hh hh1 hm).fθ ((P.gridModel Nn h m hh hh1 hm).ϑ0,
      (P.gridModel Nn h m hh hh1 hm).η0)) (fun a => (P.gridModel Nn h m hh hh1 hm).dθ
        ((P.gridModel Nn h m hh hh1 hm).ϑ0, (P.gridModel Nn h m hh hh1 hm).η0) a) n b ω = _
  rw [gridModel_base_f, gridModel_base_d]; rfl

/-- **The Part 3 information of the grid model at the truth is the Part 1 information** (`Iθ_grid_fold'`). -/
theorem gridModel_Info {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n))
    (hxm : ∀ n, x n = fun j => h n • zE (m n j)) (cD : ℝ) (Aₜ : P3Atoms q 0 Nn) (n : ℕ) :
    ((((P.gridModel Nn h m hh hh1 hm).withJNorm cD).toFoldCov.toCovData.toModel Aₜ).Info n 0
      (((P.gridModel Nn h m hh hh1 hm).withJNorm cD).toFoldCov.toCovData.toModel Aₜ).η0) = P.Iθ Nn x hx n := by
  set M' := (P.gridModel Nn h m hh hh1 hm).withJNorm cD
  rw [(M'.toFoldCov.toCovData.isCovModel_toModel Aₜ).Info_eq n]
  ext a b
  rw [Matrix.of_apply, P.Iθ_grid_fold' Nn x hx hh hh1 m hxm n a b]
  have hS : M'.toFoldCov.toCovData.Sig n 0 M'.toFoldCov.toCovData.η0 =
      specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) P.f0R)) := by
    show specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (foldE (h n) (P.tiltF (M'.ptS n 0 M'.η0)))) = _
    rw [M'.ptS_zero_eta0, hxm n]
    show specCov volume _ ((Ch (h n) : Set E).indicator (foldE (h n) (P.tiltF (0, 0)))) = _
    rw [Prod.mk_zero_zero, tiltF_zero]
  have hdS : ∀ a, M'.toFoldCov.toCovData.dSig n M'.toFoldCov.toCovData.η0 a =
      specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) (P.g0R a))) := by
    intro a
    show specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (foldE (h n) (P.tiltD (M'.ϑ0, M'.ηs M'.η0) a))) = _
    rw [hxm n, show (M'.ϑ0, M'.ηs M'.η0) = (0 : P3Vec q × P3Vec 0) from
      Prod.ext rfl (Subsingleton.elim _ _), tiltD_zero]
  simp only [hS, hdS]
  rfl

end GridModel

/-- **`J_{n,a} ≤ C ∫_{C_h} m_{γ_a}²` on a grid in a bounded set**: `N_n ≤ (2R+3)^d h^{-d}`, so the ball
`|ω| < N_n^{1/d}` lies in `B(λπ/h)`, `λ = max(1, (2R+3)/π)`; then scaling and `B(π/h) ⊆ C_h`. -/
theorem Jm_le_cube (hd : 0 < d) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (Nn : ℕ → ℕ) {h : ℕ → ℝ}
    (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hin : ∀ n j, h n • zE (m n j) ∈ Dd) :
    ∃ C, 0 ≤ C ∧ ∀ n a, P.Jm Nn n a ≤ C * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := hDd.exists_norm_le
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  set L := 2 * R + 3
  have hL : 0 < L := by positivity
  set l := max 1 (L / π)
  have hl : 1 ≤ l := le_max_left _ _
  refine ⟨l ^ d, by positivity, fun n a => ?_⟩
  have hhn := hh n
  -- the number of points
  have hb : ∀ i j, |h n * (m n i j : ℝ)| ≤ R := by
    intro i j
    have h1 : ‖h n • zE (m n i)‖ ≤ R := (hR₀ _ (hin n i)).trans (le_max_left _ _)
    refine le_trans ?_ h1
    have := PiLp.norm_apply_le (h n • zE (m n i)) j
    simpa [zE, zvec] using this
  have hcard := card_le_of_grid_abs_le' hhn (hh1 n) hR (m n) (hm n) hb
  have hrad : (Nn n : ℝ) ^ ((d : ℝ)⁻¹) ≤ l * (π / h n) := by
    have e : L ^ d / h n ^ d = (L / h n) ^ d := (div_pow _ _ _).symm
    rw [e] at hcard
    have h1 : (Nn n : ℝ) ^ ((d : ℝ)⁻¹) ≤ ((L / h n) ^ d) ^ ((d : ℝ)⁻¹) :=
      rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at h1
    refine h1.trans ?_
    calc L / h n = (L / π) * (π / h n) := by field_simp
      _ ≤ l * (π / h n) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hγ := P.γ_nonneg a
  calc P.Jm Nn n a = ∫ ω in ball (0 : E) ((Nn n : ℝ) ^ ((d : ℝ)⁻¹)), wN (P.γ a) ‖ω‖ ^ 2 := rfl
    _ ≤ ∫ ω in ball (0 : E) (l * (π / h n)), wN (P.γ a) ‖ω‖ ^ 2 :=
        setIntegral_mono_set (integrableOn_wN_sq_ball _ hγ _) (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (ball_subset_ball hrad))
    _ ≤ l ^ d * ∫ ω in ball (0 : E) (π / h n), wN (P.γ a) ‖ω‖ ^ 2 := setIntegral_ball_scale hγ hl
    _ ≤ l ^ d * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_ball_le_cube hγ hhn) (by positivity)

lemma gridModel_base_d' (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) (a : Fin q) :
    (P.gridModel Nn h m hh hh1 hm).dθ ((P.gridModel Nn h m hh hh1 hm).ϑ0, (P.gridModel Nn h m hh hh1 hm).η0) a =
      P.g0R a :=
  congrFun (P.gridModel_base_d Nn h m hh hh1 hm) a

lemma f0R_even (v : Fin d → ℝ) : P.f0R (-v) = P.f0R v := by
  have e : (WithLp.toLp 2 (-v) : E) = -WithLp.toLp 2 v := rfl
  simp only [f0R, e, P.even]

lemma g0R_even (a : Fin q) (v : Fin d → ℝ) : P.g0R a (-v) = P.g0R a v := by
  have e : (WithLp.toLp 2 (-v) : E) = -WithLp.toLp 2 v := rfl
  simp only [g0R, e, P.sc_even, P.f0R_even]

/-- trivial Part 3 atoms (unused by the information statements) -/
def gridAtoms (q : ℕ) (Nn : ℕ → ℕ) : P3Atoms q 0 Nn :=
  { Lreml := fun _ _ _ _ => 0, specLo := fun _ _ _ => 0, specHi := fun _ _ _ => 0, sigR := fun _ _ _ => 0,
    sigD := fun _ _ _ _ => 0, bessel := fun _ => True, envL2 := fun _ _ => 0, envL4 := fun _ _ => 0,
    envSup := fun _ _ _ => 0, lowFreq := fun _ _ => True, envE := fun _ _ _ => True, nuis1 := fun _ _ _ => True,
    nuis2 := fun _ _ _ => True, baseB := fun _ => True }

lemma rpow_half_mul_self_mul {x : ℝ} (hx : 0 < x) : x ^ (-(1 : ℝ) / 2) * x * x ^ (-(1 : ℝ) / 2) = 1 := by
  have h1 : x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) = x⁻¹ := by
    rw [← rpow_add hx]; norm_num; exact rpow_neg_one x
  calc x ^ (-(1 : ℝ) / 2) * x * x ^ (-(1 : ℝ) / 2) = (x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2)) * x := by ring
    _ = 1 := by rw [h1, inv_mul_cancel₀ hx.ne']

lemma rpow_half_sq' {x : ℝ} (hx : 0 < x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [sq, ← rpow_add hx]; norm_num; exact rpow_neg_one x

/-- **`cor:verify`(c), `ass:info` on grids** (`supp/part1.tex`, Corollary `cor:verify`(c); `thm:info`, `thm:main2`).
The Part 1 family `P` on a full grid `x_j = h m_j` (`G_h = hℤ^d ∩ D`, `D` bounded with `|D̄| > 0`, `|∂D| = 0`,
`0 < h ≤ 1`, `h → 0`). Conditions of `thm:main2` read on `P`: the `ω`-gradient bounds of Assumption B for `f₀` and
`s_af₀` (`hfω`, `hgω`), `γ_a ≤ d/2`, the first part of Assumption C (`hC1`), and the Whittle limit
`Γ_h = diag(J_h)^{-1/2}J_h diag(J_h)^{-1/2} → Γ ≻ 0` (`hW`, `J_h = whJ`). Then
`diag(J_h)^{-1/2} Iₙ diag(J_h)^{-1/2} → Γ` (`Iₙ` the Part 1 information, through `P3_thm_info_AB_closed`), and
**`ass:info` holds** for the Part 1 model (`cor_verify_info`; the bound `Δ²J ≤ C` from `Jm_le_cube` and `hC1`). -/
theorem cor_verify_c_info (hd : 1 ≤ d) {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0R (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0R η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0R a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0R η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJ cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJ cD h n a a ^ (-(1 : ℝ) / 2) * P.whJ cD h n a b *
      P.whJ cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (Nn n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => P.whJ cD h n a a ^ (-(1 : ℝ) / 2) * P.Iθ Nn x hx n a b *
      P.whJ cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model Nn x hx Θ Dset O trE2 kl₁ kl₂) := by
  subst hcD
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  set M := P.gridModel Nn h m hh hh1 hm with hMdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨C1, hC1⟩ := hC1
  -- `J_{h,aa} > 0`
  have hJpos : ∀ n a, 0 < P.whJ cD h n a a := by
    intro n a
    have hI : 0 < ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
        (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)]
      have hsupp : Function.support (fun ω => mEnv (d := d) (h n) (P.γ a) ω ^ 2) = Set.univ :=
        Set.eq_univ_of_forall fun ω => (pow_pos (mEnv_pos _ _ ω) 2).ne'
      rw [hsupp, Set.univ_inter, pos_iff_ne_zero]
      intro h0
      have hr : (0 : ℝ) ≤ (1 - 0) * π / h n := div_nonneg (by simp [pi_pos.le]) (hh n).le
      have hv := volume_gridCube (d := d) hr
      rw [h0, ENNReal.toReal_zero] at hv
      have : 0 < (2 * ((1 - 0) * π / h n)) ^ d :=
        pow_pos (mul_pos two_pos (div_pos (by simp [pi_pos]) (hh n))) _
      linarith
    have hJ0 : 0 ≤ P.whJ cD h n a a :=
      mul_nonneg (by positivity) (setIntegral_nonneg (gridCube_measurable _ _) fun ω _ => mul_self_nonneg _)
    rcases hJ0.lt_or_eq with h' | h'
    · exact h'
    · have := hC1 n a; rw [← h', mul_zero] at this; linarith
  set Δ' : ℕ → Fin q → ℝ := fun n a => P.whJ cD h n a a ^ (-(1 : ℝ) / 2) with hΔ'def
  have hΔ'pos : ∀ n a, 0 < Δ' n a := fun n a => rpow_pos_of_pos (hJpos n a) _
  have hnorm : ∀ n a, M.normD cD n a = Δ' n a := by
    intro n a
    unfold P3FoldModelAB.normD
    rw [P.gridModel_Jmat, ite_eq_left (hJpos n a)]
  -- `thm:info` on the grid model
  have key := P3_thm_info_AB_closed M hd hDm hDd hDd0 hDf hgrid (gridAtoms q Nn) hAω
    (f' := f') (fun η => by rw [P.gridModel_base_f]; exact hfω η)
    (fun η => by rw [P.gridModel_base_f]; exact hfω' η)
    (fun η => by rw [P.gridModel_base_f]; exact P.f0R_even η)
    (fun a η => by rw [P.gridModel_base_d']; exact P.g0R_even a η)
    (g' := g') (fun a η hη => by rw [P.gridModel_base_d']; exact hgω a η hη)
    (fun a η hη => by rw [P.gridModel_base_f]; exact hgω' a η hη) hh0 hγd
    ⟨C1, fun n a => by rw [P.gridModel_Jmat]; exact hC1 n a⟩
  have key' : ∀ a b, Tendsto (fun n => Δ' n a * (P.Iθ Nn x hx n a b - P.whJ cD h n a b) * Δ' n b) atTop (𝓝 0) := by
    intro a b
    have hc := ((continuous_id.matrix_elem a b).tendsto (0 : Matrix (Fin q) (Fin q) ℝ)).comp key
    simp only [id, Matrix.zero_apply] at hc
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    rw [P3norm_apply, Matrix.sub_apply, P.gridModel_Info Nn h m hh hh1 hm hx hxm cD (gridAtoms q Nn) n,
      P.gridModel_Jmat]
    show M.normD cD n a * _ * M.normD cD n b = _
    rw [hnorm, hnorm]
  have hconv : ∀ a b, Tendsto (fun n => Δ' n a * P.Iθ Nn x hx n a b * Δ' n b) atTop (𝓝 (Γ a b)) := by
    intro a b
    have := (key' a b).add (hW a b)
    rw [zero_add] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [hΔ'def]; ring
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    exact (rpow_half_mul_self_mul (hJpos n a)).symm
  -- `Δ'² J_{n,a} ≤ C`
  have hin : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  obtain ⟨Cc, hCc, hJm⟩ := P.Jm_le_cube (by omega) hDd Nn m hh hh1 hm hin
  have hJ : ∀ᶠ n in atTop, ∀ a, Δ' n a ^ 2 * P.Jm Nn n a ≤ Cc * |C1| + 1 := by
    refine Eventually.of_forall fun n a => ?_
    have hJ := hJpos n a
    have h1 : P.Jm Nn n a ≤ Cc * (|C1| * P.whJ cD h n a a) :=
      (hJm n a).trans (mul_le_mul_of_nonneg_left ((hC1 n a).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hJ.le)) hCc)
    show (P.whJ cD h n a a ^ (-(1 : ℝ) / 2)) ^ 2 * _ ≤ _
    rw [rpow_half_sq' hJ]
    calc (P.whJ cD h n a a)⁻¹ * P.Jm Nn n a ≤ (P.whJ cD h n a a)⁻¹ * (Cc * (|C1| * P.whJ cD h n a a)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hJ.le)
      _ = Cc * |C1| := by field_simp
      _ ≤ Cc * |C1| + 1 := by linarith
  refine ⟨hconv, Partials19b.cor_verify_info (P.model Nn x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale Nn x hx (P.Δn Nn x hx) n P.η0) (fun _ _ => rfl) hΔ'pos hconv hdiag hΓ
    (C := Cc * |C1| + 1) (by positivity) hJ trivial⟩

end P1ScoreFamily

end MLEJets.Bridge
