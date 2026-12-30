import MLEJets.Bridge.P3CovFolded
import MLEJets.Bridge.Part3ElemInputs
import GaussianLean.Lattice.TsumDerivSymb

/-!
# Part 3: the concrete `P3FoldCov` from Assumptions A–B (fields `lip`, `deriv`, `pd` proved)

`P3FoldModelAB q r d` collects the paper's inputs for the folded grid model: the spectral densities
`f_{ϑ,η}` on an open parameter set `Θ' ∋ (ϑ₀,η₀)` with the Euclidean Assumptions A–B (`P3AssABEuclid`), `∂_{ϑ_a}f = d_af`
(differentiability, (B1)), measurability, the grid design `xⱼ = h mⱼ` (`m` injective), `0 < h ≤ 1`, `Δ > 0`.

`P3FoldModelAB.toFoldCov` builds the folded covariance data, `F n u η = (f_{ϑ₀+Δₙu,η})_h`, `dF n η a = (∂_af_{ϑ₀,η})_h`
(parameters outside `Θ'` are sent to `(ϑ₀,ηs)`, `ηs = η` when `(ϑ₀,η) ∈ Θ'`, else `η₀`: this changes nothing near `u = 0`):
* `lip`, `deriv`: termwise differentiation of the lattice sum in `u_a` (`GaussianLean.hasDerivAt_foldSum_param`,
  `foldSum_param_lip`) with the (B1) majorant `|∂_af| ≤ A f ≤ AC(1+|ω|)^{-s}`;
* `pd`: `P3FoldCov.pd_of_grid` with `f_h > 0` (`foldSum_pos`).

`P3_thm_info_folded_upper_AB`: `P3_thm_info_folded_upper` for this model, with `F_h = (f_{ϑ₀,η₀})_h`; the
hypotheses `hF0`, `hdF` are proved (given `G.f = f_{ϑ₀,η₀}`, `G.g_a = ∂_af_{ϑ₀,η₀}`), no structural hypothesis left.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The paper's inputs for the folded grid model** (Assumptions A–B on an open `Θ'`, grid design). -/
structure P3FoldModelAB (q r d : ℕ) where
  N : ℕ → ℕ
  ϑ0 : P3Vec q
  η0 : P3Vec r
  Δ : ℕ → Fin q → ℝ
  noise : Option (Fin q)
  h : ℕ → ℝ
  m : ∀ n, Fin (N n) → (Fin d → ℤ)
  Θ' : Set (P3Vec q × P3Vec r)
  fθ : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ
  dθ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ
  d2θ : P3Vec q × P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ
  γ : Fin q → ℝ
  c : ℝ
  C : ℝ
  A : ℝ
  s : ℝ
  hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s
  isOpen : IsOpen Θ'
  mem0 : (ϑ0, η0) ∈ Θ'
  /-- (B1): `d_af_θ = ∂_{ϑ_a}f_θ` -/
  hdiff : ∀ p ∈ Θ', ∀ a ω, HasDerivAt
    (fun τ : ℝ => fθ (p + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ω) (dθ p a ω) 0
  fθ_meas : ∀ p ∈ Θ', Measurable (fθ p)
  dθ_meas : ∀ p ∈ Θ', ∀ a, Measurable (dθ p a)
  Δ_pos : ∀ n a, 0 < Δ n a
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  hm : ∀ n, Function.Injective (m n)

namespace P3FoldModelAB

open Classical

variable (M : P3FoldModelAB q r d)

/-- the nuisance, sent to `η₀` when `(ϑ₀,η) ∉ Θ'` -/
noncomputable def ηs (η : P3Vec r) : P3Vec r := if (M.ϑ0, η) ∈ M.Θ' then η else M.η0

/-- `(ϑ₀ + Δₙu, η)` -/
noncomputable def pt (n : ℕ) (u : P3Vec q) (η : P3Vec r) : P3Vec q × P3Vec r :=
  (M.ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * WithLp.ofLp u b), η)

/-- the parameter used, inside `Θ'` -/
noncomputable def ptS (n : ℕ) (u : P3Vec q) (η : P3Vec r) : P3Vec q × P3Vec r :=
  if M.pt n u (M.ηs η) ∈ M.Θ' then M.pt n u (M.ηs η) else (M.ϑ0, M.ηs η)

lemma base_mem (η : P3Vec r) : (M.ϑ0, M.ηs η) ∈ M.Θ' := by
  unfold ηs; split_ifs with h
  · exact h
  · exact M.mem0

lemma ptS_mem (n : ℕ) (u : P3Vec q) (η : P3Vec r) : M.ptS n u η ∈ M.Θ' := by
  unfold ptS; split_ifs with h
  · exact h
  · exact M.base_mem η

lemma pt_single (n : ℕ) (a : Fin q) (t : ℝ) (η : P3Vec r) :
    M.pt n (t • EuclideanSpace.single a 1) η =
      (M.ϑ0, η) + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) := by
  unfold pt
  ext b
  · simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst hb; simp [mul_comm]
    · simp [hb]
  · simp

lemma pt_zero (n : ℕ) (η : P3Vec r) : M.pt n 0 η = (M.ϑ0, η) := by
  unfold pt; ext b <;> simp

/-- sup-norm bounds on `Θ'` -/
lemma f_nonneg {p} (hp : p ∈ M.Θ') (ξ : Fin d → ℝ) : 0 ≤ M.fθ p ξ :=
  le_trans (by have := M.hAB.c_pos; positivity) (M.hAB.lo p hp ξ)

lemma s_nonneg : 0 ≤ M.s := (Nat.cast_nonneg d).trans M.hAB.s_gt.le

lemma sup_bounds {p} (hp : p ∈ M.Θ') :
    (∀ η, M.c * (max 1 √d) ^ (-M.s) * (1 + ‖η‖) ^ (-M.s) ≤ M.fθ p η) ∧
      (∀ η, M.fθ p η ≤ M.C * (1 + ‖η‖) ^ (-M.s)) :=
  supBounds_of_euclid M.hAB.c_pos.le M.s_nonneg (M.hAB.lo p hp) (M.hAB.hi p hp)

lemma C_nonneg : 0 ≤ M.C := by
  have h1 := (M.f_nonneg M.mem0 0).trans ((M.sup_bounds M.mem0).2 0)
  have h2 : 0 < (1 + ‖(0 : Fin d → ℝ)‖) ^ (-M.s) := by positivity
  by_contra hn; push Not at hn; nlinarith

lemma abs_f_le {p} (hp : p ∈ M.Θ') (ξ : Fin d → ℝ) : |M.fθ p ξ| ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by
  rw [abs_of_nonneg (M.f_nonneg hp ξ)]; exact (M.sup_bounds hp).2 ξ

lemma abs_d_le {p} (hp : p ∈ M.Θ') (a : Fin q) (ξ : Fin d → ℝ) :
    |M.dθ p a ξ| ≤ M.A * M.C * (1 + ‖ξ‖) ^ (-M.s) := by
  refine (M.hAB.d1 p hp a ξ).trans ?_
  have hw : (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))])
      (by linarith [M.hAB.γ_nonneg a])
  have hA := M.hAB.A_nonneg
  calc M.A * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a) * M.fθ p ξ
      ≤ M.A * 1 * M.fθ p ξ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA) (M.f_nonneg hp ξ)
    _ ≤ M.A * M.C * (1 + ‖ξ‖) ^ (-M.s) := by
        rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left ((M.sup_bounds hp).2 ξ) hA

lemma foldE_meas {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (h : ℝ) : Measurable (foldE (d := d) h g) :=
  (measurable_foldSum hg h).comp (PiLp.continuous_ofLp 2 _).measurable

lemma integrableOn_foldE {p} (hp : p ∈ M.Θ') (n : ℕ) :
    IntegrableOn (foldE (M.h n) (M.fθ p)) (Ch (M.h n) : Set E) := by
  refine Measure.integrableOn_of_bounded (M := M.C * foldOneConst 1 M.s d) (volume_Ch_ne_top _)
    (foldE_meas (M.fθ_meas p hp) _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_foldSum_le M.hAB.s_gt (M.hh n) (M.abs_f_le hp) _).trans
    (mul_le_mul_of_nonneg_left (foldSum_wpow_le M.hAB.s_gt (M.hh n) (M.hh1 n) _) M.C_nonneg)

/-- the folded densities `F n u η = (f_{ϑ₀+Δₙu,η})_h` -/
noncomputable def F (n : ℕ) (u : P3Vec q) (η : P3Vec r) : E → ℝ := foldE (M.h n) (M.fθ (M.ptS n u η))

/-- their folded `ϑ_a`-derivatives `(∂_af_{ϑ₀,η})_h` -/
noncomputable def dF (n : ℕ) (η : P3Vec r) (a : Fin q) : E → ℝ := foldE (M.h n) (M.dθ (M.ϑ0, M.ηs η) a)

/-- the local data along `u = t e_a`: radius `ε`, `F n (te_a) η = (f_{p + tΔ e})_h` on `ball 0 ε` -/
lemma local_line (n : ℕ) (η : P3Vec r) (a : Fin q) : ∃ ε > 0, ∀ t ∈ ball (0 : ℝ) ε,
    (M.ϑ0, M.ηs η) + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) ∈ M.Θ' ∧
    M.F n (t • EuclideanSpace.single a 1) η =
      foldE (M.h n) (M.fθ ((M.ϑ0, M.ηs η) + (t * M.Δ n a) •
        ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)))) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 M.isOpen _ (M.base_mem η)
  have hΔ := M.Δ_pos n a
  refine ⟨δ / M.Δ n a, div_pos hδ hΔ, fun t ht => ?_⟩
  set e : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have he : ‖e‖ ≤ 1 := by simp [e, Prod.norm_def]
  have hmem : (M.ϑ0, M.ηs η) + (t * M.Δ n a) • e ∈ M.Θ' := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hΔ]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ hΔ] at ht
    calc |t| * M.Δ n a * ‖e‖ ≤ |t| * M.Δ n a * 1 :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ < δ := by linarith
  refine ⟨hmem, ?_⟩
  unfold F ptS
  rw [M.pt_single, ite_eq_left hmem]

lemma hasDerivAt_line {p} (hp : p ∈ M.Θ') (n : ℕ) (a : Fin q) (t : ℝ) (ξ : Fin d → ℝ)
    (ht : p + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r)) ∈ M.Θ') :
    HasDerivAt (fun τ => M.fθ (p + (τ * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ξ)
      (M.Δ n a * M.dθ (p + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) a ξ) t := by
  set e : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have H := M.hdiff _ ht a ξ
  have hl : HasDerivAt (fun τ : ℝ => (τ - t) * M.Δ n a) (1 * M.Δ n a) t :=
    ((hasDerivAt_id t).sub_const t).mul_const _
  rw [show (0 : ℝ) = (t - t) * M.Δ n a by ring] at H
  have hc := (H.comp t hl).congr_deriv (by ring : _ = M.Δ n a * M.dθ (p + (t * M.Δ n a) • e) a ξ)
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  show _ = M.fθ (p + (t * M.Δ n a) • e + ((τ - t) * M.Δ n a) • e) ξ
  rw [add_assoc, ← add_smul, show t * M.Δ n a + (τ - t) * M.Δ n a = τ * M.Δ n a by ring]

end P3FoldModelAB

open P3FoldModelAB in
/-- **The concrete `P3FoldCov`** of the folded grid model from Assumptions A–B: all fields proved. -/
noncomputable def P3FoldModelAB.toFoldCov (M : P3FoldModelAB q r d) : P3FoldCov q r d where
  N := M.N
  η0 := M.η0
  Δ := M.Δ
  noise := M.noise
  h := M.h
  x n j := M.h n • GaussianLean.Poisson.zE (M.m n j)
  F := M.F
  dF := M.dF
  Δ_pos := M.Δ_pos
  F_int n u η := M.integrableOn_foldE (M.ptS_mem n u η) n
  dF_meas n η a := (foldE_meas (M.dθ_meas _ (M.base_mem η) a) _).aestronglyMeasurable
  lip n η a := by
    obtain ⟨ε, hε, hl⟩ := M.local_line n η a
    set p := (M.ϑ0, M.ηs η)
    set K := M.C + M.Δ n a * (M.A * M.C)
    have hA := M.hAB.A_nonneg; have hC := M.C_nonneg; have hΔ := M.Δ_pos n a
    have hK1 : M.C ≤ K := by simp only [K]; nlinarith [mul_nonneg hA hC]
    have hK2 : M.Δ n a * (M.A * M.C) ≤ K := by simp only [K]; linarith
    refine ⟨ε, hε, fun _ => K * foldOneConst 1 M.s d, integrableOn_const (volume_Ch_ne_top _), ?_⟩
    intro ω _ t ht
    have hg : ∀ t ∈ ball (0 : ℝ) ε, ∀ ξ, HasDerivAt
        (fun τ => M.fθ (p + (τ * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ξ)
        (M.Δ n a * M.dθ (p + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) a ξ) t :=
      fun t ht ξ => M.hasDerivAt_line (M.base_mem η) n a t ξ (hl t ht).1
    have hgb : ∀ ξ, |M.fθ (p + ((0 : ℝ) * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ξ|
        ≤ K * (1 + ‖ξ‖) ^ (-M.s) := fun ξ => by
      rw [zero_mul, zero_smul, add_zero]
      exact (M.abs_f_le (M.base_mem η) ξ).trans (mul_le_mul_of_nonneg_right hK1 (by positivity))
    have hg'b : ∀ t ∈ ball (0 : ℝ) ε, ∀ ξ,
        |M.Δ n a * M.dθ (p + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) a ξ|
          ≤ K * (1 + ‖ξ‖) ^ (-M.s) := fun t ht ξ => by
      rw [abs_mul, abs_of_pos hΔ]
      calc M.Δ n a * |M.dθ _ a ξ| ≤ M.Δ n a * (M.A * M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
            mul_le_mul_of_nonneg_left (M.abs_d_le (hl t ht).1 a ξ) hΔ.le
        _ = M.Δ n a * (M.A * M.C) * (1 + ‖ξ‖) ^ (-M.s) := by ring
        _ ≤ K * (1 + ‖ξ‖) ^ (-M.s) := mul_le_mul_of_nonneg_right hK2 (by positivity)
    have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hε
    have e0 := (hl 0 h0).2
    rw [zero_smul] at e0
    show |M.F n _ η ω - M.F n 0 η ω| ≤ _
    rw [(hl t ht).2, e0]
    have := foldSum_param_lip M.hAB.s_gt (M.hh n) hg hgb hg'b (WithLp.ofLp ω) ht
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (foldSum_wpow_le M.hAB.s_gt (M.hh n) (M.hh1 n) _) (hC.trans hK1)) (abs_nonneg t))
  deriv n η a ω _ := by
    obtain ⟨ε, hε, hl⟩ := M.local_line n η a
    set p := (M.ϑ0, M.ηs η)
    set K := M.C + M.Δ n a * (M.A * M.C)
    have hA := M.hAB.A_nonneg; have hC := M.C_nonneg; have hΔ := M.Δ_pos n a
    have hK1 : M.C ≤ K := by simp only [K]; nlinarith [mul_nonneg hA hC]
    have hK2 : M.Δ n a * (M.A * M.C) ≤ K := by simp only [K]; linarith
    have hg : ∀ t ∈ ball (0 : ℝ) ε, ∀ ξ, HasDerivAt
        (fun τ => M.fθ (p + (τ * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ξ)
        (M.Δ n a * M.dθ (p + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) a ξ) t :=
      fun t ht ξ => M.hasDerivAt_line (M.base_mem η) n a t ξ (hl t ht).1
    have hgb : ∀ ξ, |M.fθ (p + ((0 : ℝ) * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ξ|
        ≤ K * (1 + ‖ξ‖) ^ (-M.s) := fun ξ => by
      rw [zero_mul, zero_smul, add_zero]
      exact (M.abs_f_le (M.base_mem η) ξ).trans (mul_le_mul_of_nonneg_right hK1 (by positivity))
    have hg'b : ∀ t ∈ ball (0 : ℝ) ε, ∀ ξ,
        |M.Δ n a * M.dθ (p + (t * M.Δ n a) • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) a ξ|
          ≤ K * (1 + ‖ξ‖) ^ (-M.s) := fun t ht ξ => by
      rw [abs_mul, abs_of_pos hΔ]
      calc M.Δ n a * |M.dθ _ a ξ| ≤ M.Δ n a * (M.A * M.C * (1 + ‖ξ‖) ^ (-M.s)) :=
            mul_le_mul_of_nonneg_left (M.abs_d_le (hl t ht).1 a ξ) hΔ.le
        _ = M.Δ n a * (M.A * M.C) * (1 + ‖ξ‖) ^ (-M.s) := by ring
        _ ≤ K * (1 + ‖ξ‖) ^ (-M.s) := mul_le_mul_of_nonneg_right hK2 (by positivity)
    have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hε
    have hd := hasDerivAt_foldSum_param M.hAB.s_gt (M.hh n) hg hgb hg'b (WithLp.ofLp ω) h0
    have hval : foldSum (M.h n) (fun ξ => M.Δ n a * M.dθ (p + ((0 : ℝ) * M.Δ n a) •
        ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) a ξ) (WithLp.ofLp ω) = M.Δ n a * M.dF n η a ω := by
      rw [zero_mul, zero_smul, add_zero]
      unfold foldSum dF foldE foldSum; rw [tsum_mul_left]
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    show M.F n _ η ω = _
    rw [(hl t ht).2]; rfl
  pd := P3FoldCov.pd_of_grid M.m (fun _ _ => rfl) M.hm M.hh (fun n u η ω => by
      have hb := M.sup_bounds (M.ptS_mem n u η)
      exact foldSum_pos (mul_pos M.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _))
        hb.1 hb.2 M.hAB.s_gt (M.hh n) _)
    (fun n u η => M.integrableOn_foldE (M.ptS_mem n u η) n)

namespace P3CovData

/-- **`thm:info` on the concrete folded model from Assumptions A–B, upper half of D7**: `P3_thm_info_folded_upper`
for `Cv = M.toFoldCov` and `F_h = (f_{ϑ₀,η₀})_h`; the fields `lip`, `deriv`, `pd` of `P3FoldCov` and the hypotheses
`hF0`, `hdF` are proved (`G.f = f_{ϑ₀,η₀}`, `G.g_a = ∂_af_{ϑ₀,η₀}`, `G.h = h`). -/
theorem P3_thm_info_folded_upper_AB (M : P3FoldModelAB q r d) (A : P3Atoms q r M.toFoldCov.toCovData.N)
    (G : P3GridData (M.toFoldCov.toCovData.toModel A) d)
    (hΔ : ∀ n a, M.toFoldCov.toCovData.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0)))
    {CF Mx Cg : ℝ} (hF : P3PcFactsHyp (fun h => foldE h (M.fθ (M.ϑ0, M.η0))) CF Mx Cg)
    (hFe : ∀ h ω, foldE h (M.fθ (M.ϑ0, M.η0)) (-ω) = foldE (d := d) h (M.fθ (M.ϑ0, M.η0)) ω)
    (hhG : G.h = M.h) (hGf : G.f = M.fθ (M.ϑ0, M.η0)) (hGg : G.g = fun a => M.dθ (M.ϑ0, M.η0) a)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {rc Cd : ℝ}
    (hdes : P3ChristDesignR (fun h => foldE h (M.fθ (M.ϑ0, M.η0))) G.h
      (fun n => Finset.univ.image (M.toFoldCov.x n)) Dd rc Cd)
    (htend : Tendsto G.h atTop (𝓝 0))
    (hγ : ∀ a, 0 ≤ G.γ a) (hsm : ∀ n a, Measurable (p3Sym G.h G.f G.g n a))
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym G.h G.f G.g n a ω| ≤ K * mEnv (G.h n) (G.γ a) ω)
    (hcD : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hlow : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a))
        (fun n => (M.toFoldCov.toCovData.toModel A).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (M.toFoldCov.toCovData.toModel A).η0) G.γ G.s →
      P3PcInfoLower G.h G.f G.g G.γ (M.toFoldCov.toCovData.toModel A).Δ (N := (M.toFoldCov.toCovData.toModel A).N)
        (fun n u => M.toFoldCov.toCovData.Sig n u M.toFoldCov.toCovData.η0)
        (fun n a => M.toFoldCov.toCovData.dSig n M.toFoldCov.toCovData.η0 a) G.cD)
    (hA : G.toGrid.AssAB (M.toFoldCov.toCovData.toModel A).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((M.toFoldCov.toCovData.toModel A).Δ n)
      ((M.toFoldCov.toCovData.toModel A).Info n 0 (M.toFoldCov.toCovData.toModel A).η0 -
        G.toGrid.Jw n 0 (M.toFoldCov.toCovData.toModel A).η0)) atTop (𝓝 0) := by
  have hηs : M.ηs M.η0 = M.η0 := by unfold P3FoldModelAB.ηs; rw [ite_eq_left M.mem0]
  have hx : ∀ n, Function.Injective (M.toFoldCov.x n) := fun n i j hij => by
    have hh := (M.hh n).ne'
    simp only [P3FoldModelAB.toFoldCov] at hij
    have h2 := smul_right_injective _ hh hij
    refine M.hm n (funext fun k => ?_)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) h2
    simpa [GaussianLean.Poisson.zE] using this
  refine P3_thm_info_folded_upper M.toFoldCov A G hΔ hL2 _ hF hFe hx hhG (fun n => ?_) (fun n a ω hω => ?_)
    hdes htend (fun n => ?_) hγ hsm hK hsb hcD hlow hA hC1
  · show foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) = _
    have : M.ptS n 0 M.η0 = (M.ϑ0, M.η0) := by
      unfold P3FoldModelAB.ptS; rw [M.pt_zero, hηs, ite_eq_left M.mem0]
    rw [this]; rfl
  · show foldE (M.h n) (M.dθ (M.ϑ0, M.ηs M.η0) a) ω = _
    rw [hηs]
    have hpos : foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω ≠ 0 := by
      have hb := M.sup_bounds M.mem0
      exact (foldSum_pos (mul_pos M.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _))
        hb.1 hb.2 M.hAB.s_gt (M.hh n) _).ne'
    have := dF_eq_p3Sym_mul_foldE (h := M.h) (f := M.fθ (M.ϑ0, M.η0)) (g := fun a => M.dθ (M.ϑ0, M.η0) a) n a ω hpos
    rw [hhG, hGf, hGg]; exact this
  · rw [hhG]; exact M.integrableOn_foldE M.mem0 n

end P3CovData

end MLEJets.Bridge
