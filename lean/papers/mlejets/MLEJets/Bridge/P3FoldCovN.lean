import MLEJets.Bridge.P3FoldCovAB

/-!
# Part 3: the concrete `P3FoldCov` from stage-dependent densities (`lip`, `deriv`, `pd` proved)

`P3FoldModelN q r d` is the stage-dependent analogue of `P3FoldModelAB`: at stage `n` the densities `fθ n ϑ` are given on
an open neighbourhood `Θ' n ∋ ϑ₀`, positive, with `f ≤ B_n(1+|ω|)^{-s_n}`, `|∂_af| ≤ B_n(1+|ω|)^{-s_n}`, `s_n > d`
(constants may depend on `n`: every field of `P3FoldCov` is a statement at a fixed stage). This is the shape of the
centred model of `sec:unknown`, `F^c(·;ϑ^c) = f_{A_hϑ^c}` with `A_h` depending on `h`, and of any model whose
power-law exponent varies with the parameter (only positivity, not a uniform lower power law, is needed for `pd`).

`P3FoldModelN.toFoldCov`: `F n u η = (f_n(ϑ₀+Δₙu))_h` (parameters outside `Θ' n` are sent to `ϑ₀`, which changes nothing
near `u = 0`), `dF n η a = (∂_af_n(ϑ₀))_h`; `lip`, `deriv` by termwise differentiation (`hasDerivAt_foldSum_param`,
`foldSum_param_lip`), `pd` by `P3FoldCov.pd_of_grid` with `f_h > 0` (`foldSum_pos_of_pos`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `f_h > 0` from `f > 0` and `f ≤ C(1+|η|)^{-s}`, `s > d`. -/
theorem foldSum_pos_of_pos {f : (Fin d → ℝ) → ℝ} {C s h : ℝ} (hpos : ∀ η, 0 < f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hh : 0 < h) (ω : Fin d → ℝ) :
    0 < foldSum h f ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => (hpos η).le
  have hsum := summable_fold_of_le hh hs hf0 hhi ω
  unfold foldSum
  refine hsum.tsum_pos (fun q => hf0 _) 0 ?_
  simp only [intVec_zero, smul_zero, add_zero]
  exact hpos ω

/-- **Stage-dependent inputs for the folded grid model.** -/
structure P3FoldModelN (q r d : ℕ) where
  N : ℕ → ℕ
  ϑ0 : P3Vec q
  η0 : P3Vec r
  Δ : ℕ → Fin q → ℝ
  noise : Option (Fin q)
  h : ℕ → ℝ
  m : ∀ n, Fin (N n) → (Fin d → ℤ)
  Θ' : ℕ → Set (P3Vec q)
  fθ : ℕ → P3Vec q → (Fin d → ℝ) → ℝ
  dθ : ℕ → P3Vec q → Fin q → (Fin d → ℝ) → ℝ
  B : ℕ → ℝ
  s : ℕ → ℝ
  s_gt : ∀ n, (d : ℝ) < s n
  isOpen : ∀ n, IsOpen (Θ' n)
  mem0 : ∀ n, ϑ0 ∈ Θ' n
  pos : ∀ n, ∀ p ∈ Θ' n, ∀ ω, 0 < fθ n p ω
  hi : ∀ n, ∀ p ∈ Θ' n, ∀ ω, fθ n p ω ≤ B n * (1 + ‖ω‖) ^ (-s n)
  dhi : ∀ n, ∀ p ∈ Θ' n, ∀ a ω, |dθ n p a ω| ≤ B n * (1 + ‖ω‖) ^ (-s n)
  /-- `dθ n p a = ∂_{ϑ_a}fθ n p` -/
  hdiff : ∀ n, ∀ p ∈ Θ' n, ∀ a ω, HasDerivAt
    (fun τ : ℝ => fθ n (p + τ • (EuclideanSpace.single a 1 : P3Vec q)) ω) (dθ n p a ω) 0
  fθ_meas : ∀ n, ∀ p ∈ Θ' n, Measurable (fθ n p)
  dθ_meas : ∀ n a, Measurable (dθ n ϑ0 a)
  Δ_pos : ∀ n a, 0 < Δ n a
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  hm : ∀ n, Function.Injective (m n)

namespace P3FoldModelN

open Classical

variable (M : P3FoldModelN q r d)

/-- `ϑ₀ + Δₙu` -/
noncomputable def pt (n : ℕ) (u : P3Vec q) : P3Vec q :=
  M.ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * WithLp.ofLp u b)

/-- the parameter used, inside `Θ' n` -/
noncomputable def ptS (n : ℕ) (u : P3Vec q) : P3Vec q := if M.pt n u ∈ M.Θ' n then M.pt n u else M.ϑ0

lemma ptS_mem (n : ℕ) (u : P3Vec q) : M.ptS n u ∈ M.Θ' n := by
  unfold ptS; split_ifs with h
  · exact h
  · exact M.mem0 n

lemma pt_single (n : ℕ) (a : Fin q) (t : ℝ) :
    M.pt n (t • EuclideanSpace.single a 1) = M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q) := by
  unfold pt
  ext b
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hb : b = a
  · subst hb; simp [mul_comm]
  · simp [hb]

lemma B_nonneg (n : ℕ) : 0 ≤ M.B n := by
  have h1 := (M.pos n _ (M.mem0 n) 0).le.trans (M.hi n _ (M.mem0 n) 0)
  have h2 : 0 < (1 + ‖(0 : Fin d → ℝ)‖) ^ (-M.s n) := by positivity
  by_contra hn; push Not at hn; nlinarith

lemma abs_f_le (n : ℕ) {p} (hp : p ∈ M.Θ' n) (ξ : Fin d → ℝ) : |M.fθ n p ξ| ≤ M.B n * (1 + ‖ξ‖) ^ (-M.s n) := by
  rw [abs_of_pos (M.pos n p hp ξ)]; exact M.hi n p hp ξ

lemma foldE_meas {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (h : ℝ) : Measurable (foldE (d := d) h g) :=
  (measurable_foldSum hg h).comp (PiLp.continuous_ofLp 2 _).measurable

lemma integrableOn_foldE (n : ℕ) {p} (hp : p ∈ M.Θ' n) :
    IntegrableOn (foldE (M.h n) (M.fθ n p)) (Ch (M.h n) : Set E) := by
  refine Measure.integrableOn_of_bounded (M := M.B n * foldOneConst 1 (M.s n) d) (volume_Ch_ne_top _)
    (foldE_meas (M.fθ_meas n p hp) _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_foldSum_le (M.s_gt n) (M.hh n) (M.abs_f_le n hp) _).trans
    (mul_le_mul_of_nonneg_left (foldSum_wpow_le (M.s_gt n) (M.hh n) (M.hh1 n) _) (M.B_nonneg n))

/-- the folded densities `F n u η = (f_n(ϑ₀+Δₙu))_h` -/
noncomputable def F (n : ℕ) (u : P3Vec q) (_η : P3Vec r) : E → ℝ := foldE (M.h n) (M.fθ n (M.ptS n u))

/-- their folded `ϑ_a`-derivatives `(∂_af_n(ϑ₀))_h` -/
noncomputable def dF (n : ℕ) (_η : P3Vec r) (a : Fin q) : E → ℝ := foldE (M.h n) (M.dθ n M.ϑ0 a)

lemma local_line (n : ℕ) (a : Fin q) : ∃ ε > 0, ∀ t ∈ ball (0 : ℝ) ε,
    M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q) ∈ M.Θ' n ∧
    ∀ η, M.F n (t • EuclideanSpace.single a 1) η =
      foldE (M.h n) (M.fθ n (M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q))) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (M.isOpen n) _ (M.mem0 n)
  have hΔ := M.Δ_pos n a
  refine ⟨δ / M.Δ n a, div_pos hδ hΔ, fun t ht => ?_⟩
  set e : P3Vec q := EuclideanSpace.single a 1
  have he : ‖e‖ ≤ 1 := by simp [e]
  have hmem : M.ϑ0 + (t * M.Δ n a) • e ∈ M.Θ' n := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hΔ]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ hΔ] at ht
    calc |t| * M.Δ n a * ‖e‖ ≤ |t| * M.Δ n a * 1 :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ < δ := by linarith
  refine ⟨hmem, fun η => ?_⟩
  unfold F ptS
  rw [M.pt_single, ite_eq_left hmem]

lemma hasDerivAt_line (n : ℕ) (a : Fin q) (t : ℝ) (ξ : Fin d → ℝ)
    (ht : M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q) ∈ M.Θ' n) :
    HasDerivAt (fun τ => M.fθ n (M.ϑ0 + (τ * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q)) ξ)
      (M.Δ n a * M.dθ n (M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q)) a ξ) t := by
  set e : P3Vec q := EuclideanSpace.single a 1
  have H := M.hdiff n _ ht a ξ
  have hl : HasDerivAt (fun τ : ℝ => (τ - t) * M.Δ n a) (1 * M.Δ n a) t :=
    ((hasDerivAt_id t).sub_const t).mul_const _
  rw [show (0 : ℝ) = (t - t) * M.Δ n a by ring] at H
  have hc := (H.comp t hl).congr_deriv (by ring : _ = M.Δ n a * M.dθ n (M.ϑ0 + (t * M.Δ n a) • e) a ξ)
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  show _ = M.fθ n (M.ϑ0 + (t * M.Δ n a) • e + ((τ - t) * M.Δ n a) • e) ξ
  rw [add_assoc, ← add_smul, show t * M.Δ n a + (τ - t) * M.Δ n a = τ * M.Δ n a by ring]

/-- the common bounds along the line, with `K = B + ΔB` -/
lemma line_bounds (n : ℕ) (a : Fin q) {ε : ℝ}
    (hl : ∀ t ∈ ball (0 : ℝ) ε, M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q) ∈ M.Θ' n) :
    (∀ ξ, |M.fθ n (M.ϑ0 + ((0 : ℝ) * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q)) ξ|
        ≤ (M.B n + M.Δ n a * M.B n) * (1 + ‖ξ‖) ^ (-M.s n)) ∧
    (∀ t ∈ ball (0 : ℝ) ε, ∀ ξ,
        |M.Δ n a * M.dθ n (M.ϑ0 + (t * M.Δ n a) • (EuclideanSpace.single a 1 : P3Vec q)) a ξ|
          ≤ (M.B n + M.Δ n a * M.B n) * (1 + ‖ξ‖) ^ (-M.s n)) := by
  have hB := M.B_nonneg n; have hΔ := M.Δ_pos n a
  have hK1 : M.B n ≤ M.B n + M.Δ n a * M.B n := by nlinarith
  have hK2 : M.Δ n a * M.B n ≤ M.B n + M.Δ n a * M.B n := by linarith
  refine ⟨fun ξ => ?_, fun t ht ξ => ?_⟩
  · rw [zero_mul, zero_smul, add_zero]
    exact (M.abs_f_le n (M.mem0 n) ξ).trans (mul_le_mul_of_nonneg_right hK1 (by positivity))
  · rw [abs_mul, abs_of_pos hΔ]
    calc M.Δ n a * |M.dθ n _ a ξ| ≤ M.Δ n a * (M.B n * (1 + ‖ξ‖) ^ (-M.s n)) :=
          mul_le_mul_of_nonneg_left (M.dhi n _ (hl t ht) a ξ) hΔ.le
      _ = M.Δ n a * M.B n * (1 + ‖ξ‖) ^ (-M.s n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK2 (by positivity)

end P3FoldModelN

open P3FoldModelN in
/-- **The concrete `P3FoldCov`** from stage-dependent densities: all fields proved. -/
noncomputable def P3FoldModelN.toFoldCov (M : P3FoldModelN q r d) : P3FoldCov q r d where
  N := M.N
  η0 := M.η0
  Δ := M.Δ
  noise := M.noise
  h := M.h
  x n j := M.h n • GaussianLean.Poisson.zE (M.m n j)
  F := M.F
  dF := M.dF
  Δ_pos := M.Δ_pos
  F_int n u _ := M.integrableOn_foldE n (M.ptS_mem n u)
  dF_meas n _ a := (foldE_meas (M.dθ_meas n a) _).aestronglyMeasurable
  lip n η a := by
    obtain ⟨ε, hε, hl⟩ := M.local_line n a
    obtain ⟨hgb, hg'b⟩ := M.line_bounds n a (fun t ht => (hl t ht).1)
    have hB := M.B_nonneg n; have hΔ := M.Δ_pos n a
    refine ⟨ε, hε, fun _ => (M.B n + M.Δ n a * M.B n) * foldOneConst 1 (M.s n) d,
      integrableOn_const (volume_Ch_ne_top _), ?_⟩
    intro ω _ t ht
    have hg := fun t (ht : t ∈ ball (0 : ℝ) ε) ξ => M.hasDerivAt_line n a t ξ (hl t ht).1
    have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hε
    have e0 := (hl 0 h0).2 η
    rw [zero_smul] at e0
    show |M.F n _ η ω - M.F n 0 η ω| ≤ _
    rw [(hl t ht).2 η, e0]
    have := foldSum_param_lip (M.s_gt n) (M.hh n) hg hgb hg'b (WithLp.ofLp ω) ht
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (foldSum_wpow_le (M.s_gt n) (M.hh n) (M.hh1 n) _) (by positivity)) (abs_nonneg t))
  deriv n η a ω _ := by
    obtain ⟨ε, hε, hl⟩ := M.local_line n a
    obtain ⟨hgb, hg'b⟩ := M.line_bounds n a (fun t ht => (hl t ht).1)
    have hg := fun t (ht : t ∈ ball (0 : ℝ) ε) ξ => M.hasDerivAt_line n a t ξ (hl t ht).1
    have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hε
    have hd := hasDerivAt_foldSum_param (M.s_gt n) (M.hh n) hg hgb hg'b (WithLp.ofLp ω) h0
    have hval : foldSum (M.h n) (fun ξ => M.Δ n a * M.dθ n (M.ϑ0 + ((0 : ℝ) * M.Δ n a) •
        (EuclideanSpace.single a 1 : P3Vec q)) a ξ) (WithLp.ofLp ω) = M.Δ n a * M.dF n η a ω := by
      rw [zero_mul, zero_smul, add_zero]
      unfold foldSum dF foldE foldSum; rw [tsum_mul_left]
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    show M.F n _ η ω = _
    rw [(hl t ht).2 η]; rfl
  pd := P3FoldCov.pd_of_grid M.m (fun _ _ => rfl) M.hm M.hh (fun n u _ ω =>
      foldSum_pos_of_pos (M.pos n _ (M.ptS_mem n u)) (M.hi n _ (M.ptS_mem n u)) (M.s_gt n) (M.hh n) _)
    (fun n u _ => M.integrableOn_foldE n (M.ptS_mem n u))

/-- At `u = 0` the model is the folded truth: `F n 0 η = (f_n(ϑ₀))_h`. -/
lemma P3FoldModelN.toFoldCov_F_zero (M : P3FoldModelN q r d) (n : ℕ) (η : P3Vec r) :
    M.toFoldCov.F n 0 η = foldE (M.h n) (M.fθ n M.ϑ0) := by
  show foldE _ (M.fθ n (M.ptS n 0)) = _
  unfold P3FoldModelN.ptS P3FoldModelN.pt
  have : M.ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * WithLp.ofLp (0 : P3Vec q) b) = M.ϑ0 := by
    ext b; simp
  rw [this, ite_eq_left (M.mem0 n)]

end MLEJets.Bridge
