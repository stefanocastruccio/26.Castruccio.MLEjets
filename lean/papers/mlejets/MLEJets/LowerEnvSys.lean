import MLEJets.LowerHilbert
import MLEJets.TVSumPower
import GaussianLean.Lattice.Peetre
import GaussianLean.Lattice.WeightNear

/-!
# The power envelope system of `s_v` from `gd-ass:boundary`

`BoundaryScoreAss.envSys_pow`: under the score part of `gd-ass:boundary` (`|s_a| ≤ Cw_{γ_a}`, `|∇s_a| ≤ Cw_{γ_a+1}`,
`0 ≤ γ_a ≤ d/2`), the power envelopes `m = C₀∑_a|v_a|w_{γ_a}`, `o = C₀∑_a|v_a|w_{γ_a}w_1` form an envelope system
(`EnvSys`) for `s_v = ∑_a v_a s_a` on every set of frequencies, with constants `C₀`, `C_*` depending only on the
assumption (not on `v`). (S1) uses Peetre's inequality, (S2) the mean value theorem on `B(k, |k|/2)`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open MeasureTheory GaussianLean GaussianLean.R1 GaussianLean.Taper

variable {d q : ℕ}

lemma BoundaryScoreAss.γ_range {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (a : Fin q) : 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2 := by
  by_cases ha : a = J
  · subst ha; rw [hB.γJ]; exact ⟨by positivity, le_rfl⟩
  · exact ⟨(hB.γa a ha).1, (hB.γa a ha).2.le⟩

lemma wP_nonneg (γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ wP γ ω := by unfold wP; positivity

lemma wP_add_one (γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : wP (γ + 1) ω = wP γ ω * wP 1 ω := by
  unfold wP; rw [← Real.rpow_add (by positivity)]; congr 1; ring

/-- **Power envelope system from `gd-ass:boundary`** (score part). -/
theorem BoundaryScoreAss.envSys_pow {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ}
    {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) :
    ∃ C₀ Cs : ℝ, 0 ≤ C₀ ∧ ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (v : Fin q → ℝ),
      EnvSys K (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs := by
  obtain ⟨Ce, hCe0, hCe⟩ := hB.envAll
  obtain ⟨Cg, hCg⟩ := hB.grad
  set G : ℝ := (d : ℝ) / 2 + 1 with hGdef
  have hG1 : 1 ≤ G := by simp only [hGdef]; have : (0 : ℝ) ≤ d / 2 := by positivity
                         linarith
  set T : ℝ := (2 : ℝ) ^ G with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by linarith)
  set C₀ : ℝ := max (2 * Ce) (max Cg 0 * T) with hC₀
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hγ := hB.γ_range
  have hγG : ∀ a, γ a ≤ G := fun a => by have := (hγ a).2; simp only [hGdef]; linarith
  refine ⟨C₀, T ^ 2, hC₀0, fun K v => ?_⟩
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hnear : ∀ (ω k : EuclideanSpace ℝ (Fin d)), ‖ω - k‖ ≤ ‖k‖ / 2 → ∀ a,
      wP (γ a) ω ≤ T * wP (γ a) k ∧ wP (γ a) k ≤ T * wP (γ a) ω := fun ω k h a =>
    rpow_neg_near h (hγ a).1 (hγG a)
  have hnear1 : ∀ (ω k : EuclideanSpace ℝ (Fin d)), ‖ω - k‖ ≤ ‖k‖ / 2 →
      wP 1 ω ≤ T * wP 1 k ∧ wP 1 k ≤ T * wP 1 ω := fun ω k h =>
    rpow_neg_near h zero_le_one hG1
  have hT0 : 0 < T := by linarith
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω k h => ?_, fun ω k h => ?_, fun ω _ => ?_, fun k _ ω => ?_,
    fun k _ ω h => ?_⟩
  · unfold powM
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _))
  · unfold powO
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (wP_nonneg _ _)) (wP_nonneg _ _))
  · -- `m` comparable
    have hup : ∑ a, |v a| * wP (γ a) ω ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).1 (abs_nonneg (v a))
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) k)) (abs_nonneg (v a))
      nlinarith
    have hlo : ∑ a, |v a| * wP (γ a) k ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).2 (abs_nonneg (v a))
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) ω)) (abs_nonneg (v a))
      nlinarith
    unfold powM
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- `o` comparable
    have hprod : ∀ a, |v a| * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * (|v a| * wP (γ a) k * wP 1 k) ∧
        |v a| * wP (γ a) k * wP 1 k ≤ T ^ 2 * (|v a| * wP (γ a) ω * wP 1 ω) := by
      intro a
      obtain ⟨h1, h2⟩ := hnear ω k h a
      obtain ⟨h3, h4⟩ := hnear1 ω k h
      have := wP_nonneg (γ a) k; have := wP_nonneg (γ a) ω; have := wP_nonneg 1 k; have := wP_nonneg 1 ω
      have hv := abs_nonneg (v a)
      constructor
      · have : wP (γ a) ω * wP 1 ω ≤ (T * wP (γ a) k) * (T * wP 1 k) := mul_le_mul h1 h3 (by positivity) (by positivity)
        nlinarith
      · have : wP (γ a) k * wP 1 k ≤ (T * wP (γ a) ω) * (T * wP 1 ω) := mul_le_mul h2 h4 (by positivity) (by positivity)
        nlinarith
    have hup : ∑ a, |v a| * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) k * wP 1 k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).1
    have hlo : ∑ a, |v a| * wP (γ a) k * wP 1 k ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) ω * wP 1 ω := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).2
    unfold powO
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- (S1a)
    unfold powM
    calc |∑ b, v b * s b ω| ≤ ∑ b, |v b| * |s b ω| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (Ce * wP (γ b) ω) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hCe b ω) (abs_nonneg _)
      _ = Ce * ∑ b, |v b| * wP (γ b) ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ C₀ * ∑ b, |v b| * wP (γ b) ω := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _)
            (wP_nonneg _ _))
          exact le_trans (by linarith) (le_max_left _ _)
  · -- (S1b), Peetre
    rw [finrank_euclideanSpace_fin]
    have hP : 1 ≤ 1 + ‖ω - k‖ := by linarith [norm_nonneg (ω - k)]
    set P : ℝ := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have hP1 : 1 ≤ P := Real.one_le_rpow hP (by positivity)
    have hb : ∀ b, |s b ω - s b k| ≤ 2 * Ce * P * wP (γ b) k := by
      intro b
      have h1 : wP (γ b) ω ≤ P * wP (γ b) k := by
        unfold wP
        refine (peetre_rpow ω k (hγ b).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact Real.rpow_le_rpow_of_exponent_le hP (hγ b).2
      have := hCe b ω; have := hCe b k; have := wP_nonneg (γ b) k
      calc |s b ω - s b k| ≤ |s b ω| + |s b k| := abs_sub _ _
        _ ≤ Ce * wP (γ b) ω + Ce * wP (γ b) k := add_le_add (hCe b ω) (hCe b k)
        _ ≤ Ce * (P * wP (γ b) k) + Ce * (P * wP (γ b) k) := by
            gcongr; nlinarith
        _ = 2 * Ce * P * wP (γ b) k := by ring
    unfold powM
    calc |∑ b, v b * s b ω - ∑ b, v b * s b k| = |∑ b, v b * (s b ω - s b k)| := by
          rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
      _ ≤ ∑ b, |v b| * |s b ω - s b k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (2 * Ce * P * wP (γ b) k) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
      _ = P * (2 * Ce * ∑ b, |v b| * wP (γ b) k) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ P * (C₀ * ∑ b, |v b| * wP (γ b) k) := by
          gcongr
          · exact Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
          · exact le_max_left _ _
  · -- (S2), mean value theorem on `B(k, |k|/2)`
    have hb : ∀ b, |s b ω - s b k| ≤ ‖ω - k‖ * (max Cg 0 * T * (wP (γ b) k * wP 1 k)) := by
      intro b
      have hconv : Convex ℝ (Metric.closedBall k (‖k‖ / 2)) := convex_closedBall _ _
      have hbd : ∀ ξ ∈ Metric.closedBall k (‖k‖ / 2), ‖fderiv ℝ (s b) ξ‖ ≤ max Cg 0 * T * (wP (γ b) k * wP 1 k) := by
        intro ξ hξ
        rw [Metric.mem_closedBall, dist_eq_norm] at hξ
        have h1 := (rpow_neg_near hξ (by linarith [(hγ b).1] : 0 ≤ γ b + 1)
          (by linarith [hγG b, (hγ b).2] : γ b + 1 ≤ G)).1
        have h1' : wP (γ b + 1) ξ ≤ T * (wP (γ b) k * wP 1 k) := by
          have : wP (γ b + 1) ξ ≤ T * wP (γ b + 1) k := h1
          rwa [wP_add_one (γ b) k] at this
        refine (hCg b ξ).trans ?_
        have := wP_nonneg (γ b + 1) ξ
        calc Cg * wP (γ b + 1) ξ ≤ max Cg 0 * wP (γ b + 1) ξ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) this
          _ ≤ max Cg 0 * (T * (wP (γ b) k * wP 1 k)) := by
              exact mul_le_mul_of_nonneg_left h1' (le_max_right _ _)
          _ = _ := by ring
      have hk : k ∈ Metric.closedBall k (‖k‖ / 2) := Metric.mem_closedBall_self (by positivity)
      have hω : ω ∈ Metric.closedBall k (‖k‖ / 2) := by rw [Metric.mem_closedBall, dist_eq_norm]; exact h
      have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun ξ _ => ((hB.diff b) ξ)) hbd hk hω
      rw [Real.norm_eq_abs] at this
      linarith
    unfold powO
    calc |∑ b, v b * s b ω - ∑ b, v b * s b k| = |∑ b, v b * (s b ω - s b k)| := by
          rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
      _ ≤ ∑ b, |v b| * |s b ω - s b k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (‖ω - k‖ * (max Cg 0 * T * (wP (γ b) k * wP 1 k))) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
      _ = ‖ω - k‖ * (max Cg 0 * T * ∑ b, |v b| * wP (γ b) k * wP 1 k) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ ≤ ‖ω - k‖ * (C₀ * ∑ b, |v b| * wP (γ b) k * wP 1 k) := by
          gcongr
          · exact Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (abs_nonneg _) (wP_nonneg _ _))
              (wP_nonneg _ _)
          · exact le_max_right _ _

/-- **`ass:tr-density`(i) from `gd-ass:boundary`** (density part): the two-sided power bound
`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}` gives `DensityRatio f (C/c) (2β)` by Peetre's inequality, for a measurable `f`
(a spectral density is measurable; `P1CovData.f0_meas`). -/
theorem BoundaryDensityAss.densityRatio {f : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hD : BoundaryDensityAss d f β)
    (hm : Measurable f) : ∃ Cf : ℝ, DensityRatio f Cf (2 * β) := by
  obtain ⟨c, C, hc, hb⟩ := hD.bounds
  have hβ : 0 ≤ 2 * β := le_trans (by positivity) hD.two_beta.le
  refine ⟨C / c, ⟨fun ω => lt_of_lt_of_le (by positivity) (hb ω).1, hm, hβ, fun ω η => ?_⟩⟩
  exact peetre_upper hc hβ (fun ω => (hb ω).1) (fun ω => (hb ω).2) ω η


end MLEJets.Part1Lower
