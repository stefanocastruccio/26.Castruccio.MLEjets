import Mathlib
import GaussianLean.Fourier.ContPathGram_52s

/-!
# `G ≻ 0` for the continuous-path regressors, interior case

Companion paper, Lemma `lem:G`: the limit `G` of the normalized Gram matrices is positive definite. Here `G` is
`GcCont_52s e γ`, `G_{ij} = ∫_{B₁}F_iF_j/√(∫_{B₁}F_i² ∫_{B₁}F_j²)`, with the homogeneous profiles
`F_j(v) = (e_j/e₀)(v̂)|v|^{-γ_j}`. `G = D M D` with `M_{ij} = ∫_{B₁}F_iF_j` and `D = diag(M_{ii}^{-1/2})`, and
`xᵀMx = ∫_{B₁}(∑_j x_jF_j)² > 0` for `x ≠ 0`: along each ray `r ↦ r y` the function `∑_j x_jF_j` is a combination of
the powers `r^{-γ_j}` with distinct exponents (`γ` strictly increasing), which vanishes identically only if all
coefficients vanish (`powers_linIndep_52x`); `e_j ≢ 0` on the sphere then forces `x = 0`.

* `powers_linIndep_52x`, `integrableOn_profC_mul_52x`, `quadForm_profC_eq_52x`, **`gcCont_posDef_52x`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Real Metric Matrix
open scoped Topology

namespace GaussianLean.ContPathR52x

open GaussianLean.ContPathR52s

/-- **Powers with distinct exponents are linearly independent on `(0,1)`.** -/
theorem powers_linIndep_52x {n : ℕ} {γ : Fin n → ℝ} (hγ : StrictMono γ) {a : Fin n → ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∑ i, a i * r ^ (-γ i) = 0) : a = 0 := by
  classical
  by_contra ha
  set S := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS0
    exact ha (funext fun i => by simpa using hS0 (Finset.mem_univ i))
  set i0 := S.max' hS
  have hi0 : a i0 ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hgt : ∀ i, i0 < i → a i = 0 := fun i hi => by
    by_contra hai
    exact absurd (S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hai⟩)) (not_le.2 hi)
  set φ : ℝ → ℝ := fun r => ∑ i, a i * r ^ (γ i0 - γ i)
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 (∑ i, if i = i0 then a i else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    rcases lt_trichotomy i i0 with hlt | heq | hgt'
    · have hc : 0 < γ i0 - γ i := sub_pos.2 (hγ hlt)
      have h0 : Tendsto (fun r : ℝ => r ^ (γ i0 - γ i)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (γ i0 - γ i) (Or.inr hc.le)).tendsto
        rw [zero_rpow hc.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa [hlt.ne] using h0.const_mul (a i)
    · subst heq
      simp only [sub_self, rpow_zero, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hgt i hgt', zero_mul, ite_self]
      exact tendsto_const_nhds
  rw [Finset.sum_ite_eq' Finset.univ i0 a] at hlim
  simp only [Finset.mem_univ, ite_true] at hlim
  have hev : φ =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hr0 : 0 < r := hr.1
    have e : φ r = r ^ γ i0 * ∑ i, a i * r ^ (-γ i) := by
      simp only [φ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_eq_add_neg, rpow_add hr0]; ring
    rw [e, h r hr0 hr.2, mul_zero]
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  exact hi0 h0

variable {d J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (H : ContBasisValue_52s b e β γ γR)
include H

/-- `F_iF_j` is integrable on the unit ball when `γ_i + γ_j < d`. -/
theorem integrableOn_profC_mul_52x (heven : ∀ j y, e j (-y) = e j y) (hd : 0 < d) (i j : Fin (J + 1))
    (hij : γ i + γ j < d) :
    IntegrableOn (fun v => profC_52s e γ i v * profC_52s e γ j v) (closedBall (0 : Freq d) 1) := by
  obtain ⟨Ai, hAi0, hci, hbi, -⟩ := profC_props_52s H heven i
  obtain ⟨Aj, hAj0, hcj, hbj, -⟩ := profC_props_52s H heven j
  have hc1 : ContinuousOn (fun v => profC_52s e γ i v * profC_52s e γ j v) (closedBall 0 1 \ {0}) :=
    (hci.mul hcj).mono (Set.sdiff_subset_sdiff_left (closedBall_subset_closedBall (by norm_num)))
  refine integrableOn_closedBall_of_rpow_bound hd (A := Ai * Aj) (s := γ i + γ j) hij hc1 fun v hv => ?_
  have hv2 : v ∈ closedBall (0 : Freq d) 2 \ {0} :=
    ⟨closedBall_subset_closedBall (by norm_num) hv.1, hv.2⟩
  rw [abs_mul]
  have hp : ‖v‖ ^ (-(γ i + γ j)) = ‖v‖ ^ (-γ i) * ‖v‖ ^ (-γ j) := by
    rw [← rpow_add (norm_pos_iff.2 (by simpa using hv.2))]; ring_nf
  rw [hp]
  have h1 := hbi v hv2
  have h2 := hbj v hv2
  calc |profC_52s e γ i v| * |profC_52s e γ j v| ≤ (Ai * ‖v‖ ^ (-γ i)) * (Aj * ‖v‖ ^ (-γ j)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The matrix `M_{ij} = ∫_{B₁}F_iF_j` is positive definite (interior case). -/
theorem gramProf_posDef_52x (heven : ∀ j y, e j (-y) = e j y) (hd : 0 < d) (hint : ∀ j, γ j < d / 2)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    (Matrix.of fun i j => ∫ v in closedBall (0 : Freq d) 1, profC_52s e γ i v * profC_52s e γ j v).PosDef := by
  classical
  have hij : ∀ i j, γ i + γ j < d := fun i j => by linarith [hint i, hint j]
  have hI := fun i j => integrableOn_profC_mul_52x H heven hd i j (hij i j)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial]
    exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
  set g : Freq d → ℝ := fun v => ∑ i, x i * profC_52s e γ i v
  -- `xᵀMx = ∫ g²`
  have hq : star x ⬝ᵥ ((Matrix.of fun i j => ∫ v in closedBall (0 : Freq d) 1,
      profC_52s e γ i v * profC_52s e γ j v) *ᵥ x) = ∫ v in closedBall (0 : Freq d) 1, g v * g v := by
    have e1 : (fun v => g v * g v) = fun v => ∑ i, ∑ j, x i * x j * (profC_52s e γ i v * profC_52s e γ j v) := by
      funext v; simp only [g, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hI i j).const_mul _]
    simp only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hI i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; ring
  rw [hq]
  have hgint : IntegrableOn (fun v => g v * g v) (closedBall (0 : Freq d) 1) := by
    have e1 : (fun v => g v * g v) = fun v => ∑ i, ∑ j, x i * x j * (profC_52s e γ i v * profC_52s e γ j v) := by
      funext v; simp only [g, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hI i j).const_mul _
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun v => mul_self_nonneg _) hgint]
  set U : Set (Freq d) := ball 0 1 \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hcU : ContinuousOn g U := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul continuousOn_const ?_
    obtain ⟨-, -, hc, -, -⟩ := profC_props_52s H heven i
    exact hc.mono (Set.sdiff_subset_sdiff_left (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))))
  -- a point of `U` where `g ≠ 0`
  have hpt : ∃ v0 ∈ U, g v0 ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    obtain ⟨y, hy, hey⟩ := hne i
    have hy1 : ‖y‖ = 1 := by simpa using hy
    have he0 : 0 < e 0 y := H.e0_pos y hy
    have hzero := powers_linIndep_52x (γ := γ) H.gamma_mono
      (a := fun j => x j * (e j y / e 0 y)) fun r hr0 hr1 => by
        have hv : r • y ∈ U := by
          refine ⟨?_, ?_⟩
          · rw [mem_ball_zero_iff, norm_smul, hy1, mul_one, Real.norm_of_nonneg hr0.le]; exact hr1
          · simp only [Set.mem_singleton_iff, smul_eq_zero, not_or]
            exact ⟨hr0.ne', fun h => by rw [h, norm_zero] at hy1; norm_num at hy1⟩
        have hg := hall _ hv
        have hn : ‖r • y‖ = r := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hr0.le]
        have hdir : ‖r • y‖⁻¹ • (r • y) = y := by rw [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        simp only [g, profC_52s, hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at hg
        rw [← hg]
        exact Finset.sum_congr rfl fun j _ => by ring
    have := congrFun hzero i
    simp only [Pi.zero_apply, mul_eq_zero, div_eq_zero_iff] at this
    rcases this with h | h | h
    · exact hi h
    · exact hey h
    · exact he0.ne' h
  obtain ⟨v0, hv0, hg0⟩ := hpt
  set W : Set (Freq d) := U ∩ g ⁻¹' {0}ᶜ
  have hWo : IsOpen W := hcU.isOpen_inter_preimage hUo isOpen_compl_singleton
  have hWne : W.Nonempty := ⟨v0, hv0, hg0⟩
  have hWsub : W ⊆ Function.support (fun v => g v * g v) ∩ closedBall 0 1 :=
    fun v hv => ⟨mul_ne_zero hv.2 hv.2, ball_subset_closedBall hv.1.1⟩
  exact lt_of_lt_of_le (hWo.measure_pos volume hWne) (measure_mono hWsub)

/-- **`G ≻ 0`** (Lemma `lem:G`, interior case, any `J`): the limit of the normalized Gram matrices of the
continuous-path regressors is positive definite. -/
theorem gcCont_posDef_52x (heven : ∀ j y, e j (-y) = e j y) (hd : 0 < d) (hint : ∀ j, γ j < d / 2)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) : (GcCont_52s e γ).PosDef := by
  classical
  set M := Matrix.of fun i j => ∫ v in closedBall (0 : Freq d) 1, profC_52s e γ i v * profC_52s e γ j v
  have hM := gramProf_posDef_52x H heven hd hint hne
  have hpos : ∀ i, 0 < M i i := fun i =>
    integral_profC_sq_pos_52s H heven hd i (by linarith [hint i]) (hne i)
  set D : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := diagonal fun i => (√(M i i))⁻¹
  have hDinj : Function.Injective D.mulVec := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    simp only [D, mulVec_diagonal] at this
    have hne0 : (√(M i i))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (hpos i)).ne'
    exact mul_left_cancel₀ hne0 this
  have hG : GcCont_52s e γ = Dᴴ * M * D := by
    ext i j
    have hDh : Dᴴ = D := by simp [D, diagonal_conjTranspose]
    rw [hDh]
    simp only [D, diagonal_mul, mul_diagonal]
    have hMi : 0 ≤ M i i := (hpos i).le
    have h1 := (Real.sqrt_pos.2 (hpos i)).ne'
    have h2 := (Real.sqrt_pos.2 (hpos j)).ne'
    simp only [M, of_apply] at hMi h1 h2
    simp only [GcCont_52s, M, of_apply]
    rw [sqrt_mul hMi]
    field_simp
  rw [hG]
  exact hM.conjTranspose_mul_mul_same hDinj

end GaussianLean.ContPathR52x
