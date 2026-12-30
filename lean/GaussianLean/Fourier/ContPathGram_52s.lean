import Mathlib
import GaussianLean.Fourier.RegressorExpansion_52s
import GaussianLean.Lattice.ShellRiemannSums
import GaussianLean.Lattice.SingularBallIntegrals
import GaussianLean.Matrices.GramDeviation

/-!
# Lemma `lem:G` for the continuous-path regressors, interior case

Companion paper (Castruccio 2026), Lemma `lem:G`: with `a_j = B_j/B₀` on `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N}`,
`D_{N,jj} → ∞` and `H̃_N → G`. Here for the interior case `γ_j < d/2` (every coordinate), from (C1)
(`regressor_expansion_52s`) and the library's shell Riemann sums (`cross_tendsto_ev`), with the homogeneous profiles
`F_j(v) = ẽ_j(v̂)|v|^{-γ_j}` (`profC_52s`):

* `gram_scaled_tendsto_52s`: `N^{-(d-γ_i-γ_j)} H_{N,ij} → (L/2π)^d ∫_{|v|≤1} F_iF_j / 2`;
* **`normGram_tendsto_interior_52s`**: `H̃_N → G`, `G_{ij} = ∫F_iF_j/√(∫F_i² ∫F_j²)` (`GcCont_52s`);
* **`diag_tendsto_interior_52s`**: `D_{N,jj} → ∞`.

(In polar coordinates `G_{ij} = Υ_{ij}√((d-2γ_i)(d-2γ_j))/(d-γ_i-γ_j)`, the paper's formula; not needed here.)
The frequency cutoff is `R_N = N + 1`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric
open scoped Topology

namespace GaussianLean.ContPathR52s

variable {d J : ℕ}

/-- The homogeneous profile `F_j(v) = (e_j/e₀)(v̂)|v|^{-γ_j}`. -/
noncomputable def profC_52s (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) (v : Freq d) :
    ℝ :=
  e j (‖v‖⁻¹ • v) / e 0 (‖v‖⁻¹ • v) * ‖v‖ ^ (-γ j)

/-- The limit Gram matrix `G_{ij} = ∫_{|v|≤1} F_iF_j / √(∫F_i² ∫F_j²)`. -/
noncomputable def GcCont_52s (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  fun i j => (∫ v in closedBall (0 : Freq d) 1, profC_52s e γ i v * profC_52s e γ j v) /
    √((∫ v in closedBall (0 : Freq d) 1, profC_52s e γ i v * profC_52s e γ i v) *
      (∫ v in closedBall (0 : Freq d) 1, profC_52s e γ j v * profC_52s e γ j v))

/-- Scaling: `R^{-γ}F_j(R⁻¹ v) = F_j(v)`. -/
lemma profC_scale_52s (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) {R : ℝ}
    (hR : 0 < R) {v : Freq d} (hv : v ≠ 0) :
    R⁻¹ ^ γ j * profC_52s e γ j (R⁻¹ • v) = profC_52s e γ j v := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn : ‖R⁻¹ • v‖ = R⁻¹ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le]
  have hdir : ‖R⁻¹ • v‖⁻¹ • (R⁻¹ • v) = ‖v‖⁻¹ • v := by
    rw [hn, smul_smul]; congr 1; field_simp
  unfold profC_52s
  rw [hdir, hn, mul_rpow (inv_pos.2 hR).le hv0.le]
  have h1 : R⁻¹ ^ γ j * R⁻¹ ^ (-γ j) = 1 := by rw [← rpow_add (inv_pos.2 hR)]; simp
  linear_combination (e j (‖v‖⁻¹ • v) / e 0 (‖v‖⁻¹ • v) * ‖v‖ ^ (-γ j)) * h1

section Model

variable {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (H : ContBasisValue_52s b e β γ γR)
include H

omit H in
/-- `‖v‖⁻¹ • v` is continuous away from `0` and lands on the sphere. -/
lemma continuousOn_normalize_52s : ContinuousOn (fun v : Freq d => ‖v‖⁻¹ • v) (closedBall 0 2 \ {0}) :=
  ((continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 (by simpa using hv.2)).smul
    continuousOn_id)

omit H in
lemma normalize_mem_sphere_52s {v : Freq d} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : Freq d) 1 := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0), inv_mul_cancel₀ hv0.ne']

/-- Continuity, the power bound and evenness of the profiles. -/
theorem profC_props_52s (heven : ∀ j y, e j (-y) = e j y) (j : Fin (J + 1)) : ∃ A ≥ 0,
    ContinuousOn (profC_52s e γ j) (closedBall 0 2 \ {0}) ∧
      (∀ v ∈ closedBall (0 : Freq d) 2 \ {0}, |profC_52s e γ j v| ≤ A * ‖v‖ ^ (-γ j)) ∧
      ∀ v, profC_52s e γ j (-v) = profC_52s e γ j v := by
  have hcomp := isCompact_sphere (0 : Freq d) 1
  obtain ⟨ce, hce, hce'⟩ : ∃ ce : ℝ, 0 < ce ∧ ∀ y ∈ sphere (0 : Freq d) 1, ce ≤ e 0 y := by
    rcases (sphere (0 : Freq d) 1).eq_empty_or_nonempty with hemp | hnon
    · exact ⟨1, one_pos, fun y hy => by simp [hemp] at hy⟩
    · obtain ⟨y0, hy0, hmin⟩ := hcomp.exists_isMinOn hnon (H.e_cont 0)
      exact ⟨e 0 y0, H.e0_pos y0 hy0, fun y hy => hmin hy⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (H.e_cont j)
  have hmaps : Set.MapsTo (fun v : Freq d => ‖v‖⁻¹ • v) (closedBall 0 2 \ {0}) (sphere 0 1) :=
    fun v hv => normalize_mem_sphere_52s (by simpa using hv.2)
  refine ⟨max M 0 / ce, by positivity, ?_, fun v hv => ?_, fun v => ?_⟩
  · refine (((H.e_cont j).comp continuousOn_normalize_52s hmaps).div
      ((H.e_cont 0).comp continuousOn_normalize_52s hmaps) fun v hv => (H.e0_pos _ (hmaps hv)).ne').mul ?_
    exact continuousOn_id.norm.rpow_const fun v hv => Or.inl (norm_ne_zero_iff.2 (by simpa using hv.2))
  · have hv0 : v ≠ 0 := by simpa using hv.2
    have hy := normalize_mem_sphere_52s hv0
    unfold profC_52s
    have he0 := hce' _ hy
    rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hce he0), abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    have h1 : |e j (‖v‖⁻¹ • v)| ≤ max M 0 := by
      have := hM _ hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    have h2 : |e j (‖v‖⁻¹ • v)| / e 0 (‖v‖⁻¹ • v) ≤ max M 0 / ce :=
      div_le_div₀ (le_max_right _ _) h1 hce he0
    exact mul_le_mul_of_nonneg_right h2 (rpow_nonneg (norm_nonneg _) _)
  · unfold profC_52s
    rw [norm_neg, smul_neg, heven, heven]

omit H in
/-- `|φ(m)| → ∞` along the cofinite filter on the lattice. -/
lemma tendsto_norm_lattice_52s {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : Fin d → ℤ => ‖latticePt d a m‖) cofinite atTop := by
  have h := tendsto_cofinite_lattice_rpow_52s (d := d) ha (q := 1) one_pos
  rw [Filter.tendsto_atTop]
  intro R
  have hR : 0 < (1 + max R 0)⁻¹ := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hR)] with m hm
  rw [rpow_neg_one] at hm
  have h1 : 0 < 1 + ‖latticePt d a m‖ := by positivity
  rw [inv_lt_inv₀ h1 (by positivity)] at hm
  linarith [le_max_left R 0]

/-- (C1) on the lattice in the form of `cross_tendsto_ev`: `|a_j(k) - F_j(k)| ≤ |η(m)| |k|^{-γ_j}`, `η → 0`. -/
theorem eta_regressor_52s {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {a : ℝ} (ha : 0 < a) (j : Fin (J + 1)) :
    ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ m : Fin d → ℤ, latticePt d a m ≠ 0 →
      |contReg_52s b χ a m j - profC_52s e γ j (latticePt d a m)| ≤ |η m| * ‖latticePt d a m‖ ^ (-γ j) := by
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  have hrel := H.regressor_expansion_52s hA hAc hχ0 j
  set F : Freq d → ℝ := fun k => locVar (b j) A k / locVar (b 0) A k -
      e j (‖k‖⁻¹ • k) / e 0 (‖k‖⁻¹ • k) * ‖k‖ ^ (-γ j)
  refine ⟨fun m => |F (latticePt d a m)| / ‖latticePt d a m‖ ^ (-γ j), ?_, fun m hm => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, hR⟩ := hrel (δ / 2) (by positivity)
    filter_upwards [(tendsto_norm_lattice_52s (d := d) ha).eventually (eventually_ge_atTop (max R 1))] with m hm
    have hk0 : 0 < ‖latticePt d a m‖ := by linarith [le_max_right R 1]
    have hp : 0 < ‖latticePt d a m‖ ^ (-γ j) := rpow_pos_of_pos hk0 _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hp.le), div_lt_iff₀ hp]
    have := hR _ ((le_max_left _ _).trans hm)
    nlinarith
  · have hk0 : 0 < ‖latticePt d a m‖ := norm_pos_iff.2 hm
    have hp : 0 < ‖latticePt d a m‖ ^ (-γ j) := rpow_pos_of_pos hk0 _
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hp.le), div_mul_cancel₀ _ hp.ne']
    rfl

/-- **The scaled Gram entries** (`γ_i + γ_j < d`): `R_N^{-(d-γ_i-γ_j)} H_{N,ij} → (L/2π)^d ∫_{|v|≤1}F_iF_j/2`. -/
theorem gram_scaled_tendsto_52s (heven : ∀ j y, e j (-y) = e j y) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) *
        gramOn (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) i j) atTop
      (𝓝 ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ i u * profC_52s e γ j u) / 2)) := by
  have ha : 0 < 2 * π / L := by positivity
  obtain ⟨Ai, hAi, hci, hbi, hei⟩ := profC_props_52s H heven i
  obtain ⟨Aj, hAj, hcj, hbj, hej⟩ := profC_props_52s H heven j
  obtain ⟨ηi, hηi, hai⟩ := eta_regressor_52s H hχ hcs hχ0 ha i
  obtain ⟨ηj, hηj, haj⟩ := eta_regressor_52s H hχ hcs hχ0 ha j
  have hRp : ∀ N : ℕ, 0 < (N : ℝ) + 1 := fun N => by positivity
  have hRt : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hg : ∀ l, ∀ η : (Fin d → ℤ) → ℝ, (∀ m : Fin d → ℤ, latticePt d (2 * π / L) m ≠ 0 →
      |contReg_52s b χ (2 * π / L) m l - profC_52s e γ l (latticePt d (2 * π / L) m)| ≤
        |η m| * ‖latticePt d (2 * π / L) m‖ ^ (-γ l)) →
      ∀ᶠ N : ℕ in atTop, ∀ m ∈ freqSet d L K₀ ((N : ℝ) + 1),
        |contReg_52s b χ (2 * π / L) m l - ((N : ℝ) + 1)⁻¹ ^ γ l *
          profC_52s e γ l (((N : ℝ) + 1)⁻¹ • freqPt L m)| ≤
          |η m| * ‖freqPt L m‖ ^ (-γ l) * ((N : ℝ) + 1)⁻¹ ^ (γ l - γ l) := by
    intro l η hη
    refine Eventually.of_forall fun N m hm => ?_
    rw [mem_freqSet hL] at hm
    have hk0 : freqPt L m ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hK hm.2.1)
    rw [profC_scale_52s e γ l (hRp N) hk0, sub_self, rpow_zero, mul_one]
    exact hη m hk0
  have h := cross_tendsto_ev hd hL hK hRp hRt hAi hAj (H.gamma_nonneg i) (H.gamma_nonneg j) hij
    hci hcj hbi hbj hei hej hηi hηj (hg i ηi hai) (hg j ηj haj)
  refine h.congr fun N => ?_
  rw [gramOn_apply']

/-- `∫_{|v|≤1} F_j² > 0` when `2γ_j < d` and `e_j ≢ 0`. -/
theorem integral_profC_sq_pos_52s (heven : ∀ j y, e j (-y) = e j y) (hd : 0 < d) (j : Fin (J + 1))
    (hj : γ j + γ j < d) (hne : ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    0 < ∫ v in closedBall (0 : Freq d) 1, profC_52s e γ j v * profC_52s e γ j v := by
  obtain ⟨A, hA0, hc, hb, -⟩ := profC_props_52s H heven j
  have hc1 : ContinuousOn (fun v => profC_52s e γ j v * profC_52s e γ j v) (closedBall 0 1 \ {0}) :=
    (hc.mul hc).mono (Set.sdiff_subset_sdiff_left (closedBall_subset_closedBall (by norm_num)))
  have hint : IntegrableOn (fun v => profC_52s e γ j v * profC_52s e γ j v) (closedBall (0 : Freq d) 1) := by
    refine integrableOn_closedBall_of_rpow_bound hd (A := A * A) (s := γ j + γ j) hj hc1 fun v hv => ?_
    have hv2 : v ∈ closedBall (0 : Freq d) 2 \ {0} :=
      ⟨closedBall_subset_closedBall (by norm_num) hv.1, hv.2⟩
    rw [abs_mul]
    have hp : ‖v‖ ^ (-(γ j + γ j)) = ‖v‖ ^ (-γ j) * ‖v‖ ^ (-γ j) := by
      rw [← rpow_add (norm_pos_iff.2 (by simpa using hv.2))]; ring_nf
    rw [hp]
    have := hb v hv2
    have h0 : 0 ≤ ‖v‖ ^ (-γ j) := rpow_nonneg (norm_nonneg _) _
    calc |profC_52s e γ j v| * |profC_52s e γ j v| ≤ (A * ‖v‖ ^ (-γ j)) * (A * ‖v‖ ^ (-γ j)) :=
          mul_le_mul this this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun v => mul_self_nonneg _) hint]
  obtain ⟨y, hy, hey⟩ := hne
  -- the point `y/2` and an open neighbourhood where `F_j ≠ 0`
  set U : Set (Freq d) := ball 0 1 \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hcU : ContinuousOn (profC_52s e γ j) U :=
    hc.mono (Set.sdiff_subset_sdiff_left (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
  set v0 : Freq d := (1 / 2 : ℝ) • y
  have hy1 : ‖y‖ = 1 := by simpa using hy
  have hv0n : ‖v0‖ = 1 / 2 := by simp [v0, norm_smul, hy1]
  have hv0 : v0 ∈ U := ⟨by rw [mem_ball_zero_iff, hv0n]; norm_num, by
    simp only [Set.mem_singleton_iff]; intro h; rw [h, norm_zero] at hv0n; norm_num at hv0n⟩
  have hdir : ‖v0‖⁻¹ • v0 = y := by
    rw [hv0n]; simp only [v0, smul_smul]; norm_num
  have hF0 : profC_52s e γ j v0 ≠ 0 := by
    unfold profC_52s
    rw [hdir]
    have := H.e0_pos y hy
    have : 0 < ‖v0‖ ^ (-γ j) := rpow_pos_of_pos (by rw [hv0n]; norm_num) _
    exact mul_ne_zero (div_ne_zero hey (by linarith)) this.ne'
  set W : Set (Freq d) := U ∩ profC_52s e γ j ⁻¹' {0}ᶜ
  have hWo : IsOpen W := hcU.isOpen_inter_preimage hUo isOpen_compl_singleton
  have hWne : W.Nonempty := ⟨v0, hv0, hF0⟩
  have hWsub : W ⊆ Function.support (fun v => profC_52s e γ j v * profC_52s e γ j v) ∩ closedBall 0 1 :=
    fun v hv => ⟨mul_ne_zero hv.2 hv.2, ball_subset_closedBall hv.1.1⟩
  exact lt_of_lt_of_le (hWo.measure_pos volume hWne) (measure_mono hWsub)

/-- **One entry of `H̃_N → G`** when `γ_i, γ_j < d/2`. -/
theorem normGram_entry_tendsto_52s (heven : ∀ j y, e j (-y) = e j y) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (i j : Fin (J + 1)) (hi : γ i < d / 2) (hj : γ j < d / 2) :
    Tendsto (fun N : ℕ => normGram (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) i j) atTop
      (𝓝 (GcCont_52s e γ i j)) := by
  have hκ : 0 < (L / (2 * π)) ^ d := pow_pos (div_pos hL (by positivity)) _
  have hscal := fun p q (hpq : γ p + γ q < d) => gram_scaled_tendsto_52s H heven hχ hcs hχ0 hd hL hK p q hpq
  have hdiag : ∀ p, γ p < d / 2 → Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ ^ ((d : ℝ) - (γ p + γ p)) *
      gramDiag (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) p) atTop
      (𝓝 ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ p u * profC_52s e γ p u) / 2)) :=
    fun p hp => (hscal p p (by linarith)).congr fun N => by rw [gramOn_apply_diag]
  have hpos : ∀ p, γ p < d / 2 → 0 < (L / (2 * π)) ^ d *
      (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ p u * profC_52s e γ p u) / 2 := fun p hp => by
    have := integral_profC_sq_pos_52s H heven hd p (by linarith) (hne p)
    positivity
  have h := ratio_tendsto (h := fun N : ℕ => ((N : ℝ) + 1)⁻¹) (fun N => by positivity)
    (hscal i j (by linarith)) (hdiag i hi) (hdiag j hj) (hpos i hi) (hpos j hj)
    (fun N => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hI : ∀ p, γ p < d / 2 →
      0 ≤ ∫ u in closedBall (0 : Freq d) 1, profC_52s e γ p u * profC_52s e γ p u := fun p hp =>
    (integral_profC_sq_pos_52s H heven hd p (by linarith) (hne p)).le
  have hlim : (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ i u * profC_52s e γ j u) / 2 /
      √((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ i u * profC_52s e γ i u) / 2 *
        ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u) / 2)) =
      GcCont_52s e γ i j := by
    have h2 : 0 < (L / (2 * π)) ^ d / 2 := by positivity
    have := ratio_alg (sx := 1) (sy := 1) h2 one_pos one_pos (hI i hi) (hI j hj)
      (I12 := ∫ u in closedBall (0 : Freq d) 1, profC_52s e γ i u * profC_52s e γ j u)
    simp only [one_mul] at this
    rw [GcCont_52s, ← this]
    congr 1
    · ring
    · congr 1; ring
  rw [hlim] at h
  refine h.congr fun N => ?_
  rw [normGram_apply']

/-- **Lemma `lem:G`, interior case: `H̃_N → G`** when every `γ_j < d/2`. -/
theorem normGram_tendsto_interior_52s (heven : ∀ j y, e j (-y) = e j y) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) (hint : ∀ j, γ j < d / 2) :
    Tendsto (fun N : ℕ => normGram (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L))) atTop
      (𝓝 (GcCont_52s e γ)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    normGram_entry_tendsto_52s H heven hχ hcs hχ0 hd hL hK hne i j (hint i) (hint j)

/-- **Lemma `lem:G`, interior case: `D_{N,jj} → ∞`** (`γ_j < d/2`). -/
theorem diag_tendsto_interior_52s (heven : ∀ j y, e j (-y) = e j y) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j < d / 2) (hne : ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    Tendsto (fun N : ℕ => gramDiag (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) j) atTop atTop := by
  have hκ : 0 < (L / (2 * π)) ^ d := pow_pos (div_pos hL (by positivity)) _
  have hs := (gram_scaled_tendsto_52s H heven hχ hcs hχ0 hd hL hK j j (by linarith)).congr fun N => by
    rw [gramOn_apply_diag]
  have hc : 0 < (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u) / 2 := by
    have := integral_profC_sq_pos_52s H heven hd j (by linarith) hne
    positivity
  have hx : 0 < (d : ℝ) - (γ j + γ j) := by linarith
  have hR : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ ((d : ℝ) - (γ j + γ j))) atTop atTop :=
    (tendsto_rpow_atTop hx).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine (hs.pos_mul_atTop hc hR).congr fun N => ?_
  have hN : 0 < (N : ℝ) + 1 := by positivity
  rw [inv_rpow hN.le, mul_comm, ← mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hN _).ne', one_mul]

end Model

end GaussianLean.ContPathR52s
