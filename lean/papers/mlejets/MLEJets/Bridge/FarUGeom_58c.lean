import MLEJets.GaussianF

/-!
# Centred local coordinates for `thm:far-U`

`ϑ = ϑ₀ + A_nΔ_nu`: `Δ_n` diagonal with positive entries, `A_n` the shear of `sec:unknown`: the leading coefficient is
`τ = τ^c + sh_n(β - β₀)` (`sh_n = 2𝓛_n` in the paper), the other coordinates are unchanged. `phi_58c K n u` is `ϑ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set GaussianLean.Skeleton.LK
open scoped ENNReal

namespace MLEJets.FarU58c

variable {q : ℕ}

/-- The coordinates: smoothness `iβ`, leading coefficient `iτ`, truth `ϑ0`, norming `Δ`, shear `sh`. -/
structure Coord_58c (q : ℕ) where
  iβ : Fin q
  iτ : Fin q
  ne : iτ ≠ iβ
  ϑ0 : Fin q → ℝ
  Δ : ℕ → Fin q → ℝ
  Δ_pos : ∀ n a, 0 < Δ n a
  sh : ℕ → ℝ

variable (K : Coord_58c q)

/-- `ϑ = ϑ₀ + A_nΔ_nu`. -/
def phi_58c (n : ℕ) (u : Fin q → ℝ) : Fin q → ℝ := fun a =>
  K.ϑ0 a + K.Δ n a * u a + if a = K.iτ then K.sh n * (K.Δ n K.iβ * u K.iβ) else 0

/-- The image of a set `Θ` of raw parameters. -/
def img_58c (Θ : Set (Fin q → ℝ)) (n : ℕ) : Set (Fin q → ℝ) := {u | phi_58c K n u ∈ Θ}

/-- The image of `Θ ∩ {|β - β₀| < b_n}`. -/
def near_58c (Θ : Set (Fin q → ℝ)) (b : ℕ → ℝ) (n : ℕ) : Set (Fin q → ℝ) :=
  {u | phi_58c K n u ∈ Θ ∧ |phi_58c K n u K.iβ - K.ϑ0 K.iβ| < b n}

variable {K}

lemma phi_zero (n : ℕ) : phi_58c K n 0 = K.ϑ0 := by funext a; simp [phi_58c]

lemma continuous_phi (n : ℕ) : Continuous (phi_58c K n) := by
  refine continuous_pi fun a => ?_
  unfold phi_58c
  by_cases h : a = K.iτ <;> simp only [h, ite_true, ite_false] <;> fun_prop

lemma near_subset (Θ : Set (Fin q → ℝ)) (b : ℕ → ℝ) (n : ℕ) : near_58c K Θ b n ⊆ img_58c K Θ n := fun _ h => h.1

lemma meas_img {Θ : Set (Fin q → ℝ)} (hΘ : MeasurableSet Θ) (n : ℕ) : MeasurableSet (img_58c K Θ n) :=
  (continuous_phi n).measurable hΘ

lemma meas_near {Θ : Set (Fin q → ℝ)} (hΘ : MeasurableSet Θ) (b : ℕ → ℝ) (n : ℕ) : MeasurableSet (near_58c K Θ b n) := by
  have : Continuous fun u => |phi_58c K n u K.iβ - K.ϑ0 K.iβ| :=
    (((continuous_apply K.iβ).comp (continuous_phi n)).sub continuous_const).abs
  exact (meas_img (K := K) hΘ n).inter (measurableSet_lt this.measurable measurable_const)

/-- The matrix `A_nΔ_n`. -/
def mat_58c (K : Coord_58c q) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ := transvection K.iτ K.iβ (K.sh n) * diagonal (K.Δ n)

lemma phi_eq (n : ℕ) (u : Fin q → ℝ) : phi_58c K n u = K.ϑ0 + Matrix.toLin' (mat_58c K n) u := by
  funext a
  rw [Pi.add_apply, Matrix.toLin'_apply, mat_58c, transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec]
  simp only [Pi.add_apply, phi_58c, Matrix.mulVec_diagonal]
  rw [← Matrix.mulVec_mulVec]
  by_cases h : a = K.iτ
  · subst h
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Matrix.diagonal_apply]
    ring
  · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, h, Ne.symm h]

lemma det_mat (n : ℕ) : (mat_58c K n).det = ∏ a, K.Δ n a := by
  rw [mat_58c, det_mul, det_transvection_of_ne _ _ K.ne, det_diagonal, one_mul]

lemma prod_pos (K : Coord_58c q) (n : ℕ) : 0 < ∏ a, K.Δ n a := Finset.prod_pos fun a _ => K.Δ_pos n a

/-- `vol(U_n) = vol(Θ)/det Δ_n`. -/
lemma vol_img (Θ : Set (Fin q → ℝ)) (n : ℕ) :
    volume (img_58c K Θ n) = ENNReal.ofReal (∏ a, K.Δ n a)⁻¹ * volume Θ := by
  have h1 : img_58c K Θ n = (Matrix.toLin' (mat_58c K n)) ⁻¹' ((fun x => K.ϑ0 + x) ⁻¹' Θ) := by
    ext u; show phi_58c K n u ∈ Θ ↔ _; rw [phi_eq]; rfl
  have h2 : LinearMap.det (Matrix.toLin' (mat_58c K n)) = ∏ a, K.Δ n a := by rw [LinearMap.det_toLin', det_mat]
  rw [h1, Measure.addHaar_preimage_linearMap _ (by rw [h2]; exact (prod_pos K n).ne'), h2, measure_preimage_add,
    abs_of_pos (inv_pos.2 (prod_pos K n))]

/-- `Δ_{aa}|u_a| ≤ D(1+|sh_n|)` on `U_n`. -/
lemma bound_u {Θ : Set (Fin q → ℝ)} {D : ℝ} (hD : ∀ ϑ ∈ Θ, ∀ a, |ϑ a - K.ϑ0 a| ≤ D) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ img_58c K Θ n) (a : Fin q) : K.Δ n a * |u a| ≤ D * (1 + |K.sh n|) := by
  have h1 := hD _ hu a
  have h2 := hD _ hu K.iβ
  have h3 : |K.Δ n K.iβ * u K.iβ| ≤ D := by
    simp only [phi_58c, if_neg K.ne.symm] at h2
    rwa [show K.ϑ0 K.iβ + K.Δ n K.iβ * u K.iβ + 0 - K.ϑ0 K.iβ = K.Δ n K.iβ * u K.iβ by ring] at h2
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h3
  have h4 : |if a = K.iτ then K.sh n * (K.Δ n K.iβ * u K.iβ) else 0| ≤ |K.sh n| * D := by
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    · rw [abs_zero]; positivity
  have h5 : |K.Δ n a * u a| ≤ D + |K.sh n| * D := by
    have e : K.Δ n a * u a = (phi_58c K n u a - K.ϑ0 a) - if a = K.iτ then K.sh n * (K.Δ n K.iβ * u K.iβ) else 0 := by
      simp only [phi_58c]; ring
    rw [e]; exact (abs_sub _ _).trans (add_le_add h1 h4)
  rw [abs_mul, abs_of_pos (K.Δ_pos n a)] at h5
  linarith

lemma exists_D {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) (K : Coord_58c q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ϑ ∈ Θ, ∀ a, |ϑ a - K.ϑ0 a| ≤ D := by
  obtain ⟨R, hR⟩ := hΘ.isBounded.exists_norm_le
  refine ⟨|R| + ‖K.ϑ0‖, by positivity, fun ϑ hϑ a => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
  · exact (norm_le_pi_norm ϑ a).trans ((hR ϑ hϑ).trans (le_abs_self R))
  · exact norm_le_pi_norm K.ϑ0 a

/-- `U_n` is compact. -/
lemma compact_img {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) (n : ℕ) : IsCompact (img_58c K Θ n) := by
  obtain ⟨D, hD0, hD⟩ := exists_D hΘ K
  refine Metric.isCompact_of_isClosed_isBounded (hΘ.isClosed.preimage (continuous_phi n)) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨∑ b, D * (1 + |K.sh n|) / K.Δ n b, fun u hu => ?_⟩
  have h0 : ∀ b, 0 ≤ D * (1 + |K.sh n|) / K.Δ n b := fun b => div_nonneg (by positivity) (K.Δ_pos n b).le
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun b _ => h0 b)).2 fun a => ?_
  refine le_trans ?_ (Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ a))
  rw [Real.norm_eq_abs, le_div_iff₀ (K.Δ_pos n a), mul_comm]
  exact bound_u hD hu a

/-- `Δ_n → 0`, since `U_n` contains every ball for large `n` and `Θ` is bounded. -/
lemma Δ_tendsto {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ)
    (hb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ img_58c K Θ n) (a : Fin q) :
    Tendsto (fun n => K.Δ n a) atTop (𝓝 0) := by
  obtain ⟨D, hD0, hD⟩ := exists_D hΘ K
  rw [Metric.tendsto_atTop]
  intro ε hε
  set T := D / ε + 1
  have hT : 0 < T := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hb T)
  refine ⟨n₀, fun n hn => ?_⟩
  have hu : (Pi.single a T : Fin q → ℝ) ∈ img_58c K Θ n := hn₀ n hn (by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hT.le).2 fun b => ?_
    by_cases h : b = a
    · subst h; simp [abs_of_pos hT]
    · simp [h, hT.le])
  have h1 := hD _ hu a
  have h2 : phi_58c K n (Pi.single a T) a - K.ϑ0 a = K.Δ n a * T := by
    simp only [phi_58c, Pi.single_eq_same]
    by_cases h : a = K.iτ
    · have : K.iβ ≠ a := by rw [h]; exact K.ne.symm
      simp [h, K.ne.symm]
    · simp [h]
  rw [h2, abs_of_pos (mul_pos (K.Δ_pos n a) hT)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_pos (K.Δ_pos n a)]
  by_contra hcon
  have h3 : ε * T ≤ K.Δ n a * T := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hT.le
  have h4 : ε * T = D + ε := by simp only [T]; field_simp
  linarith

/-- **The prior in raw coordinates**: a density `π` on `Θ`, bounded, continuous and positive at `ϑ₀`; the local prior density
`u ↦ π(ϑ₀ + A_nΔ_nu)` is admissible. -/
theorem prior_raw {N : Type*} [MeasurableSpace N] {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ)
    (hb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ img_58c K Θ n)
    (hs : Tendsto (fun n => K.sh n * K.Δ n K.iβ) atTop (𝓝 0)) {π : (Fin q → ℝ) → ℝ} (hπm : Measurable π) {B : ℝ}
    (hπB : ∀ ϑ, 0 ≤ π ϑ ∧ π ϑ ≤ B) (hπ0 : ∀ ϑ ∉ Θ, π ϑ = 0) (hπc : ContinuousAt π K.ϑ0) (hπp : 0 < π K.ϑ0)
    {H₁ : Set N} {πH : Measure N} (hH : IsProbabilityMeasure πH) (hH1 : πH H₁ᶜ = 0) :
    BvMPrior (img_58c K Θ) H₁ (fun n u => π (phi_58c K n u)) πH := by
  refine ⟨⟨π K.ϑ0, B, ⟨hπp, fun T δ hδ => ?_⟩, fun n u => hπB _⟩, fun n u hu => hπ0 _ hu, fun n => ?_, hH, hH1⟩
  · obtain ⟨ρ, hρ, hc⟩ := Metric.continuousAt_iff.1 hπc δ hδ
    have h1 : ∀ᶠ n in atTop, ∀ a, K.Δ n a * |T| < ρ / 2 := by
      rw [eventually_all]; intro a
      have := (Δ_tendsto hΘ hb a).mul_const |T|
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ n in atTop, |K.sh n * K.Δ n K.iβ| * |T| < ρ / 2 := by
      have := hs.abs.mul_const |T|
      rw [abs_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1, h2] with n h1 h2 u hu
    have hua : ∀ a, |u a| ≤ |T| := fun a => (norm_le_pi_norm u a).trans (hu.trans (le_abs_self T))
    refine (hc (x := phi_58c K n u) ?_).le
    rw [dist_eq_norm, pi_norm_lt_iff hρ]
    intro a
    have e : (phi_58c K n u - K.ϑ0) a = K.Δ n a * u a + if a = K.iτ then (K.sh n * K.Δ n K.iβ) * u K.iβ else 0 := by
      simp only [Pi.sub_apply, phi_58c]
      split_ifs <;> ring
    rw [Real.norm_eq_abs, e]
    have h3 : |K.Δ n a * u a| < ρ / 2 := by
      rw [abs_mul, abs_of_pos (K.Δ_pos n a)]
      exact (mul_le_mul_of_nonneg_left (hua a) (K.Δ_pos n a).le).trans_lt (h1 a)
    have h4 : |if a = K.iτ then (K.sh n * K.Δ n K.iβ) * u K.iβ else 0| < ρ / 2 := by
      split_ifs
      · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hua _) (abs_nonneg _)).trans_lt h2
      · rw [abs_zero]; positivity
    exact (abs_add_le _ _).trans_lt (by linarith)
  · have hfin : volume (img_58c K Θ n) ≠ ⊤ := (compact_img hΘ n).measure_lt_top.ne
    have hind : Integrable ((img_58c K Θ n).indicator fun _ => |B|) :=
      (integrable_indicator_iff (meas_img hΘ.measurableSet n)).2 (integrableOn_const hfin)
    refine hind.mono' (hπm.comp (continuous_phi n).measurable).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ img_58c K Θ n
    · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (hπB _).1]; exact (hπB _).2.trans (le_abs_self B)
    · rw [indicator_of_notMem hu, show (fun n u => π (phi_58c K n u)) n u = 0 from hπ0 _ hu, norm_zero]

end MLEJets.FarU58c
