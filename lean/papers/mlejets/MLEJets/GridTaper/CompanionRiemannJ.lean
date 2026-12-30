import MLEJets.GridTaper.CompanionRegSlowJ
/-!
# Companion `thm:grid`(a), `J ≥ 1`: Riemann sums for the regressors, interior case
(companion paper: `appendix.tex`, Section `app:grid`, "Riemann sums": for `γ_i + γ_j < d`,
`h^{d-γ_i-γ_j} H_{N,ij} → (L/2π)^d (cπ)^{γ_i+γ_j-d} ∫_{|u|≤cπ} Φ_iΦ_j / 2`, so `H̃_N → G_c` and
`D_{N,jj} ≍ h^{2γ_j-d}`)

* `aliasSum_neg`, `gDir_neg`, `PhiG_neg`: evenness of the aliased sums and of `g_j`, `Φ_j` (reindex `p ↦ -p`);
* `GridModelPaper.gram_scaled_tendsto`: the scaled Gram entries, from the library's `cross_tendsto_ev`
  with the profile `F_j(v) = (cπ)^{γ_j} Φ_j(cπ v)` and the smoothing error `a_smooth_eta`;
* `GridModelPaper.integral_prof`: change of variables `v ↦ cπ v`;
* **`GridModelPaper.gridRegJ_interior`**: `GridRegJ` when every `γ_j < d/2`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d J : ℕ}

/-- `Ψ(-u) = Ψ(u)` for even `e` (reindex `p ↦ -p`). -/
lemma aliasSum_neg {e : Freq d → ℝ} (he : ∀ y, e (-y) = e y) (s : ℝ) (u : Freq d) :
    aliasSum e s (-u) = aliasSum e s u := by
  unfold aliasSum
  let σ : {p : Fin d → ℤ // p ≠ 0} ≃ {p : Fin d → ℤ // p ≠ 0} :=
    { toFun := fun p => ⟨-p.1, neg_ne_zero.2 p.2⟩, invFun := fun p => ⟨-p.1, neg_ne_zero.2 p.2⟩,
      left_inv := fun p => by simp, right_inv := fun p => by simp }
  rw [← σ.tsum_eq]
  refine tsum_congr fun p => ?_
  have hl : latticePt d (2 * π) (σ p).1 = -latticePt d (2 * π) p.1 := by
    ext i; simp [σ, latticePt_apply]
  rw [hl, ← neg_add, norm_neg, smul_neg, he]

lemma gDir_neg {e : Fin (J + 1) → Freq d → ℝ} (he : ∀ j y, e j (-y) = e j y) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (j : Fin (J + 1)) (u : Freq d) : gDir e β γ j (-u) = gDir e β γ j u := by
  simp only [gDir, norm_neg, smul_neg, he, aliasSum_neg (he _)]

lemma PhiG_neg {e : Fin (J + 1) → Freq d → ℝ} (he : ∀ j y, e j (-y) = e j y) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (j : Fin (J + 1)) (u : Freq d) : PhiG e β γ j (-u) = PhiG e β γ j u := by
  simp only [PhiG, norm_neg, gDir_neg he]

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

/-- `∫_{|u|≤cπ} Φ_j² > 0` when `2γ_j < d`. -/
theorem integral_Phi_sq_pos (j : Fin (J + 1)) (hj : γ j + γ j < d) :
    0 < ∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ j u * PhiG e β γ j u := by
  have hint := H.integrableOn_Phi_mul j j hj
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_closedBall fun u _ => mul_self_nonneg _) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun u => mul_self_nonneg (PhiG e β γ j u)) hint).1 h0.symm
  have := H.Phi_indep (Pi.single j 1) (by
    filter_upwards [hae] with u hu
    simp only [Pi.zero_apply, mul_self_eq_zero] at hu
    simp [Pi.single_apply, hu])
  simpa using congrFun this j

/-- The `G_c` entries in the `Φ` form, away from `d/2`. -/
theorem gridGc_eq_of_lt (i j : Fin (J + 1)) (hi : γ i < d / 2) (hj : γ j < d / 2) :
    gridGc e β γ c i j = (∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u * PhiG e β γ j u) /
      Real.sqrt ((∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u * PhiG e β γ i u) *
        (∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ j u * PhiG e β γ j u)) := by
  have hd := H.d_pos
  have hprod : ∀ i j, ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(γ i + γ j)) * gDir e β γ i u * gDir e β γ j u =
      ∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u * PhiG e β γ j u := by
    intro i j
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiG]
    rw [neg_add, Real.rpow_add hu0]; ring
  have hsq : ∀ i, ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ i)) * gDir e β γ i u ^ 2 =
      ∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u * PhiG e β γ i u := by
    intro i
    rw [← hprod i i]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only; rw [show γ i + γ i = 2 * γ i by ring]; ring
  simp only [gridGc, hi.ne, hj.ne, or_self, ite_false, hprod, hsq]

end GcHyp

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The Riemann profile `F_j(v) = (cπ)^{γ_j} Φ_j(cπ v)` (clamped to the unit ball). -/
def prof (D : GridDesign d J) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1))
    (v : Freq d) : ℝ :=
  (D.c * π) ^ γ j * profS (D.c * π) (PhiG e β γ j) v

variable (M : GridModelPaper D f μ e β γ γR)
include M

lemma prof_props (j : Fin (J + 1)) : ∃ A ≥ 0,
    ContinuousOn (prof D e β γ j) (closedBall 0 2 \ {0}) ∧
      (∀ v ∈ closedBall (0 : Freq d) 2 \ {0}, |prof D e β γ j v| ≤ A * ‖v‖ ^ (-γ j)) ∧
      ∀ v, prof D e β γ j (-v) = prof D e β γ j v := by
  have H := M.gcHyp
  obtain ⟨C, hC0, hC⟩ := H.gDir_bdd j
  have hr := H.r_pos
  have hb : ∀ u ∈ closedBall (0 : Freq d) (D.c * π) \ {0}, |PhiG e β γ j u| ≤ C * ‖u‖ ^ (-γ j) := by
    intro u hu
    rw [PhiG, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC u hu) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hc, hbd⟩ := profS_props hr hC0 (M.gamma_nonneg j) (H.continuousOn_Phi j) hb
  have hs : 0 ≤ (D.c * π) ^ γ j := Real.rpow_nonneg hr.le _
  refine ⟨(D.c * π) ^ γ j * (C * (D.c * π) ^ (-γ j) * 2 ^ γ j), by positivity, continuousOn_const.mul hc,
    fun v hv => ?_, fun v => ?_⟩
  · rw [prof, abs_mul, abs_of_nonneg hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbd v hv) hs
  · simp only [prof, profS_neg (PhiG_neg M.basis.e_even β γ j)]

/-- `R^{-γ}F_j(k/R) = |k|^{-γ}g_j(hk)` on `𝒦_N`, `R = cπ/h`. -/
lemma prof_scale (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) (hk : k ∈ D.K N) :
    (D.c * π / D.h N)⁻¹ ^ γ j * prof D e β γ j ((D.c * π / D.h N)⁻¹ • freqPt D.L k) =
      ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k) := by
  have hr := M.gcHyp.r_pos
  have hh := M.design.h_pos N
  rw [GridDesign.K, mem_freqSet M.design.L_pos] at hk
  have hk0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.design.K0_pos hk.2.1
  have hle : ‖(D.c * π / D.h N)⁻¹ • freqPt D.L k‖ ≤ 1 := by
    rw [norm_smul, inv_div, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hr,
      ← le_div_iff₀' hh]
    exact hk.2.2
  rw [prof, profS_of_le hle, smul_smul, show D.c * π * (D.c * π / D.h N)⁻¹ = D.h N by rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne'], PhiG,
    norm_smul, Real.norm_of_nonneg hh.le, Real.mul_rpow hh.le hk0.le, inv_div,
    Real.div_rpow hh.le hr.le]
  have h1 : D.h N ^ γ j * D.h N ^ (-γ j) = 1 := by rw [← Real.rpow_add hh]; simp
  have h2 : (D.c * π) ^ γ j ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [div_mul_eq_mul_div, div_eq_iff h2]
  linear_combination ((D.c * π) ^ γ j * ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)) * h1

lemma R_tendsto : Tendsto (fun N => D.c * π / D.h N) atTop atTop := by
  have := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
  simpa [div_eq_mul_inv] using this.const_mul_atTop M.gcHyp.r_pos

/-- **The scaled Gram entries** (`γ_i + γ_j < d`), via the library's `cross_tendsto_ev`. -/
theorem gram_scaled_tendsto (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * gramOn (D.K N) (D.a N) i j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d *
        (∫ u in closedBall (0 : Freq d) 1, prof D e β γ i u * prof D e β γ j u) / 2)) := by
  obtain ⟨Ai, hAi, hci, hbi, hei⟩ := M.prof_props i
  obtain ⟨Aj, hAj, hcj, hbj, hej⟩ := M.prof_props j
  obtain ⟨ηi, hηi, hai⟩ := M.a_smooth_eta i
  obtain ⟨ηj, hηj, haj⟩ := M.a_smooth_eta j
  have hr := M.gcHyp.r_pos
  have hg : ∀ l, ∀ η : (Fin d → ℤ) → ℝ, (∀ N, ∀ k ∈ D.K N,
      |D.a N k l - ‖freqPt D.L k‖ ^ (-γ l) * gDir e β γ l (D.h N • freqPt D.L k)| ≤ |η k| * ‖freqPt D.L k‖ ^ (-γ l)) →
      ∀ᶠ N in atTop, ∀ m ∈ GaussianLean.freqSet d D.L D.K₀ (D.c * π / D.h N),
        |D.a N m l - (D.c * π / D.h N)⁻¹ ^ γ l * prof D e β γ l ((D.c * π / D.h N)⁻¹ • freqPt D.L m)| ≤
          |η m| * ‖freqPt D.L m‖ ^ (-γ l) * (D.c * π / D.h N)⁻¹ ^ (γ l - γ l) := by
    intro l η hη
    refine Eventually.of_forall fun N m hm => ?_
    rw [← M.K_eq] at hm
    rw [M.prof_scale N l m hm, sub_self, Real.rpow_zero, mul_one]
    exact hη N m hm
  have h := cross_tendsto_ev M.d_pos M.design.L_pos M.design.K0_pos
    (fun N => div_pos hr (M.design.h_pos N)) M.R_tendsto hAi hAj (M.gamma_nonneg i) (M.gamma_nonneg j) hij
    hci hcj hbi hbj hei hej hηi hηj (hg i ηi hai) (hg j ηj haj)
  refine h.congr fun N => ?_
  rw [← M.K_eq, gramOn_apply']

/-- Change of variables `u = cπ v`: `∫_{B₁} F_iF_j = (cπ)^{-d}(cπ)^{γ_i}(cπ)^{γ_j} ∫_{B_{cπ}} Φ_iΦ_j`. -/
lemma integral_prof (i j : Fin (J + 1)) :
    ∫ u in closedBall (0 : Freq d) 1, prof D e β γ i u * prof D e β γ j u =
      ((D.c * π) ^ d)⁻¹ * ((D.c * π) ^ γ i * (D.c * π) ^ γ j *
        ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG e β γ i u * PhiG e β γ j u) := by
  have hr := M.gcHyp.r_pos
  have e1 : ∫ u in closedBall (0 : Freq d) 1, prof D e β γ i u * prof D e β γ j u =
      ∫ u in closedBall (0 : Freq d) 1, ((D.c * π) ^ γ i * (D.c * π) ^ γ j) *
        (fun w => PhiG e β γ i w * PhiG e β γ j w) ((D.c * π) • u) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun u hu => ?_
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    simp only [prof, profS_of_le hu1]; ring
  rw [e1, integral_const_mul, Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
    (fun w => PhiG e β γ i w * PhiG e β γ j w) _ hr,
    smul_closedBall _ _ zero_le_one, smul_zero, finrank_euclideanSpace_fin, Real.norm_of_nonneg hr.le, mul_one,
    smul_eq_mul]
  ring

/-- **One entry of `H̃_N → G_c`** when `γ_i, γ_j < d/2`. -/
theorem normGram_entry_tendsto (i j : Fin (J + 1)) (hi : γ i < d / 2) (hj : γ j < d / 2) :
    Tendsto (fun N => normGram (D.K N) (D.a N) i j) atTop (𝓝 (gridGc e β γ D.c i j)) := by
  have H := M.gcHyp
  have hr := H.r_pos
  have hint : ∀ l, l = i ∨ l = j → γ l < d / 2 := fun l hl => by rcases hl with rfl | rfl <;> assumption
  have hlt : ∀ p q, (p = i ∨ p = j) → (q = i ∨ q = j) → γ p + γ q < d := fun p q hp hq => by
    linarith [hint p hp, hint q hq]
  have hκ : 0 < (D.L / (2 * π)) ^ d := pow_pos (div_pos M.design.L_pos (by positivity)) _
  have hdiag : ∀ p, (p = i ∨ p = j) → Tendsto (fun N => (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ p + γ p)) *
      gramDiag (D.K N) (D.a N) p)
      atTop (𝓝 ((D.L / (2 * π)) ^ d *
        (∫ u in closedBall (0 : Freq d) 1, prof D e β γ p u * prof D e β γ p u) / 2)) := fun p hp =>
    (M.gram_scaled_tendsto p p (hlt p p hp hp)).congr fun N => by rw [gramOn_apply_diag]
  have hpos : ∀ p, (p = i ∨ p = j) → 0 < (D.L / (2 * π)) ^ d *
      (∫ u in closedBall (0 : Freq d) 1, prof D e β γ p u * prof D e β γ p u) / 2 := fun p hp => by
    rw [M.integral_prof p p]
    have := H.integral_Phi_sq_pos p (hlt p p hp hp)
    have : 0 < (D.c * π) ^ γ p := Real.rpow_pos_of_pos hr _
    positivity
  have hi' : i = i ∨ i = j := Or.inl rfl
  have hj' : j = i ∨ j = j := Or.inr rfl
  have h := ratio_tendsto (h := fun N => (D.c * π / D.h N)⁻¹) (fun N => inv_pos.2 (div_pos hr (M.design.h_pos N)))
    (M.gram_scaled_tendsto i j (hlt i j hi' hj')) (hdiag i hi') (hdiag j hj') (hpos i hi') (hpos j hj')
    (fun N => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hlim : (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, prof D e β γ i u * prof D e β γ j u) / 2 /
      √((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, prof D e β γ i u * prof D e β γ i u) / 2 *
        ((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, prof D e β γ j u * prof D e β γ j u) / 2)) =
      gridGc e β γ D.c i j := by
    rw [H.gridGc_eq_of_lt i j hi hj, M.integral_prof i j, M.integral_prof i i, M.integral_prof j j]
    have hk' : 0 < (D.L / (2 * π)) ^ d * ((D.c * π) ^ d)⁻¹ / 2 := by positivity
    rw [← ratio_alg hk' (Real.rpow_pos_of_pos hr (γ i)) (Real.rpow_pos_of_pos hr (γ j))
      (H.integral_Phi_sq_pos i (hlt i i hi' hi')).le (H.integral_Phi_sq_pos j (hlt j j hj' hj')).le]
    congr 1
    · ring
    · congr 1; ring
  rw [hlim] at h
  refine h.congr fun N => ?_
  rw [normGram_apply']

/-- **`H̃_N → G_c`** when every `γ_j < d/2` (interior case). -/
theorem normGram_tendsto_interior (hint : ∀ j, γ j < d / 2) :
    Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => M.normGram_entry_tendsto i j (hint i) (hint j)

/-- **The diagonal rates** `D_{N,jj} ≥ c h^{2γ_j-d}` when `γ_j < d/2`. -/
theorem diag_rate_interior (j : Fin (J + 1)) (hj : γ j < d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * D.h N ^ (2 * γ j - d) ≤ gramDiag (D.K N) (D.a N) j := by
  have H := M.gcHyp
  have hr := H.r_pos
  have hlt : γ j + γ j < d := by linarith
  set cj := (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, prof D e β γ j u * prof D e β γ j u) / 2
  have hcj : 0 < cj := by
    simp only [cj]
    rw [M.integral_prof j j]
    have := H.integral_Phi_sq_pos j hlt
    have : 0 < (D.c * π) ^ γ j := Real.rpow_pos_of_pos hr _
    have : 0 < (D.L / (2 * π)) ^ d := pow_pos (div_pos M.design.L_pos (by positivity)) _
    positivity
  have ht := (M.gram_scaled_tendsto j j hlt).eventually (lt_mem_nhds (half_lt_self hcj))
  refine ⟨cj / 2 * (D.c * π) ^ ((d : ℝ) - (γ j + γ j)), by positivity, ?_⟩
  filter_upwards [ht] with N hN
  have hh := M.design.h_pos N
  rw [gramOn_apply_diag] at hN
  have hw : 0 < (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ j + γ j)) := Real.rpow_pos_of_pos (by positivity) _
  have e1 : cj / 2 * (D.c * π) ^ ((d : ℝ) - (γ j + γ j)) * D.h N ^ (2 * γ j - d) =
      cj / 2 / (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ j + γ j)) := by
    rw [inv_div, Real.div_rpow hh.le hr.le, show 2 * γ j - (d : ℝ) = -((d : ℝ) - (γ j + γ j)) by ring,
      Real.rpow_neg hh.le]
    field_simp
  have hN' : cj / 2 < (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ j + γ j)) * gramDiag (D.K N) (D.a N) j := hN
  rw [e1, div_le_iff₀ hw]
  linarith [mul_comm (gramDiag (D.K N) (D.a N) j) ((D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ j + γ j)))]

/-- **`GridRegJ` in the interior case** (every `γ_j < d/2`). -/
theorem gridRegJ_interior (hint : ∀ j, γ j < d / 2) : GridRegJ D e β γ where
  diag_rate_pos := fun j _ => by
    obtain ⟨c, hc, h⟩ := M.diag_rate_interior j (hint j)
    exact ⟨c, hc, h.mono fun N hN => by simpa [hint j] using hN⟩
  normGram_tendsto := M.normGram_tendsto_interior hint
  reg_slow := M.regSlow

end GridModelPaper

end Microergodic

namespace MLEJets.Bridge.MaternGrid

open Real MLEJets.Bridge Microergodic GaussianLean.Poisson

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]

lemma γJ1_lt (hd5 : 5 ≤ d) (j : Fin 2) : γJ1 j < (d : ℝ) / 2 := by
  have : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  fin_cases j <;> simp [γJ1] <;> linarith

/-- **`GridRegJ` for the Matérn `J = 1` design, `5 ≤ d ≤ 7`** (interior Riemann sums). -/
theorem gridRegJ_matern_d5 (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridRegJ (P.compDesign1 L K₀ c χ) eJ1 P.pw γJ1 :=
  (P.gridModel_matern_J1 (by omega) hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid).gridRegJ_interior
    (γJ1_lt hd5)

/-- **The range pilot for `5 ≤ d ≤ 7`, unconditional**: `α̂² - α₀² = O_P(h^{d/2-2})`. -/
theorem matern_range_pilot_d5_uncond (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => P.h N ^ ((d : ℝ) / 2 - 2)) :=
  P.matern_range_pilot_d5_reg hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (P.gridRegJ_matern_d5 hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid) ξ hξ

/-- **The `log C` pilot with two basis functions, `5 ≤ d ≤ 7`, unconditional.** -/
theorem matern_logC_pilot_J1_d5_uncond (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.h N ^ ((d : ℝ) / 2))⁻¹ *
      ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).1 - P.ϑ0.ofLp 0)) 1 :=
  P.matern_logC_pilot_J1_reg (by omega) hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (P.gridRegJ_matern_d5 hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid) ξ hξ

end MaternParams

end MLEJets.Bridge.MaternGrid
