import MLEJets.GridTaper.Companion5bGec
import MLEJets.GridTaper.CompanionRiemannJ
/-!
# Companion Theorem 5(b), conclusion (2): the `ββ` diagonal of the extended Gram matrix, from Lemma `gridlambda`

(companion paper: `main_aos_flat.tex`, Theorem 5(b), second display; `supplement_aos_flat.tex`, Section
`app:gridbeta`, Lemma `gridlambda` and "Proof of Theorem 5(b)", Riemann sums.)

Write `R = N_h = cπ/h`. Lemma `gridlambda` (not proved here; plan item P4) gives
`λ^h(k) = -μ_0{2 log|k| - L_c(hk)} + r^h_k`, `|r^h_k| ≤ C|k|^{-δ}(1 + log(1/h))`. With it,
`λ^h_N(k) = λ^h(k) + 2μ_0 log N = μ_0Φ_β(hk) + r^h_k`, and the Riemann-sum machinery of `thm:grid`(a) (the library's
`cross_tendsto_ev`, profile `F(v) = μ_0Φ_β(cπv)` clamped to the unit ball, exponent `a = d/4`, since
`|Φ_β(u)| ≤ C|u|^{-d/4}`) gives conclusion (2) of `Thm5b`:
`D^e_{N,ββ} / (μ_0² ½ (L/2πh)^d ∫_{|u|≤cπ} {2 log(|u|/cπ) - L_c(u)}²) → 1`.

* `aliasSumL_neg`, `Lc_neg`, `PhiB_neg`: evenness (reindex `p ↦ -p`).
* `log_err_le`: the conversion of the `gridlambda` error `C|k|^{-δ}(1 + log(R/cπ))` into the form
  `|η(k)| |k|^{-a} R^a` with `η → 0` cofinitely, required by `cross_tendsto_ev`.
* `integral_PhiB_sq_pos`: `∫ Φ_β² > 0`.
* **`thm5b_diag_of_gridlambda`**: conclusion (2), with the conclusion of Lemma `gridlambda` as hypothesis.
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### Evenness -/

lemma aliasSumL_neg {e ℓ : Freq d → ℝ} (he : ∀ y, e (-y) = e y) (hℓ : ∀ y, ℓ (-y) = ℓ y) (β : ℝ)
    (u : Freq d) : aliasSumL e ℓ β (-u) = aliasSumL e ℓ β u := by
  unfold aliasSumL
  let σ : {p : Fin d → ℤ // p ≠ 0} ≃ {p : Fin d → ℤ // p ≠ 0} :=
    { toFun := fun p => ⟨-p.1, neg_ne_zero.2 p.2⟩, invFun := fun p => ⟨-p.1, neg_ne_zero.2 p.2⟩,
      left_inv := fun p => by simp, right_inv := fun p => by simp }
  rw [← σ.tsum_eq]
  refine tsum_congr fun p => ?_
  have hl : latticePt d (2 * π) (σ p).1 = -latticePt d (2 * π) p.1 := by
    ext i; simp [σ, latticePt_apply]
  simp only [yP]
  rw [hl, ← neg_add, norm_neg, norm_neg, smul_neg, he, hℓ]

lemma Lc_neg {e ℓ : Freq d → ℝ} (he : ∀ y, e (-y) = e y) (hℓ : ∀ y, ℓ (-y) = ℓ y) (β : ℝ) (u : Freq d) :
    Lc e ℓ β (-u) = Lc e ℓ β u := by
  simp only [Lc, norm_neg, smul_neg, he, hℓ, aliasSumL_neg he hℓ, Microergodic.aliasSum_neg he]

lemma PhiB_neg {e ℓ : Freq d → ℝ} (he : ∀ y, e (-y) = e y) (hℓ : ∀ y, ℓ (-y) = ℓ y) (β c : ℝ) (u : Freq d) :
    PhiB e ℓ β c (-u) = PhiB e ℓ β c u := by
  simp only [PhiB, norm_neg, Lc_neg he hℓ]

/-! ### The error conversion -/

lemma tendsto_rpow_neg_mul_abs_log {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ => x ^ (-δ) * |Real.log x|) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (Real.log_nonneg hx), Real.rpow_neg hx0.le]
  ring

/-- **Conversion of the `gridlambda` error.** For `0 < |k| ≤ R`, `0 < r`:
`C|k|^{-δ}(1 + log(R/r)) ≤ |η(k)| |k|^{-a} R^a` with `η(k) = |C||k|^{-δ}(1 + |log r| + 1/a + |log|k||)`. -/
lemma log_err_le {C δ a r x R : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) (hxR : x ≤ R) :
    C * x ^ (-δ) * (1 + Real.log (R / r)) ≤
      |C| * x ^ (-δ) * (1 + |Real.log r| + 1 / a + |Real.log x|) * (x ^ (-a) * R ^ a) := by
  have hR : 0 < R := lt_of_lt_of_le hx hxR
  set t := R / x
  have ht1 : 1 ≤ t := (one_le_div hx).2 hxR
  have ht0 : 0 < t := by linarith
  have hta : 1 ≤ t ^ a := Real.one_le_rpow ht1 ha.le
  have hxa : x ^ (-a) * R ^ a = t ^ a := by
    rw [Real.div_rpow hR.le hx.le, Real.rpow_neg hx.le]; ring
  have hlogt : Real.log t ≤ t ^ a / a := Real.log_le_rpow_div ht0.le ha
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hsplit : Real.log (R / r) = Real.log t + Real.log x - Real.log r := by
    rw [show R / r = t * x / r by simp only [t]; field_simp, Real.log_div (by positivity) hr.ne',
      Real.log_mul ht0.ne' hx.ne']
  have hB : |1 + Real.log (R / r)| ≤ (1 + |Real.log r| + 1 / a + |Real.log x|) * t ^ a := by
    rw [hsplit]
    have h1 : |1 + (Real.log t + Real.log x - Real.log r)| ≤ 1 + Real.log t + |Real.log x| + |Real.log r| := by
      have a1 := neg_abs_le (Real.log x)
      have a2 := le_abs_self (Real.log x)
      have a3 := neg_abs_le (Real.log r)
      have a4 := le_abs_self (Real.log r)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : (1 + |Real.log x| + |Real.log r|) ≤ (1 + |Real.log x| + |Real.log r|) * t ^ a :=
      le_mul_of_one_le_right (by positivity) hta
    have h3 : Real.log t ≤ 1 / a * t ^ a := by rw [div_mul_eq_mul_div, one_mul]; exact hlogt
    nlinarith
  have hx0 : 0 ≤ x ^ (-δ) := Real.rpow_nonneg hx.le _
  rw [hxa]
  calc C * x ^ (-δ) * (1 + Real.log (R / r)) ≤ |C * x ^ (-δ) * (1 + Real.log (R / r))| := le_abs_self _
    _ = |C| * x ^ (-δ) * |1 + Real.log (R / r)| := by rw [abs_mul, abs_mul, abs_of_nonneg hx0]
    _ ≤ |C| * x ^ (-δ) * ((1 + |Real.log r| + 1 / a + |Real.log x|) * t ^ a) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-- The `η` of `log_err_le` tends to `0` along the cofinite filter on the lattice. -/
lemma tendsto_log_err_eta {L : ℝ} (hL : 0 < L) (C r a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : Fin d → ℤ => |C| * ‖freqPt L m‖ ^ (-δ) *
      (1 + |Real.log r| + 1 / a + |Real.log ‖freqPt L m‖|)) cofinite (𝓝 0) := by
  have hn : Tendsto (fun m : Fin d → ℤ => ‖freqPt L m‖) cofinite atTop :=
    tendsto_norm_latticePt_cofinite (by positivity)
  have h1 : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hδ
  have h2 := tendsto_rpow_neg_mul_abs_log hδ
  have h3 : Tendsto (fun x : ℝ => |C| * (x ^ (-δ) * (1 + |Real.log r| + 1 / a) + x ^ (-δ) * |Real.log x|))
      atTop (𝓝 (|C| * (0 * (1 + |Real.log r| + 1 / a) + 0))) :=
    ((h1.mul_const _).add h2).const_mul _
  rw [zero_mul, zero_add, mul_zero] at h3
  refine (h3.comp hn).congr fun m => ?_
  simp only [Function.comp]
  ring

/-! ### `∫ Φ_β² > 0` -/

theorem integral_PhiB_sq_pos {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ}
    (H : GcHyp e β γ c) {ℓ : Freq d → ℝ} (hℓ : ContinuousOn ℓ (sphere 0 1)) (hγ0 : γ 0 = 0) :
    0 < ∫ u in closedBall (0 : Freq d) (c * π), PhiB (e 0) ℓ β c u ^ 2 := by
  have hb := bdry_last (d := d) γ
  have hint := GcHyp'.integrableOn_PhiE_mul H hℓ (Fin.last _) (Fin.last _) hb hb
  simp only [PhiE_last] at hint
  have hint2 : IntegrableOn (fun u => PhiB (e 0) ℓ β c u ^ 2) (closedBall 0 (c * π)) :=
    hint.congr_fun (fun u _ => by ring) measurableSet_closedBall
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_closedBall fun u _ => sq_nonneg _) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg (PhiB (e 0) ℓ β c u)) hint2).1 h0.symm
  have := GcHyp'.PhiE_indep H hℓ hγ0 (Pi.single (Fin.last _) 1) (by
    filter_upwards [hae] with u hu
    simp only [Pi.zero_apply, sq_eq_zero_iff] at hu
    simp [Pi.single_apply, PhiE_last, hu])
  simpa using congrFun this (Fin.last _)

/-! ### Conclusion (2) -/

section Diag

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `λ^h_N(k) - μ_0Φ_β(hk) = λ^h(k) + μ_0{2 log|k| - L_c(hk)}` (the `log N` terms cancel). -/
lemma aE_last_sub (N : ℕ) (k : Fin d → ℤ) (hh : 0 < D.h N) (hc : 0 < D.c) (hk : 0 < ‖freqPt D.L k‖) :
    aE D bβ N μ β k (Fin.last _) - μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k) =
      lamh D bβ N μ β k + μ 0 * (2 * Real.log ‖freqPt D.L k‖ -
        Lc (eβ β 0) (ℓ β 0) β (D.h N • freqPt D.L k)) := by
  have hr : 0 < D.c * π := mul_pos hc Real.pi_pos
  simp only [aE, snoc, Fin.snoc_last, PhiB, Nh, norm_smul, Real.norm_of_nonneg hh.le]
  rw [Real.log_div (by positivity) hr.ne', Real.log_mul hh.ne' hk.ne', Real.log_div hr.ne' hh.ne']
  ring

/-- **Conclusion (2) of Theorem 5(b)**, given the conclusion of Lemma `gridlambda`
(`λ^h(k) = -μ_0{2 log|k| - L_c(hk)} + r^h_k`, `|r^h_k| ≤ C|k|^{-δ}(1 + log(1/h))`). -/
theorem thm5b_diag_of_gridlambda (M : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR)
    (hlam : ∃ C δ : ℝ, 0 < δ ∧ ∀ N, ∀ k ∈ D.K N,
      |lamh D bβ N μ β k + μ 0 * (2 * Real.log ‖freqPt D.L k‖ -
          Lc (eβ β 0) (ℓ β 0) β (D.h N • freqPt D.L k))| ≤
        C * ‖freqPt D.L k‖ ^ (-δ) * (1 + Real.log (1 / D.h N))) :
    Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) /
        (μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d *
          ∫ u in closedBall (0 : Freq d) (D.c * π),
            (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2)) atTop (𝓝 1) := by
  obtain ⟨C, δ, hδ, hC⟩ := hlam
  have H : GcHyp (eβ β) β γ D.c := M.gcHyp
  have hℓ := A.ell_continuousOn 0
  have hd := M.d_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < D.c * π := H.r_pos
  have hL : 0 < D.L := M.design.L_pos
  have hK0 : 0 < D.K₀ := M.design.K0_pos
  have hμ := M.density.mu0_pos
  set r := D.c * π with hr_def
  set R : ℕ → ℝ := fun N => r / D.h N with hR_def
  have hRp : ∀ N, 0 < R N := fun N => div_pos hr (M.design.h_pos N)
  obtain ⟨CB, hCB0, hCB⟩ := GcHyp'.PhiB_bound H hℓ
  set G : Freq d → ℝ := fun u => μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c u with hG_def
  set a : ℝ := (d : ℝ) / 4 with ha_def
  have ha : 0 < a := by positivity
  have hGc : ContinuousOn G (closedBall 0 r \ {0}) :=
    continuousOn_const.mul (GcHyp'.continuousOn_PhiB H hℓ)
  have hGb : ∀ u ∈ closedBall (0 : Freq d) r \ {0}, |G u| ≤ (|μ 0| * CB) * ‖u‖ ^ (-a) := by
    intro u hu
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCB u hu) (abs_nonneg _)
  obtain ⟨hFc, hFb⟩ := profS_props hr (mul_nonneg (abs_nonneg _) hCB0) ha.le hGc hGb
  set F := profS r G with hF_def
  have hFe : ∀ v, F (-v) = F v := profS_neg fun u => by
    simp only [G, PhiB_neg (M.basis.e_even 0) (A.ell_even β 0)]
  set η : (Fin d → ℤ) → ℝ := fun m => |C| * ‖freqPt D.L m‖ ^ (-δ) *
    (1 + |Real.log r| + 1 / a + |Real.log ‖freqPt D.L m‖|) with hη_def
  have hη : Tendsto η cofinite (𝓝 0) := tendsto_log_err_eta (d := d) hL C r a hδ
  have hη0 : ∀ m, 0 ≤ η m := fun m => by simp only [η]; positivity
  set g : ℕ → (Fin d → ℤ) → ℝ := fun N m => aE D bβ N μ β m (Fin.last _) with hg_def
  have hg : ∀ᶠ N in atTop, ∀ m ∈ GaussianLean.freqSet d D.L D.K₀ (R N),
      |g N m - (R N)⁻¹ ^ (0 : ℝ) * F ((R N)⁻¹ • freqPt D.L m)| ≤
        |η m| * ‖freqPt D.L m‖ ^ (-a) * (R N)⁻¹ ^ ((0 : ℝ) - a) := by
    refine Eventually.of_forall fun N m hm => ?_
    have hh : 0 < D.h N := M.design.h_pos N
    have hmK : m ∈ D.K N := by rw [show D.K N = _ from M.K_eq N]; exact hm
    rw [GaussianLean.mem_freqSet hL] at hm
    have hk0 : 0 < ‖freqPt D.L m‖ := lt_of_lt_of_le hK0 hm.2.1
    have hle : ‖(R N)⁻¹ • freqPt D.L m‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hRp N)).le, inv_mul_le_iff₀ (hRp N), mul_one]
      exact hm.2.2
    have hsc : r • (R N)⁻¹ • freqPt D.L m = D.h N • freqPt D.L m := by
      rw [smul_smul]; congr 1; simp only [R]; field_simp
    rw [Real.rpow_zero, one_mul, hF_def, profS_of_le hle, hsc, abs_of_nonneg (hη0 m),
      zero_sub, Real.inv_rpow (hRp N).le, Real.rpow_neg (hRp N).le, inv_inv]
    simp only [G, g]
    rw [aE_last_sub N m hh M.design.c_pos hk0]
    refine (hC N m hmK).trans ?_
    have h1h : 1 / D.h N = R N / r := by simp only [R]; field_simp
    rw [h1h]
    have := log_err_le (C := C) (δ := δ) ha hr hk0 hm.2.2
    simpa only [η, mul_assoc] using this
  have hA : 0 ≤ |μ 0| * CB * r ^ (-a) * 2 ^ a :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg (μ 0)) hCB0) (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg zero_le_two _)
  have hcross := cross_tendsto_ev hd hL hK0 hRp M.R_tendsto hA hA ha.le ha.le (by rw [ha_def]; linarith) hFc hFc hFb hFb hFe hFe hη hη hg hg
  -- the limit integral
  set I := ∫ u in closedBall (0 : Freq d) r, (2 * Real.log (‖u‖ / r) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 with hI_def
  have hI : 0 < I := by
    have := integral_PhiB_sq_pos H hℓ M.gamma_zero
    refine this.trans_eq (integral_congr_ae (Eventually.of_forall fun u => ?_))
    simp only [PhiB, neg_sq, hr_def]
  have hint : ∫ u in closedBall (0 : Freq d) 1, F u * F u = (r ^ d)⁻¹ * (μ 0 ^ 2 * I) := by
    have e1 : ∫ u in closedBall (0 : Freq d) 1, F u * F u =
        ∫ u in closedBall (0 : Freq d) 1, (fun w => G w * G w) (r • u) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun u hu => ?_
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      simp only [F, profS_of_le hu1]
    have e2 : ∫ u in closedBall (0 : Freq d) r, G u * G u = μ 0 ^ 2 * I := by
      rw [hI_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [G, PhiB]; ring
    rw [e1, Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
      (fun w => G w * G w) _ hr, smul_closedBall _ _ zero_le_one, smul_zero, finrank_euclideanSpace_fin,
      Real.norm_of_nonneg hr.le, mul_one, smul_eq_mul, e2]
  rw [hint] at hcross
  have hκ : 0 < (D.L / (2 * π)) ^ d := pow_pos (div_pos hL (by positivity)) _
  set Lim := (D.L / (2 * π)) ^ d * ((r ^ d)⁻¹ * (μ 0 ^ 2 * I)) / 2 with hLim
  have hLim0 : 0 < Lim := by positivity
  have hfin := hcross.div_const Lim
  rw [div_self hLim0.ne'] at hfin
  refine hfin.congr fun N => ?_
  have hh : 0 < D.h N := M.design.h_pos N
  have hS : ∑ m ∈ GaussianLean.freqSet d D.L D.K₀ (R N), g N m * g N m =
      gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    rw [gramDiag, show D.K N = _ from M.K_eq N]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g]; ring
  rw [hS, add_zero, sub_zero, Real.rpow_natCast]
  simp only [R, Lim]
  have hc0 : D.c ≠ 0 := (M.design.c_pos : 0 < D.c).ne'
  rw [inv_div, div_pow, div_pow, div_pow, mul_pow]
  field_simp
  ring

end Diag

end Microergodic.C5b
