import MLEJets.Bridge.NlRegularPerturb_55f
import MLEJets.Bridge.NlBetaField_55f
import MLEJets.Bridge.NlBetaFarFR2Loose_55f

/-!
# one design predicate for `prop:nlbeta`, both design classes, and its two consequences

Paper: `supp/part2.tex`, `prop:nlbeta` ("let `T_n` satisfy the hypothesis of `prop:nlorders` or `ass:nlregular` (in the
latter case with `2m+2+d > 2(β₊+1)`)"), `ass:nlregular` (l.204-213).

* **`AssNlRegular_55f β₀ β₊ D K xd`**: the paper's `ass:nlregular`, with the degree condition of `prop:nlbeta`: any
  locations in `D` counted with multiplicity (repeats allowed), `m ≥ max(d,1)`, `2m+2+d > 2β₀`, `2m+2+d > 2(β₊+1)`,
  `2d/(m+1+d) < 1 - d/(2β₀)`, `K₁ ⊂ D°` compact with nonempty interior, `r_n → 0`, `r_n ≤ n^{-1/d+o(1)}`, (i), (ii);
* **`LprDesign_55f β₀ β₊ K xd`**: the abstract predicate: weights (W1)-(W4) at `h_n ≤ n^{-1/d+o(1)}`, noise constant
  `≤ κ₀/n`, on the design, and on designs with distinct locations converging to it;
* `lprDesign_of_quasiUnif_55f`, `lprDesign_of_nlRegular_55f`: both classes satisfy it;
* `id1At_of_lprDesign_55f` ((ID1) at `K' = N_n`), **`NlBetaAss_52m.hFR2_seqH_55f`** ((FR2) along the sequence).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks MLEJets.Part1Lower
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

/-- **`ass:nlregular`** (supp/part2.tex l.204-213) for the sample size `n = K_n`, with the degree condition
`2m+2+d > 2(β₊+1)` that `prop:nlbeta` adds (l.567). `NlRegularAt` is (i)-(ii), locations counted with multiplicity. -/
def AssNlRegular_55f (β₀ βhi : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ n j, xd n j ∈ D) ∧
  ∃ m : ℕ, max d 1 ≤ m ∧ 2 * β₀ < 2 * (m : ℝ) + 2 + d ∧ 2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d ∧
    2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / (2 * β₀) ∧
  ∃ K₁ : Set (EuclideanSpace ℝ (Fin d)), IsCompact K₁ ∧ K₁ ⊆ interior D ∧ (interior K₁).Nonempty ∧
  ∃ rr : ℕ → ℝ, Tendsto rr atTop (𝓝 0) ∧
    (∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ᶠ n in atTop, NlRegularAt m (xd n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁

/-- **The abstract design predicate of `prop:nlbeta`**: for one degree `m`, one set `K₁` with nonempty interior and
constants `C_W, κ₀`, for all large `n` a sub-design carries weights (W1)-(W4) at bandwidth `h_n ≤ n^{-1/d+o(1)}` with
noise constant `κ₀/n`, and the design is a limit of designs with distinct (sub-)locations doing the same. -/
def LprDesign_55f (β₀ βhi : ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ m : ℕ, d ≤ m ∧ 2 * β₀ < 2 * (m : ℝ) + 2 + d ∧ 2 * βhi < 2 * (m : ℝ) + 2 + d ∧
    closeExp d m < 1 - d / (2 * β₀) ∧
  ∃ K₁ : Set (EuclideanSpace ℝ (Fin d)), (interior K₁).Nonempty ∧
  ∃ (CW κ₀ : ℝ) (h : ℕ → ℝ), 0 ≤ κ₀ ∧ (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
    (∀ δ > 0, ∀ᶠ n in atTop, h n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
    (∀ᶠ n in atTop, ∃ (k : ℕ) (e : Fin k → Fin (K n)) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ),
      Function.Injective e ∧ IsLPRWeights (fun i => xd n (e i)) u K₁ (h n) CW (κ₀ / ((K n : ℕ) : ℝ)) m) ∧
    ∀ᶠ n in atTop, xd n ∈ closure {x' | LprAt_55f m K₁ (h n) CW (κ₀ / ((K n : ℕ) : ℝ)) x'}

/-- A bandwidth `Ch·h_n` is still `≤ n^{-1/d+o(1)}`. -/
theorem rate_const_55f {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {h : ℕ → ℝ} {c a : ℝ} (hc : 0 ≤ c)
    (hr : ∀ δ > 0, ∀ᶠ n in atTop, h n ≤ ((K n : ℕ) : ℝ) ^ (a + δ)) :
    ∀ δ > 0, ∀ᶠ n in atTop, c * h n ≤ ((K n : ℕ) : ℝ) ^ (a + δ) := by
  intro δ hδ
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have h2 := (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hKR
  filter_upwards [hr (δ / 2) (by positivity), h2.eventually_ge_atTop c, hKR.eventually_ge_atTop 1] with n h1 h3 h4
  have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
  calc c * h n ≤ ((K n : ℕ) : ℝ) ^ (δ / 2) * ((K n : ℕ) : ℝ) ^ (a + δ / 2) :=
        (mul_le_mul_of_nonneg_left h1 hc).trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h0.le _))
    _ = _ := by rw [← Real.rpow_add h0]; congr 1; ring

/-- **`prop:nlorders` designs satisfy the abstract predicate** (Construction 2; repeats allowed). -/
theorem lprDesign_of_quasiUnif_55f (hd : 1 ≤ d) {β₀ : ℝ} (βhi : ℝ) (hβ : (d : ℝ) < 2 * β₀)
    {D : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ → ℕ} {xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
    (hK : Tendsto K atTop atTop) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd) :
    LprDesign_55f β₀ βhi K xd := by
  obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) hβ
  obtain ⟨m1, hm1⟩ := exists_nat_ge (max β₀ βhi)
  set m := m0 + m1
  have hm1' : max β₀ βhi ≤ (m : ℝ) := hm1.trans (by
    simp only [m]; push_cast; linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)])
  have ham : closeExp d m < 1 - d / (2 * β₀) := by
    refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (m0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right m0 _
    linarith
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hKmT : Tendsto Km atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hKR
  set h : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ))) with hh
  have hh0 : ∀ n, 0 < h n := fun n => mul_pos hCh' (Real.rpow_pos_of_pos (hKm0 n) _)
  have hhT : Tendsto h atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [h] using this
  -- the ball
  obtain ⟨c0, hc0⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  have hsub : ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall c0 (ε / 4),
      Metric.closedBall x (4 * markovConst d m * h n) ⊆ D₂ := by
    have h4 : Tendsto (fun n => 4 * markovConst d m * h n) atTop (𝓝 0) := by
      simpa using hhT.const_mul (4 * markovConst d m)
    filter_upwards [h4.eventually (ge_mem_nhds (by positivity : 0 < ε / 4))] with n hn x hx y hy
    refine interior_subset (hball ?_)
    rw [Metric.mem_closedBall] at hx hy
    rw [Metric.mem_ball]
    linarith [dist_triangle y x c0]
  have hW : ∀ᶠ n in atTop, ∃ (k : ℕ) (e : Fin k → Fin (K n)) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ),
      Function.Injective e ∧ Function.Injective (fun i => xd n (e i)) ∧
      IsLPRWeights (fun i => xd n (e i)) u (Metric.closedBall c0 (ε / 4)) (h n) (lprCW d m)
        (lprKappa d m * Ch' ^ d / ((K n : ℕ) : ℝ)) m := by
    filter_upwards [hfill, hsub, hK.eventually_ge_atTop 1] with n hn hs hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := by exact_mod_cast hn1
    have hKme : Km n = ((K n : ℕ) : ℝ) := max_eq_left hn1'
    have hfn : ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n := fun y hy => by
      obtain ⟨i, hi⟩ := hn y hy
      refine ⟨i, hi.trans ?_⟩
      simp only [h, hKme]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    obtain ⟨k, e, u, he, hsep, hW⟩ := exists_isLPRWeights_sub m (xd n) (hh0 n) (Metric.closedBall c0 (ε / 4)) D₂
      Metric.isClosed_closedBall.measurableSet hfn hs
    have hhd : lprKappa d m * h n ^ d = lprKappa d m * Ch' ^ d / ((K n : ℕ) : ℝ) := by
      simp only [h]
      rw [mul_pow, hKme, ← Real.rpow_natCast (((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul (by linarith),
        show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
      ring
    rw [hhd] at hW
    exact ⟨k, e, u, he, fun i j hij => by_contra fun hne => absurd (hsep i j hne)
      (by rw [show xd n (e i) = xd n (e j) from hij, dist_self]; exact not_le.2 (hh0 n)), hW⟩
  refine ⟨m, hmd0.trans (Nat.le_add_right _ _), by linarith [le_max_left β₀ βhi], by linarith [le_max_right β₀ βhi],
    ham, Metric.closedBall c0 (ε / 4), ?_, lprCW d m, lprKappa d m * Ch' ^ d, h,
    mul_nonneg (lprKappa_nonneg d m) (by positivity), hh0, hhT, ?_, ?_, ?_⟩
  · exact ⟨c0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by positivity))⟩
  · intro δ hδ
    have h1 := rate_const_55f (K := K) hK (h := fun n => ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) (a := -(1 / (d : ℝ)))
      hCh'.le (fun δ hδ => by
        filter_upwards [hKR.eventually_ge_atTop 1] with n hn
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)) δ hδ
    filter_upwards [h1, hKR.eventually_ge_atTop 1] with n hn hn1
    simp only [h, Km, max_eq_left hn1]
    exact hn
  · filter_upwards [hW] with n ⟨k, e, u, he, _, hw⟩
    exact ⟨k, e, u, he, hw⟩
  · filter_upwards [hW] with n hw
    exact subset_closure hw

/-- **`ass:nlregular` designs satisfy the abstract predicate** (Construction 4; repeats allowed). -/
theorem lprDesign_of_nlRegular_55f (hd : 1 ≤ d) {β₀ βhi : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ → ℕ} {xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
    (hK : Tendsto K atTop atTop) (hR : AssNlRegular_55f β₀ βhi D K xd) : LprDesign_55f β₀ βhi K xd := by
  obtain ⟨-, m, hmd, hβm, hβm', ham, K₁, hK₁c, -, hK₁i, rr, hrT, hrate, c₁, C₁, hc₁, hcC, hreg⟩ := hR
  have hC₁ : 0 < C₁ := hc₁.trans_le hcC
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  set h : ℕ → ℝ := fun n => if 0 < rr n then 2 * rr n else 1 / ((n : ℝ) + 1) with hh
  have hev : ∀ᶠ n in atTop, h n = 2 * rr n := by
    filter_upwards [hreg] with n hn
    simp only [h, ite_eq_left hn.2.1]
  refine ⟨m, (le_max_left _ _).trans hmd, hβm, by linarith, ham, K₁, hK₁i,
    nllprCW d m (pertC_55f d m c₁ C₁) (C₁ * 3 ^ d), nllprKappa d m (pertC_55f d m c₁ C₁), h, ?_, fun n => ?_, ?_, ?_,
    ?_, ?_⟩
  · unfold nllprKappa
    have := measureReal_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (s := Metric.ball 0 1)
    have := pertC_pos_55f (d := d) (m := m) hc₁ hC₁
    positivity
  · simp only [h]; split_ifs
    · linarith
    · positivity
  · have h2 : Tendsto (fun n => 2 * rr n) atTop (𝓝 0) := by simpa using hrT.const_mul 2
    exact h2.congr' (hev.mono fun n hn => hn.symm)
  · intro δ hδ
    filter_upwards [rate_const_55f (K := K) hK (c := 2) (by norm_num) hrate δ hδ, hev] with n h1 h2
    rw [h2]; exact h1
  · filter_upwards [hreg, hev] with n hn he
    obtain ⟨u, hu⟩ := isLPRWeights_two_55f hK₁c.isClosed.measurableSet hc₁ hC₁ hn
    exact ⟨K n, id, u, Function.injective_id, by rw [he]; exact hu⟩
  · filter_upwards [hreg, hev] with n hn he
    rw [he]
    exact mem_closure_lprAt_55f hd hK₁c.isClosed.measurableSet hc₁ hC₁ hn

namespace NlBetaFamily

/-- The scale `N_n` is admissible for bandwidths `h ≤ n^{-1/d+o(1)}`: `N_n ≤ h^{-(1-a)}`, and `(1+N_n)^{2β₀} ≤ Cn`. -/
theorem noiseFreq_scale_55f (hd : 1 ≤ d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {m : ℕ}
    (ham : closeExp d m < 1 - d / (2 * β₀)) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hrate : ∀ δ > 0, ∀ᶠ n in atTop, h n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) :
    (∀ᶠ n in atTop, noiseFreq β₀ (K n) ≤ h n ^ (-(1 - closeExp d m))) ∧
    Tendsto (fun n => noiseFreq β₀ (K n)) atTop atTop ∧
    ∀ᶠ n in atTop, κ₀ / ((K n : ℕ) : ℝ) * (1 + noiseFreq β₀ (K n)) ^ (2 * β₀) ≤ κ₀ * 2 ^ (2 * β₀) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β₀ := by linarith
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have ha1 : 0 < 1 - closeExp d m := by
    have : 0 < d / (2 * β₀) := by positivity
    linarith
  set δ : ℝ := ((1 - closeExp d m) / d - 1 / (2 * β₀)) / (1 - closeExp d m)
  have hδ : 0 < δ := by
    refine div_pos ?_ ha1
    have h3 : (d : ℝ) / (2 * β₀) < 1 - closeExp d m := by linarith
    have h4 : (d : ℝ) < (1 - closeExp d m) * (2 * β₀) := by rwa [div_lt_iff₀ (by positivity)] at h3
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hdR]
    linarith
  refine ⟨?_, (tendsto_rpow_atTop (by positivity)).comp hKR, ?_⟩
  · filter_upwards [hrate δ hδ, hKR.eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h2' := Real.rpow_le_rpow_of_nonpos (hh n) hn (neg_nonpos.2 ha1.le)
    rw [← Real.rpow_mul h0.le] at h2'
    have hexp : (-(1 / (d : ℝ)) + δ) * -(1 - closeExp d m) = 1 / (2 * β₀) := by
      simp only [δ]; field_simp; ring
    rw [hexp] at h2'
    exact h2'
  · filter_upwards [hKR.eventually_ge_atTop 1] with n hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have hN1 : 1 ≤ noiseFreq β₀ (K n) := Real.one_le_rpow hn1' (by positivity)
    have hNN : noiseFreq β₀ (K n) ^ (2 * β₀) = ((K n : ℕ) : ℝ) := by
      unfold noiseFreq
      rw [← Real.rpow_mul h0.le, show 1 / (2 * β₀) * (2 * β₀) = 1 by field_simp, Real.rpow_one]
    have h1 : (1 + noiseFreq β₀ (K n)) ^ (2 * β₀) ≤ 2 ^ (2 * β₀) * ((K n : ℕ) : ℝ) := by
      rw [← hNN, ← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    calc κ₀ / ((K n : ℕ) : ℝ) * (1 + noiseFreq β₀ (K n)) ^ (2 * β₀)
        ≤ κ₀ / ((K n : ℕ) : ℝ) * (2 ^ (2 * β₀) * ((K n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hκ₀ h0.le)
      _ = κ₀ * 2 ^ (2 * β₀) := by field_simp

/-- **(ID1) at `K' = N_n` on every design of the abstract predicate.** -/
theorem id1At_of_lprDesign_55f {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hii : SlowVar P.f0)
    (hK : Tendsto K atTop atTop) {βhi : ℝ} (hD : LprDesign_55f P.β0 βhi K xd) :
    P.Id1At_55f L K xd σ0sq hσ (fun n => noiseFreq P.β0 (K n)) := by
  obtain ⟨m, hmd, hβm, -, ham, K₁, hK₁i, CW, κ₀, h, hκ₀, hh, hhT, hrate, -, hcl⟩ := hD
  obtain ⟨h1, h2, h3⟩ := noiseFreq_scale_55f hd P.dim_lt ham hK hh hrate hκ₀
  exact P.id1At_of_closure_55f L K xd σ0sq hσ hd hii hK₁i m hmd hβm h hh hhT _
    (fun n => div_nonneg hκ₀ (Nat.cast_nonneg _)) hcl _ h1 h2 h3

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

set_option maxHeartbeats 8000000 in
/-- **(FR2) for the general family along the sequence, centres in `Θ × H`** for local-polynomial weights at any
bandwidth `h ≤ n^{-1/d+o(1)}` with noise constant `κ₀/n` (`hFR2_seqH_54b` for both design classes), on any centre sets `PSₙ ⊆ ℝ^{q+1+r}` with `ϑ(p) ∈ Θ'`, `η(p) ∈ H'` and `0 ≤ p_e ≤ R_σ`. -/
theorem NlBetaAss_52m.hFR2_seqH_55f (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) {m : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} {CW κ₀ : ℝ} {hseq : ℕ → ℝ} (hκ₀ : 0 ≤ κ₀)
    (hrate : ∀ δ > 0, ∀ᶠ n in atTop, hseq n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ))
    (hdes : ∀ᶠ n in atTop, ∃ (k : ℕ) (e : Fin k → Fin (K n)) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ),
      Function.Injective e ∧ IsLPRWeights (fun i => xd n (e i)) u K₁ (hseq n) CW (κ₀ / ((K n : ℕ) : ℝ)) m)
    {PS : ℕ → Set (Fin (q + 1 + r) → ℝ)} {Rσ : ℝ} (hRσ0 : 0 ≤ Rσ)
    (hPS : ∀ n, ∀ p ∈ PS n, Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) ∧
      jH_54b p (Fin.last q) ≤ Rσ)
    {κ₁ : ℝ} (hκ₁ : 1 < 2 * P.β0 * κ₁)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ) {Lχ : ℝ}
    (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (hχK : ∀ x, x ∉ K₁ → χ x = 0) (hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d)
    (hm : (d : ℝ) / (2 * P.β0) < (m + 1) * (1 / d - 1 / (2 * P.β0)))
    (Hs : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike Hs v) :
    ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        P.GenFR2H_54b L K xd Δ hΔ σ0sq hσ n (PS n)
          (C4H_54b q r C * rhoG_53h d L K ((κ₁ + 2) * d + 4) n) (rhoG_53h d L K ((κ₁ + 2) * d + 4) n)
          (2 * Real.pi * (⌈L n⌉₊ : ℕ) / Lχ) (affKf L κ₁ n) Hs wr cN ε ε' := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hdβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  set κ₂ : ℝ := 2 * P.β0 * κ₁ with hκ₂def
  have hκ : 0 < κ₂ := by linarith
  have hκ₁0 : 0 < κ₁ := by
    by_contra hc; push Not at hc
    have : 2 * P.β0 * κ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hc := h.c_pos
  have hC := h.C_nonneg_52m
  have hβlo := h.βlo_gt
  obtain ⟨δ, hδ, hs, hmδ⟩ := exists_delta_55f (m := m) hd hβ0 hm
  obtain ⟨Cn, n₀, hCn, HF⟩ := h.fr2_oneH_55f hd hχ hne a0 hLχ h1 hsupp CW m hβm (κ₂ := κ₂) (κ₁ := κ₁)
    (δ := δ) hκ hs rfl hmδ
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  set Cν : ℝ := 2 * Lχ ^ d * κ₀ * 1 ^ d * 2 ^ (2 * P.β0) / (c * tN2 χ) with hCνdef
  have hCν : 0 ≤ Cν := by positivity
  set C4 : ℝ := C4H_54b q r C
  have hC40 : 0 ≤ C4 := C4H_nonneg_54b hC
  set C2 : ℝ := 2 + 3 * Cn + (σ0sq + Rσ + 1) * Cν with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨C2 ^ 2, 2 * κ₂ - 2, by positivity, by linarith, ?_⟩
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hKt : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  set κ₃ : ℝ := (κ₁ + 2) * d + 4 with hκ₃
  set b : ℝ := 2 * P.β0 - d with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set g2 : ℝ := min 1 (βlo - d / 2) with hg2
  have hg20 : 0 < g2 := lt_min one_pos (by linarith)
  -- eventualities in `x = Lₙ`
  have E1 : ∀ᶠ n in atTop, 1 ≤ L n := hLt.eventually (eventually_ge_atTop 1)
  have E2 : ∀ᶠ n in atTop, 1 ≤ affKf L κ₁ n := by
    filter_upwards [hLt.eventually (ev_rpow_exp_le (0 + κ₁) 1 (1 / 1) one_pos (by norm_num)), E1] with n hn hn1
    have := le_exp_rpow_of (x := L n) (κ := κ₁) (j := 0) (M := 1) (by linarith) one_pos hn
    rw [Real.rpow_zero, mul_one] at this
    exact this
  have E3 : ∀ᶠ n in atTop, max n₀ 1 ≤ (K n : ℝ) := hKt.eventually (eventually_ge_atTop _)
  have E5 : ∀ᶠ n in atTop, C2 * L n ^ (-κ₂) < 1 / 20 := by
    have h0 : Tendsto (fun n => L n ^ (-κ₂)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hκ).comp hLt
    have h0' := h0.const_mul C2
    rw [mul_zero] at h0'
    exact (tendsto_order.1 h0').2 _ (by norm_num)
  have F2 := hLt.eventually (ev_rpow_exp_le (κ₂ - κ₃) b (1 / (C4 + 1)) hb0 (by positivity))
  have F3 := hLt.eventually (ev_rpow_exp_le (-κ₃) b (min 1 (g2 / (C4 + 1))) hb0
    (lt_min one_pos (by positivity)))
  have F4 := hLt.eventually (ev_rpow_exp_le (1 - κ₃) b (1 / (2 * (C4 + 1))) hb0 (by positivity))
  have F5 : ∀ᶠ n in atTop, Cn * L n ^ (-κ₂) ≤ 1 := by
    have := ((tendsto_rpow_neg_atTop hκ).comp hLt).const_mul Cn
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 1 one_pos |>.mono fun _ h => h.le
  filter_upwards [E1, E2, E3, hrate δ hδ, E5, hdes, affK_hN hβ0 L K hL hK, F2, F3, F4, F5] with n hL1 hKf1 hKn hhr hsmall ⟨k, e, u, he, hW⟩ hKN hF2 hF3 hF4 hF5
  set x := L n with hxdef
  have hKn1 : (1 : ℝ) ≤ K n := (le_max_right _ _).trans hKn
  have hK0 : 0 < (K n : ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ x := hx0.le
  have hLn : nlLsc P.β0 (K n) = x := by rw [hxdef, hL n, Lsc_eq]; rfl
  have hKfeq : affKf L κ₁ n = nlK P.β0 κ₁ (K n) := affKf_eq_nlK L K hL κ₁ n hK0 hL0
  set R : ℕ := ⌈L n⌉₊ with hRdef
  have hR : 0 < R := Nat.ceil_pos.mpr (by linarith)
  have hRL : nlLsc P.β0 (K n) ≤ R := by rw [hLn]; exact Nat.le_ceil _
  -- the cell width and the bracket exponent
  set ρ : ℝ := rhoG_53h d L K κ₃ n with hρdef
  have hρr : ρ = x ^ (-κ₃) * Real.exp (-b * x) := by
    rw [hρdef, rhoG_53h, hKN]; rw [exp_div_exp_rpow d (2 * P.β0) κ₃ x]
  have hρ0 : 0 ≤ ρ := by rw [hρr]; positivity
  set t : ℝ := C4 * ρ with htdef
  have hC41 : 0 < C4 + 1 := by linarith
  have ht0 : 0 ≤ t := mul_nonneg hC40 hρ0
  have htC : ∀ y : ℝ, 0 ≤ y → ρ ≤ y / (C4 + 1) → t ≤ y := fun y hy hρy => by
    rw [le_div_iff₀ hC41] at hρy
    have : C4 * ρ ≤ (C4 + 1) * ρ := by nlinarith
    simp only [htdef]; nlinarith
  have hρ1 : ρ ≤ 1 := by rw [hρr]; exact hF3.trans (min_le_left _ _)
  have ht1 : t ≤ g2 := htC g2 hg20.le (by rw [hρr]; exact hF3.trans (min_le_right _ _))
  have htx : t ≤ x ^ (-κ₂) := by
    refine htC _ (by positivity) ?_
    rw [hρr]
    have hsplit : x ^ (-κ₃) = x ^ (-κ₂) * x ^ (κ₂ - κ₃) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [hsplit, mul_assoc]
    calc x ^ (-κ₂) * (x ^ (κ₂ - κ₃) * Real.exp (-b * x)) ≤ x ^ (-κ₂) * (1 / (C4 + 1)) :=
          mul_le_mul_of_nonneg_left hF2 (by positivity)
      _ = x ^ (-κ₂) / (C4 + 1) := by ring
  have hxt : (x + 1) * t ≤ 1 := by
    have h2 : x * ρ ≤ 1 / (2 * (C4 + 1)) := by
      rw [hρr]
      have hsplit : x ^ (1 - κ₃) = x * x ^ (-κ₃) := by
        rw [show 1 - κ₃ = 1 + -κ₃ by ring, Real.rpow_add hx0, Real.rpow_one]
      rw [← mul_assoc, ← hsplit]; exact hF4
    have h3 : ρ ≤ 1 / (2 * (C4 + 1)) := by nlinarith
    have : (x + 1) * ρ ≤ 1 / (C4 + 1) := by
      have e : 1 / (2 * (C4 + 1)) + 1 / (2 * (C4 + 1)) = 1 / (C4 + 1) := by field_simp; ring
      nlinarith
    rw [le_div_iff₀ hC41] at this
    simp only [htdef]; nlinarith
  have hnlK : 0 ≤ nlK P.β0 κ₁ (K n) := by rw [← hKfeq]; linarith
  have hDn : (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp 1 := by
    have hKf : affKf L κ₁ n ≤ Real.exp x := by
      unfold affKf
      rw [← hxdef]
      have : x ^ (-κ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have := Real.exp_pos x
      nlinarith
    have hbase : 1 + nlK P.β0 κ₁ (K n) ≤ Real.exp (x + 1) := by
      rw [← hKfeq, Real.exp_add]
      have : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      nlinarith
    calc (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp (x + 1) ^ t := Real.rpow_le_rpow (by linarith) hbase ht0
      _ = Real.exp ((x + 1) * t) := by rw [← Real.exp_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 hxt
  -- the noise rows
  set ν : ℝ := 2 * (Lχ ^ d * 1 ^ 2 * (κ₀ / ((K n : ℕ) : ℝ)) /
      (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ with hνdef
  have hν : ν ≤ Cν * x ^ (-κ₂) := by
    have := affNu_le hd L K hL hβ0 κ₁ n hK0 hL0 hKf1 hLχ one_pos hc htN hκ₀
    have e1 : κ₀ * (1 * (K n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d = κ₀ / (K n : ℝ) := by
      have hd2 : (d : ℝ) ≠ 0 := by linarith
      rw [one_mul, ← Real.rpow_natCast ((K n : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul hK0.le,
        show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
      rfl
    rw [hKfeq, e1] at this
    exact this
  have hν0 : 0 ≤ ν := by
    have : 0 < 1 + nlK P.β0 κ₁ (K n) := by linarith
    simp only [hνdef]
    positivity
  set Lk : ℝ := x ^ (-κ₂) with hLkdef
  have hLk0 : 0 ≤ Lk := Real.rpow_nonneg hL0 _
  set ε : ℝ := (2 + 3 * Cn) * Lk + σ0sq * ν with hεdef
  set ε' : ℝ := (Rσ + 1) * ν with hε'def
  have hP : ∀ p ∈ PS n, Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) + ρ ∧
      jH_54b p (Fin.last q) + ρ ≤ Rσ + 1 := fun p hp =>
    ⟨(hPS n p hp).1, (hPS n p hp).2.1, by linarith [(hPS n p hp).2.2.1], by linarith [(hPS n p hp).2.2.2]⟩
  have hεt : Real.exp t * (1 + Cn * nlLsc P.β0 (K n) ^ (-κ₂)) - 1 ≤ ε := by
    rw [hLn]
    have hε1 : Cn * Lk ≤ 1 := hF5
    have hexp : Real.exp t ≤ 1 + 2 * t := by
      have h := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t) (by
        rw [abs_of_nonneg ht0]; exact ht1.trans (min_le_left _ _)))
      have : t ^ 2 ≤ t := by nlinarith [ht1.trans (min_le_left _ _)]
      linarith [h.2]
    have ht1' : t ≤ 1 := ht1.trans (min_le_left _ _)
    have hCnLk : 0 ≤ Cn * Lk := mul_nonneg hCn hLk0
    calc Real.exp t * (1 + Cn * Lk) - 1 ≤ (1 + 2 * t) * (1 + Cn * Lk) - 1 := by gcongr
      _ = 2 * t + Cn * Lk + 2 * t * (Cn * Lk) := by ring
      _ ≤ 2 * Lk + Cn * Lk + 2 * (Cn * Lk) := by nlinarith
      _ ≤ ε := by simp only [hεdef]; nlinarith [mul_nonneg hσ.le hν0]
  have hfin := HF L K xd Δ hΔ σ0sq hσ n (PS n) ρ t e he u K₁ (hseq n) (κ₀ / ((K n : ℕ) : ℝ)) hW hχK
    ((le_max_left _ _).trans hKn) hhr R hR hRL hnlK Hs v hH (ε := ε) (ε' := ε')
    (Rn := Rσ + 1) hP ht0 ht1 hDn (by rw [hLn]; exact hF5) hεt
    (by rw [hLn]; simp only [hεdef, hε'def]
        have : 0 ≤ (Rσ + 1) * ν := by positivity
        nlinarith [mul_nonneg hCn hLk0])
    le_rfl
  have hsum : ε + ε' ≤ C2 * Lk := by
    have : (σ0sq + Rσ + 1) * ν ≤ (σ0sq + Rσ + 1) * (Cν * Lk) := mul_le_mul_of_nonneg_left hν (by positivity)
    simp only [hεdef, hε'def, hC2def]
    nlinarith
  have hε0 : 0 ≤ ε := by simp only [hεdef]; positivity
  have hε'0 : 0 ≤ ε' := by simp only [hε'def]; positivity
  refine ⟨extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k), tN2 χ / 2, ε, ε', by positivity, hε0,
    hε'0, by linarith, ?_, ?_⟩
  · calc (ε + ε') ^ 2 ≤ (C2 * Lk) ^ 2 := pow_le_pow_left₀ (by linarith) hsum 2
      _ = C2 ^ 2 * L n ^ (-2 - (2 * κ₂ - 2)) := by
        rw [mul_pow, hLkdef, ← Real.rpow_natCast (x ^ (-κ₂)) 2, ← Real.rpow_mul hL0]
        congr 2
        push_cast
        ring
  · rw [hKfeq]
    exact hfin

end NlBetaFamily

end MLEJets.NlBeta
