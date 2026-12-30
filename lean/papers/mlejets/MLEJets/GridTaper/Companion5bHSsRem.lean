import MLEJets.GridTaper.Companion5bSharpDeltaMu
/-!
# Companion Theorem 5(b), HSs, step (c): the R- and L-terms are `o_P(1)`

(supplement `app:unknownbeta`, Proposition `onestep`, step (c).)

The second sum of `scT0_sub_sE_eq`, `D^{-1/2}∑_k(R_k - L_k)Q(c₀)g_k`, is `o_P(1)`:

* `rate_log_tendsto`: `r_N²(1+N)^{d/2}(1+log(1+N))² → 0` (`N = cπ/h`, `r_N = h^{d/4}log^{-3/2}(1/h)`);
* `taylor2_abs_le`: the one-dimensional second-order Taylor bound from a bound on the second derivative;
* `IsLittleOP.sqrt'`: `X ≥ 0`, `X = o_P(1)` gives `√X = o_P(1)`;
* `remK_le`: `|R_k| ≤ C δβ²(1+log(1+N))²` on `|δβ| ≤ |r_N|` (`gridB_iter_upper_log` with `r = 2`, `Bh0_lower_log`,
  `rpow_pilot_le_two`);
* `pilK_sq_sum_le`: `∑_k L_k² ≤ C δβ²(1+log(1+N))²∑_i D_ii(μ̃_i-μ_i)²` (`ratio_log`, `env_sq_sum_le`);
* `rem_vec_le`: Cauchy–Schwarz against the Gram half, `|(D^{-1/2}∑_k u_kQg_k)_l| ≤ (∑_k u_k²)^{1/2}(Ĥ^{c₀}_{ll})^{1/2}`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-! ### General lemmas -/

/-- **One-dimensional second-order Taylor bound**: if `f' = g`, `g' = k` on `[[a, b]]` and `|k| ≤ M` there, then
`|f(b) - f(a) - (b - a)g(a)| ≤ M(b - a)²`. -/
lemma taylor2_abs_le {f g k : ℝ → ℝ} {a b M : ℝ} (hf : ∀ x ∈ uIcc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (k x) x) (hM : ∀ x ∈ uIcc a b, |k x| ≤ M) :
    |f b - f a - (b - a) * g a| ≤ M * (b - a) ^ 2 := by
  have hconv : Convex ℝ (uIcc a b) := convex_uIcc a b
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hb : b ∈ uIcc a b := right_mem_uIcc
  have hg1 : ∀ x ∈ uIcc a b, |g x - g a| ≤ M * |b - a| := by
    intro x hx
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := k)
      (fun y hy => (hg y hy).hasDerivWithinAt) (fun y hy => by rw [Real.norm_eq_abs]; exact hM y hy) ha hx
    simp only [Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hM a ha)))
    exact abs_sub_left_of_mem_uIcc hx
  have hφ : ∀ x ∈ uIcc a b, HasDerivAt (fun y => f y - y * g a) (g x - g a) x := fun x hx => by
    have := (hf x hx).fun_sub ((hasDerivAt_id' x).mul_const (g a))
    simpa using this
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => f y - y * g a)
    (f' := fun x => g x - g a) (fun y hy => (hφ y hy).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hg1 y hy) ha hb
  simp only [Real.norm_eq_abs] at this
  have e : f b - b * g a - (f a - a * g a) = f b - f a - (b - a) * g a := by ring
  rw [e] at this
  calc _ ≤ M * |b - a| * |b - a| := this
    _ = M * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **`√` of a nonnegative `o_P(1)`** is `o_P(1)`. -/
theorem IsLittleOP.sqrt' {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {X : ∀ N, Ω N → ℝ} (h : IsLittleOP P atTop X 1) :
    IsLittleOP P atTop (fun N ω => Real.sqrt (X N ω)) 1 := by
  intro ε hε
  refine tendsto_zero_of_eventually_le (h (ε ^ 2) (by positivity)) (Eventually.of_forall fun N =>
    measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hω ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hω
  have h1 : ε ^ 2 < Real.sqrt (X N ω) ^ 2 := by gcongr
  rw [Real.sq_sqrt' ] at h1
  exact h1.trans_le ((max_le (le_abs_self _) (abs_nonneg _)))

/-- **Cauchy–Schwarz against the Gram half**: `|(D^{-1/2}∑_k u_k v_k)_l| ≤ (∑_k u_k²)^{1/2}(D^{-1/2}(∑_k v_kv_kᵀ)D^{-1/2})_{ll}^{1/2}`. -/
lemma rem_vec_le {ι : Type*} {p : ℕ} (K : Finset ι) (a v : ι → Fin p → ℝ) (u : ι → ℝ) (l : Fin p) :
    |(invSqrtD K a *ᵥ ∑ k ∈ K, u k • v k) l| ≤
      Real.sqrt (∑ k ∈ K, u k ^ 2) * Real.sqrt ((invSqrtD K a * gramOn K v * invSqrtD K a) l l) := by
  set s := (Real.sqrt (gramDiag K a l))⁻¹
  have e1 : (invSqrtD K a *ᵥ ∑ k ∈ K, u k • v k) l = ∑ k ∈ K, u k * (s * v k l) := by
    simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, s]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : (invSqrtD K a * gramOn K v * invSqrtD K a) l l = ∑ k ∈ K, (s * v k l) ^ 2 := by
    rw [invSqrtD_conj_apply, gramOn_apply', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [s]; ring
  rw [e1, e2]
  exact abs_sum_mul_le_sqrt _ _ _

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **The log-precise pilot rate**: `r_N²(1+N)^{d/2}(1+log(1+N))² → 0`, `N = cπ/h`. -/
theorem rate_log_tendsto (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    Tendsto (fun N => pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) *
      (1 + Real.log (1 + Nh D N)) ^ 2) atTop (𝓝 0) := by
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hc0 : 0 < D.c := Mo.design.c_pos
  have hc : 0 < D.c * π := mul_pos hc0 Real.pi_pos
  have h0 : Tendsto D.h atTop (𝓝 0) := Mo.design.h_tendsto
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have hh' : Tendsto D.h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hh⟩
    exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')).congr fun N => by simp [one_div]
  set a := 1 + Real.log (1 + D.c * π)
  have ha : 1 ≤ a := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + D.c * π); simp only [a]; linarith
  set K := (1 + D.c * π) ^ ((d : ℝ) / 2) * (a + 1) ^ 2
  have hlim : Tendsto (fun N => K * (Real.log (1 / D.h N))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun N => by
    have := hh N; unfold Nh; positivity) ?_ hlim
  filter_upwards [hlog.eventually_ge_atTop 1, h0.eventually (Iic_mem_nhds one_pos)] with N hu hh1
  have hhN := hh N
  set u := Real.log (1 / D.h N)
  have hu0 : 0 < u := by linarith
  have hr2 : pilotRateH D N ^ 2 = D.h N ^ ((d : ℝ) / 2) / u ^ 3 := by
    unfold pilotRateH
    rw [mul_pow, ← Real.rpow_mul_natCast hhN.le, ← Real.rpow_mul_natCast hu0.le]
    have e1 : (d : ℝ) / 4 * ((2 : ℕ) : ℝ) = (d : ℝ) / 2 := by push_cast; ring
    have e2 : -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, Real.rpow_neg hu0.le, Real.rpow_natCast, div_eq_mul_inv]
    ring_nf
  have hN1 : D.h N ^ ((d : ℝ) / 2) * (1 + Nh D N) ^ ((d : ℝ) / 2) ≤ (1 + D.c * π) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow hhN.le (by unfold Nh; positivity)]
    refine Real.rpow_le_rpow (by unfold Nh; positivity) ?_ (by positivity)
    unfold Nh
    have : D.h N * (1 + D.c * π / D.h N) = D.h N + D.c * π := by field_simp
    rw [this]; linarith
  have hL : 1 + Real.log (1 + Nh D N) ≤ a + u := by
    have e : 1 + Nh D N = (D.h N + D.c * π) * (1 / D.h N) := by unfold Nh; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have : Real.log (D.h N + D.c * π) ≤ Real.log (1 + D.c * π) :=
      Real.log_le_log (by positivity) (by linarith)
    simp only [a, u] at this ⊢; linarith
  have hL0 : 0 ≤ 1 + Real.log (1 + Nh D N) := by
    have := Real.log_nonneg (by unfold Nh; have : 0 ≤ D.c * π / D.h N := by positivity
                                linarith : (1 : ℝ) ≤ 1 + Nh D N)
    linarith
  have hau : a + u ≤ (a + 1) * u := by nlinarith
  calc pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)) ^ 2
      = (D.h N ^ ((d : ℝ) / 2) * (1 + Nh D N) ^ ((d : ℝ) / 2)) * (1 + Real.log (1 + Nh D N)) ^ 2 / u ^ 3 := by
        rw [hr2]; ring
    _ ≤ (1 + D.c * π) ^ ((d : ℝ) / 2) * ((a + 1) * u) ^ 2 / u ^ 3 := by
        gcongr
        · exact hL.trans hau
    _ = K * u⁻¹ := by simp only [K]; field_simp

lemma Nh_pos (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (N : ℕ) : 0 < Nh D N :=
  div_pos (mul_pos Mo.design.c_pos Real.pi_pos) (Mo.design.h_pos N)

/-- The radius used for the uniform bounds near `β`: `ρ = min(β-lo, hi-β, (2β-d)/2)/8`. -/
def rad (lo hi β : ℝ) (d : ℕ) : ℝ := min (min (β - lo) (hi - β)) ((2 * β - d) / 2) / 8

lemma rad_facts (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    0 < rad lo hi β d ∧ lo < β - rad lo hi β d ∧ β + rad lo hi β d < hi ∧
      (d : ℝ) < 2 * (β - rad lo hi β d) - 2 * rad lo hi β d ∧ (d : ℝ) < 2 * (β - rad lo hi β d) := by
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  set m := min (min (β - lo) (hi - β)) ((2 * β - d) / 2)
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)) (by linarith)
  have hm1 : m ≤ β - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ hi - β := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (2 * β - d) / 2 := min_le_right _ _
  have e : rad lo hi β d = m / 8 := rfl
  rw [e]
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

/-- Eventually the pilot window `|b-β| ≤ |r_N|` lies in `[β-ρ, β+ρ]`, `ρ = rad`. -/
lemma pilot_small (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N in atTop, |pilotRateH D N| ≤ ρ := by
  have := (pilotRateH_tendsto Mo).abs
  rw [abs_zero] at this
  exact (this.eventually (gt_mem_nhds hρ)).mono fun _ h => h.le

/-- **The Taylor remainder** `R_k`: eventually, `|R_k(b)| ≤ C(b-β)²(1+log(1+N))²` for `|b-β| ≤ |r_N|`, `k ∈ 𝒦_N`. -/
theorem remK_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b : ℝ, |b - β| ≤ |pilotRateH D N| → ∀ k ∈ D.K N,
      |remK D bβ μ β N b k| ≤ C * (b - β) ^ 2 * (1 + Real.log (1 + Nh D N)) ^ 2 := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  obtain ⟨hρ, hlo', hhi', hd, hdρ⟩ := rad_facts Mo A
  set ρ := rad lo hi β d
  choose C2 hC2 h2 using fun i => gridB_iter_upper_log Mo A hρ.le hρ hlo' hhi' hd i
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_log Mo A hρ.le hlo' hhi' hdρ
  set C := 4 / c * ∑ i, |μ i| * C2 i
  have hC : 0 ≤ C := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (abs_nonneg (μ i)) (hC2 i)
    positivity
  refine ⟨C, hC, ?_⟩
  have hhc : 0 < min 1 ((2 - D.c) * π) := by
    have hc1 : D.c < 1 := Mo.design.c_lt_one
    exact lt_min one_pos (mul_pos (by linarith) Real.pi_pos)
  filter_upwards [pilot_small Mo hρ, rpow_pilot_le_two Mo,
    Mo.design.h_tendsto.eventually (Iic_mem_nhds hh₀),
    Mo.design.h_tendsto.eventually (Iic_mem_nhds hhc)] with N hsm h2N hN0 hN1 b hb k hk
  set δ := |b - β|
  set X := 1 + ‖freqPt D.L k‖
  have hX1 : 1 ≤ X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  have hX0 : 0 < X := by linarith
  set Lk := 1 + Real.log X
  have hLk0 : 0 ≤ Lk := by have := Real.log_nonneg hX1; simp only [Lk]; linarith
  have hLN : Lk ≤ 1 + Real.log (1 + Nh D N) := by
    have hk' : ‖freqPt D.L k‖ ≤ D.c * π / D.h N := Mo.norm_freq_le hk
    have := Real.log_le_log hX0 (show X ≤ 1 + Nh D N by simp only [X, Nh]; linarith)
    simp only [Lk]; linarith
  have hδρ : δ ≤ ρ := hb.trans hsm
  have hmemI : ∀ x ∈ uIcc b β, |x - β| ≤ δ ∧ x ∈ Icc (β - ρ) (β + ρ) := by
    intro x hx
    have h1 : |β - x| ≤ |β - b| := abs_sub_right_of_mem_uIcc hx
    rw [abs_sub_comm β x, abs_sub_comm β b] at h1
    refine ⟨h1, ?_, ?_⟩ <;> linarith [abs_le.1 (h1.trans hδρ)]
  have hXβ : X ^ (-(2 * β)) > 0 := Real.rpow_pos_of_pos hX0 _
  -- the second-derivative bound
  have hM : ∀ i, ∀ x ∈ uIcc b β, |gridB (fun ω => iteratedDeriv 2 (fun b => bβ b i ω) x) D.χ (D.h N) (D.t N)
      (freqPt D.L k)| ≤ 2 * C2 i * X ^ (-(2 * β)) * Lk ^ 2 := by
    intro i x hx
    obtain ⟨hxδ, hxI⟩ := hmemI x hx
    refine (h2 i N hN1 x hxI 2 le_rfl k hk).trans ?_
    have e1 : X ^ (-(2 * β + γ i)) ≤ X ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hγ i])
    have e2 : X ^ (2 * |x - β|) ≤ 2 := h2N _ (abs_nonneg _) (hxδ.trans hb) k hk
    have e3 : 0 ≤ X ^ (2 * |x - β|) := Real.rpow_nonneg hX0.le _
    calc C2 i * (1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ i)) *
          ((1 + ‖freqPt D.L k‖) ^ (2 * |x - β|) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ 2)
        = C2 i * X ^ (-(2 * β + γ i)) * (X ^ (2 * |x - β|) * Lk ^ 2) := rfl
      _ ≤ C2 i * X ^ (-(2 * β)) * (2 * Lk ^ 2) := by
          have := hC2 i
          gcongr
      _ = _ := by ring
  -- Taylor for each `i`
  have hT : ∀ i, |Bh D bβ N β i k - Bh D bβ N b i k - (β - b) * dBh D bβ N b i k| ≤
      2 * C2 i * X ^ (-(2 * β)) * Lk ^ 2 * (b - β) ^ 2 := by
    intro i
    have := taylor2_abs_le (f := fun x => Bh D bβ N x i k) (g := fun x => dBh D bβ N x i k)
      (k := fun x => gridB (fun ω => iteratedDeriv 2 (fun b => bβ b i ω) x) D.χ (D.h N) (D.t N)
        (freqPt D.L k)) (a := b) (b := β)
      (fun x hx => by
        obtain ⟨-, hxI⟩ := hmemI x hx
        exact A.hasDerivAt_Bh hγ ⟨by linarith [hxI.1], by linarith [hxI.2]⟩ (by linarith [hxI.1]) i D N k)
      (fun x hx => by
        obtain ⟨-, hxI⟩ := hmemI x hx
        exact A.hasDerivAt_dBh hγ ⟨by linarith [hxI.1], by linarith [hxI.2]⟩ (by linarith [hxI.1]) i D N k)
      (hM i)
    rw [show (β - b) ^ 2 = (b - β) ^ 2 by ring] at this
    exact this
  -- the lower bound on `B_0(b)`
  have hbI : b ∈ Icc (β - ρ) (β + ρ) := (hmemI b left_mem_uIcc).2
  have hB0 : c * X ^ (-(2 * β)) / 2 ≤ Bh D bβ N b 0 k := by
    refine le_trans ?_ (hlow N hN0 b hbI k)
    have e2 : X ^ (2 * δ) ≤ 2 := h2N _ (abs_nonneg _) hb k hk
    have e3 : 1 / 2 ≤ X ^ (-(2 * δ)) := by
      rw [Real.rpow_neg hX0.le]
      have : 0 < X ^ (2 * δ) := Real.rpow_pos_of_pos hX0 _
      rw [one_div]; exact inv_anti₀ this e2
    have : 0 < c * X ^ (-(2 * β)) := by positivity
    show c * X ^ (-(2 * β)) / 2 ≤ c * X ^ (-(2 * β)) * X ^ (-(2 * δ))
    nlinarith
  have hB0p : 0 < c * X ^ (-(2 * β)) / 2 := by positivity
  have hB0p' : 0 < Bh D bβ N b 0 k := hB0p.trans_le hB0
  unfold remK
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i, |μ i * (Bh D bβ N β i k - Bh D bβ N b i k - (β - b) * dBh D bβ N b i k) /
      Bh D bβ N b 0 k| ≤ 4 / c * (|μ i| * C2 i) * (b - β) ^ 2 * Lk ^ 2 := by
    intro i
    rw [abs_div, abs_mul, abs_of_pos hB0p']
    have hnum : |μ i| * |Bh D bβ N β i k - Bh D bβ N b i k - (β - b) * dBh D bβ N b i k| ≤
        |μ i| * (2 * C2 i * X ^ (-(2 * β)) * Lk ^ 2 * (b - β) ^ 2) :=
      mul_le_mul_of_nonneg_left (hT i) (abs_nonneg _)
    calc |μ i| * |Bh D bβ N β i k - Bh D bβ N b i k - (β - b) * dBh D bβ N b i k| / Bh D bβ N b 0 k
        ≤ |μ i| * (2 * C2 i * X ^ (-(2 * β)) * Lk ^ 2 * (b - β) ^ 2) / (c * X ^ (-(2 * β)) / 2) := by
          have := hC2 i
          exact div_le_div₀ (by positivity) hnum hB0p hB0
      _ = 4 / c * (|μ i| * C2 i) * (b - β) ^ 2 * Lk ^ 2 := by
          field_simp; ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have hL2 : Lk ^ 2 ≤ (1 + Real.log (1 + Nh D N)) ^ 2 := pow_le_pow_left₀ hLk0 hLN 2
  have : 0 ≤ C * (b - β) ^ 2 := by positivity
  calc (4 / c * ∑ i, |μ i| * C2 i) * (b - β) ^ 2 * Lk ^ 2 = C * (b - β) ^ 2 * Lk ^ 2 := rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2 this

/-- **The pilot-`μ` term** `L_k`: eventually, for `|b-β| ≤ |r_N|` and every data vector,
`∑_k L_k(b)² ≤ C(b-β)²(1+log(1+N))²∑_i D_ii(μ̃_i(b)-μ_i)²`. -/
theorem pilK_sq_sum_le (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b : ℝ, |b - β| ≤ |pilotRateH D N| → ∀ y : Fin (D.n N) → ℝ,
      ∑ k ∈ D.K N, pilK D bβ μ β N b y k ^ 2 ≤ C * (b - β) ^ 2 * (1 + Real.log (1 + Nh D N)) ^ 2 *
        ∑ i, gramDiag (D.K N) (aE D bβ N μ β) i.castSucc * (muTilde D bβ N b y i - μ i) ^ 2 := by
  obtain ⟨hρ, hlo', hhi', hd, hdρ⟩ := rad_facts Mo A
  set ρ := rad lo hi β d
  choose C1 hC1 h1 hh1 hr1 using fun i => ratio_log Mo A hρ.le hρ hlo' hhi' hd i
  choose B hB using fun i => env_sq_sum_le (μ := μ) R Mo A le_rfl i
  set C := 16 * ((J : ℝ) + 1) * ∑ i, C1 i ^ 2 * |B i|
  have hCi : ∀ i, 16 * ((J : ℝ) + 1) * (C1 i ^ 2 * |B i|) ≤ C := fun i => by
    have := Finset.single_le_sum (f := fun i => C1 i ^ 2 * |B i|) (fun i _ => by positivity) (Finset.mem_univ i)
    simp only [C]; gcongr
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 16 * ((J : ℝ) + 1) * (C1 0 ^ 2 * |B 0|)).trans (hCi 0)
  refine ⟨C, hC, ?_⟩
  have hh : ∀ᶠ N in atTop, ∀ i, D.h N ≤ h1 i :=
    eventually_all.2 fun i => (Mo.design.h_tendsto.eventually (gt_mem_nhds (hh1 i))).mono fun _ h => h.le
  filter_upwards [pilot_small Mo hρ, rpow_pilot_le_two Mo, hh, eventually_all.2 hB] with N hsm h2N hhN hBN
    b hb y
  set δ := |b - β|
  set LN := 1 + Real.log (1 + Nh D N)
  have hLN1 : 1 ≤ LN := by
    have : (0 : ℝ) ≤ Nh D N := (Nh_pos Mo N).le
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith)
    simp only [LN]; linarith
  have hδρ : δ ≤ ρ := hb.trans hsm
  have hbI : b ∈ Icc (β - ρ) (β + ρ) := by
    constructor <;> linarith [abs_le.1 hδρ]
  set e : Fin (J + 1) → ℝ := fun i => muTilde D bβ N b y i - μ i
  set Dg : Fin (J + 1) → ℝ := fun i => gramDiag (D.K N) (aE D bβ N μ β) i.castSucc
  have hDg : ∀ i, 0 ≤ Dg i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the ratio bound with the pilot factor absorbed
  have hρik : ∀ i, ∀ k ∈ D.K N, |dBh D bβ N b i k / Bh D bβ N b 0 k| ≤
      4 * C1 i * (1 + ‖freqPt D.L k‖) ^ (-(γ i)) * LN := by
    intro i k hk
    set X := 1 + ‖freqPt D.L k‖
    have hX1 : 1 ≤ X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
    have hX0 : 0 < X := by linarith
    have hk' : ‖freqPt D.L k‖ ≤ D.c * π / D.h N := Mo.norm_freq_le hk
    have hLk : 1 + Real.log X ≤ LN := by
      have := Real.log_le_log hX0 (show X ≤ 1 + Nh D N by simp only [X, Nh]; linarith)
      simp only [LN]; linarith
    have h4 : X ^ (4 * δ) ≤ 4 := by
      have e2 : X ^ (2 * δ) ≤ 2 := h2N _ (abs_nonneg _) hb k hk
      have : X ^ (4 * δ) = (X ^ (2 * δ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
      rw [this]; nlinarith [Real.rpow_nonneg hX0.le (2 * δ)]
    refine ((hr1 i N (hhN i) k hk b hbI).1).trans ?_
    have := hC1 i
    have : 0 ≤ X ^ (-(γ i)) := Real.rpow_nonneg hX0.le _
    have : 0 ≤ 1 + Real.log X := by have := Real.log_nonneg hX1; linarith
    calc C1 i * X ^ (-(γ i)) * (X ^ (4 * |b - β|) * (1 + Real.log X)) ≤ C1 i * X ^ (-(γ i)) * (4 * LN) := by
          gcongr
      _ = _ := by ring
  have hk : ∀ k ∈ D.K N, pilK D bβ μ β N b y k ^ 2 ≤
      (b - β) ^ 2 * (((J : ℝ) + 1) * ∑ i, e i ^ 2 * (16 * C1 i ^ 2 * LN ^ 2 *
        ((1 + ‖freqPt D.L k‖) ^ (-(γ i) + 0)) ^ 2)) := by
    intro k hk
    unfold pilK
    rw [mul_pow, show (β - b) ^ 2 = (b - β) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => e i * (dBh D bβ N b i k / Bh D bβ N b 0 k))
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcs
    have e1 : ∑ i, (muTilde D bβ N b y i - μ i) * dBh D bβ N b i k / Bh D bβ N b 0 k =
        ∑ i, e i * (dBh D bβ N b i k / Bh D bβ N b 0 k) :=
      Finset.sum_congr rfl fun i _ => by simp only [e]; ring
    rw [e1]
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
    rw [mul_pow, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := hρik i k hk
    have h0 : 0 ≤ 4 * C1 i * (1 + ‖freqPt D.L k‖) ^ (-(γ i)) * LN := (abs_nonneg _).trans h
    calc (dBh D bβ N b i k / Bh D bβ N b 0 k) ^ 2 = |dBh D bβ N b i k / Bh D bβ N b 0 k| ^ 2 := (sq_abs _).symm
      _ ≤ (4 * C1 i * (1 + ‖freqPt D.L k‖) ^ (-(γ i)) * LN) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  refine (Finset.sum_le_sum hk).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hi : ∀ i, ∑ k ∈ D.K N, e i ^ 2 * (16 * C1 i ^ 2 * LN ^ 2 * ((1 + ‖freqPt D.L k‖) ^ (-(γ i) + 0)) ^ 2) ≤
      e i ^ 2 * (16 * C1 i ^ 2 * LN ^ 2 * (|B i| * Dg i)) := by
    intro i
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
    refine (hBN i).trans ?_
    simp only [mul_zero, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hDg i)
  calc (b - β) ^ 2 * (((J : ℝ) + 1) * ∑ i, ∑ k ∈ D.K N, e i ^ 2 *
        (16 * C1 i ^ 2 * LN ^ 2 * ((1 + ‖freqPt D.L k‖) ^ (-(γ i) + 0)) ^ 2))
      ≤ (b - β) ^ 2 * (((J : ℝ) + 1) * ∑ i, e i ^ 2 * (16 * C1 i ^ 2 * LN ^ 2 * (|B i| * Dg i))) := by
        gcongr with i; exact hi i
    _ = (b - β) ^ 2 * LN ^ 2 * ∑ i, (16 * ((J : ℝ) + 1) * (C1 i ^ 2 * |B i|)) * (Dg i * e i ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (b - β) ^ 2 * LN ^ 2 * ∑ i, C * (Dg i * e i ^ 2) := by
        gcongr with i
        · exact mul_nonneg (hDg i) (sq_nonneg _)
        · exact hCi i
    _ = _ := by rw [← Finset.mul_sum]; ring

end Microergodic.C5b
