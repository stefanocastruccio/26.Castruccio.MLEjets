import MLEJets.GridTaper.Companion5bHSsRem
/-!
# Companion Theorem 5(b), HSs, step (c), stochastic part: `D^{-1/2}∑_k(R_k - L_k)Q(c₀)g_k = o_P(1)`

(supplement `app:unknownbeta`, Proposition `onestep`, step (c).)

* `pilot_event`: `P(|β̃-β| > |r_N|) → 0`;
* `scoreMu_pilot_isBigOP`: `ŝ_μ(β̃) = O_P(1 + |r_N|N^{d/2}(1+log(1+N)))` (sharp `(Δμ)` + `ŝ_μ(β) = O_P(1)`);
* `muDev_scaled_littleOP`: `(β̃-β)(1+log(1+N))D_ii^{1/2}(μ̃_i-μ_i) = o_P(1)`;
* `remSq_littleOP`: `∑_k(R_k - L_k)² = o_P(1)`;
* **`remTerm_littleOP`**: the second sum of `scT0_sub_sE_eq` is `o_P(1)` (Cauchy–Schwarz against the proved Gram half
  `Ĥ^{c₀} →P G_{e,c}`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **`√|Y|`-domination preserves `O_P(1)`.** -/
theorem isBigOP_one_of_le_sqrt {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {Y Z : ∀ N, Ω N → ℝ} (hY : IsBigOP P atTop Y 1) (hZ : ∀ N ω, |Z N ω| ≤ Real.sqrt |Y N ω|) :
    IsBigOP P atTop Z 1 := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hY δ hδ
  refine ⟨Real.sqrt (max M 0), hM.mono fun N hN => le_trans (measure_mono fun ω hω => ?_) hN⟩
  simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hω ⊢
  have h1 := hω.trans_le (hZ N ω)
  rw [Real.sqrt_lt_sqrt_iff (le_max_right _ _)] at h1
  exact lt_of_le_of_lt (le_max_left _ _) h1

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **The pilot window has probability `→ 1`**: `P(|β̃-β| > |r_N|) → 0`. -/
lemma pilot_event {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (X : ∀ N, Ω N → ℝ) (hβ : IsLittleOP P atTop (fun N ω => X N ω - β) (pilotRateH D)) :
    Tendsto (fun N => P N {ω | |X N ω - β| ≤ |pilotRateH D N|}ᶜ) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le (hβ 1 one_pos) (Eventually.of_forall fun N => measure_mono fun ω hω => ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, one_mul, Real.norm_eq_abs] at hω ⊢
  exact hω

/-- `|r_N|(1+log(1+N)) → 0` and `r_N²N^{d/2}(1+log(1+N))² → 0`, in bounded-eventually form. -/
lemma rate_small (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |pilotRateH D N| * (1 + Real.log (1 + Nh D N)) ≤ ε ∧
      pilotRateH D N ^ 2 * (Nh D N ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)) ^ 2) ≤ ε := by
  have ht := rate_log_tendsto Mo
  filter_upwards [ht.eventually (Iic_mem_nhds (by positivity : 0 < min ε (ε ^ 2)))] with N hN
  set L := 1 + Real.log (1 + Nh D N)
  have hN0 := Nh_pos Mo N
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith); simp only [L]; linarith
  have h1 : 1 ≤ (1 + Nh D N) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have h2 : Nh D N ^ ((d : ℝ) / 2) ≤ (1 + Nh D N) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow hN0.le (by linarith) (by positivity)
  have hN' : pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * L ^ 2 ≤ min ε (ε ^ 2) := hN
  have hA : 0 ≤ pilotRateH D N ^ 2 * L ^ 2 := by positivity
  constructor
  · have hsq : (|pilotRateH D N| * L) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, sq_abs]
      calc pilotRateH D N ^ 2 * L ^ 2 ≤ pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * L ^ 2 := by
            nlinarith
        _ ≤ ε ^ 2 := hN'.trans (min_le_right _ _)
    exact (abs_le_of_sq_le_sq' hsq hε.le).2
  · calc pilotRateH D N ^ 2 * (Nh D N ^ ((d : ℝ) / 2) * L ^ 2)
        ≤ pilotRateH D N ^ 2 * ((1 + Nh D N) ^ ((d : ℝ) / 2) * L ^ 2) := by gcongr
      _ = pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * L ^ 2 := by ring
      _ ≤ ε := hN'.trans (min_le_left _ _)

/-- **The pilot score at `β̃`**: `ŝ_μ(β̃) = O_P(1 + |r_N|N^{d/2}(1+log(1+N)))` (sharp `(Δμ)` on the pilot window and
`ŝ_μ(β) = O_P(1)`). -/
theorem scoreMu_pilot_isBigOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)
      (fun N => 1 + |pilotRateH D N| * (Nh D N ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)))) := by
  set rate : ℕ → ℝ := fun N => Nh D N ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N))
  have hrate0 : ∀ N, 0 ≤ rate N := fun N => by
    have hN0 := Nh_pos Mo N
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith)
    have := Real.rpow_nonneg hN0.le ((d : ℝ) / 2)
    simp only [rate]; positivity
  obtain ⟨W, hW0, hWO, hWle⟩ := scoreMuDiff_sharp R Mo A ξ hξ
  have hs : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N β (ξ N ω).ofLp) 1 :=
    (sE_isBigOP R Mo A ξ hξ).of_norm_le 1 (Eventually.of_forall fun N ω => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      rw [scoreMu_true_eq]
      exact norm_le_pi_norm _ _)
  have hdW : IsLittleOP P atTop (fun N ω => (βt N (ξ N ω).ofLp - β) * W N ω) (pilotRateH D * rate) :=
    hβ.of_norm_le_mul hWO 1 (Eventually.of_forall fun N ω => by rw [one_mul, norm_mul])
  have hdiff : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      scoreMu D bβ μ β N β (ξ N ω).ofLp) (pilotRateH D * rate) := by
    refine isBigOP_of_le_on _ (pilot_event (fun N ω => βt N (ξ N ω).ofLp) hβ) ?_ hdW.isBigOP
    filter_upwards [hWle] with N hN ω hω
    refine (hN ω _ hω).trans (le_of_eq ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hW0 N ω)]
  have h1 : (pilotRateH D * rate) =O[atTop] (fun N => 1 + |pilotRateH D N| * rate N) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun N => by
      have := hrate0 N
      have h0 : 0 ≤ 1 + |pilotRateH D N| * rate N := add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) this)
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg this,
        abs_of_nonneg h0, one_mul]
      linarith)
  have h2 : (1 : ℕ → ℝ) =O[atTop] (fun N => 1 + |pilotRateH D N| * rate N) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun N => by
      have := hrate0 N
      have h0 : 0 ≤ |pilotRateH D N| * rate N := mul_nonneg (abs_nonneg _) this
      rw [Pi.one_apply, norm_one, Real.norm_eq_abs, abs_of_nonneg (by linarith), one_mul]
      linarith)
  have := (hdiff.trans_isBigO h1).add (hs.trans_isBigO h2)
  simpa using this

/-- **The scaled `μ̃` deviation**: `(β̃-β)(1+log(1+N))D_ii^{1/2}(μ̃_i - μ_i) = o_P(1)`. -/
theorem muDev_scaled_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (i : Fin (J + 1)) :
    IsLittleOP P atTop (fun N ω => (1 + Real.log (1 + Nh D N)) * ((βt N (ξ N ω).ofLp - β) *
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - μ i)))) 1 := by
  set L : ℕ → ℝ := fun N => 1 + Real.log (1 + Nh D N)
  set r' : ℕ → ℝ := fun N => 1 + |pilotRateH D N| * (Nh D N ^ ((d : ℝ) / 2) * L N)
  have hv := muRate_of_score R Mo A ξ βt hβ (scoreMu_pilot_isBigOP R Mo A ξ hξ βt hβ) i
  have h1 := hβ.of_norm_le_mul hv 1 (W := fun N ω => (βt N (ξ N ω).ofLp - β) *
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - μ i)))
    (Eventually.of_forall fun N ω => by rw [one_mul]; exact (norm_mul _ _).le)
  have h2 := (isBigOP_of_isBigO (P := P) (Asymptotics.isBigO_refl L atTop)).smul_isLittleOP h1
  have h3 : (L * (pilotRateH D * r')) =O[atTop] (1 : ℕ → ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [rate_small Mo (ε := 1 / 2) (by norm_num)] with N ⟨hA, hB⟩
    have hN0 := Nh_pos Mo N
    have hL0 : 0 ≤ L N := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith); simp only [L]; linarith
    have hNd := Real.rpow_nonneg hN0.le ((d : ℝ) / 2)
    rw [Pi.one_apply, norm_one, one_mul, Pi.mul_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hL0]
    have hr' : |r' N| ≤ 1 + |pilotRateH D N| * (Nh D N ^ ((d : ℝ) / 2) * L N) := by
      rw [abs_of_nonneg (by simp only [r']; positivity)]
    calc L N * (|pilotRateH D N| * |r' N|)
        ≤ L N * (|pilotRateH D N| * (1 + |pilotRateH D N| * (Nh D N ^ ((d : ℝ) / 2) * L N))) := by gcongr
      _ = |pilotRateH D N| * L N + pilotRateH D N ^ 2 * (Nh D N ^ ((d : ℝ) / 2) * L N ^ 2) := by
          rw [← sq_abs (pilotRateH D N)]; ring
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hA hB
      _ = 1 := by norm_num
  refine (h2.trans_isBigO h3).congr_norm (Eventually.of_forall fun N ω => ?_)
  simp only [smul_eq_mul, L]

/-- `#𝒦_N ≤ m^d(1+N)^d`, `m = L/π + 1`. -/
lemma card_K_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (N : ℕ) :
    ((D.K N).card : ℝ) ≤ (D.L / π + 1) ^ d * (1 + Nh D N) ^ (d : ℝ) := by
  have hL := Mo.design.L_pos
  have hR0 : 0 ≤ D.c * π / D.h N := (Nh_pos Mo N).le
  have h := GaussianLean.TaperGrid.card_lat_le_of_norm_le hL hR0 (T := D.K N) fun k hk => Mo.norm_freq_le hk
  refine h.trans ?_
  rw [Real.rpow_natCast, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  show D.c * π / D.h N * D.L / π + 1 ≤ (D.L / π + 1) * (1 + D.c * π / D.h N)
  have ha : 0 ≤ D.L / π := div_nonneg hL.le Real.pi_pos.le
  have e : (D.L / π + 1) * (1 + D.c * π / D.h N) - (D.c * π / D.h N * D.L / π + 1) =
      D.L / π + D.c * π / D.h N := by ring
  linarith

/-- **`∑_k(R_k - L_k)² = o_P(1)`** at `b = β̃`. -/
theorem remSq_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    IsLittleOP P atTop (fun N ω => ∑ k ∈ D.K N, (remK D bβ μ β N (βt N (ξ N ω).ofLp) k -
      pilK D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp k) ^ 2) 1 := by
  obtain ⟨CR, hCR0, hR⟩ := remK_le (μ := μ) Mo A
  obtain ⟨CL, hCL0, hLb⟩ := pilK_sq_sum_le R Mo A
  set L : ℕ → ℝ := fun N => 1 + Real.log (1 + Nh D N)
  have hL0 : ∀ N, 0 ≤ L N := fun N => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith [Nh_pos Mo N]); simp only [L]; linarith
  set m := D.L / π + 1
  have hm : 0 ≤ m := add_nonneg (div_nonneg Mo.design.L_pos.le Real.pi_pos.le) zero_le_one
  set δ : ∀ N, Ω N → ℝ := fun N ω => βt N (ξ N ω).ofLp - β
  set KN : ℕ → ℝ := fun N => 2 * CR ^ 2 * m ^ d * (1 + Nh D N) ^ (d : ℝ) * L N ^ 4
  -- first part: `K_N δ⁴ = o_P(1)`
  have hδ2 := hβ.of_norm_le_mul hβ.isBigOP 1 (W := fun N ω => δ N ω * δ N ω)
    (Eventually.of_forall fun N ω => by rw [one_mul]; exact (norm_mul _ _).le)
  have hδ4 := hδ2.of_norm_le_mul hδ2.isBigOP 1 (W := fun N ω => δ N ω * δ N ω * (δ N ω * δ N ω))
    (Eventually.of_forall fun N ω => by rw [one_mul]; exact (norm_mul _ _).le)
  have hY1 : IsLittleOP P atTop (fun N ω => KN N * (δ N ω * δ N ω * (δ N ω * δ N ω))) 1 := by
    refine hδ4.isBigOP.scale_tendsto ?_
    have ht := ((rate_log_tendsto Mo).pow 2).const_mul (2 * CR ^ 2 * m ^ d)
    rw [zero_pow two_ne_zero, mul_zero] at ht
    refine ht.congr fun N => ?_
    have hN1 : 0 ≤ 1 + Nh D N := by linarith [Nh_pos Mo N]
    have e : (1 + Nh D N) ^ (d : ℝ) = ((1 + Nh D N) ^ ((d : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN1]; congr 1; push_cast; ring
    simp only [KN, Pi.mul_apply, L, e]; ring
  -- second part
  have hY2 : IsLittleOP P atTop (fun N ω => 2 * CL * ∑ i, (L N * (δ N ω *
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - μ i)))) ^ 2) 1 := by
    have hs := isLittleOP_finset_sum (P := P) Finset.univ (X := fun i N ω => (L N * (δ N ω *
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - μ i)))) ^ 2) fun i _ => by
      have h := muDev_scaled_littleOP R Mo A ξ hξ βt hβ i
      exact (h.mul_real h).congr_norm (Eventually.of_forall fun N ω => by rw [sq])
    exact hs.of_norm_le (2 * CL) (Eventually.of_forall fun N ω => by
      rw [norm_mul, Real.norm_eq_abs (2 * CL), abs_of_nonneg (by positivity)])
  refine isLittleOP_of_abs_le_on _ (pilot_event (fun N ω => βt N (ξ N ω).ofLp) hβ) ?_ (hY1.add hY2)
  filter_upwards [hR, hLb] with N hRN hLN ω hω
  set b := βt N (ξ N ω).ofLp
  set y := (ξ N ω).ofLp
  have hS0 : 0 ≤ ∑ k ∈ D.K N, (remK D bβ μ β N b k - pilK D bβ μ β N b y k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hS0]
  have h1 : ∑ k ∈ D.K N, (remK D bβ μ β N b k - pilK D bβ μ β N b y k) ^ 2 ≤
      2 * ∑ k ∈ D.K N, remK D bβ μ β N b k ^ 2 + 2 * ∑ k ∈ D.K N, pilK D bβ μ β N b y k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (remK D bβ μ β N b k + pilK D bβ μ β N b y k)]
  have h2 : ∑ k ∈ D.K N, remK D bβ μ β N b k ^ 2 ≤
      (D.K N).card * (CR * (b - β) ^ 2 * L N ^ 2) ^ 2 := by
    have := Finset.sum_le_card_nsmul (D.K N) (fun k => remK D bβ μ β N b k ^ 2)
      ((CR * (b - β) ^ 2 * L N ^ 2) ^ 2) fun k hk => by
        have h := hRN b hω k hk
        exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
    simpa [nsmul_eq_mul] using this
  have h3 := hLN b hω y
  have hcard := card_K_le Mo N
  have hY1le : 2 * ((D.K N).card * (CR * (b - β) ^ 2 * L N ^ 2) ^ 2) ≤
      KN N * (δ N ω * δ N ω * (δ N ω * δ N ω)) := by
    have e : KN N * (δ N ω * δ N ω * (δ N ω * δ N ω)) =
        2 * (m ^ d * (1 + Nh D N) ^ (d : ℝ) * (CR * (b - β) ^ 2 * L N ^ 2) ^ 2) := by
      simp only [KN, δ]; ring
    rw [e]
    gcongr
  have hY2le : 2 * (CL * (b - β) ^ 2 * L N ^ 2 *
      ∑ i, gramDiag (D.K N) (aE D bβ N μ β) i.castSucc * (muTilde D bβ N b y i - μ i) ^ 2) =
      2 * CL * ∑ i, (L N * (δ N ω * (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
        (muTilde D bβ N b y i - μ i)))) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hD : 0 ≤ gramDiag (D.K N) (aE D bβ N μ β) i.castSucc := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD]
    simp only [δ]; ring
  calc _ ≤ _ := h1
    _ ≤ 2 * ((D.K N).card * (CR * (b - β) ^ 2 * L N ^ 2) ^ 2) + 2 * (CL * (b - β) ^ 2 * L N ^ 2 *
        ∑ i, gramDiag (D.K N) (aE D bβ N μ β) i.castSucc * (muTilde D bβ N b y i - μ i) ^ 2) := by
        gcongr
    _ ≤ _ := by rw [hY2le]; exact add_le_add hY1le le_rfl

/-- The fluctuation/bias term of step (d): `D^{-1/2}∑_k e_k(ν_kQ(c₀)g_k - a^e_k)` (first sum of `scT0_sub_sE_eq`). -/
def flucT (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ) (b : ℝ)
    (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N, eK D bβ μ β N y m •
    (nuK D bβ β N b m • (Qc (cTrue D μ N) *ᵥ gT D bβ N b y m) - aE D bβ N μ β m)

/-- The remainder term of step (c): `D^{-1/2}∑_k(R_k - L_k)Q(c₀)g_k` (second sum of `scT0_sub_sE_eq`). -/
def remT (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ) (b : ℝ)
    (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N, (remK D bβ μ β N b m - pilK D bβ μ β N b y m) •
    (Qc (cTrue D μ N) *ᵥ gT D bβ N b y m)

/-- **Step (c): the remainder term is `o_P(1)`** (`∑_k(R_k-L_k)² = o_P(1)`, Cauchy–Schwarz against the diagonal of the
proved Gram half `Ĥ^{c₀} →P G_{e,c}`). -/
theorem remTerm_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    IsLittleOP P atTop (fun N ω => remT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 1 := by
  obtain ⟨a, ha0, ha, h⟩ := scoreMuDiff_isBigOP R Mo A ξ hξ βt hβ
  have hH := hcT0_tendsto_of_scoreMu R Mo A ξ βt hβ ⟨a, ha, scoreMu_rate_of_diff R Mo A ξ hξ βt ha0 h⟩
  have hHb := hH.isBigOP
  have hS := IsLittleOP.sqrt' (remSq_littleOP R Mo A ξ hξ βt hβ)
  have hl : ∀ l : Fin (J + 2), IsLittleOP P atTop
      (fun N ω => |remT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp l|) 1 := by
    intro l
    have hHl : IsBigOP P atTop (fun N ω => HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp l l) 1 :=
      hHb.of_norm_le 1 (Eventually.of_forall fun N ω => by
        rw [one_mul]
        exact (norm_le_pi_norm (toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) l) l).trans
          (norm_le_pi_norm _ l))
    have hsH : IsBigOP P atTop (fun N ω =>
        Real.sqrt (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp l l)) 1 :=
      isBigOP_one_of_le_sqrt hHl fun N ω => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (le_abs_self _)
    have := hS.of_norm_le_mul hsH 1
      (W := fun N ω => |remT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp l|)
      (Eventually.of_forall fun N ω => by
        rw [one_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact rem_vec_le _ _ _ _ l)
    simpa using this
  have hsum := isLittleOP_finset_sum (P := P) Finset.univ
    (X := fun l N ω => |remT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp l|) fun l _ => hl l
  refine hsum.of_norm_le 1 (Eventually.of_forall fun N ω => ?_)
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun l => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun l => |remT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ l)

/-- **HSs from the fluctuation term**: `ŝ^{c₀}(β̃) - s^e = o_P(1)` once the step-(d) term `flucT` is `o_P(1)`
(exact decomposition `scT0_sub_sE_eq` on the pilot window, step (c) `remTerm_littleOP`). -/
theorem scT0_sub_sE_of_fluct (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (hF : IsLittleOP P atTop (fun N ω => flucT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 1) :
    IsLittleOP P atTop (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      sE D bβ μ β N (ξ N ω).ofLp) 1 := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  obtain ⟨hρ, hlo', hhi', hd, hdρ⟩ := rad_facts Mo A
  refine isLittleOP_of_le_on _ (pilot_event (fun N ω => βt N (ξ N ω).ofLp) hβ) ?_
    (hF.add (remTerm_littleOP R Mo A ξ hξ βt hβ))
  filter_upwards [pilot_small Mo hρ] with N hsm ω hω
  have hω' : |βt N (ξ N ω).ofLp - β| ≤ rad lo hi β d := hω.trans hsm
  have hmem : ∀ x, |x - β| ≤ rad lo hi β d → ∀ m, Bh D bβ N x 0 m ≠ 0 := fun x hx m => by
    have h := abs_le.1 hx
    exact (Bh0_pos_of_mem Mo A hγ ⟨by linarith, by linarith⟩ (by linarith) N m).ne'
  rw [scT0_sub_sE_eq N _ _ (fun m _ => hmem _ hω' m) (fun m _ => hmem β (by simp; exact hρ.le) m)]
  rfl

/-- **`Thm5b'` from HB and the step-(d) fluctuation term only**: steps (a), (b), (c) and the Gram half are proved. -/
theorem thm5b'_of_HB_fluct
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HF : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        IsLittleOP P atTop (fun N ω => flucT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_HB_HSs HB fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ =>
    scT0_sub_sE_of_fluct R Mo A ξ hξ βt hβ (HF R Mo A Ω mΩ P ξ hξ βt hβm hβ)

end Microergodic.C5b
