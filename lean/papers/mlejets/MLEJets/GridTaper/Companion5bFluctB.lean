import MLEJets.GridTaper.Companion5bFluctA
/-!
# Companion Theorem 5(b), HSs step (d), part (B): the `μ̃`-part of the fluctuation term

(supplement `app:unknownbeta`, Proposition `onestep`, step (d).)

The second summand of `flucT_eq` is `e_β·∑_i U_i·G_i(β̃)` with `U_i = D_ii^{1/2}(μ̃_i-μ_i)` (`muRate_of_score`) and
`G_i(b) = ∑_k e_kH_{ik}(b)`, `H_{ik}(b) = D_ii^{-1/2}D_ββ^{-1/2}ν_k(b)∂_βB_i(k;b)/B_0(k;b)`:

* **`mvtLin_littleOP`** (general): `U·∑_k e_kH_k(β̃) = o_P(1)` from `U = O_P(u)`, the pilot rate,
  `∑_kH_k(β)e_k = O_P(s)` with `us → 0`, and the mean-value term `|r_N|∑_k|e_k|W_k = o_P(v)` with `uv = O(1)`
  (`|∂_bH_k| ≤ W_k` on the window);
* **`flucB_littleOP`**: the `β`-coordinate of the second summand of `flucT_eq` is `o_P(1)` from the pilot rate, a
  score rate `ŝ_μ(β̃) = O_P(u)` and the deterministic inputs on `H_{ik}`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology ENNReal

noncomputable section

namespace Microergodic.C5b

/-- **Mean value reduction of a random-amplitude, `b`-indexed linear statistic** (general). -/
theorem mvtLin_littleOP {ι : Type*} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} (K : ℕ → Finset ι) (e : ∀ N, Ω N → ι → ℝ) (X U : ∀ N, Ω N → ℝ)
    {β : ℝ} {r s u v : ℕ → ℝ} (H H1 : ℕ → ι → ℝ → ℝ) (W : ℕ → ι → ℝ)
    (hX : IsLittleOP P atTop (fun N ω => X N ω - β) r) (hU : IsBigOP P atTop U u)
    (hH : ∀ N, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → HasDerivAt (H N k) (H1 N k x) x)
    (hW : ∀ N, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → |H1 N k x| ≤ W N k)
    (hlin : IsBigOP P atTop (fun N ω => ∑ k ∈ K N, H N k β * e N ω k) s)
    (hus : Tendsto (fun N => u N * s N) atTop (𝓝 0))
    (hquad : IsLittleOP P atTop (fun N ω => |r N| * ∑ k ∈ K N, |e N ω k| * W N k) v)
    (huv : (fun N => u N * v N) =O[atTop] (1 : ℕ → ℝ)) :
    IsLittleOP P atTop (fun N ω => U N ω * ∑ k ∈ K N, e N ω k * H N k (X N ω)) 1 := by
  set A : ∀ N, Set (Ω N) := fun N => {ω | |X N ω - β| ≤ |r N|}
  have hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_le (hX 1 one_pos) (Eventually.of_forall fun N => measure_mono fun ω hω => ?_)
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, one_mul, Real.norm_eq_abs] at hω ⊢
    exact hω
  set Y1 : ∀ N, Ω N → ℝ := fun N ω => |U N ω| * |∑ k ∈ K N, H N k β * e N ω k|
  set Y2 : ∀ N, Ω N → ℝ := fun N ω => |U N ω| * (|r N| * ∑ k ∈ K N, |e N ω k| * W N k)
  have hY1 : IsLittleOP P atTop Y1 1 := by
    have h := hU.of_norm_le_mul (Y := fun N ω => ∑ k ∈ K N, H N k β * e N ω k) (W := Y1) hlin 1
      (Eventually.of_forall fun N ω => by
        simp only [Y1, Real.norm_eq_abs, one_mul, abs_mul, abs_abs]; exact le_rfl)
    exact h.trans_isLittleO (s := (1 : ℕ → ℝ)) ((Asymptotics.isLittleO_one_iff ℝ).2 hus)
  have hY2 : IsLittleOP P atTop Y2 1 := by
    have h := hU.of_norm_le_mul_isLittleOP (W := Y2) hquad 1 (Eventually.of_forall fun N ω => by
      simp only [Y2, Real.norm_eq_abs, one_mul, abs_mul, abs_abs]
      rw [abs_of_nonneg (a := ∑ k ∈ K N, |e N ω k| * W N k)]
      refine Finset.sum_nonneg fun k hk => mul_nonneg (abs_nonneg _) ?_
      exact (abs_nonneg _).trans (hW N k hk β (by simp)))
    exact h.trans_isBigO (s := (1 : ℕ → ℝ)) huv
  refine isLittleOP_of_abs_le_on A hA (Eventually.of_forall fun N ω hω => ?_) (hY1.add hY2)
  simp only [A, Set.mem_ofPred_eq] at hω
  set b := X N ω
  have hwin : ∀ x ∈ uIcc β b, |x - β| ≤ |r N| := fun x hx => (abs_sub_left_of_mem_uIcc hx).trans hω
  have hmvt : ∀ k ∈ K N, |H N k b - H N k β| ≤ W N k * |b - β| := fun k hk => by
    have hc : Convex ℝ (uIcc β b) := convex_uIcc β b
    have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := H N k) (f' := H1 N k)
      (fun y hy => (hH N k hk y (hwin y hy)).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hW N k hk y (hwin y hy)) left_mem_uIcc right_mem_uIcc
    simpa only [Real.norm_eq_abs] using this
  have hW0 : ∀ k ∈ K N, 0 ≤ W N k := fun k hk => (abs_nonneg _).trans (hW N k hk β (by simp))
  have hdec : ∑ k ∈ K N, e N ω k * H N k b = ∑ k ∈ K N, H N k β * e N ω k +
      ∑ k ∈ K N, e N ω k * (H N k b - H N k β) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have hsum : |∑ k ∈ K N, e N ω k * (H N k b - H N k β)| ≤ |r N| * ∑ k ∈ K N, |e N ω k| * W N k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul]
    calc |e N ω k| * |H N k b - H N k β| ≤ |e N ω k| * (W N k * |b - β|) :=
          mul_le_mul_of_nonneg_left (hmvt k hk) (abs_nonneg _)
      _ ≤ |e N ω k| * (W N k * |r N|) := by gcongr; exact hW0 k hk
      _ = _ := by ring
  rw [hdec, abs_mul]
  calc |U N ω| * |∑ k ∈ K N, H N k β * e N ω k + ∑ k ∈ K N, e N ω k * (H N k b - H N k β)|
      ≤ |U N ω| * (|∑ k ∈ K N, H N k β * e N ω k| + |r N| * ∑ k ∈ K N, |e N ω k| * W N k) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl hsum)) (abs_nonneg _)
    _ = Y1 N ω + Y2 N ω := by simp only [Y1, Y2]; ring


variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The deterministic weights of part (B): `H_{ik}(b) = D_ii^{-1/2}D_ββ^{-1/2}ν_k(b)∂_βB_i(k;b)/B_0(k;b)`. -/
def hB (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ)
    (i : Fin (J + 1)) (m : Fin d → ℤ) (b : ℝ) : ℝ :=
  (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc))⁻¹ *
    (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
      (nuK D bβ β N b m * (dBh D bβ N b i m / Bh D bβ N b 0 m))

/-- **Part (B) of step (d)**: the `β`-coordinate `D_ββ^{-1/2}∑_k e_kν_k(β̃)∑_i(μ̃_i-μ_i)ρ_ik(β̃)` of the second
summand of `flucT_eq` is `o_P(1)`, from the pilot rate, a score rate `ŝ_μ(β̃) = O_P(u)` and, for each `i`, the
deterministic inputs on `H_{ik} = hB … i k`: a derivative `H¹_{ik}` with `|H¹_{ik}| ≤ W_{ik}` on the pilot window,
`∑_kH_{ik}(β)² ≤ s_i²` with `us_i → 0`, and the mean-value term `|r_N|∑_k|e_k|W_{ik} = o_P(v_i)` with `uv_i = O(1)`. -/
theorem flucB_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) {u : ℕ → ℝ}
    (hsc : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) u)
    (H1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ → ℝ) (W : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ)
    (s v : Fin (J + 1) → ℕ → ℝ)
    (hH : ∀ i N, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (hB D bβ μ β N i k) (H1 i N k x) x)
    (hW : ∀ i N, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| → |H1 i N k x| ≤ W i N k)
    (hs : ∀ i, ∀ᶠ N in atTop, 0 < s i N)
    (hs1 : ∀ i, ∀ᶠ N in atTop, ∑ k ∈ D.K N, hB D bβ μ β N i k β ^ 2 ≤ s i N ^ 2)
    (hus : ∀ i, Tendsto (fun N => u N * s i N) atTop (𝓝 0))
    (hquad : ∀ i, IsLittleOP P atTop (fun N ω => |pilotRateH D N| *
      ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * W i N k) (v i))
    (huv : ∀ i, (fun N => u N * v i N) =O[atTop] (1 : ℕ → ℝ)) :
    IsLittleOP P atTop (fun N ω =>
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m * nuK D bβ β N (βt N (ξ N ω).ofLp) m *
          muPart D bβ μ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp m) 1 := by
  have P0 := Mo.pgramInputs
  set U : Fin (J + 1) → ∀ N, Ω N → ℝ := fun i N ω =>
    Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - μ i)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (J + 1))), IsLittleOP P atTop (fun N ω => U i N ω *
      ∑ k ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp k * hB D bβ μ β N i k (βt N (ξ N ω).ofLp)) 1 := by
    intro i _
    have hU := muRate_of_score R Mo A ξ βt hβ hsc i
    have hlin := linStat_eK_isBigOP Mo ξ hξ (fun N k => hB D bβ μ β N i k β) (s i) (hs i) (hs1 i)
    exact mvtLin_littleOP D.K (fun N ω k => eK D bβ μ β N (ξ N ω).ofLp k) (fun N ω => βt N (ξ N ω).ofLp)
      (U i) (fun N => hB D bβ μ β N i) (H1 i) (W i) hβ hU (hH i) (hW i) hlin (hus i) (hquad i) (huv i)
  refine (isLittleOP_finset_sum Finset.univ hterm).congr_norm ?_
  have hpos : ∀ i : Fin (J + 1), ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (aE D bβ N μ β) i.castSucc := fun i =>
    ((P0.diag_tendsto i).congr fun N => (gramDiag_aE_castSucc D bβ μ β N i).symm).eventually_gt_atTop 0
  filter_upwards [eventually_all.2 hpos] with N hN ω
  congr 1
  simp only [U, hB, muPart, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hs0 : Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) ≠ 0 :=
    (Real.sqrt_pos.2 (hN i)).ne'
  field_simp

end Microergodic.C5b
