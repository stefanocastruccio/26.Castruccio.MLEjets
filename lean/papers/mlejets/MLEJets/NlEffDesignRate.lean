import MLEJets.NlOrdersDesign

/-!
# `prop:nlboundary`, `σ_ε²` unknown, on `ass:design` designs: the rate of the cross term

Paper: `supp/part2.tex`, proof of `prop:nlboundary` (*`σ_ε²` unknown*): with `b_a(K')² ≥ cN_n^{d-2γ_a}n^{-o(1)}`
(`≥ c log K'` if `γ_a = d/2`), `N_n^d = n^{d/(2β)}`, `d/(2β) < 1`, the subtracted term is `o(vᵀIₙv)`.

* `rate_aux`: `N^d·max(N/K',1)^d/n → 0` for `N = n^{1/s}`, `d < s`, `log K' ≥ (d/s)(1/d − o)log n`.
* `bSqP_ge_pow_all`: `b_γ(K)² ≥ cK^{d-2γ}` for large `K`, `0 ≤ γ ≤ d/2`.
* `Jε_le_tail`: `J^ε_{n,j} ≤ V₁ + b_j(K')² + K'^{-2γ_j}|B₁|max(N,K')^d` (`1 ≤ N`, `1 ≤ K'`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

/-- `N^d·max(N/K',1)^d/n → 0` (`N = n^{1/s}`, `d < s`, `log K' ≥ (d/s)(1/d − oₙ)log n`, `oₙ → 0`). -/
lemma rate_aux {d : ℕ} (hd : 0 < d) {s : ℝ} (hds : (d : ℝ) < s) {Kp oh : ℕ → ℝ} (hKp : ∀ n, 0 < Kp n)
    (hoh : Tendsto oh atTop (𝓝 0))
    (hlog : ∀ᶠ n in atTop, (d : ℝ) / s * ((1 / (d : ℝ) - oh n) * Real.log n) ≤ Real.log (Kp n)) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ s⁻¹) ^ d * max ((n : ℝ) ^ s⁻¹ / Kp n) 1 ^ d / n) atTop (𝓝 0) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < s := lt_trans hdR hds
  set g : ℝ := 1 - (d : ℝ) / s
  have hg : 0 < g := by simp only [g]; rw [sub_pos, div_lt_one hs]; exact hds
  have hbound : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(g / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hbound
  have hsmall : ∀ᶠ n in atTop, (d : ℝ) / s * oh n ≤ g / (2 * d) :=
    (hoh.const_mul ((d : ℝ) / s)).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hlog, hsmall, eventually_ge_atTop 1] with n hn hsm hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN0 : 0 < (n : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos hn0 _
  -- `N/K' ≤ n^{g/(2d)}`
  have hratio : (n : ℝ) ^ s⁻¹ / Kp n ≤ (n : ℝ) ^ (g / (2 * d)) := by
    rw [div_le_iff₀ (hKp n), ← Real.log_le_log_iff hN0 (by have := hKp n; positivity),
      Real.log_mul (Real.rpow_pos_of_pos hn0 _).ne' (hKp n).ne', Real.log_rpow hn0, Real.log_rpow hn0]
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1'
    have e : (d : ℝ) / s * ((1 / (d : ℝ) - oh n) * Real.log n) = s⁻¹ * Real.log n - (d : ℝ) / s * oh n * Real.log n := by
      field_simp
    have : (d : ℝ) / s * oh n * Real.log n ≤ g / (2 * d) * Real.log n := mul_le_mul_of_nonneg_right hsm hl
    linarith
  have hM : max ((n : ℝ) ^ s⁻¹ / Kp n) 1 ≤ (n : ℝ) ^ (g / (2 * d)) :=
    max_le hratio (Real.one_le_rpow hn1' (by positivity))
  have hM0 : 0 ≤ max ((n : ℝ) ^ s⁻¹ / Kp n) 1 := le_max_of_le_right zero_le_one
  have hMd : max ((n : ℝ) ^ s⁻¹ / Kp n) 1 ^ d ≤ (n : ℝ) ^ (g / 2) := by
    refine (pow_le_pow_left₀ hM0 hM d).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; field_simp
  have hNd : ((n : ℝ) ^ s⁻¹) ^ d / n = (n : ℝ) ^ (-g) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, div_eq_iff hn0.ne', ← Real.rpow_add_one hn0.ne']
    congr 1; simp only [g]; field_simp; ring
  calc ((n : ℝ) ^ s⁻¹) ^ d * max ((n : ℝ) ^ s⁻¹ / Kp n) 1 ^ d / n
      = ((n : ℝ) ^ s⁻¹) ^ d / n * max ((n : ℝ) ^ s⁻¹ / Kp n) 1 ^ d := by ring
    _ ≤ (n : ℝ) ^ (-g) * (n : ℝ) ^ (g / 2) := by
        rw [hNd]; exact mul_le_mul_of_nonneg_left hMd (by positivity)
    _ = (n : ℝ) ^ (-(g / 2)) := by rw [← Real.rpow_add hn0]; congr 1; ring

/-- `b_γ(K)² ≥ cK^{d-2γ}` for large `K`, `0 ≤ γ ≤ d/2`. -/
lemma bSqP_ge_pow_all {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) :
    ∃ c > 0, ∀ᶠ K : ℝ in atTop, c * K ^ ((d : ℝ) - 2 * γ) ≤ bSqP d γ K := by
  rcases hγd.lt_or_eq with hlt | heq
  · have hV := Vd_pos hd
    exact ⟨_, by positivity, bSqP_ge_pow hd hγ hlt⟩
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [(bSqP_tendsto_atTop hd hγ hγd).eventually_ge_atTop 1] with K hK
    rw [heq, sub_self, Real.rpow_zero, mul_one]; exact hK

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `J^ε_{n,j} ≤ V₁ + b_j(K')² + K'^{-2γ_j}|B₁|max(N,K')^d` (`N = K_n^{1/s} ≥ 1`, `K' ≥ 1`). -/
lemma Jε_le_tail (n : ℕ) (j : Fin q) {Kp : ℝ} (h1 : 1 ≤ ((K n : ℕ) : ℝ) ^ P.s⁻¹) (hKp : 1 ≤ Kp) :
    P.Jε K n j ≤ (∫ ω in (closedAnnulus 0 1 : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))) + bSqP d (P.γ j) Kp +
      Kp ^ (-(2 * P.γ j)) * (volume.real (ball (0 : E) 1) * max (((K n : ℕ) : ℝ) ^ P.s⁻¹) Kp ^ d) := by
  set R := max (((K n : ℕ) : ℝ) ^ P.s⁻¹) Kp
  have hR : Kp ≤ R := le_max_right _ _
  have hJ := P.Jε_le_bSqP K n j h1 (le_max_left _ _ : ((K n : ℕ) : ℝ) ^ P.s⁻¹ ≤ R)
  have hnn : ∀ ω : E, 0 ≤ (1 + ‖ω‖) ^ (-(2 * P.γ j)) := fun ω => by positivity
  have hsplit : bSqP d (P.γ j) R ≤ bSqP d (P.γ j) Kp +
      ∫ ω in (closedAnnulus Kp R : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j)) := by
    rw [bSqP_eq, bSqP_eq]
    exact setIntegral_closedAnnulus_split_le volume hnn (integrableOn_wpow_closedAnnulus _ _ _ _) hKp hR
  have htail : (∫ ω in (closedAnnulus Kp R : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))) ≤
      Kp ^ (-(2 * P.γ j)) * (volume.real (ball (0 : E) 1) * R ^ d) := by
    have hfin : volume (closedAnnulus Kp R : Set E) < ⊤ :=
      (measure_mono (fun ω (hω : ω ∈ (closedAnnulus Kp R : Set E)) =>
        (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) R))).trans_lt measure_closedBall_lt_top
    have h2 : (∫ ω in (closedAnnulus Kp R : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))) ≤
        ∫ ω in (closedAnnulus Kp R : Set E), Kp ^ (-(2 * P.γ j)) := by
      refine setIntegral_mono_on (integrableOn_wpow_closedAnnulus _ _ _ _) (integrableOn_const hfin.ne)
        (closedAnnulus_measurableSet _ _) fun ω hω => ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hω.1]) (by linarith [P.γ_nonneg j])
    refine h2.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hR0 : 0 ≤ R := by linarith
    have hvb : volume.real (closedBall (0 : E) R) = volume.real (ball (0 : E) 1) * R ^ d := by
      rw [measureReal_def, Measure.addHaar_closedBall volume 0 hR0, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, mul_comm]; rfl
    rw [← hvb]
    exact measureReal_mono (fun ω (hω : ω ∈ (closedAnnulus Kp R : Set E)) =>
      (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) R)) measure_closedBall_lt_top.ne
  linarith

end MLEJets.Bridge.P1ScoreFamily
