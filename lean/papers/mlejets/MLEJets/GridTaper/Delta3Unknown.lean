import AsymptoticStats.Rates.DeltaMethod
import AsymptoticStats.Rates.Slutsky
/-!
# A three-coordinate delta method for a ratio, with a log-recentred leading coordinate (general)

Setting (companion Theorem 5(b), unknown smoothness). An estimator `x = (x₀, x₁, x₂)` of `θ = (θ₀, θ₁, θ₂)` is
asymptotically normal only after recentring its first coordinate:
`θ̂^c = (x₀ − 2x₀(x₂ − θ₂)L_N, x₁, x₂)` satisfies `diag(√d_N)(θ̂^c − θ) ⇒ Z ~ N(0, S)`.
For the ratio `g(x) = a − x₁/(x₂x₀)` and the rate `s_N = √d_{N,1}` of the middle coordinate, if
`d_{N,1}/d_{N,0} → 0`, `d_{N,1}/d_{N,2} → 0` and `d_{N,1}L_N²/d_{N,2} → 0`, `L_N²/d_{N,2} → 0`, then

  `s_N (g(x) − g(θ)) ⇒ N(0, S₁₁/(θ₂θ₀)²)`:

the recentring of `x₀` (of order `L_N/√d_{N,2}`) does not affect the ratio to first order.

* `tendstoInProb_of_eq_of_small`: `Y = X` off `{|R| ≥ 1/2}`, `X → c`, `R → 0` in probability give `Y → c`.
* `tendstoInProb_coord_of_clt`: coordinates of a diagonally normalized CLT converge in probability.
* `hasGradientAt_ratio3`: the gradient of `g`.
* **`delta3_recentred`**: the statement above.

General. No `sorry`, no `axiom`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Asymptotics
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace AsymptoticStats.Delta3

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- `Y = X` wherever `|R| < 1/2`; if `X → c` and `R → 0` in probability then `Y → c`. -/
theorem tendstoInProb_of_eq_of_small {X Y R : ∀ N, Ω N → ℝ} {c : ℝ}
    (hX : TendstoInProb P atTop X c) (hR : TendstoInProb P atTop R 0)
    (h : ∀ N ω, |R N ω| < 1 / 2 → Y N ω = X N ω) : TendstoInProb P atTop Y c := by
  intro ε hε
  have hs := (hX ε hε).add (hR (1 / 2) (by norm_num))
  rw [add_zero] at hs
  refine tendsto_zero_of_eventually_le hs (Eventually.of_forall fun N => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_cases hr : |R N ω| < 1 / 2
  · left; rwa [← h N ω hr]
  · right; simpa [Real.norm_eq_abs] using (not_lt.1 hr)

/-- A deterministic coefficient tending to `0` times an `O_P(1)` sequence tends to `0` in probability. -/
theorem tendstoInProb_coef_mul {V W : ∀ N, Ω N → ℝ} {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 0))
    (hV : IsBigOP P atTop V 1) (hW : ∀ᶠ N in atTop, ∀ ω, |W N ω| ≤ |k N| * |V N ω|) :
    TendstoInProb P atTop W 0 := by
  have hk' : IsLittleOP P atTop (fun N (_ : Ω N) => k N) 1 :=
    isLittleOP_of_isLittleO (f := k) ((isLittleO_one_iff ℝ).mpr hk)
  have := hk'.of_norm_le_mul hV 1 (W := W) (hW.mono fun N h ω => by
    simpa [Real.norm_eq_abs, one_mul] using h ω)
  rw [tendstoInProb_zero_iff]
  simpa using this

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma toEuclideanCLM_diagonal_apply (f : n → ℝ) (v : EuclideanSpace ℝ n) (j : n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal f) v j = f j * v j := by
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec_diagonal]

/-- The coordinates of a diagonally normalized CLT are `O_P(1)`. -/
theorem isBigOP_coord_of_clt {θh : ∀ N, Ω N → EuclideanSpace ℝ n} {θ : EuclideanSpace ℝ n}
    {d : ℕ → n → ℝ} {Z : Ω' → EuclideanSpace ℝ n}
    (hY : TendstoInDistribution (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => Real.sqrt (d N j)) (θh N ω - θ)) atTop Z P P') (j : n) :
    IsBigOP P atTop (fun N ω => Real.sqrt (d N j) * (θh N ω j - θ j)) 1 := by
  have h := AsymptoticStats.TendstoInDistribution.isBigOP_one
    (AsymptoticStats.TendstoInDistribution.continuous_comp' (g := fun v : EuclideanSpace ℝ n => v j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous hY)
  refine h.congr_norm (Eventually.of_forall fun N ω => ?_)
  rw [toEuclideanCLM_diagonal_apply]
  simp

/-- The coordinates of a diagonally normalized CLT with diverging norming converge in probability. -/
theorem tendstoInProb_coord_of_clt {θh : ∀ N, Ω N → EuclideanSpace ℝ n} {θ : EuclideanSpace ℝ n}
    {d : ℕ → n → ℝ} {Z : Ω' → EuclideanSpace ℝ n}
    (hY : TendstoInDistribution (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => Real.sqrt (d N j)) (θh N ω - θ)) atTop Z P P') (j : n)
    (hd : Tendsto (fun N => d N j) atTop atTop) :
    TendstoInProb P atTop (fun N ω => θh N ω j) (θ j) := by
  have hk : Tendsto (fun N => (Real.sqrt (d N j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hd)
  have h := tendstoInProb_coef_mul (W := fun N ω => θh N ω j - θ j) hk (isBigOP_coord_of_clt hY j) ?_
  · have := h.add (tendstoInProb_const (P := P) (l := atTop) (θ j))
    simpa using this
  · filter_upwards [hd.eventually_gt_atTop 0] with N hN ω
    have hs : 0 < Real.sqrt (d N j) := Real.sqrt_pos.2 hN
    rw [abs_inv, abs_of_pos hs, abs_mul, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-! ### The ratio map -/

/-- `g(x) = a − x₁/(x₂x₀)` on `ℝ³`. -/
def ratio3 (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := a - x 1 / (x 2 * x 0)

/-- Its gradient at `θ`. -/
def ratio3Grad (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![θ 1 / (θ 2 * θ 0 ^ 2), -(1 / (θ 2 * θ 0)), θ 1 / (θ 2 ^ 2 * θ 0)]

theorem hasGradientAt_ratio3 (a : ℝ) {θ : EuclideanSpace ℝ (Fin 3)} (h0 : θ 0 ≠ 0) (h2 : θ 2 ≠ 0) :
    HasGradientAt (ratio3 a) (ratio3Grad θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 2 * x 0)
      (θ 2 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hne : θ 2 * θ 0 ≠ 0 := mul_ne_zero h2 h0
  have hinv := (hasFDerivAt_inv hne).comp θ hp
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hm := (h1.mul hinv).const_sub a
  refine hm.congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext x
    simp [ratio3Grad, Fin.sum_univ_three, PiLp.inner_apply]
    field_simp
    ring
  · simp [ratio3, div_eq_mul_inv]

theorem continuous_ratio3 (a : ℝ) : Measurable (ratio3 a) := by
  unfold ratio3
  have hc : ∀ j : Fin 3, Measurable fun x : EuclideanSpace ℝ (Fin 3) => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  exact measurable_const.sub ((hc 1).div ((hc 2).mul (hc 0)))

theorem measurable_ratio3' (a : ℝ) : Measurable (ratio3 a) := continuous_ratio3 a

/-- **Three-coordinate delta method with a log-recentred leading coordinate** (general). -/
theorem delta3_recentred (a : ℝ) {θ : EuclideanSpace ℝ (Fin 3)} (h0 : θ 0 ≠ 0) (h2 : θ 2 ≠ 0)
    {θc : ∀ N, Ω N → EuclideanSpace ℝ (Fin 3)} {x : ∀ N, Ω N → Fin 3 → ℝ} {d : ℕ → Fin 3 → ℝ} {L : ℕ → ℝ}
    (hd : ∀ j, Tendsto (fun N => d N j) atTop atTop)
    (h10 : Tendsto (fun N => d N 1 / d N 0) atTop (𝓝 0))
    (h12 : Tendsto (fun N => d N 1 / d N 2) atTop (𝓝 0))
    (hL1 : Tendsto (fun N => d N 1 * L N ^ 2 / d N 2) atTop (𝓝 0))
    (hL2 : Tendsto (fun N => L N ^ 2 / d N 2) atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hY : TendstoInDistribution (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => Real.sqrt (d N j)) (θc N ω - θ)) atTop Z P P')
    (hθm : ∀ N, AEMeasurable (θc N) (P N))
    (hxm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (x N ω) : EuclideanSpace ℝ (Fin 3))) (P N))
    (hrel0 : ∀ N ω, θc N ω 0 = x N ω 0 - 2 * x N ω 0 * (x N ω 2 - θ 2) * L N)
    (hrel1 : ∀ N ω, θc N ω 1 = x N ω 1) (hrel2 : ∀ N ω, θc N ω 2 = x N ω 2) :
    ∃ W : Ω' → ℝ, TendstoInDistribution (fun N ω => Real.sqrt (d N 1) *
        (ratio3 a (WithLp.toLp 2 (x N ω)) - ratio3 a θ)) atTop W P P' ∧
      HasLaw W (gaussianReal 0 (S 1 1 / (θ 2 * θ 0) ^ 2).toNNReal) P' := by
  classical
  -- the delta method for `g(θ̂^c)`
  have hs : ∀ j, Tendsto (fun N => Real.sqrt (d N 1) / Real.sqrt (d N j)) atTop (𝓝 (![0, 1, 0] j)) := by
    intro j
    fin_cases j
    · show Tendsto (fun N => Real.sqrt (d N 1) / Real.sqrt (d N 0)) atTop (𝓝 0)
      have := h10.sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr' ?_
      filter_upwards [(hd 0).eventually_gt_atTop 0] with N hN
      rw [Real.sqrt_div' _ hN.le]
    · show Tendsto (fun N => Real.sqrt (d N 1) / Real.sqrt (d N 1)) atTop (𝓝 1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hd 1).eventually_gt_atTop 0] with N hN
      rw [div_self (Real.sqrt_pos.2 hN).ne']
    · show Tendsto (fun N => Real.sqrt (d N 1) / Real.sqrt (d N 2)) atTop (𝓝 0)
      have := h12.sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr' ?_
      filter_upwards [(hd 2).eventually_gt_atTop 0] with N hN
      rw [Real.sqrt_div' _ hN.le]
  have hgm : ∀ N, AEMeasurable (fun ω => ratio3 a (θc N ω)) (P N) := fun N =>
    (continuous_ratio3 a).comp_aemeasurable (hθm N)
  have H := delta_method_diagonal_gaussian (θhat := θc) (θ := θ) (hasGradientAt_ratio3 a h0 h2) hd hs hS hZ
    hY hgm
  -- the remainder
  have hV2 := isBigOP_coord_of_clt hY 2
  have hc : ∀ j, TendstoInProb P atTop (fun N ω => θc N ω j) (θ j) := fun j =>
    tendstoInProb_coord_of_clt hY j (hd j)
  have hr : TendstoInProb P atTop (fun N ω => 2 * L N * (x N ω 2 - θ 2)) 0 := by
    refine tendstoInProb_coef_mul (k := fun N => 2 * Real.sqrt (L N ^ 2 / d N 2)) ?_ hV2 ?_
    · have := (hL2.sqrt).const_mul 2
      simpa using this
    · filter_upwards [(hd 2).eventually_gt_atTop 0] with N hN ω
      have hs2 : 0 < Real.sqrt (d N 2) := Real.sqrt_pos.2 hN
      rw [hrel2, Real.sqrt_div' _ hN.le, Real.sqrt_sq_eq_abs]
      refine le_of_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_abs, abs_of_pos hs2, abs_two]
      field_simp
  have hQ : TendstoInProb P atTop (fun N ω => Real.sqrt (d N 1) * (2 * L N * (x N ω 2 - θ 2))) 0 := by
    refine tendstoInProb_coef_mul (k := fun N => 2 * Real.sqrt (d N 1 * L N ^ 2 / d N 2)) ?_ hV2 ?_
    · have := (hL1.sqrt).const_mul 2
      simpa using this
    · filter_upwards [(hd 2).eventually_gt_atTop 0, (hd 1).eventually_gt_atTop 0] with N hN hN1 ω
      have hs2 : 0 < Real.sqrt (d N 2) := Real.sqrt_pos.2 hN
      rw [hrel2, Real.sqrt_div' _ hN.le, Real.sqrt_mul hN1.le, Real.sqrt_sq_eq_abs]
      refine le_of_eq ?_
      simp only [abs_mul, abs_div, abs_abs, abs_two, abs_of_pos hs2, abs_of_nonneg (Real.sqrt_nonneg _)]
      field_simp
  have hq : TendstoInProb P atTop (fun N ω => θc N ω 1 / (θc N ω 2 * θc N ω 0)) (θ 1 / (θ 2 * θ 0)) :=
    ((hc 0).prodMk ((hc 1).prodMk (hc 2))).continuousAt_comp
      (g := fun p : ℝ × ℝ × ℝ => p.2.1 / (p.2.2 * p.1))
      (ContinuousAt.div (continuous_fst.comp continuous_snd).continuousAt
        ((continuous_snd.comp continuous_snd).continuousAt.mul continuous_fst.continuousAt) (mul_ne_zero h2 h0))
  have hQq := hQ.smul hq
  simp only [smul_eq_mul, zero_mul] at hQq
  have hrem : TendstoInProb P atTop (fun N ω =>
      Real.sqrt (d N 1) * (ratio3 a (WithLp.toLp 2 (x N ω)) - ratio3 a θ) -
        Real.sqrt (d N 1) * (ratio3 a (θc N ω) - ratio3 a θ)) 0 := by
    refine tendstoInProb_of_eq_of_small hQq hr fun N ω ht => ?_
    simp only [ratio3, hrel0, hrel1, hrel2]
    have e : x N ω 0 - 2 * x N ω 0 * (x N ω 2 - θ 2) * L N = x N ω 0 * (1 - 2 * L N * (x N ω 2 - θ 2)) := by
      ring
    rw [e]
    have h1t : 1 - 2 * L N * (x N ω 2 - θ 2) ≠ 0 := by
      intro h; rw [abs_lt] at ht; linarith
    by_cases hu : x N ω 0 = 0
    · simp [hu]
    by_cases hv : x N ω 2 = 0
    · simp [hv]
    simp only [WithLp.ofLp_toLp, PiLp.toLp_apply]
    field_simp
    ring
  have hYm : ∀ N, AEMeasurable (fun ω => Real.sqrt (d N 1) *
      (ratio3 a (WithLp.toLp 2 (x N ω)) - ratio3 a θ)) (P N) := fun N =>
    (((continuous_ratio3 a).comp_aemeasurable (hxm N)).sub_const _).const_mul _
  refine ⟨_, tendstoInDistribution_of_tendstoInProb_sub H.1 hrem hYm, ?_⟩
  convert H.2 using 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.diagonal_apply, ratio3Grad]
  field_simp

end AsymptoticStats.Delta3
