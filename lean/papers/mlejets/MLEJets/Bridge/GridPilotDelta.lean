import MLEJets.Skeleton.Part3

/-!
# The pilot condition by the delta method (`supp/part3.tex`, `sec:onestep`, paragraph "The pilot")

"Otherwise the pilot is obtained from the spectral moment estimate `μ̃` of the basis coordinates `μ` by the delta
method, which preserves the coordinatewise rates if `ϑ` is a `C¹` function of `μ` on a convex neighbourhood `𝒪` of the
truth and `sup_{μ' ∈ 𝒪} Σ_k |∂ϑ_a/∂μ_k(μ')| D_{N,kk}^{-1/2} = O(Δ_{h,aa})` for every jet coordinate `a` … on the event
`μ̃ ∈ 𝒪`, of probability tending to one, the mean value theorem gives `|ϑ̃_a - ϑ_a| ≤ sup Σ_k |∂ϑ_a/∂μ_k| |μ̃_k - μ_k|
= O_P(Δ_{h,aa})`, as `μ̃_k - μ_k = O_P(D_{N,kk}^{-1/2})`."

* `delta_coord_bound` (deterministic): the mean value bound
  `|g_a(x) - g_a(μ₀)| ≤ (Σ_k |∂_kg_a| s_k) · Σ_k |x_k - μ₀_k|/s_k` along the segment in `𝒪`.
* **`P3OP_delta_pilot`**: from coordinate rates `(μ̃_k - μ_k)/s_{n,k} = O_P(1)`, `P(μ̃ ∉ 𝒪) → 0` and the weighted
  derivative bound `Σ_k |∂_kg_a(x)| s_{n,k} ≤ B Δ_{n,a}` on `𝒪`, the pilot `Δₙ⁻¹(g(μ̃) - g(μ₀))` is `O_P(1)`
  (`P3OP`, the pilot condition of `thm:onestep`).

General (no model). All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology GaussianLean.Skeleton

variable {K q : ℕ}

/-- A continuous linear functional on `ℝ^K` in coordinates. -/
lemma clm_apply_eq_sum (Lm : (Fin K → ℝ) →L[ℝ] ℝ) (v : Fin K → ℝ) :
    Lm v = ∑ k, v k * Lm (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (Pi.single k (v k) : Fin K → ℝ) = v k • Pi.single k 1 := by
    ext j; by_cases h : j = k
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [this, map_smul, smul_eq_mul]

/-- **The mean value bound of the delta method.** -/
theorem delta_coord_bound {O : Set (Fin K → ℝ)} (hO : Convex ℝ O) {μ0 x : Fin K → ℝ} (hμ0 : μ0 ∈ O) (hx : x ∈ O)
    (f : (Fin K → ℝ) → ℝ) (f' : (Fin K → ℝ) → (Fin K → ℝ) →L[ℝ] ℝ) (hf : ∀ y ∈ O, HasFDerivAt f (f' y) y)
    (s : Fin K → ℝ) (hs : ∀ k, 0 < s k) {C : ℝ} (hC : ∀ y ∈ O, ∑ k, |f' y (Pi.single k 1)| * s k ≤ C) :
    |f x - f μ0| ≤ C * ∑ k, |x k - μ0 k| / s k := by
  set R := ∑ k, |x k - μ0 k| / s k
  have hR : ∀ k, |x k - μ0 k| / s k ≤ R := fun k =>
    Finset.single_le_sum (f := fun k => |x k - μ0 k| / s k) (fun k _ => div_nonneg (abs_nonneg _) (hs k).le)
      (Finset.mem_univ k)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hs k).le
  set φ : ℝ → ℝ := fun t => f (μ0 + t • (x - μ0))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, μ0 + t • (x - μ0) ∈ O := fun t ht => by
    have := hO.add_smul_sub_mem hμ0 hx ht
    simpa using this
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (f' (μ0 + t • (x - μ0)) (x - μ0)) (Icc 0 1) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => μ0 + t • (x - μ0)) (x - μ0) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - μ0)).const_add μ0
    exact ((hf _ (hseg t ht)).comp_hasDerivAt t hl).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' (μ0 + t • (x - μ0)) (x - μ0)‖ ≤ C * R := by
    intro t ht
    set y := μ0 + t • (x - μ0)
    have hy := hseg t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs, clm_apply_eq_sum]
    calc |∑ k, (x - μ0) k * f' y (Pi.single k 1)| ≤ ∑ k, |(x - μ0) k * f' y (Pi.single k 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, (|f' y (Pi.single k 1)| * s k) * (|x k - μ0 k| / s k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, Pi.sub_apply]; field_simp [(hs k).ne']
      _ ≤ ∑ k, (|f' y (Pi.single k 1)| * s k) * R := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hR k) (mul_nonneg (abs_nonneg _) (hs k).le)
      _ = (∑ k, |f' y (Pi.single k 1)| * s k) * R := by rw [Finset.sum_mul]
      _ ≤ C * R := mul_le_mul_of_nonneg_right (hC y hy) hR0
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd 1 (right_mem_Icc.2 zero_le_one)
  simp only [φ, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, mul_one, Real.norm_eq_abs] at h
  exact h

/-- **The pilot condition by the delta method** (`sec:onestep`, "The pilot"): coordinate rates
`(μ̃_{n,k} - μ₀_k)/s_{n,k} = O_P(1)` (`s_{n,k} = D_{N,kk}^{-1/2}`, the companion's Theorem 5), `P(μ̃ₙ ∉ 𝒪) → 0`, `g`
differentiable on the convex `𝒪 ∋ μ₀`, and `Σ_k |∂_kg_a(x)| s_{n,k} ≤ B Δ_{n,a}` on `𝒪` for large `n` give
`Δₙ⁻¹(g(μ̃ₙ) - g(μ₀)) = O_P(1)`. -/
theorem P3OP_delta_pilot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μt : ℕ → Ω → (Fin K → ℝ)) (μ0 : Fin K → ℝ) (s : ℕ → Fin K → ℝ) (hs : ∀ n k, 0 < s n k)
    (hrate : ∀ k, P3OP P (fun n ω => (μt n ω k - μ0 k) / s n k))
    {O : Set (Fin K → ℝ)} (hO : Convex ℝ O) (hμ0 : μ0 ∈ O)
    (hin : ∀ ε > 0, ∀ᶠ n in atTop, P {ω | μt n ω ∉ O} ≤ ENNReal.ofReal ε)
    (g : (Fin K → ℝ) → Fin q → ℝ) (g' : (Fin K → ℝ) → Fin q → (Fin K → ℝ) →L[ℝ] ℝ)
    (hg : ∀ x ∈ O, ∀ a, HasFDerivAt (fun y => g y a) (g' x a) x)
    (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ n a, 0 < Δ n a) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∀ x ∈ O, ∀ a, ∑ k, |g' x a (Pi.single k 1)| * s n k ≤ B * Δ n a) :
    P3OP P (fun n ω => (WithLp.toLp 2 (fun a => (Δ n a)⁻¹ * (g (μt n ω) a - g μ0 a)) :
      EuclideanSpace ℝ (Fin q))) := by
  intro ε hε
  set ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  choose Kk hKk using fun k => hrate k ε' hε'
  set S := ∑ k, max (Kk k) 0
  refine ⟨q * (|B| * S), ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ k, P {ω | Kk k < ‖(μt n ω k - μ0 k) / s n k‖} ≤ ENNReal.ofReal ε' :=
    eventually_all.2 hKk
  filter_upwards [hall, hin ε' hε', hB] with n hn hnO hnB
  -- the bad event
  have hsub : {ω | q * (|B| * S) < ‖(WithLp.toLp 2 (fun a => (Δ n a)⁻¹ * (g (μt n ω) a - g μ0 a)) :
      EuclideanSpace ℝ (Fin q))‖} ⊆
      {ω | μt n ω ∉ O} ∪ ⋃ k ∈ (Finset.univ : Finset (Fin K)), {ω | Kk k < ‖(μt n ω k - μ0 k) / s n k‖} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, Finset.mem_univ, true_and, not_or, not_exists, not_lt] at hc
    obtain ⟨hO', hk⟩ := hc
    have hO'' : μt n ω ∈ O := not_not.1 hO'
    have hRS : ∑ k, |μt n ω k - μ0 k| / s n k ≤ S := Finset.sum_le_sum fun k _ => by
      have := hk k trivial
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs n k)] at this
      exact this.trans (le_max_left _ _)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => le_max_right _ _
    have hcoord : ∀ a, |(Δ n a)⁻¹ * (g (μt n ω) a - g μ0 a)| ≤ |B| * S := by
      intro a
      have h1 := delta_coord_bound hO hμ0 hO'' (fun y => g y a) (fun y => g' y a) (fun y hy => hg y hy a) (s n)
        (hs n) (fun y hy => hnB y hy a)
      rw [abs_mul, abs_inv, abs_of_pos (hΔ n a)]
      rw [inv_mul_le_iff₀ (hΔ n a)]
      calc |g (μt n ω) a - g μ0 a| ≤ B * Δ n a * ∑ k, |μt n ω k - μ0 k| / s n k := h1
        _ ≤ |B| * Δ n a * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self B) (hΔ n a).le) hRS
            (Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hs n k).le)
            (mul_nonneg (abs_nonneg B) (hΔ n a).le)
        _ = Δ n a * (|B| * S) := by ring
    have hnorm : ‖(WithLp.toLp 2 (fun a => (Δ n a)⁻¹ * (g (μt n ω) a - g μ0 a)) : EuclideanSpace ℝ (Fin q))‖ ≤
        q * (|B| * S) := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ a, ‖(WithLp.toLp 2 (fun a => (Δ n a)⁻¹ * (g (μt n ω) a - g μ0 a)) :
          EuclideanSpace ℝ (Fin q)) a‖ ^ 2 ≤ (∑ _a : Fin q, |B| * S) ^ 2 := by
        refine (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _).trans ?_
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => norm_nonneg _)
          (Finset.sum_le_sum fun a _ => by simpa [Real.norm_eq_abs] using hcoord a) 2
      calc √(∑ a, _) ≤ √((∑ _a : Fin q, |B| * S) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = q * (|B| * S) := by
          rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity)]
          simp
    exact absurd hω (not_lt.2 hnorm)
  calc P _ ≤ P ({ω | μt n ω ∉ O} ∪ ⋃ k ∈ (Finset.univ : Finset (Fin K)),
        {ω | Kk k < ‖(μt n ω k - μ0 k) / s n k‖}) := measure_mono hsub
    _ ≤ P {ω | μt n ω ∉ O} + ∑ k : Fin K, P {ω | Kk k < ‖(μt n ω k - μ0 k) / s n k‖} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal ε' + ∑ _k : Fin K, ENNReal.ofReal ε' :=
        add_le_add hnO (Finset.sum_le_sum fun k _ => hn k)
    _ = ENNReal.ofReal ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hε'.le (by positivity)]
        congr 1
        simp only [ε']
        field_simp
        ring

end MLEJets.Bridge
