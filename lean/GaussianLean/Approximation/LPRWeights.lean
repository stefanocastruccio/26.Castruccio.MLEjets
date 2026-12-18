import GaussianLean.Approximation.LocalPolynomial

/-!
# Local polynomial reproduction weights: Lemmas `gd-lem:lpr` and `lem:nllpr` (`tool_test.tex`, Construction 2 and 4)

Paper-shaped statements assembled from `GaussianLean.Approximation.LocalPolynomial`. Locations `t : J → ℝᵈ`
(a finite family, repetitions allowed), a measurable set `K₁` of centres; the weights are set to `0` for `x ∉ K₁`.
`D = dim π_m = #MultiIdx d m`, `V = |B(0,1)|`.

* `lpr`: (`gd-lem:lpr`) for `h`-separated locations whose `2h`-neighbourhoods cover `B(x, 4C_m h)` for `x ∈ K₁`
  (`C_m = markovConst d m`), the minimal-norm weights `lprWeight` with `r = 8 C_m h` are Borel, supported in `B(x,r)`,
  reproduce `π_m`, satisfy `∑_j |u_j(x)| ≤ C'_m := 2(1+16C_m)^d`, and (W4) with `κ = C'_m² (8C_m)^d V h^d`:
  `∑_j a_j(g)² ≤ κ ‖g‖₂²`; `lpr_count`: `h^d #{j' : |t_{j'} - t_j| ≤ ϱ} ≤ 3^d (h^d + ϱ^d)`.
* `nllpr`: (`lem:nllpr`) under Assumption `ass:nlregular`(ii) on `K₁` (`N_x ≥ c₁ n r^d`, `λ_min(G_x) ≥ c₁`), the weights
  `nllprWeight` are Borel, supported in `B(x,r)`, reproduce `π_m`, `|u_j| ≤ D/(c₁² n r^d)`, `∑_j |u_j| ≤ D/c₁`, and
  `∑_j a_j(g)² ≤ (D² V / c₁³) n⁻¹ ‖g‖₂²`; `nllpr_count`: (W4) counting part from Assumption `ass:nlregular`(i).

Not formalized: the low/high-frequency consequences (`gd-eq:low`, `gd-lem:high`), and the choice of `T'` as a maximal
separated subset (taken as hypotheses: separation and fill distance).
-/

open MeasureTheory GaussianLean Matrix

namespace GaussianLean

variable {d m : ℕ} {J : Type*} [Fintype J]

/-- **Lemma `gd-lem:lpr`** (local polynomial reproduction on a separated quasi-uniform set). -/
theorem lpr (t : J → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (hsep : ∀ i j, i ≠ j → h ≤ dist (t i) (t j)) (K₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hK₁ : MeasurableSet K₁)
    (hfill : ∀ x ∈ K₁, ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), ∃ j, dist (t j) y ≤ 2 * h) :
    let r := 2 * (4 * markovConst d m * h)
    let Cm := 2 * (1 + 16 * markovConst d m) ^ d
    let u : J → EuclideanSpace ℝ (Fin d) → ℝ := fun j => K₁.indicator fun x => lprWeight d m t r x j
    (∀ j, Measurable (u j)) ∧ (∀ j x, r < dist (t j) x → u j x = 0) ∧
    (∀ x, ∑ j, |u j x| ≤ Cm) ∧
    (∀ x ∈ K₁, ∀ f ∈ polyLe d m, ∑ j, u j x * f (t j) = f x) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → ℝ, MemLp g 2 volume →
      ∑ j, (∫ x, u j x * g x) ^ 2 ≤
        Cm * (8 * markovConst d m) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * Cm *
          h ^ d * ∫ x, g x ^ 2) := by
  intro r Cm u
  set C := markovConst d m
  have hC : 1 ≤ C := one_le_markovConst
  have hr : 0 < r := by positivity
  have hcard : ∀ x, ((ballIdx t r x).card : ℝ) ≤ (1 + 16 * C) ^ d := fun x => by
    have := card_ballIdx_le t hh hr.le hsep x
    have e : 2 * r / h = 16 * C := by simp only [r]; field_simp; ring
    rwa [e] at this
  have hsum : ∀ x, ∑ j, |u j x| ≤ Cm := by
    intro x
    by_cases hx : x ∈ K₁
    · simp only [u, Set.indicator_of_mem hx]
      have h1 := (lprWeight_spec (m := m) t x hh (hfill x hx)).2.2
      have ha : 1 ≤ (1 + 16 * C) ^ d := one_le_pow₀ (by linarith)
      have h2 : (∑ j, |lprWeight d m t r x j|) ^ 2 ≤ 4 * (1 + 16 * C) ^ d :=
        h1.trans (by linarith [hcard x])
      have h3 : 0 ≤ ∑ j, |lprWeight d m t r x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [Cm]
      nlinarith
    · simp only [u, Set.indicator_of_notMem hx, abs_zero, Finset.sum_const_zero]; positivity
  have hsupp : ∀ j x, r < dist (t j) x → u j x = 0 := by
    intro j x hjx
    by_cases hx : x ∈ K₁
    · simp only [u, Set.indicator_of_mem hx]; exact lprWeight_eq_zero hjx
    · simp [u, hx]
  have hmeas : ∀ j, Measurable (u j) := fun j => (measurable_lprWeight m t r j).indicator hK₁
  refine ⟨hmeas, hsupp, hsum, fun x hx f hf => ?_, fun g hg => ?_⟩
  · simp only [u, Set.indicator_of_mem hx]
    exact (lprWeight_spec t x hh (hfill x hx)).2.1 f hf
  · have hpt : ∀ j x, |u j x| ≤ Cm := fun j x =>
      (Finset.single_le_sum (f := fun j => |u j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (hsum x)
    have hball := fun j => integral_abs_le_of_ball (hmeas j) (t j) hr.le (hpt j)
      (fun x hx => hsupp j x hx)
    have hCm : 0 ≤ Cm := by positivity
    have hV : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measureReal_nonneg
    have hrd : r ^ d = (8 * C) ^ d * h ^ d := by rw [← mul_pow]; congr 1; simp only [r]; ring
    have := sum_sq_integral_le u g (A := Cm * (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
      (B := Cm) (by positivity) (fun j => (hmeas j).aestronglyMeasurable) (fun j => (hball j).1)
      (fun j => (hball j).2) hsum hg
    refine this.trans (le_of_eq ?_)
    rw [hrd]; ring

/-- **(W4), counting part, for `gd-lem:lpr`**: `h^d · #{j' : |t_{j'} - t_j| ≤ ϱ} ≤ 3^d (h^d + ϱ^d)`. -/
theorem lpr_count (t : J → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (hsep : ∀ i j, i ≠ j → h ≤ dist (t i) (t j)) (j : J) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    h ^ d * ((ballIdx t ϱ (t j)).card : ℝ) ≤ 3 ^ d * (h ^ d + ϱ ^ d) := by
  have h1 := card_ballIdx_le t hh hϱ hsep (t j)
  calc h ^ d * ((ballIdx t ϱ (t j)).card : ℝ) ≤ h ^ d * (1 + 2 * ϱ / h) ^ d := by gcongr
    _ = (h + 2 * ϱ) ^ d := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ 3 ^ d * (h ^ d + ϱ ^ d) := add_two_mul_pow_le hh.le hϱ d

/-- **Lemma `lem:nllpr`** (local polynomial reproduction with small weights). Hypotheses: Assumption
`ass:nlregular`(ii) for `x ∈ K₁`: `N_x ≥ c₁ n r^d` and `λ_min(G_x) ≥ c₁`, `G_x = N_x⁻¹ ∑ P((t-x)/r) P((t-x)/r)ᵀ`. -/
theorem nllpr (t : J → EuclideanSpace ℝ (Fin d)) {n r c₁ : ℝ} (hn : 0 < n) (hr : 0 < r) (hc₁ : 0 < c₁)
    (K₁ : Set (EuclideanSpace ℝ (Fin d))) (hK₁ : MeasurableSet K₁)
    (hN : ∀ x ∈ K₁, c₁ * n * r ^ d ≤ (ballIdx t r x).card)
    (hlam : ∀ x ∈ K₁, ∀ w : MultiIdx d m → ℝ, c₁ * (w ⬝ᵥ w) ≤
      ((ballIdx t r x).card : ℝ)⁻¹ * (w ⬝ᵥ (gramMat (scaledFeat d m t r x) (ballIdx t r x) *ᵥ w))) :
    let D : ℝ := Fintype.card (MultiIdx d m)
    let u : J → EuclideanSpace ℝ (Fin d) → ℝ := fun j => K₁.indicator fun x => nllprWeight d m t r x j
    (∀ j, Measurable (u j)) ∧ (∀ j x, r < dist (t j) x → u j x = 0) ∧
    (∀ j x, |u j x| ≤ D / (c₁ ^ 2 * n * r ^ d)) ∧ (∀ x, ∑ j, |u j x| ≤ D / c₁) ∧
    (∀ x ∈ K₁, ∀ f ∈ polyLe d m, ∑ j, u j x * f (t j) = f x) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → ℝ, MemLp g 2 volume →
      ∑ j, (∫ x, u j x * g x) ^ 2 ≤
        D ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / c₁ ^ 3 / n * ∫ x, g x ^ 2) := by
  intro D u
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hpos : ∀ x ∈ K₁, 0 < (ballIdx t r x).card := fun x hx => by
    have := hN x hx
    have : (0 : ℝ) < (ballIdx t r x).card := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  have hspec := fun x (hx : x ∈ K₁) => nllprWeight_spec (m := m) t x hr hc₁ (hpos x hx) (hlam x hx)
  have hsupp : ∀ j x, r < dist (t j) x → u j x = 0 := by
    intro j x hjx
    by_cases hx : x ∈ K₁
    · simp only [u, Set.indicator_of_mem hx]; exact (hspec x hx).1 j hjx
    · simp [u, hx]
  have hpt : ∀ j x, |u j x| ≤ D / (c₁ ^ 2 * n * r ^ d) := by
    intro j x
    by_cases hx : x ∈ K₁
    · simp only [u, Set.indicator_of_mem hx]
      refine ((hspec x hx).2.2.1 j).trans ?_
      have := hN x hx
      have h0 : 0 < c₁ * n * r ^ d := by positivity
      calc D / (c₁ * ((ballIdx t r x).card : ℝ)) ≤ D / (c₁ * (c₁ * n * r ^ d)) := by gcongr
        _ = D / (c₁ ^ 2 * n * r ^ d) := by ring
    · simp only [u, Set.indicator_of_notMem hx, abs_zero]; positivity
  have hsum : ∀ x, ∑ j, |u j x| ≤ D / c₁ := by
    intro x
    by_cases hx : x ∈ K₁
    · simp only [u, Set.indicator_of_mem hx]; exact (hspec x hx).2.2.2
    · simp only [u, Set.indicator_of_notMem hx, abs_zero, Finset.sum_const_zero]; positivity
  have hmeas : ∀ j, Measurable (u j) := fun j => (measurable_nllprWeight t r j).indicator hK₁
  refine ⟨hmeas, hsupp, hpt, hsum, fun x hx f hf => ?_, fun g hg => ?_⟩
  · simp only [u, Set.indicator_of_mem hx]; exact (hspec x hx).2.1 f hf
  · have hball := fun j => integral_abs_le_of_ball (hmeas j) (t j) hr.le (hpt j)
      (fun x hx => hsupp j x hx)
    have hV : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measureReal_nonneg
    have := sum_sq_integral_le u g
      (A := D / (c₁ ^ 2 * n * r ^ d) * (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
      (B := D / c₁) (by positivity) (fun j => (hmeas j).aestronglyMeasurable) (fun j => (hball j).1)
      (fun j => (hball j).2) hsum hg
    refine this.trans (le_of_eq ?_)
    field_simp

/-- **(W4), counting part, for `lem:nllpr`**: from Assumption `ass:nlregular`(i) (`#B(y,ϱ) ≤ C₁ n ϱ^d` for `ϱ ≥ r`),
`κ · #{j' : |t_{j'} - t_j| ≤ ϱ} ≤ κ' C₁ (ϱ^d + r^d)` with `κ = κ'/n`. -/
theorem nllpr_count (t : J → EuclideanSpace ℝ (Fin d)) {n r C₁ κ' : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hκ : 0 ≤ κ') (j : J)
    (hi : ∀ ϱ, r ≤ ϱ → ((ballIdx t ϱ (t j)).card : ℝ) ≤ C₁ * n * ϱ ^ d) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    κ' / n * ((ballIdx t ϱ (t j)).card : ℝ) ≤ κ' * C₁ * (ϱ ^ d + r ^ d) := by
  have hmono : ((ballIdx t ϱ (t j)).card : ℝ) ≤ ((ballIdx t (max ϱ r) (t j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk => by
      rw [mem_ballIdx] at hk ⊢; exact hk.trans (le_max_left _ _)
  have h1 := hmono.trans (hi (max ϱ r) (le_max_right _ _))
  have hC : 0 ≤ C₁ * n * max ϱ r ^ d := (Nat.cast_nonneg _).trans h1
  have hmax : max ϱ r ^ d ≤ ϱ ^ d + r ^ d := by
    rcases le_total ϱ r with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hϱ d]
    · rw [max_eq_left h]; linarith [pow_nonneg hr.le d]
  have hC₁ : 0 ≤ C₁ := by
    by_contra hneg; rw [not_le] at hneg
    have : 0 < max ϱ r ^ d := pow_pos (lt_max_of_lt_right hr) d
    nlinarith [mul_pos (mul_pos (neg_pos.mpr hneg) hn) this]
  calc κ' / n * ((ballIdx t ϱ (t j)).card : ℝ) ≤ κ' / n * (C₁ * n * max ϱ r ^ d) := by gcongr
    _ = κ' * C₁ * max ϱ r ^ d := by field_simp
    _ ≤ κ' * C₁ * (ϱ ^ d + r ^ d) := by gcongr

end GaussianLean
