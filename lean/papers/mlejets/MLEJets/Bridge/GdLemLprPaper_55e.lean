import GaussianLean.Approximation.LPRSeparated
import MLEJets.LowerTraceLink

/-!
# `gd-lem:lpr`, faithful paper form

Paper: `supp/tool_test.tex`, paragraph "Weights on a separated subset" and Lemma `gd-lem:lpr`: compacts `K₁ ⊂ K₂` with
`dist(K₁, ∂K₂) > 0`, `h = h_n(K₂) = sup_{x∈K₂} min_j |x - t_j|`, `T' ⊂ T_n ∩ K₂^+` a maximal set of distinct locations
with `|t - t'| ≥ h`, one observation assigned to each `t ∈ T'`; then the properties of `T'` and the weights.

* `IsMaxSep_55e h K t e`: the points `t (e i)`, `i : Fin k`, are pairwise distinct (one observation `e i` for each) and
  their set `T'` is maximal, for inclusion, among the subsets of `T_n ∩ K^+` (`K^+` the closed `h`-neighbourhood of
  `K`) that are `h`-separated. This is Mathlib's `Maximal` on `Set E`, no reformulation.
* **`gd_lem_lpr_paper_55e`**: `δ > 0` depends on `K₁`, `K₂` only, and is chosen before the degree `m`, the number `n` of
  observations, the design `t` and the scale `h` (P-1); for every `h > 0` with `r = 2h/c_m ≤ δ` and `h_n(K₂) ≤ h`:
  a maximal `T'` exists, and for EVERY maximal `T'` (P-2): fill distance `≤ 2h` on `K₂`, separation `≥ h`,
  `N(x,ϱ) ≤ (1+2ϱ/h)^d`, `B(x,r) ⊂ K₂` for `x ∈ K₁`, and the weights with all their properties and (W1)-(W4),
  `κ = κ_m h^d`. The constants `c_m = 1/(4 C'_m)` (`lprcm_55e`), `C_m = lprCm`, `lprCW`, `κ_m = lprKappa` depend on
  `d` and `m` only. Repeated locations are allowed in `t`.
* `premises_eventually_55e` (the premises are satisfiable, for the paper's own `h`): for every design satisfying
  `ass:design` on `D ⊃ K₂` and `h = h_n(K₂)` (`Part1Lower.fillDist`), all premises hold for all large `n`.
* **`gd_lem_lpr_design_55e`**: hence along `T_n`, with `h = h_n(K₂)` exactly, the conclusions hold for all large `n`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.LprR55e

open MeasureTheory GaussianLean Filter Topology Set

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `T' = {t (e i)}` is a maximal `h`-separated set of distinct locations of `T_n ∩ K^+`, with one observation `e i`
assigned to each. -/
structure IsMaxSep_55e {n k : ℕ} (h : ℝ) (K : Set E) (t : Fin n → E) (e : Fin k → Fin n) : Prop where
  /-- one observation for each location of `T'` -/
  inj : Function.Injective fun i => t (e i)
  /-- `T'` is maximal among the `h`-separated subsets of `T_n ∩ K^+` -/
  maximal : Maximal (fun A : Set E => A ⊆ range t ∩ Metric.cthickening h K ∧ A.Pairwise fun a b => h ≤ dist a b)
    (range fun i => t (e i))

/-- The constant `c_m > 0` of the lemma; `r = 2h/c_m`. -/
def lprcm_55e (d m : ℕ) : ℝ := 1 / (4 * markovConst d m)

lemma lprcm_pos_55e (m : ℕ) : 0 < lprcm_55e d m := by
  have := one_le_markovConst (d := d) (m := m)
  unfold lprcm_55e; positivity

lemma radius_eq_55e (m : ℕ) (h : ℝ) : 2 * h / lprcm_55e d m = 2 * (4 * markovConst d m * h) := by
  have := one_le_markovConst (d := d) (m := m)
  unfold lprcm_55e; field_simp

namespace IsMaxSep_55e

variable {n k : ℕ} {h : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))} {t : Fin n → EuclideanSpace ℝ (Fin d)} {e : Fin k → Fin n}

lemma mem (H : IsMaxSep_55e h K t e) (i : Fin k) : t (e i) ∈ Metric.cthickening h K :=
  (H.maximal.prop.1 ⟨i, rfl⟩).2

lemma sep (H : IsMaxSep_55e h K t e) (i j : Fin k) (hij : i ≠ j) : h ≤ dist (t (e i)) (t (e j)) :=
  H.maximal.prop.2 ⟨i, rfl⟩ ⟨j, rfl⟩ fun h' => hij (H.inj h')

/-- Maximality: every observed location of `K^+` is closer than `h` to `T'`. -/
lemma cover (hh : 0 < h) (H : IsMaxSep_55e h K t e) (j : Fin n) (hj : t j ∈ Metric.cthickening h K) :
    ∃ i, dist (t (e i)) (t j) < h := by
  by_contra hcon
  push Not at hcon
  have hP : insert (t j) (range fun i => t (e i)) ⊆ range t ∩ Metric.cthickening h K ∧
      (insert (t j) (range fun i => t (e i))).Pairwise fun a b => h ≤ dist a b := by
    refine ⟨insert_subset ⟨⟨j, rfl⟩, hj⟩ H.maximal.prop.1, ?_⟩
    intro a ha b hb hab
    rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨i', rfl⟩
    · exact absurd rfl hab
    · rw [dist_comm]; exact hcon i'
    · exact hcon i
    · exact H.maximal.prop.2 ⟨i, rfl⟩ ⟨i', rfl⟩ hab
  obtain ⟨i, hi⟩ := H.maximal.le_of_ge hP (subset_insert _ _) (mem_insert _ _)
  have := hcon i
  simp only at hi
  rw [hi, dist_self] at this
  linarith

/-- The covering property and separation give maximality. -/
lemma of_cover (hh : 0 < h) (hmem : ∀ i, t (e i) ∈ Metric.cthickening h K)
    (hsep : ∀ i j, i ≠ j → h ≤ dist (t (e i)) (t (e j)))
    (hcov : ∀ j, t j ∈ Metric.cthickening h K → ∃ i, dist (t (e i)) (t j) < h) : IsMaxSep_55e h K t e := by
  refine ⟨fun i j hij => ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · by_contra hne
    have h1 := hsep i j hne
    simp only at hij
    rw [hij, dist_self] at h1; linarith
  · rintro _ ⟨i, rfl⟩; exact ⟨⟨e i, rfl⟩, hmem i⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hsep i j fun h' => hij (by rw [h'])
  · rintro A ⟨hA1, hA2⟩ hle y hy
    obtain ⟨⟨j, rfl⟩, hj⟩ := hA1 hy
    obtain ⟨i, hi⟩ := hcov j hj
    by_contra hnot
    have hne : t (e i) ≠ t j := fun h' => hnot ⟨i, h'⟩
    exact absurd (hA2 (hle ⟨i, rfl⟩) hy hne) (not_le.2 hi)

end IsMaxSep_55e

/-- A maximal `h`-separated subset exists. -/
theorem exists_isMaxSep_55e {n : ℕ} {h : ℝ} (hh : 0 < h) (K : Set E) (t : Fin n → E) :
    ∃ (k : ℕ) (e : Fin k → Fin n), IsMaxSep_55e h K t e := by
  classical
  obtain ⟨k, e', -, hsep, hcov⟩ :=
    exists_maximal_separated (fun j : {j : Fin n // t j ∈ Metric.cthickening h K} => t j.1) hh
  exact ⟨k, fun i => (e' i).1, .of_cover hh (fun i => (e' i).2) hsep fun j hj => hcov ⟨j, hj⟩⟩

open scoped Classical in
/-- The conclusions of `gd-lem:lpr` (and of the paragraph before it) for a separated set `T' = {t (e i)}`: weights
`u i = u_{t(e i)}` with support radius `r = 2h/c_m`. -/
def LprConcl_55e (m : ℕ) (K₁ K₂ : Set E) (h : ℝ) {n k : ℕ} (t : Fin n → E) (e : Fin k → Fin n) : Prop :=
  -- `T'` has fill distance at most `2h` on `K₂`, separation at least `h`, and `N(x,ϱ) ≤ (1+2ϱ/h)^d`
  (∀ y ∈ K₂, ∃ i, dist (t (e i)) y ≤ 2 * h) ∧
  (∀ i i', i ≠ i' → h ≤ dist (t (e i)) (t (e i'))) ∧
  (∀ (x : E) (ϱ : ℝ), 0 ≤ ϱ → ((ballIdx (fun i => t (e i)) ϱ x).card : ℝ) ≤ (1 + 2 * ϱ / h) ^ d) ∧
  -- `B(x, r) ⊂ K₂`
  (∀ x ∈ K₁, Metric.closedBall x (2 * h / lprcm_55e d m) ⊆ K₂) ∧
  -- the weights
  ∃ u : Fin k → E → ℝ, (∀ i, Measurable (u i)) ∧
    (∀ i x, 2 * h / lprcm_55e d m < dist (t (e i)) x → u i x = 0) ∧
    (∀ x, ∑ i, |u i x| ≤ lprCm d m) ∧
    (∀ x ∈ K₁, ∀ f ∈ polyLe d m, ∑ i, u i x * f (t (e i)) = f x) ∧
    (∀ g : E → ℝ, MemLp g 2 volume →
      ∑ i, (∫ x, u i x * g x) ^ 2 ≤ lprKappa d m * h ^ d * ∫ x, g x ^ 2) ∧
    -- (W1)-(W4) with `κ = κ_m h^d` (complex `g`)
    Taper.IsLPRWeights (fun i => t (e i)) u K₁ h (lprCW d m) (lprKappa d m * h ^ d) m

/-- **`gd-lem:lpr`, paper form** (see the module docstring): `δ` depends on `K₁`, `K₂` only; every maximal `T'`. -/
theorem gd_lem_lpr_paper_55e (K₁ K₂ : Set E) (hK₁ : IsCompact K₁) (hsub : K₁ ⊆ interior K₂) :
    ∃ δ > (0 : ℝ), ∀ (m n : ℕ) (t : Fin n → E) (h : ℝ), 0 < h → 2 * h / lprcm_55e d m ≤ δ →
      (∀ y ∈ K₂, ∃ j, dist (t j) y ≤ h) →
      (∃ (k : ℕ) (e : Fin k → Fin n), IsMaxSep_55e h K₂ t e) ∧
      ∀ (k : ℕ) (e : Fin k → Fin n), IsMaxSep_55e h K₂ t e → LprConcl_55e m K₁ K₂ h t e := by
  classical
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hK₁ hsub
  refine ⟨δ, hδ, fun m n t h hh hsmall hfill => ⟨exists_isMaxSep_55e hh K₂ t, fun k e H => ?_⟩⟩
  have hC := one_le_markovConst (d := d) (m := m)
  have hball2 : ∀ x ∈ K₁, Metric.closedBall x (2 * h / lprcm_55e d m) ⊆ K₂ := fun x hx =>
    (Metric.closedBall_subset_closedBall hsmall).trans (hball x hx)
  have hfill2 : ∀ y ∈ K₂, ∃ i, dist (t (e i)) y ≤ 2 * h := by
    intro y hy
    obtain ⟨j, hj⟩ := hfill y hy
    obtain ⟨i, hi⟩ := H.cover hh j (Metric.mem_cthickening_of_dist_le _ _ _ _ hy hj)
    exact ⟨i, (dist_triangle _ (t j) _).trans (by linarith)⟩
  have hfillB : ∀ x ∈ K₁, ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), ∃ i, dist (t (e i)) y ≤ 2 * h :=
    fun x hx y hy => hfill2 y (hball2 x hx (by
      rw [radius_eq_55e]; exact Metric.closedBall_subset_closedBall (by nlinarith) hy))
  have hK₁m : MeasurableSet K₁ := hK₁.isClosed.measurableSet
  obtain ⟨hmeas, hsupp, hsum, hrep, hbes⟩ := lpr (m := m) (fun i => t (e i)) hh H.sep K₁ hK₁m hfillB
  refine ⟨hfill2, H.sep, fun x ϱ hϱ => card_ballIdx_le (fun i => t (e i)) hh hϱ H.sep x, hball2, _, hmeas, ?_, hsum, hrep,
    fun g hg => (hbes g hg).trans (le_of_eq ?_), isLPRWeights_lpr m (fun i => t (e i)) hh H.sep K₁ hK₁m hfillB⟩
  · intro i x hx
    rw [radius_eq_55e] at hx; exact hsupp i x hx
  · simp only [lprKappa, lprCm]

/-- **The premises hold for the paper's `h = h_n(K₂)`** and all large `n`, for every design with `ass:design`. -/
theorem premises_eventually_55e (hd : 0 < d) {D : Set E} {x : ∀ n, Fin n → E} (hdes : Part1Lower.AssDesign D x)
    {K₂ : Set E} (hK₂ : IsCompact K₂) (hK₂D : K₂ ⊆ interior D) (hne : (interior K₂).Nonempty) (m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 < Part1Lower.fillDist K₂ (x n) ∧ 2 * Part1Lower.fillDist K₂ (x n) / lprcm_55e d m ≤ δ ∧
      ∀ y ∈ K₂, ∃ j, dist (x n j) y ≤ Part1Lower.fillDist K₂ (x n) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial E := inferInstance
  obtain ⟨oh, hoh, hev⟩ := hdes K₂ hK₂ hK₂D
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc' : (0 : ℝ) < 1 / (2 * d) := by positivity
  have hexp : ∀ᶠ n in atTop, oh n < 1 / (2 * d) := (tendsto_order.1 hoh).2 _ hc'
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc').comp tendsto_natCast_atTop_atTop
  have hcm := lprcm_pos_55e (d := d) m
  have hsm := (tendsto_order.1 hsmall).2 (δ * lprcm_55e d m / 2) (by positivity)
  filter_upwards [hev, hexp, hsm, eventually_ge_atTop 1] with n h1 h2 h3 hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n) ≤ (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have : 1 / (d : ℝ) = 2 * (1 / (2 * d)) := by field_simp
    linarith
  -- the supremum is bounded
  have hbdd : BddAbove ((fun z => ⨅ i, dist z (x n i)) '' K₂) := by
    obtain ⟨C, hC⟩ := (hK₂.image (f := fun z => dist z (x n ⟨0, hn⟩)) (by fun_prop)).bddAbove
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact dist_nonneg⟩ (⟨0, hn⟩ : Fin n)).trans (hC ⟨z, hz, rfl⟩)
  have hfill : ∀ y ∈ K₂, ∃ j, dist (x n j) y ≤ Part1Lower.fillDist K₂ (x n) := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin n => dist y (x n i))
    refine ⟨i, ?_⟩
    rw [dist_comm, hi]
    exact le_csSup hbdd ⟨y, hy, rfl⟩
  refine ⟨?_, ?_, hfill⟩
  · -- `K₂` has a point outside the finite set `T_n`
    have hinf : (interior K₂).Infinite := infinite_of_mem_nhds hne.some (isOpen_interior.mem_nhds hne.some_mem)
    obtain ⟨y, hy, hyt⟩ := hinf.exists_notMem_finite (finite_range (x n))
    obtain ⟨j, hj⟩ := hfill y (interior_subset hy)
    refine lt_of_lt_of_le (dist_pos.2 fun h' => hyt ⟨j, h'⟩) hj
  · rw [div_le_iff₀ hcm]; linarith [h1.trans hle]

/-- **`gd-lem:lpr` along the design `T_n`, with `h = h_n(K₂)`**: under `ass:design`, for compacts `K₁ ⊂ K₂° `,
`K₂ ⊂ D°`, `K₂° ≠ ∅` and every degree `m`, for all large `n` a maximal separated `T'` exists and every such `T'` has the
properties of the lemma. -/
theorem gd_lem_lpr_design_55e (hd : 0 < d) {D : Set E} {x : ∀ n, Fin n → E} (hdes : Part1Lower.AssDesign D x)
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hsub : K₁ ⊆ interior K₂) (hK₂ : IsCompact K₂) (hK₂D : K₂ ⊆ interior D)
    (hne : (interior K₂).Nonempty) (m : ℕ) :
    ∀ᶠ n in atTop, 0 < Part1Lower.fillDist K₂ (x n) ∧
      (∃ (k : ℕ) (e : Fin k → Fin n), IsMaxSep_55e (Part1Lower.fillDist K₂ (x n)) K₂ (x n) e) ∧
      ∀ (k : ℕ) (e : Fin k → Fin n), IsMaxSep_55e (Part1Lower.fillDist K₂ (x n)) K₂ (x n) e →
        LprConcl_55e m K₁ K₂ (Part1Lower.fillDist K₂ (x n)) (x n) e := by
  obtain ⟨δ, hδ, H⟩ := gd_lem_lpr_paper_55e K₁ K₂ hK₁ hsub
  filter_upwards [premises_eventually_55e hd hdes hK₂ hK₂D hne m hδ] with n hn
  exact ⟨hn.1, H m n (x n) _ hn.1 hn.2.1 hn.2.2⟩

end MLEJets.LprR55e
