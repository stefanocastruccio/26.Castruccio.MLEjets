import Mathlib
import GaussianLean.Lattice.HalfLattice
import GaussianLean.Tapers.GridCross

/-!
# Completing the lattice on average (companion `thm:clt`, Step 2, item 3), abstract form

Companion paper, proof of `thm:clt`, Step 2, item 3: with `|r_{kℓ}|² = R(k,ℓ)`,
`#𝒦_N⁻¹ ∑_{k ∈ 𝒦_N} |∑_{ℓ ∈ 𝒦_N} R(k,ℓ) - κ| → 0`, from

* domination `R(k,ℓ) ≤ q(ℓ-k)`, `q` summable (Lemma `lem:loc`);
* local stationarity `R(k,ℓ) ≈ ρ̃(ℓ-k)` uniformly for `|k| ≥ ρ`, `|ℓ-k| ≤ r` (Lemma `lem:locstat`), `∑_m ρ̃(m) = κ`;
* the bad frequencies (a fixed ball and the boundary layer of width `r`) are a vanishing fraction of `𝒦_N`
  (Lemma `lem:noconc`).

This is the grid proof (`MLEJets/GridTaper/CompanionCompleteJ0.lean`, `avg_complete_tendsto`) with the model
removed: `R`, `q`, `ρ̃`, `𝒦_N` are arbitrary, so it serves the continuous-path case.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open Filter Real
open scoped Topology

namespace GaussianLean.ContPathR52x

variable {d : ℕ}

/-- **Completing the lattice on average** (abstract Step 2, item 3). -/
theorem avg_complete_tendsto_52x {L : ℝ} (hL : 0 < L) (K : ℕ → Finset (Fin d → ℤ))
    (R : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (q ρt : (Fin d → ℤ) → ℝ) {κ : ℝ}
    (hR0 : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, 0 ≤ R k l)
    (hq0 : ∀ m, 0 ≤ q m) (hqs : Summable q)
    (hRq : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, R k l ≤ q (l - k))
    (hsum : HasSum ρt κ)
    (Hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
      ρ ≤ ‖freqPt L k‖ → ‖freqPt L (l - k)‖ ≤ r → |R k l - ρt (l - k)| ≤ η)
    (hbad : ∀ ρ r : ℝ, Tendsto (fun N => (((K N).filter fun k => ‖freqPt L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / L) (K N) r).card : ℝ) / (K N).card) atTop (𝓝 0))
    (hpos : ∀ᶠ N in atTop, 0 < (K N).card) :
    Tendsto (fun N => ((K N).card : ℝ)⁻¹ * ∑ k ∈ K N, |∑ l ∈ K N, R k l - κ|) atTop (𝓝 0) := by
  classical
  set a := 2 * π / L with ha_def
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  have hinj : ∀ (k : Fin d → ℤ) (A : Finset (Fin d → ℤ)), Set.InjOn (fun l => l - k) A :=
    fun k A x _ y _ hxy => by simpa using hxy
  have hrow : ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, R k l ≤ Q := by
    intro N k hk
    refine (Finset.sum_le_sum fun l hl => hRq N k hk l hl).trans ?_
    rw [← Finset.sum_image (f := q) (g := fun l => l - k) (hinj k _)]
    exact sum_le_hasSum _ (fun m _ => hq0 m) hq
  have hnn : ∀ N, 0 ≤ ((K N).card : ℝ)⁻¹ * ∑ k ∈ K N, |∑ l ∈ K N, R k l - κ| :=
    fun N => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (hnn N), fun b hb => ?_⟩
  set ε := b / 8 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (hsum.eventually (Metric.ball_mem_nhds κ hε))
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q hε))
  set r := ∑ m ∈ s0 ∪ s1, ‖freqPt L m‖
  have hr : ∀ m ∈ s0 ∪ s1, ‖freqPt L m‖ ≤ r := fun m hm =>
    Finset.single_le_sum (f := fun m => ‖freqPt L m‖) (fun _ _ => norm_nonneg _) hm
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Cr := (r * L / π + 1) ^ d
  have hCr : 0 ≤ Cr := by positivity
  set η := ε / (Cr + 1)
  have hη : 0 < η := by positivity
  have hCrη : Cr * η ≤ ε := by
    simp only [η]; rw [mul_div_assoc']; rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨ρ, Hl⟩ := Hloc η hη r
  -- the good frequencies
  have hgood : ∀ N, ∀ k ∈ K N, ¬ (‖freqPt L k‖ < ρ ∨ k ∈ bdryLayer a (K N) r) →
      |∑ l ∈ K N, R k l - κ| ≤ 4 * ε := by
    intro N k hk hgk
    push Not at hgk
    obtain ⟨hkρ, hkb⟩ := hgk
    have hin : ∀ l, ‖freqPt L (l - k)‖ ≤ r → l ∈ K N := by
      intro l hl
      by_contra hlK
      exact hkb (mem_bdryLayer.2 ⟨hk, l, hlK, hl⟩)
    set G := (K N).filter fun l => ‖freqPt L (l - k)‖ ≤ r
    set T := (K N).filter fun l => ¬ ‖freqPt L (l - k)‖ ≤ r
    have hsplit := Finset.sum_filter_add_sum_filter_not (K N) (fun l => ‖freqPt L (l - k)‖ ≤ r)
      (fun l => R k l)
    have hnear : |∑ l ∈ G, R k l - ∑ m ∈ G.image (fun l => l - k), ρt m| ≤ ε := by
      rw [Finset.sum_image (hinj k G), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard : (G.card : ℝ) ≤ Cr := by
        have := TaperGrid.card_lat_le_of_norm_le hL hr0 (T := G.image fun l => l - k) fun m hm => by
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
          exact (Finset.mem_filter.1 hl).2
        rwa [Finset.card_image_of_injOn (hinj k G)] at this
      calc ∑ l ∈ G, |R k l - ρt (l - k)| ≤ ∑ _l ∈ G, η :=
            Finset.sum_le_sum fun l hl => Hl N k hk l (Finset.mem_filter.1 hl).1 hkρ
              (Finset.mem_filter.1 hl).2
        _ = G.card * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Cr * η := by gcongr
        _ ≤ ε := hCrη
    have hs0G : s0 ⊆ G.image (fun l => l - k) := by
      intro m hm
      have hmr : ‖freqPt L m‖ ≤ r := hr m (Finset.mem_union_left _ hm)
      refine Finset.mem_image.2 ⟨m + k, Finset.mem_filter.2 ⟨hin _ (by simpa using hmr), by simpa using hmr⟩,
        by simp⟩
    have hκ : |∑ m ∈ G.image (fun l => l - k), ρt m - κ| < ε := by
      have := hs0 _ hs0G
      rwa [Real.dist_eq] at this
    have hfar : ∑ l ∈ T, R k l ≤ 2 * ε := by
      refine (Finset.sum_le_sum fun l hl => hRq N k hk l (Finset.mem_filter.1 hl).1).trans ?_
      rw [← Finset.sum_image (f := q) (g := fun l => l - k) (hinj k T)]
      set T' := T.image fun l => l - k
      have hdisj : Disjoint s1 T' := by
        rw [Finset.disjoint_left]
        intro m hm hmT
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hmT
        exact (Finset.mem_filter.1 hl).2 (hr _ (Finset.mem_union_right _ hm))
      have e1 := hs1 (s1 ∪ T') Finset.subset_union_left
      have e2 := hs1 s1 le_rfl
      rw [Real.dist_eq, Finset.sum_union hdisj] at e1
      rw [Real.dist_eq] at e2
      have := abs_lt.1 e1
      have := abs_lt.1 e2
      linarith
    rw [← hsplit]
    have hfar0 : 0 ≤ ∑ l ∈ T, R k l :=
      Finset.sum_nonneg fun l hl => hR0 N k hk l (Finset.mem_filter.1 hl).1
    calc |∑ l ∈ G, R k l + ∑ l ∈ T, R k l - κ|
        ≤ |∑ l ∈ G, R k l - ∑ m ∈ G.image (fun l => l - k), ρt m| +
          |∑ m ∈ G.image (fun l => l - k), ρt m - κ| + ∑ l ∈ T, R k l := by
          have e : ∑ l ∈ G, R k l + ∑ l ∈ T, R k l - κ =
            (∑ l ∈ G, R k l - ∑ m ∈ G.image (fun l => l - k), ρt m) +
            (∑ m ∈ G.image (fun l => l - k), ρt m - κ) + ∑ l ∈ T, R k l := by ring
          rw [e]
          refine (abs_add_three _ _ _).trans ?_
          rw [abs_of_nonneg hfar0]
      _ ≤ ε + ε + 2 * ε := by gcongr
      _ = 4 * ε := by ring
  -- all frequencies
  have hQ0 : 0 ≤ Q := tsum_nonneg hq0
  set B := Q + |κ|
  have hB : 0 ≤ B := by positivity
  filter_upwards [(hbad ρ r).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (B + 1))), hpos]
    with N hbN hKN
  have hn : (0 : ℝ) < (K N).card := by exact_mod_cast hKN
  set P : (Fin d → ℤ) → Prop := fun k => ‖freqPt L k‖ < ρ ∨ k ∈ bdryLayer a (K N) r
  have hpt : ∀ k ∈ K N, |∑ l ∈ K N, R k l - κ| ≤ 4 * ε + (if P k then B else 0) := by
    intro k hk
    by_cases hP : P k
    · simp only [hP, ↓reduceIte]
      have h1 := hrow N k hk
      have h2 : 0 ≤ ∑ l ∈ K N, R k l := Finset.sum_nonneg fun l hl => hR0 N k hk l hl
      have h3 : |∑ l ∈ K N, R k l - κ| ≤ ∑ l ∈ K N, R k l + |κ| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h2]
      simp only [B]
      linarith
    · simp only [hP, ↓reduceIte]
      simpa using hgood N k hk hP
  have hsum' := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at hsum'
  have hbad' : (((K N).filter P).card : ℝ) / (K N).card * B < ε := by
    have h0 : 0 ≤ (((K N).filter P).card : ℝ) / (K N).card := by positivity
    calc (((K N).filter P).card : ℝ) / (K N).card * B ≤
          (((K N).filter P).card : ℝ) / (K N).card * (B + 1) := by gcongr; linarith
      _ < ε / (B + 1) * (B + 1) := by gcongr
      _ = ε := by field_simp
  calc ((K N).card : ℝ)⁻¹ * ∑ k ∈ K N, |∑ l ∈ K N, R k l - κ|
      ≤ ((K N).card : ℝ)⁻¹ * (((K N).card : ℝ) * (4 * ε) + (((K N).filter P).card : ℝ) * B) := by
        gcongr
    _ = 4 * ε + (((K N).filter P).card : ℝ) / (K N).card * B := by
        field_simp
    _ < 4 * ε + ε := by linarith
    _ < b := by simp only [ε]; linarith

/-- **The pointwise completion bound off the bad frequencies**: for every `ε > 0` there are `ρ, r` with
`|∑_{ℓ ∈ 𝒦_N} R(k,ℓ) - κ| ≤ ε` for all `k ∈ 𝒦_N` with `|k| ≥ ρ` outside the boundary layer of width `r`. -/
theorem complete_good_52x {L : ℝ} (hL : 0 < L) (K : ℕ → Finset (Fin d → ℤ))
    (R : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (q ρt : (Fin d → ℤ) → ℝ) {κ : ℝ}
    (hR0 : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, 0 ≤ R k l)
    (hq0 : ∀ m, 0 ≤ q m) (hqs : Summable q)
    (hRq : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, R k l ≤ q (l - k))
    (hsum : HasSum ρt κ)
    (Hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
      ρ ≤ ‖freqPt L k‖ → ‖freqPt L (l - k)‖ ≤ r → |R k l - ρt (l - k)| ≤ η) :
    ∀ ε > 0, ∃ ρ r : ℝ, ∀ N, ∀ k ∈ K N, ¬ (‖freqPt L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / L) (K N) r) →
      |∑ l ∈ K N, R k l - κ| ≤ ε := by
  classical
  intro ε' hε'
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  have hinj : ∀ (k : Fin d → ℤ) (A : Finset (Fin d → ℤ)), Set.InjOn (fun l => l - k) A :=
    fun k A x _ y _ hxy => by simpa using hxy
  set ε := ε' / 4 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (hsum.eventually (Metric.ball_mem_nhds κ hε))
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q hε))
  set r := ∑ m ∈ s0 ∪ s1, ‖freqPt L m‖
  have hr : ∀ m ∈ s0 ∪ s1, ‖freqPt L m‖ ≤ r := fun m hm =>
    Finset.single_le_sum (f := fun m => ‖freqPt L m‖) (fun _ _ => norm_nonneg _) hm
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Cr := (r * L / π + 1) ^ d
  have hCr : 0 ≤ Cr := by positivity
  set η := ε / (Cr + 1)
  have hη : 0 < η := by positivity
  have hCrη : Cr * η ≤ ε := by
    simp only [η]; rw [mul_div_assoc']; rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨ρ, Hl⟩ := Hloc η hη r
  refine ⟨ρ, r, fun N k hk hgk => ?_⟩
  push Not at hgk
  obtain ⟨hkρ, hkb⟩ := hgk
  have hin : ∀ l, ‖freqPt L (l - k)‖ ≤ r → l ∈ K N := by
    intro l hl
    by_contra hlK
    exact hkb (mem_bdryLayer.2 ⟨hk, l, hlK, hl⟩)
  set G := (K N).filter fun l => ‖freqPt L (l - k)‖ ≤ r
  set T := (K N).filter fun l => ¬ ‖freqPt L (l - k)‖ ≤ r
  have hsplit := Finset.sum_filter_add_sum_filter_not (K N) (fun l => ‖freqPt L (l - k)‖ ≤ r)
    (fun l => R k l)
  have hnear : |∑ l ∈ G, R k l - ∑ m ∈ G.image (fun l => l - k), ρt m| ≤ ε := by
    rw [Finset.sum_image (hinj k G), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (G.card : ℝ) ≤ Cr := by
      have := TaperGrid.card_lat_le_of_norm_le hL hr0 (T := G.image fun l => l - k) fun m hm => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
        exact (Finset.mem_filter.1 hl).2
      rwa [Finset.card_image_of_injOn (hinj k G)] at this
    calc ∑ l ∈ G, |R k l - ρt (l - k)| ≤ ∑ _l ∈ G, η :=
          Finset.sum_le_sum fun l hl => Hl N k hk l (Finset.mem_filter.1 hl).1 hkρ
            (Finset.mem_filter.1 hl).2
      _ = G.card * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cr * η := by gcongr
      _ ≤ ε := hCrη
  have hs0G : s0 ⊆ G.image (fun l => l - k) := by
    intro m hm
    have hmr : ‖freqPt L m‖ ≤ r := hr m (Finset.mem_union_left _ hm)
    refine Finset.mem_image.2 ⟨m + k, Finset.mem_filter.2 ⟨hin _ (by simpa using hmr), by simpa using hmr⟩,
      by simp⟩
  have hκ : |∑ m ∈ G.image (fun l => l - k), ρt m - κ| < ε := by
    have := hs0 _ hs0G
    rwa [Real.dist_eq] at this
  have hfar : ∑ l ∈ T, R k l ≤ 2 * ε := by
    refine (Finset.sum_le_sum fun l hl => hRq N k hk l (Finset.mem_filter.1 hl).1).trans ?_
    rw [← Finset.sum_image (f := q) (g := fun l => l - k) (hinj k T)]
    set T' := T.image fun l => l - k
    have hdisj : Disjoint s1 T' := by
      rw [Finset.disjoint_left]
      intro m hm hmT
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hmT
      exact (Finset.mem_filter.1 hl).2 (hr _ (Finset.mem_union_right _ hm))
    have e1 := hs1 (s1 ∪ T') Finset.subset_union_left
    have e2 := hs1 s1 le_rfl
    rw [Real.dist_eq, Finset.sum_union hdisj] at e1
    rw [Real.dist_eq] at e2
    have := abs_lt.1 e1
    have := abs_lt.1 e2
    linarith
  rw [← hsplit]
  have hfar0 : 0 ≤ ∑ l ∈ T, R k l :=
    Finset.sum_nonneg fun l hl => hR0 N k hk l (Finset.mem_filter.1 hl).1
  calc |∑ l ∈ G, R k l + ∑ l ∈ T, R k l - κ|
      ≤ |∑ l ∈ G, R k l - ∑ m ∈ G.image (fun l => l - k), ρt m| +
        |∑ m ∈ G.image (fun l => l - k), ρt m - κ| + ∑ l ∈ T, R k l := by
        have e : ∑ l ∈ G, R k l + ∑ l ∈ T, R k l - κ =
          (∑ l ∈ G, R k l - ∑ m ∈ G.image (fun l => l - k), ρt m) +
          (∑ m ∈ G.image (fun l => l - k), ρt m - κ) + ∑ l ∈ T, R k l := by ring
        rw [e]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_of_nonneg hfar0]
    _ ≤ ε + ε + 2 * ε := by gcongr
    _ = ε' := by simp only [ε]; ring

end GaussianLean.ContPathR52x
