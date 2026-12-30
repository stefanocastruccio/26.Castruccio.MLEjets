import Mathlib

/-!
# Cover of a bounded parameter set by sup-norm cells (the cover of `cor:far`)

Paper: `supp/tool_far.tex`, proof of `cor:far` (the far set is covered by `𝒩 ≤ Cρ^{-q}` cubes of side `ρ`, so
`log 𝒩 ≤ C log n` once `ρ ≥ n^{-C}`).

General (no model): for `S ⊆ [-R, R]^q` and `ρ > 0`, the cells `ρ(k + [0,1)^q)`, `k ∈ ℤ^q`, that meet `S` give
finitely many centres `c_k ∈ S` with every `p ∈ S` within sup-distance `ρ` of some centre, and
`#cells ≤ (2R/ρ + 2)^q`.

* `box_cover`: the cover (centres in `S`, sup-distance `≤ ρ`, count `≤ (2R/ρ+2)^q`).
* `box_cover_log`: `log 𝒩 ≤ q log(2R/ρ + 2)`.
* `log_cover_le_log_n`: `q log(2R/ρ + 2) ≤ C_N log n` once `ρ ≥ n^{-a}`, `ρ ≤ 1`, `n ≥ 2`.
* `box_cover_all`: the cover with every centre in `S` (for `S ≠ ∅`).
-/

namespace GaussianLean

open Real

/-- **The cover of a bounded set by sup-norm cells**: if `S ⊆ [-R,R]^q` and `ρ > 0`, there are finitely many indices
`k ∈ ℤ^q` with centres `c k ∈ S` such that every `p ∈ S` is within sup-distance `ρ` of a centre, and the number of
indices is at most `(2R/ρ + 2)^q`. -/
theorem box_cover {q : ℕ} (S : Set (Fin q → ℝ)) {R ρ : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hS : ∀ p ∈ S, ∀ i, |p i| ≤ R) :
    ∃ (s : Finset (Fin q → ℤ)) (c : (Fin q → ℤ) → (Fin q → ℝ)), (∀ k ∈ s, c k ∈ S) ∧
      (∀ p ∈ S, ∃ k ∈ s, ‖p - c k‖ ≤ ρ) ∧ (s.card : ℝ) ≤ (2 * R / ρ + 2) ^ q := by
  classical
  set cell : (Fin q → ℤ) → Set (Fin q → ℝ) := fun k => {p | ∀ i, ⌊p i / ρ⌋ = k i}
  set T : Finset (Fin q → ℤ) := Fintype.piFinset fun _ => Finset.Icc ⌊-R / ρ⌋ ⌊R / ρ⌋
  set s : Finset (Fin q → ℤ) := T.filter fun k => (cell k ∩ S).Nonempty
  let c : (Fin q → ℤ) → (Fin q → ℝ) := fun k =>
    if h : (cell k ∩ S).Nonempty then h.some else 0
  have hc : ∀ k ∈ s, c k ∈ cell k ∩ S := by
    intro k hk
    have h : (cell k ∩ S).Nonempty := (Finset.mem_filter.1 hk).2
    simp only [c, h]
    exact h.some_mem
  refine ⟨s, c, fun k hk => (hc k hk).2, fun p hp => ?_, ?_⟩
  · set k : Fin q → ℤ := fun i => ⌊p i / ρ⌋
    have hpk : p ∈ cell k := fun i => rfl
    have hkT : k ∈ T := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · have := (abs_le.1 (hS p hp i)).1
        exact div_le_div_of_nonneg_right this hρ.le
      · have := (abs_le.1 (hS p hp i)).2
        exact div_le_div_of_nonneg_right this hρ.le
    have hks : k ∈ s := Finset.mem_filter.2 ⟨hkT, p, hpk, hp⟩
    refine ⟨k, hks, ?_⟩
    have hck := (hc k hks).1
    refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h1 : ⌊p i / ρ⌋ = k i := rfl
    have h2 : ⌊c k i / ρ⌋ = k i := hck i
    have a1 := Int.floor_le (p i / ρ)
    have a2 := Int.lt_floor_add_one (p i / ρ)
    have b1 := Int.floor_le (c k i / ρ)
    have b2 := Int.lt_floor_add_one (c k i / ρ)
    rw [h1] at a1 a2
    rw [h2] at b1 b2
    have hp1 : (k i : ℝ) * ρ ≤ p i := by rwa [le_div_iff₀ hρ] at a1
    have hp2 : p i < ((k i : ℝ) + 1) * ρ := by rwa [div_lt_iff₀ hρ] at a2
    have hc1 : (k i : ℝ) * ρ ≤ c k i := by rwa [le_div_iff₀ hρ] at b1
    have hc2 : c k i < ((k i : ℝ) + 1) * ρ := by rwa [div_lt_iff₀ hρ] at b2
    rw [abs_le]
    constructor <;> nlinarith
  · have hsT : s.card ≤ T.card := Finset.card_filter_le _ _
    have hT : (T.card : ℝ) = ((⌊R / ρ⌋ + 1 - ⌊-R / ρ⌋).toNat : ℝ) ^ q := by
      simp [T, Fintype.card_piFinset, Int.card_Icc]
    have hW : ((⌊R / ρ⌋ + 1 - ⌊-R / ρ⌋).toNat : ℝ) ≤ 2 * R / ρ + 2 := by
      have h0 : 0 ≤ ⌊R / ρ⌋ + 1 - ⌊-R / ρ⌋ := by
        have : ⌊-R / ρ⌋ ≤ ⌊R / ρ⌋ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hρ.le)
        omega
      rw [show ((⌊R / ρ⌋ + 1 - ⌊-R / ρ⌋).toNat : ℝ) = ((⌊R / ρ⌋ + 1 - ⌊-R / ρ⌋ : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg h0]
      push_cast
      have e1 := Int.floor_le (R / ρ)
      have e2 := Int.lt_floor_add_one (-R / ρ)
      have : 2 * R / ρ = R / ρ - (-R / ρ) := by ring
      linarith
    calc (s.card : ℝ) ≤ T.card := by exact_mod_cast hsT
      _ = _ := hT
      _ ≤ (2 * R / ρ + 2) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hW q

/-- `log 𝒩 ≤ q log(2R/ρ + 2)` for the cover of `box_cover`. -/
theorem box_cover_log {q : ℕ} (S : Set (Fin q → ℝ)) {R ρ : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hS : ∀ p ∈ S, ∀ i, |p i| ≤ R) :
    ∃ (s : Finset (Fin q → ℤ)) (c : (Fin q → ℤ) → (Fin q → ℝ)), (∀ k ∈ s, c k ∈ S) ∧
      (∀ p ∈ S, ∃ k ∈ s, ‖p - c k‖ ≤ ρ) ∧ (s.card : ℝ) ≤ (2 * R / ρ + 2) ^ q ∧
      Real.log s.card ≤ q * Real.log (2 * R / ρ + 2) := by
  obtain ⟨s, c, h1, h2, h3⟩ := box_cover S hρ hR hS
  refine ⟨s, c, h1, h2, h3, ?_⟩
  have hb : 0 ≤ 2 * R / ρ := by positivity
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have : 0 ≤ Real.log (2 * R / ρ + 2) := Real.log_nonneg (by linarith)
    positivity
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) h3

/-- `box_cover` with every centre in `S` (indices outside the cover are sent to a fixed point of `S`), for `S ≠ ∅`. -/
theorem box_cover_all {q : ℕ} (S : Set (Fin q → ℝ)) (hS0 : S.Nonempty) {R ρ : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hS : ∀ p ∈ S, ∀ i, |p i| ≤ R) :
    ∃ (s : Finset (Fin q → ℤ)) (c : (Fin q → ℤ) → (Fin q → ℝ)), s.Nonempty ∧ (∀ k, c k ∈ S) ∧
      (∀ p ∈ S, ∃ k ∈ s, ‖p - c k‖ ≤ ρ) ∧ (s.card : ℝ) ≤ (2 * R / ρ + 2) ^ q := by
  classical
  obtain ⟨s, c, h1, h2, h3⟩ := box_cover S hρ hR hS
  obtain ⟨p₀, hp₀⟩ := hS0
  refine ⟨s, fun k => if k ∈ s then c k else p₀, ?_, fun k => ?_, fun p hp => ?_, h3⟩
  · obtain ⟨k, hk, -⟩ := h2 p₀ hp₀
    exact ⟨k, hk⟩
  · by_cases hk : k ∈ s
    · simp only [hk, ite_true]; exact h1 k hk
    · simp only [hk, ite_false]; exact hp₀
  · obtain ⟨k, hk, hpk⟩ := h2 p hp
    exact ⟨k, hk, by simpa only [hk, ite_true] using hpk⟩

/-- **`log 𝒩 ≤ C_N log n`**: if `n^{-a} ≤ ρ ≤ 1`, `n ≥ 2`, `R ≥ 0`, then
`q log(2R/ρ + 2) ≤ q (log(2R + 2)/log 2 + a) log n`. -/
theorem log_cover_le_log_n {q : ℕ} {R ρ a n : ℝ} (hR : 0 ≤ R) (hn : 2 ≤ n)
    (hρn : n ^ (-a) ≤ ρ) (hρ1 : ρ ≤ 1) :
    q * Real.log (2 * R / ρ + 2) ≤ q * (Real.log (2 * R + 2) / Real.log 2 + a) * Real.log n := by
  have hn0 : 0 < n := by linarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le (rpow_pos_of_pos hn0 _) hρn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hlogn0 : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
  -- `2R/ρ + 2 ≤ (2R + 2)/ρ`
  have h1 : 2 * R / ρ + 2 ≤ (2 * R + 2) / ρ := by
    rw [add_div]
    have : 2 ≤ 2 / ρ := by rw [le_div_iff₀ hρ0]; nlinarith
    linarith
  have h2 : Real.log (2 * R / ρ + 2) ≤ Real.log (2 * R + 2) - Real.log ρ := by
    rw [← Real.log_div (by positivity) hρ0.ne']
    exact Real.log_le_log (by positivity) h1
  have h3 : -Real.log ρ ≤ a * Real.log n := by
    have := Real.log_le_log (rpow_pos_of_pos hn0 _) hρn
    rw [Real.log_rpow hn0] at this
    linarith
  have h4 : Real.log (2 * R + 2) ≤ Real.log (2 * R + 2) / Real.log 2 * Real.log n := by
    have h0 : 0 ≤ Real.log (2 * R + 2) := Real.log_nonneg (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogn h0
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have : Real.log (2 * R / ρ + 2) ≤ (Real.log (2 * R + 2) / Real.log 2 + a) * Real.log n := by
    rw [add_mul]; linarith
  calc (q : ℝ) * Real.log (2 * R / ρ + 2) ≤ q * ((Real.log (2 * R + 2) / Real.log 2 + a) * Real.log n) :=
        mul_le_mul_of_nonneg_left this hq
    _ = _ := by ring

end GaussianLean
