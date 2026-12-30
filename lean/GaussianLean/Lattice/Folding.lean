import Mathlib

/-!
# Folded densities and folded series (`lem:fold`, `lem:foldS`, `lem:symS`, `lem:intS`)

Frequencies live in `Fin d → ℝ` with Mathlib's sup norm `|·|_∞`; the fundamental cell is `C_h = {|ω|_∞ ≤ π/h}`
(the paper's half-open cube, closed here, which only enlarges it) and the aliases of `ω` are `ω + (2π/h) q`, `q ∈ ℤ^d`.
The paper's Euclidean statements follow from `|ω|_∞ ≤ |ω| ≤ √d |ω|_∞`.

First part: alias geometry and the lattice series (`alias_norm_ge`, `fold_tail_le`, `foldS_series`); second part
(section `FoldedSeries`, formerly the module `GaussianLean.Lattice.FoldedSeries`): the folding `foldSum`, termwise
differentiation and envelope bounds.
-/

namespace GaussianLean

open Real Finset

variable {d : ℕ}

/-- The real vector of an integer vector. -/
def intVec (q : Fin d → ℤ) : Fin d → ℝ := fun i => (q i : ℝ)

@[simp] lemma intVec_zero : intVec (0 : Fin d → ℤ) = 0 := by funext i; simp [intVec]

lemma one_le_norm_intVec {q : Fin d → ℤ} (hq : q ≠ 0) : 1 ≤ ‖intVec q‖ := by
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra h; push Not at h; exact hq (funext h)
  calc (1 : ℝ) ≤ |(q i : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
    _ = ‖intVec q i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖intVec q‖ := norm_le_pi_norm _ i

/-- **Alias geometry** (`lem:fold`, proof): for `ω ∈ C_h` and `q ≠ 0`,
`|ω + 2πq/h|_∞ ≥ (2|q|_∞ - 1)π/h ≥ |q|_∞ π/h ≥ |ω|_∞`. -/
theorem alias_norm_ge {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) {q : Fin d → ℤ} (hq : q ≠ 0) :
    (2 * ‖intVec q‖ - 1) * (π / h) ≤ ‖ω + (2 * π / h) • intVec q‖ ∧
    ‖intVec q‖ * (π / h) ≤ (2 * ‖intVec q‖ - 1) * (π / h) ∧ ‖ω‖ ≤ ‖intVec q‖ * (π / h) := by
  have hq1 := one_le_norm_intVec hq
  have hπh : 0 < π / h := div_pos pi_pos hh
  refine ⟨?_, by nlinarith, by nlinarith⟩
  -- coordinatewise
  have hcoord : ∀ i, (2 * π / h) * |intVec q i| - π / h ≤ ‖ω + (2 * π / h) • intVec q‖ := by
    intro i
    have h1 : |ω i| ≤ π / h := (Real.norm_eq_abs _ ▸ norm_le_pi_norm ω i).trans hω
    have h2 : |ω i + (2 * π / h) * intVec q i| ≤ ‖ω + (2 * π / h) • intVec q‖ := by
      have := norm_le_pi_norm (ω + (2 * π / h) • intVec q) i
      simpa [Real.norm_eq_abs] using this
    have h3 : |(2 * π / h) * intVec q i| ≤ |ω i + (2 * π / h) * intVec q i| + |ω i| := by
      have := abs_sub_abs_le_abs_sub ((2 * π / h) * intVec q i) (-ω i)
      rw [abs_neg] at this
      have e : (2 * π / h) * intVec q i - -ω i = ω i + (2 * π / h) * intVec q i := by ring
      rw [e] at this; linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / h)] at h3
    linarith
  have hle : ‖intVec q‖ ≤ (‖ω + (2 * π / h) • intVec q‖ + π / h) / (2 * π / h) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]
    have := hcoord i; linarith
  rw [le_div_iff₀ (by positivity)] at hle
  have e : (2 * ‖intVec q‖ - 1) * (π / h) = ‖intVec q‖ * (2 * π / h) - π / h := by ring
  rw [e]; linarith

/-- Summability of a product over `ℤ^d`: if `g ≥ 0` is summable on `ℤ`, so is `q ↦ ∏ᵢ g(qᵢ)` on `Fin d → ℤ`. -/
theorem summable_pi_prod {g : ℤ → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hg : Summable g) :
    ∀ d : ℕ, Summable fun q : Fin d → ℤ => ∏ i, g (q i)
  | 0 => (hasSum_fintype _).summable
  | d + 1 => by
    have ih := summable_pi_prod hg0 hg d
    have hp := hg.mul_of_nonneg ih (fun z => hg0 z) (fun q => prod_nonneg fun i _ => hg0 (q i))
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).summable_iff]
    refine hp.congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- `z ↦ max(|z|,1)^{-r}` is summable on `ℤ` for `r > 1`. -/
theorem summable_max_abs_one_rpow {r : ℝ} (hr : 1 < r) :
    Summable fun z : ℤ => (max |(z : ℝ)| 1) ^ (-r) := by
  have h1 := summable_abs_int_rpow hr
  have h2 : Summable fun z : ℤ => if z = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun z hz => by simp at hz; simp [hz]
  refine Summable.of_nonneg_of_le (fun z => rpow_nonneg (by positivity) _) (fun z => ?_) (h1.add h2)
  by_cases hz : z = 0
  · subst hz; simp; exact rpow_nonneg le_rfl _
  · have : 1 ≤ |(z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    rw [max_eq_left this]; simp [hz]

/-- **Lattice series** (`lem:fold`, proof): `∑_{q ∈ ℤ^d} |q|_∞^{-s} < ∞` for `s > d` (the `q = 0` term is `0^{-s} = 0`). -/
theorem summable_norm_intVec_rpow {s : ℝ} (hs : (d : ℝ) < s) :
    Summable fun q : Fin d → ℤ => ‖intVec q‖ ^ (-s) := by
  rcases Nat.eq_zero_or_pos d with h | hd
  · subst h; exact (hasSum_fintype _).summable
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 1 < s / d := by rw [lt_div_iff₀ hd']; linarith
  have hsum := summable_pi_prod (fun z => rpow_nonneg (by positivity) _) (summable_max_abs_one_rpow hr) d
  refine Summable.of_nonneg_of_le (fun q => rpow_nonneg (norm_nonneg _) _) (fun q => ?_) hsum
  by_cases hq : q = 0
  · subst hq
    have : ‖intVec (0 : Fin d → ℤ)‖ = 0 := by simp
    rw [this, zero_rpow (by linarith)]
    exact prod_nonneg fun i _ => rpow_nonneg (by positivity) _
  · have hq1 := one_le_norm_intVec hq
    have hM : 0 < ‖intVec q‖ := by linarith
    calc ‖intVec q‖ ^ (-s) = ∏ _i : Fin d, ‖intVec q‖ ^ (-(s / d)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul hM.le]
          congr 1; field_simp
      _ ≤ ∏ i, (max |((q i : ℤ) : ℝ)| 1) ^ (-(s / d)) := by
          refine prod_le_prod₀ (fun i _ => rpow_nonneg hM.le _) fun i _ => ?_
          refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          refine max_le ?_ hq1
          have := norm_le_pi_norm (intVec q) i
          simpa [intVec, Real.norm_eq_abs] using this

/-- **Tail of the folded density** (`lem:fold`(1), proof): if `0 ≤ f(η) ≤ C(1+|η|_∞)^{-s}`, `s > d`, `0 < h ≤ 1` and
`ω ∈ C_h`, then `∑_{q ≠ 0} f(ω + 2πq/h) ≤ C π^{-s} (1+π)^s S_s (1+|ω|_∞)^{-s}`, `S_s = ∑_q |q|_∞^{-s}`. -/
theorem fold_tail_le {f : (Fin d → ℝ) → ℝ} {C s h : ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1)
    {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) :
    Summable (fun q : Fin d → ℤ => if q = 0 then 0 else f (ω + (2 * π / h) • intVec q)) ∧
    ∑' q : Fin d → ℤ, (if q = 0 then 0 else f (ω + (2 * π / h) • intVec q)) ≤
      C * π ^ (-s) * (1 + π) ^ s * (∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s)) * (1 + ‖ω‖) ^ (-s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hS := summable_norm_intVec_rpow hs
  have hC : 0 ≤ C := by
    have := (hf0 0).trans (hf 0); simpa using this
  -- `h^s ≤ (1+π)^s (1+|ω|)^{-s}`
  have hhs : h ^ s ≤ (1 + π) ^ s * (1 + ‖ω‖) ^ (-s) := by
    have h1 : h * (1 + ‖ω‖) ≤ 1 + π := by
      have : h * ‖ω‖ ≤ π := by rw [le_div_iff₀ hh] at hω; linarith
      nlinarith
    have h2 : 0 < 1 + ‖ω‖ := by positivity
    rw [rpow_neg h2.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos h2 _), ← mul_rpow hh.le h2.le]
    exact rpow_le_rpow (by positivity) h1 hs0.le
  set K := C * π ^ (-s) * (1 + π) ^ s * (1 + ‖ω‖) ^ (-s)
  have hterm : ∀ q : Fin d → ℤ, (if q = 0 then 0 else f (ω + (2 * π / h) • intVec q)) ≤
      K * ‖intVec q‖ ^ (-s) := by
    intro q
    by_cases hq : q = 0
    · simp only [hq, ite_true]
      exact mul_nonneg (by positivity) (rpow_nonneg (norm_nonneg _) _)
    simp only [hq, ite_false]
    obtain ⟨h1, h2, -⟩ := alias_norm_ge hh hω hq
    have hq1 := one_le_norm_intVec hq
    set N := ‖ω + (2 * π / h) • intVec q‖
    have hNpos : 0 < ‖intVec q‖ * (π / h) := by positivity
    calc f (ω + (2 * π / h) • intVec q) ≤ C * (1 + N) ^ (-s) := hf _
      _ ≤ C * (‖intVec q‖ * (π / h)) ^ (-s) := by
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hNpos (by linarith) (by linarith)) hC
      _ = C * π ^ (-s) * h ^ s * ‖intVec q‖ ^ (-s) := by
          rw [mul_rpow (by positivity) (by positivity), div_rpow pi_pos.le hh.le, rpow_neg hh.le]
          field_simp
      _ ≤ C * π ^ (-s) * ((1 + π) ^ s * (1 + ‖ω‖) ^ (-s)) * ‖intVec q‖ ^ (-s) := by gcongr
      _ = K * ‖intVec q‖ ^ (-s) := by simp only [K]; ring
  have hsum : Summable (fun q : Fin d → ℤ => if q = 0 then 0 else f (ω + (2 * π / h) • intVec q)) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> simp [hf0]) hterm (hS.mul_left K)
  refine ⟨hsum, ?_⟩
  calc ∑' q : Fin d → ℤ, (if q = 0 then 0 else f (ω + (2 * π / h) • intVec q))
      ≤ ∑' q : Fin d → ℤ, K * ‖intVec q‖ ^ (-s) := hsum.tsum_le_tsum hterm (hS.mul_left K)
    _ = _ := by rw [tsum_mul_left]; simp only [K]; ring

/-- **Series of `lem:foldS`**: for `0 ≤ e ≤ η`, `ε₀ > 0` and `s - η - 2ε₀ > d`, the series
`∑_q log²(2+|q|) (2+|q|)^e |q|^{-s}` converges, with a bound uniform in `e ∈ [0, η]` (this is the uniformity in
`ε_h → 0`, with `e = Cε_h`, `s = 2β₀`). -/
theorem foldS_series {s η ε₀ e : ℝ} (hε₀ : 0 < ε₀) (he : 0 ≤ e) (heη : e ≤ η) (hs : (d : ℝ) < s - η - 2 * ε₀) :
    Summable (fun q : Fin d → ℤ => log (2 + ‖intVec q‖) ^ 2 * (2 + ‖intVec q‖) ^ e * ‖intVec q‖ ^ (-s)) ∧
    ∑' q : Fin d → ℤ, log (2 + ‖intVec q‖) ^ 2 * (2 + ‖intVec q‖) ^ e * ‖intVec q‖ ^ (-s) ≤
      3 ^ (η + 2 * ε₀) / ε₀ ^ 2 * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η - 2 * ε₀)) := by
  have hS := summable_norm_intVec_rpow hs
  have hs0 : 0 < s := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  set K := 3 ^ (η + 2 * ε₀) / ε₀ ^ 2
  have hterm : ∀ q : Fin d → ℤ, log (2 + ‖intVec q‖) ^ 2 * (2 + ‖intVec q‖) ^ e * ‖intVec q‖ ^ (-s) ≤
      K * ‖intVec q‖ ^ (-(s - η - 2 * ε₀)) := by
    intro q
    set x := ‖intVec q‖
    have hx0 : 0 ≤ x := norm_nonneg _
    by_cases hq : q = 0
    · have : x = 0 := by simp [x, hq]
      rw [this, zero_rpow (by linarith), mul_zero, zero_rpow (by linarith), mul_zero]
    have hx1 : 1 ≤ x := one_le_norm_intVec hq
    have hx : 0 < x := by linarith
    have hl : log (2 + x) ≤ (2 + x) ^ ε₀ / ε₀ := log_le_rpow_div (by linarith) hε₀
    have hl0 : 0 ≤ log (2 + x) := log_nonneg (by linarith)
    have hl2 : log (2 + x) ^ 2 ≤ (2 + x) ^ (2 * ε₀) / ε₀ ^ 2 := by
      calc log (2 + x) ^ 2 ≤ ((2 + x) ^ ε₀ / ε₀) ^ 2 := pow_le_pow_left₀ hl0 hl 2
        _ = (2 + x) ^ (2 * ε₀) / ε₀ ^ 2 := by
            rw [div_pow, ← rpow_natCast, ← rpow_mul (by linarith)]; ring_nf
    have he2 : (2 + x) ^ e ≤ (2 + x) ^ η := rpow_le_rpow_of_exponent_le (by linarith) heη
    have h3 : (2 + x) ^ (η + 2 * ε₀) ≤ (3 * x) ^ (η + 2 * ε₀) :=
      rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc log (2 + x) ^ 2 * (2 + x) ^ e * x ^ (-s)
        ≤ (2 + x) ^ (2 * ε₀) / ε₀ ^ 2 * (2 + x) ^ η * x ^ (-s) := by gcongr
      _ = (2 + x) ^ (η + 2 * ε₀) / ε₀ ^ 2 * x ^ (-s) := by
          rw [rpow_add (by linarith)]; ring
      _ ≤ (3 * x) ^ (η + 2 * ε₀) / ε₀ ^ 2 * x ^ (-s) := by gcongr
      _ = K * x ^ (-(s - η - 2 * ε₀)) := by
          rw [mul_rpow (by norm_num) hx.le, show -(s - η - 2 * ε₀) = (η + 2 * ε₀) + -s by ring,
            rpow_add hx (η + 2 * ε₀) (-s)]
          simp only [K]; ring
  have hnn : ∀ q : Fin d → ℤ, 0 ≤ log (2 + ‖intVec q‖) ^ 2 * (2 + ‖intVec q‖) ^ e * ‖intVec q‖ ^ (-s) :=
    fun q => mul_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg (by positivity) _)) (rpow_nonneg (norm_nonneg _) _)
  have hsum := Summable.of_nonneg_of_le hnn hterm (hS.mul_left K)
  refine ⟨hsum, ?_⟩
  calc _ ≤ ∑' q : Fin d → ℤ, K * ‖intVec q‖ ^ (-(s - η - 2 * ε₀)) := hsum.tsum_le_tsum hterm (hS.mul_left K)
    _ = K * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η - 2 * ε₀)) := tsum_mul_left

/-!
## Folded series: termwise differentiation and envelope bounds (`lem:fold`(2),(3), `lem:symS`, `lem:intS`)

Conventions as above: frequencies in `V = Fin d → ℝ` with the sup norm `|·|_∞`, the closed cell
`C_h = {|ω|_∞ ≤ π/h}` and the aliases `ω_q = ω + (2π/h) q`, `q ∈ ℤ^d`. The folding of `g` is
`g_h(ω) = ∑_q g(ω_q)` (`foldSum h g`). Envelopes are `w_γ(ω) = (1+|ω|_∞)^{-γ}`; on `C_h` the periodic envelope `m_γ`
equals `w_γ` (the paper's Euclidean envelopes are comparable within factors depending only on `d` and `γ`, since
`|ω|_∞ ≤ |ω| ≤ √d |ω|_∞`; the norm of a gradient is that of the derivative as a linear functional on `(V, |·|_∞)`,
the `ℓ¹` norm of the gradient, again within `√d` of the Euclidean one).

* `hasFDerivAt_foldSum`: the folded series may be differentiated termwise at every `ω ∈ C_h \ {0}` (Mathlib's
  `hasFDerivAt_tsum_of_isPreconnected` on a small ball, with a summable uniform bound on the derivatives).
* `fold_two`: `lem:fold`(2) on `C_h`; `fold_three_log` and `fold_three_score`: `lem:fold`(3).
* `foldSum_periodic`: `g_h` is `Λ_h^*`-periodic.
* `symS_envelope`: the last claim of `lem:symS`, `Λ̄_h(ω+ξ) ≤ {1+log(1+|ξ|)} Λ̄_h(ω) ≤ 2(1+|ξ|)^{1/2} Λ̄_h(ω)`.
* `intS_boundary`, `intS_ball`: the last two claims of `lem:intS`.
-/

section FoldedSeries

open Real Finset Filter Topology

variable {d : ℕ}

/-- The folding `g_h(ω) = ∑_{q ∈ ℤ^d} g(ω + (2π/h) q)` (notation section of the supplement). -/
noncomputable def foldSum (h : ℝ) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : ℝ :=
  ∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q)

lemma intVec_add (p q : Fin d → ℤ) : intVec (q + p) = intVec q + intVec p := by
  funext i; simp [intVec]

/-- The folding is `Λ_h^*`-periodic. -/
theorem foldSum_periodic (h : ℝ) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) (p : Fin d → ℤ) :
    foldSum h g (ω + (2 * π / h) • intVec p) = foldSum h g ω := by
  unfold foldSum
  have : ∀ q : Fin d → ℤ, ω + (2 * π / h) • intVec p + (2 * π / h) • intVec q =
      ω + (2 * π / h) • intVec (q + p) := by
    intro q; rw [intVec_add, smul_add]; abel
  simp_rw [this]
  exact (Equiv.addRight p).tsum_eq (fun q => g (ω + (2 * π / h) • intVec q))

/-- Alias bound on the enlarged cell `|ω|_∞ ≤ 3π/(2h)`: `|ω + 2πq/h|_∞ ≥ |q|_∞ π/(2h)` for `q ≠ 0`. -/
theorem alias_norm_ge_half {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ 3 * π / (2 * h))
    {q : Fin d → ℤ} (hq : q ≠ 0) : ‖intVec q‖ * (π / (2 * h)) ≤ ‖ω + (2 * π / h) • intVec q‖ := by
  have hq1 := one_le_norm_intVec hq
  set N := ‖ω + (2 * π / h) • intVec q‖
  set P := π / h with hP
  have hp : 0 < P := div_pos pi_pos hh
  have hn : ‖(2 * π / h) • intVec q‖ = 2 * P * ‖intVec q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; simp only [P]; ring
  have h1 : ‖(2 * π / h) • intVec q‖ ≤ N + ‖ω‖ := by
    have := norm_sub_le (ω + (2 * π / h) • intVec q) ω
    simpa using this
  rw [hn] at h1
  have e2 : 3 * π / (2 * h) = 3 / 2 * P := by simp only [P]; field_simp
  have e3 : π / (2 * h) = P / 2 := by simp only [P]; field_simp
  rw [e2] at hω; rw [e3]
  nlinarith [mul_nonneg hp.le (sub_nonneg.2 hq1)]

/-- The uniform summable majorant `u_q = C (π/(2h))^{-s} |q|_∞^{-s} + C·1_{q=0}`. -/
noncomputable def foldMajorant (C s h : ℝ) (q : Fin d → ℤ) : ℝ :=
  C * (π / (2 * h)) ^ (-s) * ‖intVec q‖ ^ (-s) + if q = 0 then C else 0

lemma summable_foldMajorant {C s h : ℝ} (hs : (d : ℝ) < s) :
    Summable (foldMajorant (d := d) C s h) := by
  refine ((summable_norm_intVec_rpow hs).mul_left _).add ?_
  exact summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]

/-- If `|G(η)| ≤ C(1+|η|_∞)^{-s}` for `η ≠ 0` (`s > 0`, `C ≥ 0`), then for `|ω|_∞ ≤ 3π/(2h)`, `ω ≠ 0`,
`|G(ω_q)| ≤ u_q`. -/
lemma le_foldMajorant {C s h : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hh : 0 < h) {N : (Fin d → ℝ) → ℝ}
    (hN : ∀ η, η ≠ 0 → N η ≤ C * (1 + ‖η‖) ^ (-s)) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ 3 * π / (2 * h))
    (hω0 : ω ≠ 0) (q : Fin d → ℤ) : N (ω + (2 * π / h) • intVec q) ≤ foldMajorant C s h q := by
  unfold foldMajorant
  by_cases hq : q = 0
  · subst hq
    simp only [intVec_zero, smul_zero, add_zero, ite_true, norm_zero]
    rw [zero_rpow (by linarith), mul_zero, zero_add]
    calc N ω ≤ C * (1 + ‖ω‖) ^ (-s) := hN ω hω0
      _ ≤ C * 1 := by
          gcongr; exact rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
      _ = C := mul_one C
  · simp only [hq, ite_false, add_zero]
    have hal := alias_norm_ge_half hh hω hq
    have hq1 := one_le_norm_intVec hq
    have hpos : 0 < ‖intVec q‖ * (π / (2 * h)) := by positivity
    have hne : ω + (2 * π / h) • intVec q ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hal; linarith
    calc N (ω + (2 * π / h) • intVec q) ≤ C * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := hN _ hne
      _ ≤ C * (‖intVec q‖ * (π / (2 * h))) ^ (-s) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact rpow_le_rpow_of_nonpos hpos (by linarith [norm_nonneg (ω + (2 * π / h) • intVec q)])
            (by linarith)
      _ = C * (π / (2 * h)) ^ (-s) * ‖intVec q‖ ^ (-s) := by
          rw [mul_rpow (by positivity) (by positivity)]; ring

/-- **Termwise differentiation of the folded series** (`lem:fold`(2), "the series of derivatives converges
uniformly"): let `g` be differentiable off the origin with `|g(η)| ≤ C(1+|η|_∞)^{-s}` and
`‖g'(η)‖ ≤ C(1+|η|_∞)^{-s}` there, `s > d`. Then at every `ω₀ ∈ C_h`, `ω₀ ≠ 0`, the folded series and the series of
derivatives converge (absolutely) and `g_h` has derivative `∑_q g'(ω₀ + 2πq/h)`. -/
theorem hasFDerivAt_foldSum {g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {C s h : ℝ}
    (hs : (d : ℝ) < s) (hh : 0 < h) (hC : 0 ≤ C)
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η)
    (hgb : ∀ η, η ≠ 0 → |g η| ≤ C * (1 + ‖η‖) ^ (-s))
    (hg'b : ∀ η, η ≠ 0 → ‖g' η‖ ≤ C * (1 + ‖η‖) ^ (-s))
    {ω₀ : Fin d → ℝ} (hω₀ : ‖ω₀‖ ≤ π / h) (h0 : ω₀ ≠ 0) :
    Summable (fun q : Fin d → ℤ => |g (ω₀ + (2 * π / h) • intVec q)|) ∧
    Summable (fun q : Fin d → ℤ => ‖g' (ω₀ + (2 * π / h) • intVec q)‖) ∧
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω₀ + (2 * π / h) • intVec q)) ω₀ := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hu := summable_foldMajorant (d := d) (C := C) (h := h) hs
  have hr0 : 0 < ‖ω₀‖ := norm_pos_iff.2 h0
  set r := min ‖ω₀‖ (π / (2 * h)) with hr
  have hrpos : 0 < r := lt_min hr0 (by positivity)
  -- points of the ball
  have hball : ∀ y ∈ Metric.ball ω₀ r, ‖y‖ ≤ 3 * π / (2 * h) ∧ y ≠ 0 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ‖y‖ ≤ ‖y - ω₀‖ + ‖ω₀‖ := by
      have := norm_add_le (y - ω₀) ω₀; simpa using this
    have h2 : r ≤ π / (2 * h) := min_le_right _ _
    have h3 : r ≤ ‖ω₀‖ := min_le_left _ _
    refine ⟨?_, ?_⟩
    · have e : 3 * π / (2 * h) = π / (2 * h) + π / h := by field_simp; ring
      rw [e]; linarith
    · intro hy0; rw [hy0, zero_sub, norm_neg] at hy; linarith
  have hω₀' : ‖ω₀‖ ≤ 3 * π / (2 * h) := by
    have : π / h ≤ 3 * π / (2 * h) := by
      rw [div_le_div_iff₀ hh (by positivity)]; nlinarith [pi_pos]
    linarith
  have hgbN : ∀ η, η ≠ 0 → |g η| ≤ C * (1 + ‖η‖) ^ (-s) := hgb
  have hsum0 : Summable (fun q : Fin d → ℤ => |g (ω₀ + (2 * π / h) • intVec q)|) :=
    Summable.of_nonneg_of_le (fun q => abs_nonneg _)
      (le_foldMajorant (N := fun η => |g η|) hs0 hC hh hgbN hω₀' h0) hu
  have hsum1 : Summable (fun q : Fin d → ℤ => ‖g' (ω₀ + (2 * π / h) • intVec q)‖) :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _)
      (le_foldMajorant (N := fun η => ‖g' η‖) hs0 hC hh hg'b hω₀' h0) hu
  refine ⟨hsum0, hsum1, ?_⟩
  have key := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (u := foldMajorant C s h)
    (f := fun q y => g (y + (2 * π / h) • intVec q))
    (f' := fun q y => g' (y + (2 * π / h) • intVec q)) (s := Metric.ball ω₀ r) (x₀ := ω₀) (x := ω₀) hu
    Metric.isOpen_ball (convex_ball ω₀ r).isPreconnected ?_ ?_ (Metric.mem_ball_self hrpos)
    (Summable.of_abs hsum0) (Metric.mem_ball_self hrpos)
  · exact key
  · intro q y hy
    obtain ⟨hy1, hy0⟩ := hball y hy
    refine (hasFDerivAt_comp_add_right _).mpr (hg _ ?_)
    by_cases hq : q = 0
    · subst hq; simpa using hy0
    · have hal := alias_norm_ge_half hh hy1 hq
      have hq1 := one_le_norm_intVec hq
      intro h0'; rw [h0', norm_zero] at hal
      have : 0 < ‖intVec q‖ * (π / (2 * h)) := by positivity
      linarith
  · intro q y hy
    obtain ⟨hy1, hy0⟩ := hball y hy
    exact le_foldMajorant (N := fun η => ‖g' η‖) hs0 hC hh hg'b hy1 hy0 q

/-- The envelope `w_γ(η) = (1+|η|_∞)^{-γ}`. -/
noncomputable def wEnv (γ : ℝ) (η : Fin d → ℝ) : ℝ := (1 + ‖η‖) ^ (-γ)

lemma wEnv_nonneg (γ : ℝ) (η : Fin d → ℝ) : 0 ≤ wEnv γ η := rpow_nonneg (by positivity) _

lemma wEnv_le_one {γ : ℝ} (hγ : 0 ≤ γ) (η : Fin d → ℝ) : wEnv γ η ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η]) (by linarith)

/-- Aliases have no smaller envelope: for `ω ∈ C_h` and every `q`, `w_γ(ω_q) ≤ w_γ(ω)` (`γ ≥ 0`). -/
lemma wEnv_alias_le {γ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h)
    (q : Fin d → ℤ) : wEnv γ (ω + (2 * π / h) • intVec q) ≤ wEnv γ ω := by
  by_cases hq : q = 0
  · subst hq; simp
  obtain ⟨h1, h2, h3⟩ := alias_norm_ge hh hω hq
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- **`lem:fold`(2), first claim, on `C_h`**: if `|g| ≤ A w_γ f` with `f ≥ 0` and the folded series of `f` and `g`
converge absolutely, then `|g_h| ≤ A w_γ f_h` on `C_h` (`= A m_γ f_h` there). -/
theorem fold_two_value {g f : (Fin d → ℝ) → ℝ} {A γ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) (hA : 0 ≤ A)
    (hf0 : ∀ η, 0 ≤ f η) (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h)
    (hsg : Summable fun q : Fin d → ℤ => |g (ω + (2 * π / h) • intVec q)|)
    (hsf : Summable fun q : Fin d → ℤ => f (ω + (2 * π / h) • intVec q)) :
    |foldSum h g ω| ≤ A * wEnv γ ω * foldSum h f ω := by
  unfold foldSum
  have hb : ∀ q : Fin d → ℤ, |g (ω + (2 * π / h) • intVec q)| ≤
      A * wEnv γ ω * f (ω + (2 * π / h) • intVec q) := by
    intro q
    calc _ ≤ A * wEnv γ (ω + (2 * π / h) • intVec q) * f (ω + (2 * π / h) • intVec q) := hgf _
      _ ≤ A * wEnv γ ω * f (ω + (2 * π / h) • intVec q) := by
          gcongr
          · exact hf0 _
          · exact wEnv_alias_le hγ hh hω q
  calc |∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q)| ≤ ∑' q : Fin d → ℤ, |g (ω + (2 * π / h) • intVec q)| := by
        have := norm_tsum_le_tsum_norm (f := fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q))
          (by simpa [Real.norm_eq_abs] using hsg)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' q : Fin d → ℤ, A * wEnv γ ω * f (ω + (2 * π / h) • intVec q) :=
        hsg.tsum_le_tsum hb (hsf.mul_left _)
    _ = A * wEnv γ ω * ∑' q : Fin d → ℤ, f (ω + (2 * π / h) • intVec q) := tsum_mul_left

/-- **`lem:fold`(2), gradient claim, on `C_h \ {0}`**: if moreover `‖g'‖ ≤ A w_γ w_1 f` off the origin, then the
derivative of `g_h` at `ω` (the termwise series) has norm at most `A w_γ(ω) w_1(ω) f_h(ω)` (`= A m_γ m_1 f_h`). -/
theorem fold_two_grad {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {f : (Fin d → ℝ) → ℝ} {A γ h : ℝ}
    (hγ : 0 ≤ γ) (hh : 0 < h) (hA : 0 ≤ A) (hf0 : ∀ η, 0 ≤ f η)
    (hgf : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h)
    (hω0 : ω ≠ 0)
    (hsg : Summable fun q : Fin d → ℤ => ‖g' (ω + (2 * π / h) • intVec q)‖)
    (hsf : Summable fun q : Fin d → ℤ => f (ω + (2 * π / h) • intVec q)) :
    ‖∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)‖ ≤ A * wEnv γ ω * wEnv 1 ω * foldSum h f ω := by
  unfold foldSum
  have hb : ∀ q : Fin d → ℤ, ‖g' (ω + (2 * π / h) • intVec q)‖ ≤
      A * wEnv γ ω * wEnv 1 ω * f (ω + (2 * π / h) • intVec q) := by
    intro q
    have hne : ω + (2 * π / h) • intVec q ≠ 0 := by
      by_cases hq : q = 0
      · subst hq; simpa using hω0
      · obtain ⟨h1, h2, h3⟩ := alias_norm_ge hh hω hq
        intro h0; rw [h0, norm_zero] at h1
        have := one_le_norm_intVec hq
        have : 0 < ‖intVec q‖ * (π / h) := by have := div_pos pi_pos hh; positivity
        linarith
    calc _ ≤ A * wEnv γ (ω + (2 * π / h) • intVec q) * wEnv 1 (ω + (2 * π / h) • intVec q) *
          f (ω + (2 * π / h) • intVec q) := hgf _ hne
      _ ≤ A * wEnv γ ω * wEnv 1 ω * f (ω + (2 * π / h) • intVec q) := by
          have h1 := wEnv_alias_le hγ hh hω q
          have h2 := wEnv_alias_le zero_le_one hh hω q
          have := hf0 (ω + (2 * π / h) • intVec q)
          have := wEnv_nonneg γ (ω + (2 * π / h) • intVec q)
          have := wEnv_nonneg 1 (ω + (2 * π / h) • intVec q)
          have := wEnv_nonneg γ ω
          gcongr
  calc _ ≤ ∑' q : Fin d → ℤ, ‖g' (ω + (2 * π / h) • intVec q)‖ := norm_tsum_le_tsum_norm hsg
    _ ≤ ∑' q : Fin d → ℤ, A * wEnv γ ω * wEnv 1 ω * f (ω + (2 * π / h) • intVec q) :=
        hsg.tsum_le_tsum hb (hsf.mul_left _)
    _ = A * wEnv γ ω * wEnv 1 ω * ∑' q : Fin d → ℤ, f (ω + (2 * π / h) • intVec q) := tsum_mul_left

/-- **`lem:fold`(2), assembled**: for `g` differentiable off the origin with `|g| ≤ A w_γ f`, `‖g'‖ ≤ A w_γ w_1 f`,
and `0 ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`: at every `ω ∈ C_h \ {0}`, `g_h` is differentiable, `|g_h| ≤ A m_γ f_h` and
`|∇g_h| ≤ A m_γ m_1 f_h` (on `C_h`, `m_γ = w_γ`). The constant is the same `A` (sup-norm envelopes). -/
theorem fold_two {g f : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A γ C s h : ℝ}
    (hs : (d : ℝ) < s) (hγ : 0 ≤ γ) (hh : 0 < h) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf0 : ∀ η, 0 ≤ f η) (hfC : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η)
    (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η)
    (hg'f : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η)
    {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) (hω0 : ω ≠ 0) :
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω ∧
    |foldSum h g ω| ≤ A * wEnv γ ω * foldSum h f ω ∧
    ‖∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)‖ ≤ A * wEnv γ ω * wEnv 1 ω * foldSum h f ω := by
  -- common majorant `A C (1+|η|)^{-s}`
  have hwle : ∀ γ' : ℝ, 0 ≤ γ' → ∀ η : Fin d → ℝ, wEnv γ' η ≤ 1 := fun γ' h η => wEnv_le_one h η
  have hgb : ∀ η, η ≠ 0 → |g η| ≤ A * C * (1 + ‖η‖) ^ (-s) := by
    intro η _
    calc |g η| ≤ A * wEnv γ η * f η := hgf η
      _ ≤ A * 1 * (C * (1 + ‖η‖) ^ (-s)) := by
          have := wEnv_nonneg γ η
          gcongr
          · exact hf0 η
          · exact hwle γ hγ η
          · exact hfC η
      _ = A * C * (1 + ‖η‖) ^ (-s) := by ring
  have hg'b : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * C * (1 + ‖η‖) ^ (-s) := by
    intro η hη
    calc ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η := hg'f η hη
      _ ≤ A * 1 * 1 * (C * (1 + ‖η‖) ^ (-s)) := by
          have := wEnv_nonneg γ η
          have := wEnv_nonneg 1 η
          gcongr
          · exact hf0 η
          · exact hwle γ hγ η
          · exact hwle 1 zero_le_one η
          · exact hfC η
      _ = A * C * (1 + ‖η‖) ^ (-s) := by ring
  obtain ⟨hs0, hs1, hd⟩ := hasFDerivAt_foldSum hs hh (mul_nonneg hA hC) hg hgb hg'b hω hω0
  have hfb : ∀ η, η ≠ 0 → |f η| ≤ C * (1 + ‖η‖) ^ (-s) := fun η _ => by
    rw [abs_of_nonneg (hf0 η)]; exact hfC η
  have hsf : Summable fun q : Fin d → ℤ => f (ω + (2 * π / h) • intVec q) := by
    have hs0' : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
    have hω' : ‖ω‖ ≤ 3 * π / (2 * h) := by
      have : π / h ≤ 3 * π / (2 * h) := by
        rw [div_le_div_iff₀ hh (by positivity)]; nlinarith [pi_pos]
      linarith
    exact Summable.of_nonneg_of_le (fun q => hf0 _)
      (fun q => (le_abs_self _).trans (le_foldMajorant (N := fun η => |f η|) hs0' hC hh hfb hω' hω0 q))
      (summable_foldMajorant hs)
  exact ⟨hd, fold_two_value hγ hh hA hf0 hgf hω hs0 hsf, fold_two_grad hγ hh hA hf0 hg'f hω hω0 hs1 hsf⟩

/-- **Quotient step of `lem:fold`(3)**: if `F, G` are differentiable at `ω` with `G(ω) > 0`, `|F| ≤ a G`,
`‖F'‖ ≤ a b G` and `‖G'‖ ≤ b' G`, then `‖(F/G)'‖ ≤ a b + a b'`. With `F = (∂_jf)_h`, `G = f_h`, `a = C m_j`,
`b = b' = C m_1` this is `|∇s_{θ,j}| ≤ C m_j m_1`; `|s_{θ,j}| ≤ C m_j` is `|F/G| ≤ a`. -/
theorem quotient_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ}
    {F' G' : E →L[ℝ] ℝ} {x : E} (hF : HasFDerivAt F F' x) (hG : HasFDerivAt G G' x) (hGx : 0 < G x)
    {a b b' : ℝ} (ha : 0 ≤ a) (hFa : |F x| ≤ a * G x) (hF' : ‖F'‖ ≤ a * b * G x) (hG' : ‖G'‖ ≤ b' * G x) :
    |F x / G x| ≤ a ∧
    HasFDerivAt (fun y => F y / G y) ((G x)⁻¹ • F' + (-(F x) / G x ^ 2) • G') x ∧
    ‖(G x)⁻¹ • F' + (-(F x) / G x ^ 2) • G'‖ ≤ a * b + a * b' := by
  have hGinv : HasFDerivAt (fun y => (G y)⁻¹) ((-(G x ^ 2)⁻¹) • G') x :=
    (hasDerivAt_inv hGx.ne').comp_hasFDerivAt x hG
  have hprod := hF.mul hGinv
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hGx, div_le_iff₀ hGx]; exact hFa
  · have e : (fun y => F y / G y) = (fun y => F y) * fun y => (G y)⁻¹ := by
      funext y; simp [div_eq_mul_inv]
    rw [e]
    convert hprod using 1
    rw [smul_smul, add_comm]; congr 1
    ext v; simp [div_eq_mul_inv]
  · calc ‖(G x)⁻¹ • F' + (-(F x) / G x ^ 2) • G'‖ ≤ ‖(G x)⁻¹ • F'‖ + ‖(-(F x) / G x ^ 2) • G'‖ := norm_add_le _ _
      _ = (G x)⁻¹ * ‖F'‖ + |F x| / G x ^ 2 * ‖G'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hGx, abs_div,
            abs_neg, abs_of_pos (by positivity : 0 < G x ^ 2)]
      _ ≤ (G x)⁻¹ * (a * b * G x) + a * G x / G x ^ 2 * (b' * G x) := by
          gcongr
      _ = a * b + a * b' := by field_simp

/-- **`lem:fold`(3), log-gradient**: if `f_h > 0` at `ω` with derivative `F'`, `‖F'‖ ≤ A w_1 f_h` (from `fold_two`
with `g = f`, `γ = 0`), then `log f_h` has derivative `f_h⁻¹ F'` of norm `≤ A w_1(ω)` (`= A m_1` on `C_h`). -/
theorem fold_three_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {G' : E →L[ℝ] ℝ} {x : E}
    (hG : HasFDerivAt G G' x) (hGx : 0 < G x) {B : ℝ} (hG' : ‖G'‖ ≤ B * G x) :
    HasFDerivAt (fun y => Real.log (G y)) ((G x)⁻¹ • G') x ∧ ‖(G x)⁻¹ • G'‖ ≤ B := by
  refine ⟨hG.log hGx.ne', ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hGx, inv_mul_le_iff₀ hGx]
  linarith [mul_comm B (G x)]

/-! ## `lem:symS`: the envelope `Λ̄_h` -/

/-- `Λ̄_h(ω) = 1 + |log{h(1 + dist(ω, S))}|` for a set `S` (in the paper `S = Λ_h^*`, any normed space). -/
noncomputable def LambdaBar {E : Type*} [NormedAddCommGroup E] (h : ℝ) (S : Set E) (ω : E) : ℝ :=
  1 + |Real.log (h * (1 + Metric.infDist ω S))|

/-- `1 + log(1+x) ≤ 2(1+x)^{1/2}` for `x ≥ 0`. -/
lemma one_add_log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : 1 + Real.log (1 + x) ≤ 2 * Real.sqrt (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  set u := Real.sqrt (1 + x)
  have hu : 1 ≤ u := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hu2 : u ^ 2 = 1 + x := Real.sq_sqrt h1.le
  have hl : Real.log (1 + x) = 2 * Real.log u := by
    rw [← hu2, Real.log_pow]; norm_num
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
  rw [hl]; linarith

/-- **`lem:symS`, last claim**: `Λ̄_h(ω+ξ) ≤ {1+log(1+|ξ|)} Λ̄_h(ω) ≤ 2(1+|ξ|)^{1/2} Λ̄_h(ω)` (any `h > 0`, any
nonempty set `S`; the distance to `S` is `1`-Lipschitz). -/
theorem symS_envelope {E : Type*} [NormedAddCommGroup E] {h : ℝ} (hh : 0 < h) (S : Set E) (ω ξ : E) :
    LambdaBar h S (ω + ξ) ≤ (1 + Real.log (1 + ‖ξ‖)) * LambdaBar h S ω ∧
    (1 + Real.log (1 + ‖ξ‖)) * LambdaBar h S ω ≤ 2 * Real.sqrt (1 + ‖ξ‖) * LambdaBar h S ω := by
  unfold LambdaBar
  set D1 := Metric.infDist ω S
  set D2 := Metric.infDist (ω + ξ) S
  have hD1 : 0 ≤ D1 := Metric.infDist_nonneg
  have hD2 : 0 ≤ D2 := Metric.infDist_nonneg
  have hlip1 : D2 ≤ D1 + ‖ξ‖ := by
    have := Metric.infDist_le_infDist_add_dist (s := S) (x := ω + ξ) (y := ω)
    rwa [dist_eq_norm, add_sub_cancel_left] at this
  have hlip2 : D1 ≤ D2 + ‖ξ‖ := by
    have := Metric.infDist_le_infDist_add_dist (s := S) (x := ω) (y := ω + ξ)
    rwa [dist_eq_norm, sub_add_cancel_left, norm_neg] at this
  have hξ := norm_nonneg ξ
  set X := 1 + ‖ξ‖
  have hX : 1 ≤ X := by simp [X]
  -- `Δ(ω)/(1+|ξ|) ≤ Δ(ω+ξ) ≤ (1+|ξ|)Δ(ω)`
  have hup : h * (1 + D2) ≤ X * (h * (1 + D1)) := by
    simp only [X]; nlinarith [mul_nonneg hh.le (mul_nonneg hD1 hξ)]
  have hlo : h * (1 + D1) ≤ X * (h * (1 + D2)) := by
    simp only [X]; nlinarith [mul_nonneg hh.le (mul_nonneg hD2 hξ)]
  have hpos1 : 0 < h * (1 + D1) := by positivity
  have hpos2 : 0 < h * (1 + D2) := by positivity
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have key : |Real.log (h * (1 + D2))| ≤ |Real.log (h * (1 + D1))| + Real.log X := by
    have u1 : Real.log (h * (1 + D2)) ≤ Real.log X + Real.log (h * (1 + D1)) := by
      rw [← Real.log_mul (by linarith) hpos1.ne']; exact Real.log_le_log hpos2 hup
    have u2 : Real.log (h * (1 + D1)) ≤ Real.log X + Real.log (h * (1 + D2)) := by
      rw [← Real.log_mul (by linarith) hpos2.ne']; exact Real.log_le_log hpos1 hlo
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log (h * (1 + D1))); linarith
    · have := le_abs_self (Real.log (h * (1 + D1))); linarith
  have hA := abs_nonneg (Real.log (h * (1 + D1)))
  constructor
  · nlinarith
  · have := one_add_log_le_two_sqrt hξ
    have : 0 ≤ 1 + |Real.log (h * (1 + D1))| := by linarith
    gcongr

/-! ## `lem:intS`: the last two claims -/

/-- **`lem:intS`, last claim** (sup-norm form): for `0 < h ≤ 1`, `δ ∈ (0, 1/2]` and `ω ∈ C_h \ C_h^δ`
(`(1-δ)π/h ≤ |ω|_∞ ≤ π/h`), `Λ_h(ω) = 1 + |log{h(1+|ω|_∞)}| ≤ C₀ = 1 + log(1+π)`, independent of `δ`. (With the
Euclidean norm the constant is `1 + log(1+√d π)`, as in the paper.) -/
theorem intS_boundary {h δ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hδ : δ ≤ 1 / 2) {ω : Fin d → ℝ}
    (hlo : (1 - δ) * (π / h) ≤ ‖ω‖) (hhi : ‖ω‖ ≤ π / h) :
    1 + |Real.log (h * (1 + ‖ω‖))| ≤ 1 + Real.log (1 + π) := by
  have hpi := pi_gt_three
  have h1 : 1 ≤ h * (1 + ‖ω‖) := by
    have : π / 2 ≤ h * ‖ω‖ := by
      have e : h * ((1 - δ) * (π / h)) = (1 - δ) * π := by field_simp
      have := mul_le_mul_of_nonneg_left hlo hh.le
      rw [e] at this; nlinarith
    nlinarith
  have h2 : h * (1 + ‖ω‖) ≤ 1 + π := by
    have : h * ‖ω‖ ≤ π := by
      have := mul_le_mul_of_nonneg_left hhi hh.le
      rwa [mul_div_cancel₀ _ hh.ne'] at this
    nlinarith
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  linarith [Real.log_le_log (by linarith) h2]

/-- On a fixed ball `|ω| ≤ ρ` and for `h(1+ρ) ≤ 1`: `Λ_h(ω) ≤ 1 + log(1/h)`. -/
lemma Lambda_le_on_ball {E : Type*} [NormedAddCommGroup E] {h ρ : ℝ} (hh : 0 < h) (hρh : h * (1 + ρ) ≤ 1)
    {ω : E} (hω : ‖ω‖ ≤ ρ) : 1 + |Real.log (h * (1 + ‖ω‖))| ≤ 1 + Real.log (1 / h) := by
  have hp : 0 < h * (1 + ‖ω‖) := by positivity
  have hle : h * (1 + ‖ω‖) ≤ 1 := le_trans (by gcongr) hρh
  have hge : h ≤ h * (1 + ‖ω‖) := by nlinarith [norm_nonneg ω]
  rw [abs_of_nonpos (Real.log_nonpos hp.le hle), one_div, Real.log_inv]
  linarith [Real.log_le_log hh hge]

/-- `h^d (1 + log(1/h))² → 0` as `h → 0⁺` (`d ≥ 1`). -/
lemma tendsto_pow_mul_one_add_log_sq {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun h : ℝ => h ^ d * (1 + Real.log (1 / h)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  -- substitute `x = 1/h → ∞`
  have hx : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have key : Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 / x ^ d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      have e : ∀ x : ℝ, (1 + Real.log x) ^ 2 / x =
          Real.log x ^ 2 / (1 * x + 0) + 2 * (Real.log x ^ 1 / (1 * x + 0)) + 1 / x := by
        intro x; ring
      simp_rw [e]
      have a1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have a2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have a3 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero
      simpa using (a1.add (a2.const_mul 2)).add a3
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hxd : x ≤ x ^ d := by
        calc x = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ d := pow_le_pow_right₀ hx hd
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hxd
  have := key.comp hx
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp, one_div, inv_pow]
  have : (0:ℝ) < h := hh
  field_simp

/-- **`lem:intS`, third claim**: `h^d ∫_{B(0,ρ)} Λ_h² → 0` for fixed `ρ` (any finite-measure set inside the ball,
any measure; `d ≥ 1`). -/
theorem intS_ball {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
    {ρ : ℝ} (hfin : μ (Metric.closedBall (0 : E) ρ) < ⊤) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun h : ℝ => h ^ d * ∫ ω in Metric.closedBall (0 : E) ρ, (1 + |Real.log (h * (1 + ‖ω‖))|) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  set V := μ.real (Metric.closedBall (0 : E) ρ)
  have hlim := (tendsto_pow_mul_one_add_log_sq hd).const_mul V
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have : (0:ℝ) < h := hh
    exact mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg measurableSet_closedBall
      fun _ _ => sq_nonneg _)
  · have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), h * (1 + ρ) ≤ 1 := by
      have : Tendsto (fun h : ℝ => h * (1 + ρ)) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_id.mul continuous_const).tendsto (0:ℝ) (f := fun h : ℝ => h * (1 + ρ))
        simpa using this.mono_left nhdsWithin_le_nhds
      exact this.eventually (ge_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, hev] with h hh hρh
    have hh' : (0:ℝ) < h := hh
    have hbd : ∀ ω ∈ Metric.closedBall (0 : E) ρ,
        (1 + |Real.log (h * (1 + ‖ω‖))|) ^ 2 ≤ (1 + Real.log (1 / h)) ^ 2 := by
      intro ω hω
      rw [Metric.mem_closedBall, dist_zero_right] at hω
      exact pow_le_pow_left₀ (by positivity) (Lambda_le_on_ball hh' hρh hω) 2
    have hint : ∫ ω in Metric.closedBall (0 : E) ρ, (1 + |Real.log (h * (1 + ‖ω‖))|) ^ 2 ∂μ ≤
        V * (1 + Real.log (1 / h)) ^ 2 := by
      have hfin' : (μ.restrict (Metric.closedBall (0 : E) ρ)) Set.univ < ⊤ := by
        rw [MeasureTheory.Measure.restrict_apply_univ]; exact hfin
      have : MeasureTheory.IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) ρ)) := ⟨hfin'⟩
      calc _ ≤ ∫ _ω in Metric.closedBall (0 : E) ρ, (1 + Real.log (1 / h)) ^ 2 ∂μ := by
            refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_closedBall hbd
            · refine MeasureTheory.Integrable.mono' (g := fun _ => (1 + Real.log (1 / h)) ^ 2)
                (MeasureTheory.integrable_const _) ?_ ?_
              · exact (by fun_prop : Measurable fun ω : E =>
                  (1 + |Real.log (h * (1 + ‖ω‖))|) ^ 2).aestronglyMeasurable
              · refine (MeasureTheory.ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall ?_)
                intro ω hω
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd ω hω
            · exact MeasureTheory.integrable_const _
        _ = V * (1 + Real.log (1 / h)) ^ 2 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    calc h ^ d * ∫ ω in Metric.closedBall (0 : E) ρ, (1 + |Real.log (h * (1 + ‖ω‖))|) ^ 2 ∂μ
        ≤ h ^ d * (V * (1 + Real.log (1 / h)) ^ 2) := by gcongr
      _ = V * (h ^ d * (1 + Real.log (1 / h)) ^ 2) := by ring

end FoldedSeries

end GaussianLean
