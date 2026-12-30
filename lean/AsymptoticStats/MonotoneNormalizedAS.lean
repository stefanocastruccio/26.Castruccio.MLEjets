import AsymptoticStats.AeTailSummable

/-!
# Almost sure limsup/liminf of monotone normalized sequences from a variance bound

Let `Z_n ≥ 0` be nondecreasing in `n` (pointwise), `0 ≤ Z_n ≤ M n^α` (`0 < α ≤ 1`), and
`Var Z_n ≤ K(n(φ_n - φ_{n-1}) + n^α)` for a nondecreasing `0 ≤ φ_n ≤ C n^α`. Then, almost surely,
`limsup Z_n/n^α = limsup E Z_n/n^α` and `liminf Z_n/n^α = liminf E Z_n/n^α`.

The proof (as in `supp/part1.tex`, `prop:random`): on blocks `W_k = (k^r, (k+1)^r]`, `rα ≥ 3`, choose `n_k` with the
smallest increment `δ_n = φ_n - φ_{n-1}` (`exists_block_min`), so `∑_k Var(Z_{n_k}/n_k^α) < ∞`; Chebyshev and
Borel–Cantelli (`ae_tendsto_zero_of_tail_le`) give `Z_{n_k}/n_k^α - E Z_{n_k}/n_k^α → 0` a.s.; monotonicity and
`n_{k+1}/n_k → 1` sandwich every `n` between consecutive `n_k` (`limsup_liminf_eq_of_sandwich`, deterministic).

* `limsup_le_limsup_of_exists_ge`, `liminf_le_liminf_of_exists_ge`: comparison of limsup/liminf of bounded sequences;
* `exists_bracket`: every `n ≥ n_0` lies in some `[n_k, n_{k+1})`;
* `limsup_liminf_eq_of_sandwich`: the deterministic sandwich;
* `sum_Ioc_sub_telescope`, `exists_block_min`: block selection;
* `ae_limsup_liminf_eq_of_monotone_var`: the main theorem.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace AsymptoticStats

section Deterministic

variable {x y : ℕ → ℝ} {M : ℝ}

/-- If for every `η > 0` and `N`, eventually `x_n ≤ y_m + η` for some `m ≥ N`, then `limsup x ≤ limsup y`
(sequences in `[0,M]`). -/
lemma limsup_le_limsup_of_exists_ge (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M) (hy : ∀ n, 0 ≤ y n ∧ y n ≤ M)
    (h : ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∀ᶠ n in atTop, ∃ m ≥ N, x n ≤ y m + η) :
    limsup x atTop ≤ limsup y atTop := by
  have hyb : IsBoundedUnder (· ≤ ·) atTop y := isBoundedUnder_of ⟨M, fun n => (hy n).2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : limsup y atTop < limsup y atTop + ε / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt hyb)
  have hle : limsup x atTop ≤ limsup y atTop + ε / 2 + ε / 2 := by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => (hx n).1) ?_
    filter_upwards [h (ε / 2) (by linarith) N] with n ⟨m, hm, hxm⟩
    linarith [hN m hm]
  linarith

/-- If for every `η > 0` and `N`, eventually `x_m ≤ y_n + η` for some `m ≥ N`, then `liminf x ≤ liminf y`
(sequences in `[0,M]`). -/
lemma liminf_le_liminf_of_exists_ge (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M) (hy : ∀ n, 0 ≤ y n ∧ y n ≤ M)
    (h : ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∀ᶠ n in atTop, ∃ m ≥ N, x m ≤ y n + η) :
    liminf x atTop ≤ liminf y atTop := by
  have hxb : IsBoundedUnder (· ≥ ·) atTop x := isBoundedUnder_of ⟨0, fun n => (hx n).1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : liminf y atTop < liminf y atTop + ε / 2 := by linarith
  have hfr := frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop fun n => (hy n).2) hlt
  have hle : liminf x atTop ≤ liminf y atTop + ε / 2 + ε / 2 := by
    refine liminf_le_of_frequently_le ?_ hxb
    rw [frequently_atTop]
    intro N
    obtain ⟨n, ⟨m, hm, hxm⟩, hyn⟩ := ((h (ε / 2) (by linarith) N).and_frequently hfr).exists
    exact ⟨m, hm, by linarith⟩
  linarith

/-- Every `n ≥ n_0` lies in a bracket `[n_k, n_{k+1})` of a strictly increasing sequence. -/
lemma exists_bracket {nk : ℕ → ℕ} (h : StrictMono nk) {n : ℕ} (hn : nk 0 ≤ n) :
    ∃ k, nk k ≤ n ∧ n < nk (k + 1) := by
  classical
  have hex : ∃ k, n < nk (k + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (h.id_le (n + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases hk : Nat.find hex with _ | j
  · simpa using hn
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    exact not_lt.1 this

/-- The two comparison conditions from the sandwich, for `(x,y)`. -/
lemma sandwich_aux {g : ℕ → ℝ} {nk : ℕ → ℕ} (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M) (hy : ∀ n, 0 ≤ y n ∧ y n ≤ M)
    (hg : ∀ n, 0 < g n) (hgm : Monotone g) (hxm : Monotone fun n => g n * x n)
    (hym : Monotone fun n => g n * y n) (hnk : StrictMono nk)
    (hρ : Tendsto (fun k => g (nk (k + 1)) / g (nk k)) atTop (𝓝 1))
    (hxy : Tendsto (fun k => x (nk k) - y (nk k)) atTop (𝓝 0)) :
    (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∀ᶠ n in atTop, ∃ m ≥ N, x n ≤ y m + η) ∧
    (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∀ᶠ n in atTop, ∃ m ≥ N, x m ≤ y n + η) := by
  have hM : 0 ≤ M := (hx 0).1.trans (hx 0).2
  have key : ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∀ᶠ n in atTop, ∃ k ≥ N, nk k ≤ n ∧ n < nk (k + 1) ∧
      g (nk (k + 1)) / g (nk k) ≤ 1 + η ∧ |x (nk k) - y (nk k)| ≤ η ∧
      |x (nk (k + 1)) - y (nk (k + 1))| ≤ η := by
    intro η hη N
    have h1 := hρ.eventually (Iic_mem_nhds (show (1 : ℝ) < 1 + η by linarith))
    have h2 := (tendsto_zero_iff_abs_tendsto_zero _ |>.1 hxy).eventually (Iic_mem_nhds hη)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.and h2)
    filter_upwards [eventually_ge_atTop (nk (K + N))] with n hn
    obtain ⟨k, hk1, hk2⟩ := exists_bracket hnk ((hnk.monotone (Nat.zero_le _)).trans hn)
    have hKk : K + N < k + 1 := hnk.lt_iff_lt.1 (lt_of_le_of_lt hn hk2)
    exact ⟨k, by omega, hk1, hk2, (hK k (by omega)).1, (hK k (by omega)).2, (hK (k + 1) (by omega)).2⟩
  refine ⟨fun η hη N => ?_, fun η hη N => ?_⟩
  all_goals
    set η' := min 1 (η / (M + 2)) with hη'
    have hη'0 : 0 < η' := lt_min one_pos (div_pos hη (by linarith))
    have hη'1 : η' ≤ 1 := min_le_left _ _
    have hη'2 : η' * (M + 2) ≤ η := by
      have := min_le_right 1 (η / (M + 2)); rw [← hη'] at this
      calc η' * (M + 2) ≤ η / (M + 2) * (M + 2) := mul_le_mul_of_nonneg_right this (by linarith)
        _ = η := div_mul_cancel₀ _ (by linarith)
  · filter_upwards [key η' hη'0 N] with n ⟨k, hkN, hk1, hk2, hρk, _, hc⟩
    refine ⟨nk (k + 1), le_trans (show N ≤ k + 1 by omega) (hnk.id_le _), ?_⟩
    set m := nk (k + 1)
    have hgn : g (nk k) ≤ g n := hgm hk1
    have hmono : g n * x n ≤ g m * x m := hxm hk2.le
    have hxn : x n ≤ g m / g (nk k) * x m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hg _)]
      nlinarith [(hx n).1, hg (nk k)]
    have hxm' : x m ≤ y m + η' := by linarith [le_abs_self (x m - y m)]
    have hρ0 : 0 ≤ g m / g (nk k) := (div_pos (hg _) (hg _)).le
    calc x n ≤ g m / g (nk k) * x m := hxn
      _ ≤ (1 + η') * (y m + η') := mul_le_mul hρk hxm' (hx m).1 (by linarith)
      _ ≤ y m + η := by nlinarith [(hy m).1, (hy m).2]
  · filter_upwards [key η' hη'0 N] with n ⟨k, hkN, hk1, hk2, hρk, hc, _⟩
    refine ⟨nk k, le_trans hkN (hnk.id_le _), ?_⟩
    have hgk : g n ≤ g (nk (k + 1)) := hgm hk2.le
    have hmono : g (nk k) * y (nk k) ≤ g n * y n := hym hk1
    have hyk : y (nk k) ≤ g (nk (k + 1)) / g (nk k) * y n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hg _)]
      nlinarith [(hy n).1, hg n]
    have hxk : x (nk k) ≤ y (nk k) + η' := by linarith [le_abs_self (x (nk k) - y (nk k))]
    calc x (nk k) ≤ g (nk (k + 1)) / g (nk k) * y n + η' := by linarith
      _ ≤ (1 + η') * y n + η' := by nlinarith [(hy n).1]
      _ ≤ y n + η := by nlinarith [(hy n).1, (hy n).2]

/-- **Deterministic sandwich.** Let `x, y` take values in `[0,M]`, `g > 0` nondecreasing with `g·x`, `g·y`
nondecreasing, and `n_k` strictly increasing with `g(n_{k+1})/g(n_k) → 1` and `x_{n_k} - y_{n_k} → 0`. Then
`limsup x = limsup y` and `liminf x = liminf y`. -/
theorem limsup_liminf_eq_of_sandwich {g : ℕ → ℝ} {nk : ℕ → ℕ} (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M)
    (hy : ∀ n, 0 ≤ y n ∧ y n ≤ M) (hg : ∀ n, 0 < g n) (hgm : Monotone g) (hxm : Monotone fun n => g n * x n)
    (hym : Monotone fun n => g n * y n) (hnk : StrictMono nk)
    (hρ : Tendsto (fun k => g (nk (k + 1)) / g (nk k)) atTop (𝓝 1))
    (hxy : Tendsto (fun k => x (nk k) - y (nk k)) atTop (𝓝 0)) :
    limsup x atTop = limsup y atTop ∧ liminf x atTop = liminf y atTop := by
  have hyx : Tendsto (fun k => y (nk k) - x (nk k)) atTop (𝓝 0) := by
    simpa using hxy.neg
  obtain ⟨a1, a2⟩ := sandwich_aux hx hy hg hgm hxm hym hnk hρ hxy
  obtain ⟨b1, b2⟩ := sandwich_aux hy hx hg hgm hym hxm hnk hρ hyx
  exact ⟨le_antisymm (limsup_le_limsup_of_exists_ge hx hy a1) (limsup_le_limsup_of_exists_ge hy hx b1),
    le_antisymm (liminf_le_liminf_of_exists_ge hx hy a2) (liminf_le_liminf_of_exists_ge hy hx b2)⟩

end Deterministic

section Selection

/-- Telescoping over `(a,b]`. -/
lemma sum_Ioc_sub_telescope (φ : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, (φ m - φ (m - 1)) = φ b - φ a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ioc_succ_top hab, ih, Nat.add_sub_cancel]; ring

/-- On a nonempty block `(a,b]` some `n` has `(b-a)δ_n ≤ ∑_{(a,b]}δ`. -/
lemma exists_block_min (δ : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∃ n ∈ Finset.Ioc a b, ((b - a : ℕ) : ℝ) * δ n ≤ ∑ m ∈ Finset.Ioc a b, δ m := by
  obtain ⟨n, hn, hmin⟩ := (Finset.Ioc a b).exists_min_image δ (Finset.nonempty_Ioc.2 hab)
  refine ⟨n, hn, ?_⟩
  calc ((b - a : ℕ) : ℝ) * δ n = ∑ _m ∈ Finset.Ioc a b, δ n := by simp [Nat.card_Ioc]
    _ ≤ _ := Finset.sum_le_sum hmin

/-- `y ≤ x ≤ cy` (`y > 0`) gives `x^s ≤ c^{|s|}y^s` for every real `s`. -/
lemma rpow_le_of_bracket {x y c s : ℝ} (hy : 0 < y) (h1 : y ≤ x) (h2 : x ≤ c * y) :
    x ^ s ≤ c ^ |s| * y ^ s := by
  have hc : 1 ≤ c := by
    by_contra hc; push Not at hc; nlinarith
  have hx : 0 < x := hy.trans_le h1
  have ht1 : 1 ≤ x / y := by rw [le_div_iff₀ hy]; linarith
  have ht2 : x / y ≤ c := by rw [div_le_iff₀ hy]; linarith
  have e : x ^ s = (x / y) ^ s * y ^ s := by
    rw [← Real.mul_rpow (by positivity) hy.le, div_mul_cancel₀ _ hy.ne']
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _)
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact Real.rpow_le_rpow (by linarith) ht2 hs
  · exact (Real.rpow_le_one_of_one_le_of_nonpos ht1 hs.le).trans (Real.one_le_rpow hc (abs_nonneg _))

/-- **Block selection.** For `φ` nondecreasing with `0 ≤ φ_n ≤ Cn^α` (`α > 0`) there are `n_k ≥ 1` strictly
increasing with `(n_{k+1}/n_k)^α → 1` and `∑_k (n_kδ_{n_k} + n_k^α)/n_k^{2α} < ∞`, `δ_n = φ_n - φ_{n-1}`. -/
theorem exists_subseq_summable {φ : ℕ → ℝ} {α Cφ : ℝ} (hα : 0 < α) (hφm : Monotone φ)
    (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ Cφ * (n : ℝ) ^ α) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ (∀ k, 1 ≤ nk k) ∧
      Tendsto (fun k => ((nk (k + 1) : ℝ) / nk k) ^ α) atTop (𝓝 1) ∧
      Summable fun k => ((nk k : ℝ) * (φ (nk k) - φ (nk k - 1)) + (nk k : ℝ) ^ α) / ((nk k : ℝ) ^ α) ^ 2 := by
  set r : ℕ := ⌈3 / α⌉₊ with hr
  have hr3 : 3 ≤ (r : ℝ) * α := by
    have := Nat.le_ceil (3 / α); rw [← hr] at this
    rwa [div_le_iff₀ hα] at this
  have hr1 : 1 ≤ r := by
    by_contra h; push Not at h; interval_cases r; simp at hr3; linarith
  have hblk : ∀ k : ℕ, k ^ r < (k + 1) ^ r := fun k => Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by omega)
  choose nk hnk hmin using fun k => exists_block_min (fun n => φ n - φ (n - 1)) (hblk k)
  have hlo : ∀ k, k ^ r < nk k := fun k => (Finset.mem_Ioc.1 (hnk k)).1
  have hhi : ∀ k, nk k ≤ (k + 1) ^ r := fun k => (Finset.mem_Ioc.1 (hnk k)).2
  have hmono : StrictMono nk := strictMono_nat_of_lt_succ fun k =>
    lt_of_le_of_lt (hhi k) (hlo (k + 1))
  have hpos : ∀ k, 1 ≤ nk k := fun k => by have := hlo k; omega
  refine ⟨nk, hmono, hpos, ?_, ?_⟩
  · -- ratio: `1 ≤ n_{k+1}/n_k ≤ (1 + 2/k)^r`
    have hu : Tendsto (fun k : ℕ => ((1 + 2 / (k : ℝ)) ^ r) ^ α) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => 1 + 2 / (k : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
      simpa using (h1.pow r).rpow_const (Or.inl (by simp))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · refine Eventually.of_forall fun k => Real.one_le_rpow ?_ hα.le
      have h0 : (0 : ℝ) < nk k := by exact_mod_cast hpos k
      rw [le_div_iff₀ h0, one_mul]; exact_mod_cast (hmono (Nat.lt_succ_self k)).le
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have h0 : (0 : ℝ) < nk k := by exact_mod_cast hpos k
      refine Real.rpow_le_rpow (by positivity) ?_ hα.le
      have a1 : ((k : ℝ)) ^ r ≤ nk k := by exact_mod_cast (hlo k).le
      have a2 : (nk (k + 1) : ℝ) ≤ ((k : ℝ) + 2) ^ r := by
        have := hhi (k + 1); exact_mod_cast this
      have e : (1 + 2 / (k : ℝ)) ^ r = ((k : ℝ) + 2) ^ r / (k : ℝ) ^ r := by
        rw [← div_pow]; congr 1; field_simp
      rw [e, div_le_div_iff₀ h0 (by positivity)]
      exact mul_le_mul a2 a1 (by positivity) (by positivity)
  · -- summability: the term is at most `A k^{1-rα} + B k^{-rα}` for `k ≥ 1`
    set c : ℝ := 2 ^ r
    set A : ℝ := c ^ |1 - 2 * α| * (Cφ * c ^ α)
    have hsum : Summable fun k : ℕ => A * (k : ℝ) ^ (1 - r * α) + c ^ α * (k : ℝ) ^ (-(r * α)) :=
      ((Real.summable_nat_rpow.2 (by linarith)).mul_left A).add
        ((Real.summable_nat_rpow.2 (by linarith)).mul_left _)
    refine Summable.of_norm_bounded_eventually hsum ?_
    filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    set n := nk k
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos k
    set P : ℝ := (k : ℝ) ^ r
    have hP : 0 < P := by positivity
    have hPr : P = (k : ℝ) ^ (r : ℝ) := (Real.rpow_natCast _ _).symm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hPn : P ≤ n := by show (k : ℝ) ^ r ≤ (nk k : ℝ); exact_mod_cast (hlo k).le
    have hnc : (n : ℝ) ≤ c * P := by
      have : (n : ℝ) ≤ ((k : ℝ) + 1) ^ r := by exact_mod_cast hhi k
      refine this.trans ?_
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) r
    have hδ0 : 0 ≤ φ n - φ (n - 1) := sub_nonneg.2 (hφm (Nat.sub_le _ _))
    -- `k^{r-1} δ ≤ Cφ c^α P^α`
    have hδ : (k : ℝ) ^ ((r : ℝ) - 1) * (φ n - φ (n - 1)) ≤ Cφ * c ^ α * P ^ α := by
      have h1 := hmin k
      rw [sum_Ioc_sub_telescope φ (hblk k).le] at h1
      have hlen : (k : ℝ) ^ ((r : ℝ) - 1) ≤ (((k + 1) ^ r - k ^ r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hblk k).le]; push_cast
        rw [Real.rpow_sub hk0, Real.rpow_one, Real.rpow_natCast]
        obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        rw [hs, pow_succ, pow_succ, mul_div_assoc, div_self hk0.ne', mul_one]
        have : (k : ℝ) ^ s ≤ ((k : ℝ) + 1) ^ s := pow_le_pow_left₀ hk0.le (by linarith) s
        nlinarith
      have hφb : φ ((k + 1) ^ r) ≤ Cφ * c ^ α * P ^ α := by
        refine (hφ _).2.trans ?_
        have hb := rpow_le_of_bracket (s := α) hP (show P ≤ (((k + 1) ^ r : ℕ) : ℝ) by
          push_cast; exact pow_le_pow_left₀ hk0.le (by linarith) r) (show (((k + 1) ^ r : ℕ) : ℝ) ≤ c * P by
          push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) r)
        rw [abs_of_pos hα] at hb
        have hC : 0 ≤ Cφ := by
          have := (hφ 1).1.trans (hφ 1).2; simpa using this
        calc Cφ * (((k + 1) ^ r : ℕ) : ℝ) ^ α ≤ Cφ * (c ^ α * P ^ α) := mul_le_mul_of_nonneg_left hb hC
          _ = _ := by ring
      calc (k : ℝ) ^ ((r : ℝ) - 1) * (φ n - φ (n - 1))
          ≤ (((k + 1) ^ r - k ^ r : ℕ) : ℝ) * (φ n - φ (n - 1)) := mul_le_mul_of_nonneg_right hlen hδ0
        _ ≤ φ ((k + 1) ^ r) - φ (k ^ r) := h1
        _ ≤ Cφ * c ^ α * P ^ α := by linarith [(hφ (k ^ r)).1]
    have hb1 := rpow_le_of_bracket (s := 1 - 2 * α) hP hPn hnc
    have hb2 := rpow_le_of_bracket (s := -α) hP hPn hnc
    rw [abs_neg, abs_of_pos hα] at hb2
    have eterm : ((n : ℝ) * (φ n - φ (n - 1)) + (n : ℝ) ^ α) / ((n : ℝ) ^ α) ^ 2 =
        (n : ℝ) ^ (1 - 2 * α) * (φ n - φ (n - 1)) + (n : ℝ) ^ (-α) := by
      rw [Real.rpow_sub hn0, Real.rpow_neg hn0.le, Real.rpow_one, Real.rpow_mul hn0.le]
      have : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
      rw [show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ (2 : ℕ) from Real.rpow_natCast _ 2]
      rw [show ((n : ℝ) ^ (2 : ℕ)) ^ α = ((n : ℝ) ^ α) ^ (2 : ℕ) by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le, mul_comm]]
      field_simp
    have hKexp : (k : ℝ) ^ (1 - r * α) = P ^ (1 - 2 * α) * P ^ α / (k : ℝ) ^ ((r : ℝ) - 1) := by
      rw [hPr, ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le, ← Real.rpow_add hk0, ← Real.rpow_sub hk0]
      congr 1; ring
    have hKexp2 : (k : ℝ) ^ (-(r * α)) = P ^ (-α) := by
      rw [hPr, ← Real.rpow_mul hk0.le]; congr 1; ring
    have hkr : 0 < (k : ℝ) ^ ((r : ℝ) - 1) := Real.rpow_pos_of_pos hk0 _
    have hδ' : φ n - φ (n - 1) ≤ Cφ * c ^ α * P ^ α / (k : ℝ) ^ ((r : ℝ) - 1) := by
      rw [le_div_iff₀ hkr, mul_comm]; exact hδ
    have hterm0 : 0 ≤ (n : ℝ) ^ (1 - 2 * α) * (φ n - φ (n - 1)) + (n : ℝ) ^ (-α) := by positivity
    rw [Real.norm_eq_abs, eterm, abs_of_nonneg hterm0, hKexp, hKexp2]
    have hcα : 0 ≤ c ^ |1 - 2 * α| := by positivity
    have hP1 : 0 ≤ P ^ (1 - 2 * α) := by positivity
    calc (n : ℝ) ^ (1 - 2 * α) * (φ n - φ (n - 1)) + (n : ℝ) ^ (-α)
        ≤ c ^ |1 - 2 * α| * P ^ (1 - 2 * α) * (Cφ * c ^ α * P ^ α / (k : ℝ) ^ ((r : ℝ) - 1)) +
          c ^ α * P ^ (-α) := by
          gcongr
      _ = A * (P ^ (1 - 2 * α) * P ^ α / (k : ℝ) ^ ((r : ℝ) - 1)) + c ^ α * P ^ (-α) := by ring

end Selection

section Main

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Chebyshev for the normalized variable**: `P(|Z/c - EZ/c| ≥ ε) ≤ Var Z/(εc)²`. -/
lemma meas_ge_div_le_variance (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    P {ω | ε ≤ |Z ω / c - (∫ ω', Z ω' ∂P) / c|} ≤ ENNReal.ofReal (variance Z P / (ε * c) ^ 2) := by
  have e : {ω | ε ≤ |Z ω / c - (∫ ω', Z ω' ∂P) / c|} = {ω | ε * c ≤ |Z ω - ∫ ω', Z ω' ∂P|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sub_div, abs_div, abs_of_pos hc, le_div_iff₀ hc]
  rw [e]
  exact meas_ge_le_variance_div_sq hZ (mul_pos hε hc)

/-- **Almost sure limsup/liminf of a monotone normalized sequence.** Let `Z_n ∈ L²(P)` be pointwise nondecreasing
in `n`, `0 ≤ Z_n ≤ Mn^α` (`α > 0`), and `Var Z_n ≤ K(n(φ_n - φ_{n-1}) + n^α)` (`n ≥ 1`, `K ≥ 0`) for a nondecreasing
`φ` with `0 ≤ φ_n ≤ C_φn^α`. Then almost surely `limsup_n Z_n/n^α = limsup_n EZ_n/n^α` and
`liminf_n Z_n/n^α = liminf_n EZ_n/n^α`. -/
theorem ae_limsup_liminf_eq_of_monotone_var (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    {φ : ℕ → ℝ} {α M K Cφ : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hL2 : ∀ n, MemLp (Z n) 2 P)
    (hmono : ∀ n ω, Z n ω ≤ Z (n + 1) ω) (hbd : ∀ n ω, 0 ≤ Z n ω ∧ Z n ω ≤ M * (n : ℝ) ^ α)
    (hφm : Monotone φ) (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ Cφ * (n : ℝ) ^ α)
    (hvar : ∀ n, 1 ≤ n → variance (Z n) P ≤ K * ((n : ℝ) * (φ n - φ (n - 1)) + (n : ℝ) ^ α)) :
    ∀ᵐ ω ∂P, limsup (fun n => Z n ω / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', Z n ω' ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => Z n ω / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', Z n ω' ∂P) / (n : ℝ) ^ α) atTop := by
  obtain ⟨nk, hnk, hpos, hρ, hsum⟩ := exists_subseq_summable hα hφm hφ
  have hint : ∀ n, Integrable (Z n) P := fun n => (hL2 n).integrable one_le_two
  -- a.s. convergence along `n_k`
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k => Z (nk k) ω / (nk k : ℝ) ^ α -
      (∫ ω', Z (nk k) ω' ∂P) / (nk k : ℝ) ^ α) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tail_le P _ fun ε hε => ?_
    refine ⟨fun k => K * (((nk k : ℝ) * (φ (nk k) - φ (nk k - 1)) + (nk k : ℝ) ^ α) /
      ((nk k : ℝ) ^ α) ^ 2) / ε ^ 2, fun k => ?_, (hsum.mul_left K).div_const _, fun k => ?_⟩
    · have : 0 ≤ φ (nk k) - φ (nk k - 1) := sub_nonneg.2 (hφm (Nat.sub_le _ _))
      positivity
    · have hc : 0 < (nk k : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hpos k) _
      refine (meas_ge_div_le_variance P (hL2 (nk k)) hc hε).trans (ENNReal.ofReal_le_ofReal ?_)
      have hv := hvar _ (hpos k)
      calc variance (Z (nk k)) P / (ε * (nk k : ℝ) ^ α) ^ 2
          = variance (Z (nk k)) P / ((nk k : ℝ) ^ α) ^ 2 / ε ^ 2 := by ring
        _ ≤ K * ((nk k : ℝ) * (φ (nk k) - φ (nk k - 1)) + (nk k : ℝ) ^ α) / ((nk k : ℝ) ^ α) ^ 2 / ε ^ 2 := by
            gcongr
        _ = _ := by ring
  filter_upwards [hae] with ω hω
  -- shifted sequences
  set g : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ)) ^ α
  have hg : ∀ n, 0 < g n := fun n => Real.rpow_pos_of_pos (by positivity) _
  have hgm : Monotone g := fun a b hab => Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega)) hα.le
  have hM : 0 ≤ M := by
    have h1 := (hbd 1 ω).1.trans (hbd 1 ω).2; simpa using h1
  have hx : ∀ n, 0 ≤ Z (n + 1) ω / g n ∧ Z (n + 1) ω / g n ≤ M := fun n =>
    ⟨div_nonneg (hbd _ ω).1 (hg n).le, by rw [div_le_iff₀ (hg n)]; exact (hbd _ ω).2⟩
  have hy : ∀ n, 0 ≤ (∫ ω', Z (n + 1) ω' ∂P) / g n ∧ (∫ ω', Z (n + 1) ω' ∂P) / g n ≤ M := fun n => by
    refine ⟨div_nonneg (integral_nonneg fun ω' => (hbd _ ω').1) (hg n).le, ?_⟩
    rw [div_le_iff₀ (hg n)]
    have := integral_mono (hint (n + 1)) (integrable_const (M * g n)) fun ω' => (hbd (n + 1) ω').2
    simpa using this
  have hxm : Monotone fun n => g n * (Z (n + 1) ω / g n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [mul_div_cancel₀ _ (hg _).ne']; exact hmono _ ω
  have hym : Monotone fun n => g n * ((∫ ω', Z (n + 1) ω' ∂P) / g n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [mul_div_cancel₀ _ (hg _).ne']
    exact integral_mono (hint _) (hint _) fun ω' => hmono _ ω'
  have hnk' : StrictMono fun k => nk k - 1 := fun a b hab => by
    show nk a - 1 < nk b - 1
    have := hnk hab; have := hpos a; omega
  have hsucc : ∀ k, nk k - 1 + 1 = nk k := fun k => by have := hpos k; omega
  have hρ' : Tendsto (fun k => g (nk (k + 1) - 1) / g (nk k - 1)) atTop (𝓝 1) := by
    refine hρ.congr fun k => ?_
    simp only [g, hsucc]
    rw [Real.div_rpow (by positivity) (by positivity)]
  have hxy : Tendsto (fun k => Z (nk k - 1 + 1) ω / g (nk k - 1) -
      (∫ ω', Z (nk k - 1 + 1) ω' ∂P) / g (nk k - 1)) atTop (𝓝 0) := by
    refine hω.congr fun k => ?_
    simp only [g, hsucc]
  obtain ⟨h1, h2⟩ := limsup_liminf_eq_of_sandwich hx hy hg hgm hxm hym hnk' hρ' hxy
  have e1 := Filter.limsup_nat_add (fun n => Z n ω / (n : ℝ) ^ α) 1
  have e2 := Filter.limsup_nat_add (fun n => (∫ ω', Z n ω' ∂P) / (n : ℝ) ^ α) 1
  have e3 := Filter.liminf_nat_add (fun n => Z n ω / (n : ℝ) ^ α) 1
  have e4 := Filter.liminf_nat_add (fun n => (∫ ω', Z n ω' ∂P) / (n : ℝ) ^ α) 1
  simp only [g, Nat.cast_add, Nat.cast_one] at h1 h2 e1 e2 e3 e4
  exact ⟨e1 ▸ e2 ▸ h1, e3 ▸ e4 ▸ h2⟩

end Main

end AsymptoticStats
