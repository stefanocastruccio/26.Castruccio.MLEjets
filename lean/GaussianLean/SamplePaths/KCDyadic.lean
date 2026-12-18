import Mathlib

/-!
# Kolmogorov–Chentsov, part 1: dyadic grids and deterministic chaining

On `Fin d → ℝ` (sup norm) we use the dyadic grids `D_n = 2^{-n} ℤ^d`, the dyadic floor projection
`dyFloor n x = ⌊2^n x⌋ / 2^n` (coordinatewise) and the cubes `[-N, N]^d`.

* `dyFloor_isDyadic`, `dist_dyFloor_le`, `dyFloor_mem_cube`, `IsDyadic.dyFloor_eq`, `IsDyadic.mono`;
* `abs_sub_dyFloor_le_of_good`, `abs_sub_le_of_good` (chaining): if all neighbouring pairs of `D_n ∩ [-N,N]^d`
  at distance `≤ 3·2^{-n}` have increments `≤ ρ^n` for every `n ≥ n₀`, then all dyadic points of the cube at
  distance `≤ 2^{-n}` (`n ≥ n₀`) have increments `≤ (2/(1-ρ) + 1) ρ^n`;
* `dyUC_of_good`: hence the restriction to dyadic points of each cube is uniformly continuous;
* `dyExt`, `tendsto_dyExt`, `continuous_dyExt`: a function uniformly continuous on the dyadic points of every cube
  has a continuous extension, the limit of `f (dyFloor n t)`.
-/

open Filter Topology

namespace GaussianLean

variable {d : ℕ}

/-- `x` is a point of the dyadic grid `2^{-n} ℤ^d`. -/
def IsDyadic (n : ℕ) (x : Fin d → ℝ) : Prop := ∃ k : Fin d → ℤ, x = fun i => (k i : ℝ) / 2 ^ n

/-- The cube `[-N, N]^d`. -/
def dyCube (N : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ N}

/-- Dyadic floor projection onto `2^{-n} ℤ^d`. -/
noncomputable def dyFloor (n : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun i => (⌊(2 : ℝ) ^ n * x i⌋ : ℝ) / 2 ^ n

lemma dyFloor_isDyadic (n : ℕ) (x : Fin d → ℝ) : IsDyadic n (dyFloor n x) :=
  ⟨fun i => ⌊(2 : ℝ) ^ n * x i⌋, rfl⟩

lemma IsDyadic.dyFloor_eq {n : ℕ} {x : Fin d → ℝ} (hx : IsDyadic n x) : dyFloor n x = x := by
  obtain ⟨k, rfl⟩ := hx
  funext i
  simp only [dyFloor]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2, Int.floor_intCast]

lemma IsDyadic.succ {n : ℕ} {x : Fin d → ℝ} (hx : IsDyadic n x) : IsDyadic (n + 1) x := by
  obtain ⟨k, rfl⟩ := hx
  refine ⟨fun i => 2 * k i, ?_⟩
  funext i
  push_cast
  rw [pow_succ]
  field_simp

lemma IsDyadic.mono {m n : ℕ} {x : Fin d → ℝ} (hx : IsDyadic m x) (hmn : m ≤ n) : IsDyadic n x := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact ih.succ

lemma dyFloor_le (n : ℕ) (x : Fin d → ℝ) (i : Fin d) : dyFloor n x i ≤ x i := by
  simp only [dyFloor]
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Int.floor_le _

lemma lt_dyFloor_add (n : ℕ) (x : Fin d → ℝ) (i : Fin d) : x i < dyFloor n x i + 1 / 2 ^ n := by
  simp only [dyFloor]
  rw [← add_div, lt_div_iff₀ (by positivity), mul_comm]
  exact Int.lt_floor_add_one _

lemma dist_dyFloor_le (n : ℕ) (x : Fin d → ℝ) : dist (dyFloor n x) x ≤ 1 / 2 ^ n := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq, abs_le]
  have h1 := dyFloor_le n x i
  have h2 := lt_dyFloor_add n x i
  constructor <;> linarith

lemma dyFloor_mem_cube {N n : ℕ} {x : Fin d → ℝ} (hx : x ∈ dyCube N) : dyFloor n x ∈ dyCube N := by
  intro i
  have hxi := abs_le.1 (hx i)
  have h1 := dyFloor_le n x i
  rw [abs_le]
  refine ⟨?_, by linarith [hxi.2]⟩
  simp only [dyFloor]
  rw [le_div_iff₀ (by positivity)]
  have : (-(N : ℝ) * 2 ^ n) = ((-(N * 2 ^ n : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [this, Int.cast_le, Int.le_floor]
  push_cast
  nlinarith [hxi.1, (by positivity : (0 : ℝ) < 2 ^ n)]

lemma dist_dyFloor_dyFloor_le {n : ℕ} {x y : Fin d → ℝ} (h : dist x y ≤ 1 / 2 ^ n) :
    dist (dyFloor n x) (dyFloor n y) ≤ 3 / 2 ^ n := by
  have h1 := dist_dyFloor_le n x
  have h2 := dist_dyFloor_le n y
  calc dist (dyFloor n x) (dyFloor n y)
      ≤ dist (dyFloor n x) x + dist x y + dist y (dyFloor n y) := dist_triangle4 _ _ _ _
    _ ≤ 1 / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n := by rw [dist_comm y]; gcongr
    _ = 3 / 2 ^ n := by ring

lemma dist_dyFloor_succ_le (n : ℕ) (x : Fin d → ℝ) :
    dist (dyFloor n x) (dyFloor (n + 1) x) ≤ 3 / 2 ^ (n + 1) := by
  have h1 := dist_dyFloor_le n x
  have h2 := dist_dyFloor_le (n + 1) x
  calc dist (dyFloor n x) (dyFloor (n + 1) x)
      ≤ dist (dyFloor n x) x + dist x (dyFloor (n + 1) x) := dist_triangle _ _ _
    _ ≤ 1 / 2 ^ n + 1 / 2 ^ (n + 1) := by rw [dist_comm x]; gcongr
    _ = 3 / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; ring

/-- The good event at level `n` on the cube `[-N, N]^d`: neighbouring grid points have increments `≤ ρ^n`. -/
def DyGood (f : (Fin d → ℝ) → ℝ) (ρ : ℝ) (N n : ℕ) : Prop :=
  ∀ x y, IsDyadic n x → IsDyadic n y → x ∈ dyCube N → y ∈ dyCube N → dist x y ≤ 3 / 2 ^ n →
    |f x - f y| ≤ ρ ^ n

section Chaining

variable {f : (Fin d → ℝ) → ℝ} {ρ : ℝ} {N n₀ : ℕ}

lemma abs_sub_dyFloor_add_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hG : ∀ n ≥ n₀, DyGood f ρ N n)
    {x : Fin d → ℝ} (hx : x ∈ dyCube N) {n : ℕ} (hn : n₀ ≤ n) (j : ℕ) :
    |f (dyFloor (n + j) x) - f (dyFloor n x)| ≤ (ρ ^ n - ρ ^ (n + j)) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : |f (dyFloor (n + j + 1) x) - f (dyFloor (n + j) x)| ≤ ρ ^ (n + j) := by
      have := hG (n + j + 1) (by omega) (dyFloor (n + j + 1) x) (dyFloor (n + j) x)
        (dyFloor_isDyadic _ _) (dyFloor_isDyadic _ _).succ (dyFloor_mem_cube hx) (dyFloor_mem_cube hx)
        (by rw [dist_comm]; exact dist_dyFloor_succ_le _ _)
      exact this.trans (pow_le_pow_of_le_one hρ0 hρ1.le (by omega))
    calc |f (dyFloor (n + (j + 1)) x) - f (dyFloor n x)|
        ≤ |f (dyFloor (n + j + 1) x) - f (dyFloor (n + j) x)| +
          |f (dyFloor (n + j) x) - f (dyFloor n x)| := by
          rw [← add_assoc]; exact abs_sub_le _ _ _
      _ ≤ ρ ^ (n + j) + (ρ ^ n - ρ ^ (n + j)) / (1 - ρ) := add_le_add hstep ih
      _ = (ρ ^ n - ρ ^ (n + (j + 1))) / (1 - ρ) := by
          field_simp; ring

lemma abs_sub_dyFloor_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hG : ∀ n ≥ n₀, DyGood f ρ N n)
    {x : Fin d → ℝ} (hx : x ∈ dyCube N) {m : ℕ} (hxm : IsDyadic m x) {n : ℕ} (hn : n₀ ≤ n) :
    |f x - f (dyFloor n x)| ≤ ρ ^ n / (1 - ρ) := by
  have h := abs_sub_dyFloor_add_le hρ0 hρ1 hG hx hn m
  rw [(hxm.mono (by omega : m ≤ n + m)).dyFloor_eq] at h
  refine h.trans ?_
  have h1ρ : 0 < 1 - ρ := by linarith
  gcongr
  linarith [pow_nonneg hρ0 (n + m)]

/-- **Chaining**: increments between dyadic points of the cube at distance `≤ 2^{-n}`. -/
lemma abs_sub_le_of_good (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hG : ∀ n ≥ n₀, DyGood f ρ N n)
    {x y : Fin d → ℝ} (hx : x ∈ dyCube N) (hy : y ∈ dyCube N) {m m' : ℕ} (hxm : IsDyadic m x)
    (hym : IsDyadic m' y) {n : ℕ} (hn : n₀ ≤ n) (hxy : dist x y ≤ 1 / 2 ^ n) :
    |f x - f y| ≤ (2 / (1 - ρ) + 1) * ρ ^ n := by
  have h1 := abs_sub_dyFloor_le hρ0 hρ1 hG hx hxm hn
  have h2 := abs_sub_dyFloor_le hρ0 hρ1 hG hy hym hn
  have h3 := hG n hn (dyFloor n x) (dyFloor n y) (dyFloor_isDyadic _ _) (dyFloor_isDyadic _ _)
    (dyFloor_mem_cube hx) (dyFloor_mem_cube hy) (dist_dyFloor_dyFloor_le hxy)
  calc |f x - f y| ≤ |f x - f (dyFloor n x)| + |f (dyFloor n x) - f (dyFloor n y)| +
        |f (dyFloor n y) - f y| := by
          have h₁ := abs_sub_le (f x) (f (dyFloor n x)) (f y)
          have h₂ := abs_sub_le (f (dyFloor n x)) (f (dyFloor n y)) (f y)
          linarith
    _ ≤ ρ ^ n / (1 - ρ) + ρ ^ n + ρ ^ n / (1 - ρ) := by
        rw [abs_sub_comm (f (dyFloor n y))]; gcongr
    _ = (2 / (1 - ρ) + 1) * ρ ^ n := by ring

end Chaining

/-- Uniform continuity of `f` on the dyadic points of the cube `[-N, N]^d`. -/
def DyUC (f : (Fin d → ℝ) → ℝ) (N : ℕ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, (∃ m, IsDyadic m x) → (∃ m, IsDyadic m y) → x ∈ dyCube N → y ∈ dyCube N →
    dist x y ≤ δ → |f x - f y| ≤ ε

lemma dyUC_of_good {f : (Fin d → ℝ) → ℝ} {ρ : ℝ} {N n₀ : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hG : ∀ n ≥ n₀, DyGood f ρ N n) : DyUC f N := by
  intro ε hε
  set C := 2 / (1 - ρ) + 1
  have hC : 0 < C := by have : 0 < 1 - ρ := by linarith
                        positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hρ1
  refine ⟨1 / 2 ^ (n₀ + k), by positivity, ?_⟩
  rintro x y ⟨m, hm⟩ ⟨m', hm'⟩ hx hy hxy
  refine (abs_sub_le_of_good hρ0 hρ1 hG hx hy hm hm' (by omega) hxy).trans ?_
  have : ρ ^ (n₀ + k) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  have := (lt_div_iff₀' hC).1 (this.trans_lt hk)
  linarith

lemma exists_two_div_pow_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 2 / 2 ^ n < δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  rw [div_pow, one_pow] at hn
  have : 2 / (2 : ℝ) ^ n = 2 * (1 / 2 ^ n) := by ring
  linarith

lemma dist_dyFloor_dyFloor_le_of_le {n : ℕ} (x y : Fin d → ℝ) :
    dist (dyFloor n x) (dyFloor n y) ≤ 2 / 2 ^ n + dist x y := by
  have h1 := dist_dyFloor_le n x
  have h2 := dist_dyFloor_le n y
  calc dist (dyFloor n x) (dyFloor n y)
      ≤ dist (dyFloor n x) x + dist x y + dist y (dyFloor n y) := dist_triangle4 _ _ _ _
    _ ≤ 1 / 2 ^ n + dist x y + 1 / 2 ^ n := by rw [dist_comm y]; gcongr
    _ = 2 / 2 ^ n + dist x y := by ring

lemma mem_dyCube_ceil_norm (t : Fin d → ℝ) : t ∈ dyCube ⌈‖t‖⌉₊ := fun i =>
  ((norm_le_pi_norm t i).trans (Nat.le_ceil _))

/-- The continuous extension: limit of `f` along the dyadic floor projections. -/
noncomputable def dyExt (f : (Fin d → ℝ) → ℝ) (t : Fin d → ℝ) : ℝ :=
  limUnder atTop fun n => f (dyFloor n t)

lemma cauchySeq_dyFloor {f : (Fin d → ℝ) → ℝ} (hf : ∀ N, DyUC f N) (t : Fin d → ℝ) :
    CauchySeq fun n => f (dyFloor n t) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨δ, hδ, hUC⟩ := hf ⌈‖t‖⌉₊ (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := exists_two_div_pow_lt hδ
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hUC _ _ ⟨_, dyFloor_isDyadic _ _⟩ ⟨_, dyFloor_isDyadic _ _⟩
    (dyFloor_mem_cube (mem_dyCube_ceil_norm t)) (dyFloor_mem_cube (mem_dyCube_ceil_norm t)) ?_)
    (half_lt_self hε)
  have h1 := dist_dyFloor_le n t
  have h2 := dist_dyFloor_le n₀ t
  have h3 : 1 / (2 : ℝ) ^ n ≤ 1 / 2 ^ n₀ :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  calc dist (dyFloor n t) (dyFloor n₀ t) ≤ dist (dyFloor n t) t + dist t (dyFloor n₀ t) :=
        dist_triangle _ _ _
    _ ≤ 1 / 2 ^ n₀ + 1 / 2 ^ n₀ := by rw [dist_comm t]; linarith
    _ = 2 / 2 ^ n₀ := by ring
    _ ≤ δ := hn₀.le

lemma tendsto_dyExt {f : (Fin d → ℝ) → ℝ} (hf : ∀ N, DyUC f N) (t : Fin d → ℝ) :
    Tendsto (fun n => f (dyFloor n t)) atTop (𝓝 (dyExt f t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_dyFloor hf t))

lemma continuous_dyExt {f : (Fin d → ℝ) → ℝ} (hf : ∀ N, DyUC f N) : Continuous (dyExt f) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  set N := ⌈‖t‖⌉₊ + 1
  obtain ⟨δ, hδ, hUC⟩ := hf N (ε / 2) (half_pos hε)
  refine ⟨min 1 (δ / 2), by positivity, fun s hs => ?_⟩
  have hs1 : dist s t < 1 := hs.trans_le (min_le_left _ _)
  have hs2 : dist s t < δ / 2 := hs.trans_le (min_le_right _ _)
  have htN : t ∈ dyCube N := fun i =>
    (mem_dyCube_ceil_norm t i).trans (by simp only [N]; push_cast; linarith)
  have hsN : s ∈ dyCube N := by
    intro i
    have h1 : |s i - t i| ≤ dist s t := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist s t i
    have h2 := mem_dyCube_ceil_norm t i
    have h3 : |s i| ≤ |s i - t i| + |t i| := by
      calc |s i| = |(s i - t i) + t i| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    simp only [N]; push_cast; linarith
  obtain ⟨n₀, hn₀⟩ := exists_two_div_pow_lt (half_pos hδ)
  have hlim : Tendsto (fun n => |f (dyFloor n s) - f (dyFloor n t)|) atTop
      (𝓝 |dyExt f s - dyExt f t|) :=
    ((tendsto_dyExt hf s).sub (tendsto_dyExt hf t)).abs
  have hle : |dyExt f s - dyExt f t| ≤ ε / 2 := by
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
    refine hUC _ _ ⟨_, dyFloor_isDyadic _ _⟩ ⟨_, dyFloor_isDyadic _ _⟩ (dyFloor_mem_cube hsN)
      (dyFloor_mem_cube htN) ?_
    have h3 : 2 / (2 : ℝ) ^ n ≤ 2 / 2 ^ n₀ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
    have := dist_dyFloor_dyFloor_le_of_le (n := n) s t
    linarith
  rw [Real.dist_eq]
  linarith

end GaussianLean
