import MLEJets.Part1Lower
import MLEJets.TVSumPower
import GaussianLean.Lattice.PowerShellsDelta

/-!
# `gd-thm:lower`, Steps 2–3 for power envelopes: the error terms uniformly in the direction

Paper: `supp/part1.tex`, proof of Theorem `gd-thm:lower`, steps *Trace bound* and *Efficient information*. For
`s_v = ∑_a v_as_a` with the power envelope system `m = C₀∑_a|v_a|w_{γ_a}`, `o = C₀∑_a|v_a|w_{γ_a}w_1`, `γ_J = d/2`,
`γ_a < d/2` (`a ≠ J`), and `x_a = v_ab̃_a(K)` (`b̃_a(K)² = ∫_{|ω|≤K}s_a² ≥ c_b ∫_{1≤|ω|≤K}w_{γ_a}²`), the paper claims

* `E_diag ≤ Cv_J²{R² + (τ_R²+ε²)log K} + ∑_{a≠J}v_a²(Cτ_R² + o(1))b_a(K)²`, and
* `E_lat = o(v_J²log K + ∑_{a≠J}v_a²b_a(K)²)`, **uniformly in `v`**.

This file checks these two claims in the form of the conjuncts of `MLEJets.Part1Lower.LowerStepInputs` (for `v_J = 1`):

* `dir_sum_le_littleO` (arithmetic): if `P_J/L → 0` and `P_a/b̃_a² → 0` (`a ≠ J`), one `o → 0` gives
  `∑_a v_a²P_a ≤ o(L + |x|²)` for **all** `v` with `v_J = 1`;
* `dir_sum_ediag_le` (arithmetic): the `E_diag` form `q{CR + (T+o)L + (T+o)|x|²}` with `T = C'max(C_J, 1/c_b)τ_R²`,
  from `ϑ_J ≤ Θ`, `b_J² ≤ C_JL`, `ϑ_a/b_a² → 0`, `ε' → 0`;
* `powO_mul_powM_le`, `powM_sq_le`: Cauchy–Schwarz for the envelopes;
* `elat_power_le`: `E_lat` (with `c = 0`, `ρ ≥ 1`) `≤ CC₀²q∑_a v_a²{∫_{1/2≤|ω|≤2K}w_{2γ_a+1} + ∫_N w_{2γ_a}}`;
* `lower_step3_power`: both conjuncts of `LowerStepInputs` for the concrete `E_lat = ElatC`, `E_diag = EdiagC` of
  `lem:tv-sum`(b),(c), uniformly over `v_J = 1`, from `K → ∞`, `L = log K`-type growth (`L → ∞`, `b_J(K)² ≤ C_JL`),
  `ε' → 0`, the comparison `b̃_a² ≥ c_b b_a²`, and the order of the boundary shells `N` (named: `∫_N w_{2γ_a} =
  o(b_a(K)²)`, `∫_N w_d = o(L)`). The orders of `∫_{1/2≤|ω|≤2K} w_{2γ+1}` (bounded at `γ = d/2`, `o(b(K)²)` below)
  are `GaussianLean.integral_wpow_half_crit_bdd` and `GaussianLean.tendsto_integral_wpow_half_ratio`.

Finding: the uniformity claims hold as stated; the `o(·)` depends on `R` (through `R²ϑ_a/b_a²`) and on the order of
`ρ_n` (shells), which is compatible with the paper's order of limits (`n → ∞` first, `R` fixed).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix

/-! ## Uniformity in the direction (arithmetic) -/

/-- `∑_a v_a²P_a = P_J + ∑_{a≠J}x_a²(P_a/b̃_a²)` for `v_J = 1`, `x_a = v_ab̃_a`, `b̃_a ≠ 0`. -/
lemma dir_sum_split {q : ℕ} (J : Fin q) (P bt v : Fin q → ℝ) (hv : v J = 1)
    (hbt : ∀ a, a ≠ J → bt a ≠ 0) :
    ∑ a, v a ^ 2 * P a =
      P J + ∑ i : {a : Fin q // a ≠ J}, xco (J := J) bt v i ^ 2 * (P i / bt i ^ 2) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ J, hv, one_pow, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hbt i.1 i.2
  simp only [xco]
  field_simp

/-- **Uniformity in the direction**: if `P_J/L → 0`, `L > 0` eventually, and `P_a/b̃_a² → 0` for `a ≠ J`, then a single
`o → 0` gives, eventually, `∑_a v_a²P_a ≤ o(L + |x|²)` for every `v` with `v_J = 1`. -/
theorem dir_sum_le_littleO {q : ℕ} (J : Fin q) (P bt : ℕ → Fin q → ℝ) (L : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n) (hJ : Tendsto (fun n => P n J / L n) atTop (𝓝 0))
    (ha : ∀ a, a ≠ J → Tendsto (fun n => P n a / bt n a ^ 2) atTop (𝓝 0))
    (hbt : ∀ᶠ n in atTop, ∀ a, a ≠ J → bt n a ≠ 0) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
      ∑ a, v a ^ 2 * P n a ≤ o n * (L n + xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v) := by
  refine ⟨fun n => |P n J / L n| + ∑ i : {a : Fin q // a ≠ J}, |P n i / bt n i ^ 2|, ?_, ?_⟩
  · have h1 : Tendsto (fun n => |P n J / L n|) atTop (𝓝 0) := by simpa using hJ.abs
    have h2 : Tendsto (fun n => ∑ i : {a : Fin q // a ≠ J}, |P n i / bt n i ^ 2|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset {a : Fin q // a ≠ J})
        (fun i _ => (ha i.1 i.2).abs)
      simpa using this
    simpa using h1.add h2
  · filter_upwards [hL, hbt] with n hLn hbn v hv
    rw [dir_sum_split J (P n) (bt n) v hv hbn]
    set o := |P n J / L n| + ∑ i : {a : Fin q // a ≠ J}, |P n i / bt n i ^ 2|
    set X := xco (J := J) (bt n) v
    have hS0 : 0 ≤ ∑ i : {a : Fin q // a ≠ J}, |P n i / bt n i ^ 2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hoJ : |P n J / L n| ≤ o := le_add_of_nonneg_right hS0
    have hoi : ∀ i : {a : Fin q // a ≠ J}, |P n i / bt n i ^ 2| ≤ o := fun i =>
      (Finset.single_le_sum (f := fun i : {a : Fin q // a ≠ J} => |P n i / bt n i ^ 2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))
    have hPJ : P n J ≤ o * L n := by
      have e : P n J = P n J / L n * L n := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoJ) hLn.le
    have hX : ∑ i : {a : Fin q // a ≠ J}, X i ^ 2 * (P n i / bt n i ^ 2) ≤ o * (X ⬝ᵥ X) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hoi i)) (sq_nonneg (X i))
      nlinarith
    nlinarith

/-- **`E_diag` in the form of `LowerStepInputs`** (arithmetic, uniform over `v_J = 1`): from
`E_diag ≤ C'q∑_av_a²{R²ϑ_a + (τ²+ε'²)b_a²}` (`lem_tv_sum_power`), `ϑ_J ≤ Θ`, `b_J² ≤ C_JL`, `c_bb_a² ≤ b̃_a²`,
`ϑ_a/b_a² → 0` (`a ≠ J`) and `ε' → 0`: `E_diag ≤ q{C'R²Θ + (T+o)L + (T+o)|x|²}`, `T = C'max(C_J,1/c_b)τ²`. -/
theorem dir_sum_ediag_le {q : ℕ} (J : Fin q) (th bs bt : ℕ → Fin q → ℝ) (L ε' : ℕ → ℝ)
    {C' R τ Θ CJ cb : ℝ} (hC' : 0 ≤ C') (hCJ : 0 ≤ CJ) (hcb : 0 < cb)
    (hthJ : ∀ᶠ n in atTop, th n J ≤ Θ) (hbsJ : ∀ᶠ n in atTop, bs n J ≤ CJ * L n)
    (hL : ∀ᶠ n in atTop, 0 ≤ L n)
    (hbt : ∀ᶠ n in atTop, ∀ a, a ≠ J → cb * bs n a ≤ bt n a ^ 2)
    (hbspos : ∀ᶠ n in atTop, ∀ a, a ≠ J → 0 < bs n a)
    (hth : ∀ a, a ≠ J → Tendsto (fun n => th n a / bs n a) atTop (𝓝 0))
    (hε' : Tendsto ε' atTop (𝓝 0)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
      C' * q * ∑ a, |v a| ^ 2 * (R ^ 2 * th n a + (τ ^ 2 + ε' n ^ 2) * bs n a) ≤
        q * (C' * R ^ 2 * Θ + (C' * max CJ cb⁻¹ * τ ^ 2 + o n) * L n +
          (C' * max CJ cb⁻¹ * τ ^ 2 + o n) * (xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v)) := by
  set M := max CJ cb⁻¹
  have hM : 0 ≤ M := le_max_of_le_left hCJ
  have hCJM : CJ ≤ M := le_max_left _ _
  have hcbM : cb⁻¹ ≤ M := le_max_right _ _
  refine ⟨fun n => C' * M * ε' n ^ 2 + C' * R ^ 2 * cb⁻¹ * ∑ i : {a : Fin q // a ≠ J}, |th n i / bs n i|,
    ?_, ?_⟩
  · have h1 : Tendsto (fun n => C' * M * ε' n ^ 2) atTop (𝓝 (C' * M * 0 ^ 2)) :=
      (hε'.pow 2).const_mul _
    have h2 : Tendsto (fun n => ∑ i : {a : Fin q // a ≠ J}, |th n i / bs n i|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset {a : Fin q // a ≠ J}) (fun i _ => (hth i.1 i.2).abs)
      simpa using this
    have h3 := h1.add (h2.const_mul (C' * R ^ 2 * cb⁻¹))
    simpa using h3
  · filter_upwards [hthJ, hbsJ, hL, hbt, hbspos] with n hthn hbsn hLn hbtn hbpn v hv
    have hbt0 : ∀ a, a ≠ J → bt n a ≠ 0 := fun a ha h => by
      have := hbtn a ha; have := hbpn a ha; rw [h] at *; nlinarith
    set P : Fin q → ℝ := fun a => R ^ 2 * th n a + (τ ^ 2 + ε' n ^ 2) * bs n a
    have hvabs : ∑ a, |v a| ^ 2 * P a = ∑ a, v a ^ 2 * P a := by
      simp only [sq_abs]
    rw [hvabs, dir_sum_split J P (bt n) v hv hbt0]
    set X := xco (J := J) (bt n) v
    set S := ∑ i : {a : Fin q // a ≠ J}, |th n i / bs n i|
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- the `J` term
    have hPJ : P J ≤ R ^ 2 * Θ + (M * τ ^ 2 + M * ε' n ^ 2) * L n := by
      have h1 : R ^ 2 * th n J ≤ R ^ 2 * Θ := mul_le_mul_of_nonneg_left hthn (sq_nonneg R)
      have h2 : (τ ^ 2 + ε' n ^ 2) * bs n J ≤ (τ ^ 2 + ε' n ^ 2) * (M * L n) :=
        mul_le_mul_of_nonneg_left (hbsn.trans (mul_le_mul_of_nonneg_right hCJM hLn)) (by positivity)
      have e : (τ ^ 2 + ε' n ^ 2) * (M * L n) = (M * τ ^ 2 + M * ε' n ^ 2) * L n := by ring
      show R ^ 2 * th n J + (τ ^ 2 + ε' n ^ 2) * bs n J ≤ _
      linarith
    -- the other terms
    have hPi : ∀ i : {a : Fin q // a ≠ J}, P i / bt n i ^ 2 ≤
        R ^ 2 * cb⁻¹ * |th n i / bs n i| + (M * τ ^ 2 + M * ε' n ^ 2) := by
      intro i
      have hb := hbpn i.1 i.2
      have hbt2 : 0 < bt n i ^ 2 := by have := hbtn i.1 i.2; nlinarith
      have hcbb : cb * bs n i ≤ bt n i ^ 2 := hbtn i.1 i.2
      rw [div_le_iff₀ hbt2]
      -- `R²ϑ ≤ R²c_b⁻¹|ϑ/b|·b̃²` and `(τ²+ε'²)b ≤ M(τ²+ε'²)b̃²`
      have e1 : R ^ 2 * th n i ≤ R ^ 2 * cb⁻¹ * |th n i / bs n i| * bt n i ^ 2 := by
        have hthb : th n i = th n i / bs n i * bs n i := by field_simp
        have hk : th n i / bs n i * bs n i ≤ |th n i / bs n i| * (cb⁻¹ * bt n i ^ 2) := by
          have : bs n i ≤ cb⁻¹ * bt n i ^ 2 := by
            rw [le_inv_mul_iff₀ hcb]; exact hcbb
          exact mul_le_mul (le_abs_self _) this hb.le (abs_nonneg _)
        calc R ^ 2 * th n i = R ^ 2 * (th n i / bs n i * bs n i) := by rw [← hthb]
          _ ≤ R ^ 2 * (|th n i / bs n i| * (cb⁻¹ * bt n i ^ 2)) := mul_le_mul_of_nonneg_left hk (sq_nonneg R)
          _ = _ := by ring
      have e2 : (τ ^ 2 + ε' n ^ 2) * bs n i ≤ (M * τ ^ 2 + M * ε' n ^ 2) * bt n i ^ 2 := by
        have : bs n i ≤ M * bt n i ^ 2 := by
          have h1 : bs n i ≤ cb⁻¹ * bt n i ^ 2 := by rw [le_inv_mul_iff₀ hcb]; exact hcbb
          exact h1.trans (mul_le_mul_of_nonneg_right hcbM (sq_nonneg _))
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ ^ 2 + ε' n ^ 2)
        nlinarith
      simp only [P]; nlinarith
    have hsum : ∑ i : {a : Fin q // a ≠ J}, X i ^ 2 * (P i / bt n i ^ 2) ≤
        (R ^ 2 * cb⁻¹ * S + (M * τ ^ 2 + M * ε' n ^ 2)) * (X ⬝ᵥ X) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hSi : |th n i / bs n i| ≤ S :=
        Finset.single_le_sum (f := fun i : {a : Fin q // a ≠ J} => |th n i / bs n i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hRc : (0 : ℝ) ≤ R ^ 2 * cb⁻¹ := by positivity
      have hSi' := mul_le_mul_of_nonneg_left hSi hRc
      have h1 : P i / bt n i ^ 2 ≤ R ^ 2 * cb⁻¹ * S + (M * τ ^ 2 + M * ε' n ^ 2) :=
        (hPi i).trans (by linarith)
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (X i))
      nlinarith
    have hXX : 0 ≤ X ⬝ᵥ X := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hmain : P J + ∑ i : {a : Fin q // a ≠ J}, X i ^ 2 * (P i / bt n i ^ 2) ≤
        R ^ 2 * Θ + (M * τ ^ 2 + M * ε' n ^ 2) * L n +
          (R ^ 2 * cb⁻¹ * S + (M * τ ^ 2 + M * ε' n ^ 2)) * (X ⬝ᵥ X) := by linarith
    have hmainC := mul_le_mul_of_nonneg_left hmain (mul_nonneg hC' hq)
    have hS2 : 0 ≤ C' * M * ε' n ^ 2 := by positivity
    have hS3 : 0 ≤ C' * R ^ 2 * cb⁻¹ * S := by positivity
    have hL2 : C' * (M * ε' n ^ 2) * L n ≤ (C' * M * ε' n ^ 2 + C' * R ^ 2 * cb⁻¹ * S) * L n := by
      nlinarith [mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS3 : C' * M * ε' n ^ 2 ≤
        C' * M * ε' n ^ 2 + C' * R ^ 2 * cb⁻¹ * S) hLn]
    nlinarith [mul_le_mul_of_nonneg_left hL2 hq]

/-! ## `E_lat` for power envelopes -/

/-- Cauchy–Schwarz: `o·m ≤ C₀²q∑_aB_a²w_{2γ_a+1}` for the power envelopes. -/
lemma powO_mul_powM_le {d q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    powO C₀ B γ ω * powM C₀ B γ ω ≤ C₀ ^ 2 * q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 1)) := by
  have h2 : (∑ a, B a * wP (γ a) ω) ^ 2 ≤ q * ∑ a, (B a * wP (γ a) ω) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun a => B a * wP (γ a) ω)
  have hw1 : 0 ≤ wP 1 ω := by unfold wP; positivity
  have eo : powO C₀ B γ ω = C₀ * (∑ a, B a * wP (γ a) ω) * wP 1 ω := by
    simp only [powO, Finset.sum_mul, mul_assoc]
  have e : ∀ a, (B a * wP (γ a) ω) ^ 2 * wP 1 ω = B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 1)) := fun a => by
    have hpos : 0 < 1 + ‖ω‖ := by positivity
    simp only [wP, mul_pow]
    rw [← Real.rpow_natCast ((1 + ‖ω‖) ^ (-γ a)) 2, ← Real.rpow_mul hpos.le, mul_assoc,
      ← Real.rpow_add hpos]
    · congr 2; push_cast; ring
  have hs : (∑ a, B a * wP (γ a) ω) ^ 2 * wP 1 ω ≤ q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 1)) := by
    have := mul_le_mul_of_nonneg_right h2 hw1
    rw [mul_assoc, Finset.sum_mul] at this
    simpa only [e] using this
  rw [eo, powM]
  have : C₀ * (∑ a, B a * wP (γ a) ω) * wP 1 ω * (C₀ * ∑ a, B a * wP (γ a) ω) =
      C₀ ^ 2 * ((∑ a, B a * wP (γ a) ω) ^ 2 * wP 1 ω) := by ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- Cauchy–Schwarz: `m² ≤ C₀²q∑_aB_a²w_{2γ_a}`. -/
lemma powM_sq_le {d q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    powM C₀ B γ ω ^ 2 ≤ C₀ ^ 2 * q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) := by
  have h2 : (∑ a, B a * wP (γ a) ω) ^ 2 ≤ q * ∑ a, (B a * wP (γ a) ω) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun a => B a * wP (γ a) ω)
  have e : ∀ a, (B a * wP (γ a) ω) ^ 2 = B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) := fun a => by
    rw [mul_pow, wP_sq]
  simp only [e] at h2
  rw [powM, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

lemma latN_isCompact {d : ℕ} (ρ K r : ℝ) : IsCompact (latN d ρ K r) := by
  have hc : IsClosed (latN d ρ K r) := by
    have e : latN d ρ K r = {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - ρ| ≤ r} ∪
        {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - K| ≤ r} := by
      ext ω; simp [latN]
    rw [e]
    exact (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const).union
      (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := |ρ| + |K| + |r|)).subset ?_
  intro ω hω
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hω with h | h
  · have := (abs_le.1 h).2; have := le_abs_self ρ; have := le_abs_self r; have := abs_nonneg K; linarith
  · have := (abs_le.1 h).2; have := le_abs_self K; have := le_abs_self r; have := abs_nonneg ρ; linarith

/-- **`E_lat` for power envelopes** (`c = 0`, `ρ ≥ 1`):
`E_lat ≤ CC₀²q∑_aB_a²{∫_{1/2≤|ω|≤2K}w_{2γ_a+1} + ∫_N w_{2γ_a}}`. -/
theorem elat_power_le {d q : ℕ} {C : ℝ} (hC : 0 ≤ C) (C₀ : ℝ) (B γ : Fin q → ℝ) {r ρ K : ℝ} (hρ : 1 ≤ ρ) :
    ElatC d C r ρ K 0 (powM C₀ B γ) (powO C₀ B γ) ≤
      C * C₀ ^ 2 * q * ∑ a, B a ^ 2 * ((∫ ω in (closedAnnulus (1 / 2) (2 * K) : Set (EuclideanSpace ℝ (Fin d))),
          (1 + ‖ω‖) ^ (-(2 * γ a + 1))) + ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ a))) := by
  unfold ElatC
  set A : Set (EuclideanSpace ℝ (Fin d)) := closedAnnulus (ρ / 2) (2 * K)
  set A' : Set (EuclideanSpace ℝ (Fin d)) := closedAnnulus (1 / 2) (2 * K)
  set N := latN d ρ K r
  have hAA' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hCC : 0 ≤ C₀ ^ 2 * q := mul_nonneg (sq_nonneg _) hq
  -- the `o·m` part
  set F1 : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 1))
  set F2 : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a))
  have hF1c : Continuous F1 := continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_wpow (E := EuclideanSpace ℝ (Fin d)) _)
  have hF2c : Continuous F2 := continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_wpow (E := EuclideanSpace ℝ (Fin d)) _)
  have hF10 : ∀ ω, 0 ≤ F1 ω := fun ω => Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω)
  have hom : Continuous fun ω : EuclideanSpace ℝ (Fin d) => powO C₀ B γ ω * (|(0 : ℝ)| + powM C₀ B γ ω) :=
    (continuous_powO C₀ B γ).mul (continuous_const.add (continuous_powM C₀ B γ))
  have hiA' : IntegrableOn F1 A' := hF1c.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have s1 : ∫ ω in A, powO C₀ B γ ω * (|(0 : ℝ)| + powM C₀ B γ ω) ≤ C₀ ^ 2 * q * ∫ ω in A', F1 ω := by
    rw [← integral_const_mul]
    have t1 : ∫ ω in A, powO C₀ B γ ω * (|(0 : ℝ)| + powM C₀ B γ ω) ≤ ∫ ω in A, C₀ ^ 2 * q * F1 ω :=
      setIntegral_mono_on (hom.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _))
        ((hiA'.mono_set hAA').const_mul (C₀ ^ 2 * q)) (closedAnnulus_measurableSet _ _) fun ω _ => by
          simpa [F1] using powO_mul_powM_le C₀ B γ ω
    have t2 : ∫ ω in A, C₀ ^ 2 * q * F1 ω ≤ ∫ ω in A', C₀ ^ 2 * q * F1 ω :=
      setIntegral_mono_set (hiA'.const_mul (C₀ ^ 2 * q))
        (Eventually.of_forall fun ω => mul_nonneg hCC (hF10 ω)) (Eventually.of_forall hAA')
    exact t1.trans t2
  -- the shell part
  have hmc : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (0 : ℝ) ^ 2 + powM C₀ B γ ω ^ 2 :=
    continuous_const.add ((continuous_powM C₀ B γ).pow 2)
  have hiN : IntegrableOn F2 N := hF2c.continuousOn.integrableOn_compact (latN_isCompact _ _ _)
  have hNm : MeasurableSet N := (latN_isCompact ρ K r).isClosed.measurableSet
  have s2 : ∫ ω in N, ((0 : ℝ) ^ 2 + powM C₀ B γ ω ^ 2) ≤ C₀ ^ 2 * q * ∫ ω in N, F2 ω := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hmc.continuousOn.integrableOn_compact (latN_isCompact _ _ _))
      (hiN.const_mul (C₀ ^ 2 * q)) hNm fun ω _ => ?_
    simpa [F2] using powM_sq_le C₀ B γ ω
  -- assemble
  have e : (∫ ω in A', F1 ω) + ∫ ω in N, F2 ω = ∑ a, B a ^ 2 * ((∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a + 1))) +
      ∫ ω in N, (1 + ‖ω‖) ^ (-(2 * γ a))) := by
    have hiA1 : ∀ a ∈ (Finset.univ : Finset (Fin q)), Integrable
        (fun ω : EuclideanSpace ℝ (Fin d) => B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 1))) (volume.restrict A') :=
      fun a _ => ((continuous_wpow (E := EuclideanSpace ℝ (Fin d)) _).continuousOn.integrableOn_compact
        (closedAnnulus_isCompact _ _)).const_mul _
    have hiN1 : ∀ a ∈ (Finset.univ : Finset (Fin q)), Integrable
        (fun ω : EuclideanSpace ℝ (Fin d) => B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a))) (volume.restrict N) :=
      fun a _ => ((continuous_wpow (E := EuclideanSpace ℝ (Fin d)) _).continuousOn.integrableOn_compact
        (latN_isCompact _ _ _)).const_mul _
    have h1 : ∫ ω in A', F1 ω = ∑ a, ∫ ω in A', B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 1)) :=
      integral_finsetSum _ hiA1
    have h2 : ∫ ω in N, F2 ω = ∑ a, ∫ ω in N, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) :=
      integral_finsetSum _ hiN1
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_const_mul, mul_add]
  have := add_le_add (mul_le_mul_of_nonneg_left s1 hC) (mul_le_mul_of_nonneg_left s2 hC)
  have hfin : C * (C₀ ^ 2 * q * ∫ ω in A', F1 ω) + C * (C₀ ^ 2 * q * ∫ ω in N, F2 ω) =
      C * C₀ ^ 2 * q * ∑ a, B a ^ 2 * ((∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a + 1))) +
        ∫ ω in N, (1 + ‖ω‖) ^ (-(2 * γ a))) := by
    rw [← e]; ring
  exact this.trans (le_of_eq hfin)

/-! ## Steps 2–3 of `gd-thm:lower` for power envelopes, uniformly in the direction -/

/-- **Steps 2–3 of `gd-thm:lower` (power envelopes), the two error conjuncts of `LowerStepInputs`**: with
`m = powM C₀ |v| γ`, `o = powO C₀ |v| γ`, `γ_J = d/2`, `0 ≤ γ_a < d/2` for `a ≠ J`, `K_n → ∞`, `ρ_n ≥ 1`, `L_n → ∞`
with `b_J(K_n)² ≤ C_JL_n`, `c_bb_a(K_n)² ≤ b̃_{n,a}²`, `ε'_n → 0`, and the boundary shells
`∫_{N_n}w_d = o(L_n)`, `∫_{N_n}w_{2γ_a} = o(b_a(K_n)²)` (named), one `o → 0` gives eventually, for all `v` with
`v_J = 1` (`x_a = v_ab̃_{n,a}`):
* `E_lat ≤ o(L + |x|²)`;
* `E_diag ≤ q{C'R²Θ + (T+o)L + (T+o)|x|²}`, `T = C'max(C_J, 1/c_b)τ²`, `Θ = 2d|B₁|`, `C'` of `lem_tv_sum_power`. -/
theorem lower_step3_power {d q : ℕ} (hd : 0 < d) (J : Fin q) (γ : Fin q → ℝ) (hγJ : γ J = (d : ℝ) / 2)
    (hγ : ∀ a, a ≠ J → 0 ≤ γ a ∧ γ a < (d : ℝ) / 2) {C Cd C₀ : ℝ} (hC : 0 ≤ C) (hCd : 0 ≤ Cd) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (K ρ L ε' rr : ℕ → ℝ) (bt : ℕ → Fin q → ℝ) (R τ CJ cb : ℝ), 0 ≤ CJ → 0 < cb →
      Tendsto K atTop atTop → (∀ n, 1 ≤ ρ n) → Tendsto L atTop atTop →
      (∀ᶠ n in atTop, bSqP d (γ J) (K n) ≤ CJ * L n) →
      (∀ᶠ n in atTop, ∀ a, a ≠ J → cb * bSqP d (γ a) (K n) ≤ bt n a ^ 2) →
      Tendsto ε' atTop (𝓝 0) →
      Tendsto (fun n => (∫ ω in latN d (ρ n) (K n) (rr n), (1 + ‖ω‖) ^ (-(2 * γ J))) / L n) atTop (𝓝 0) →
      (∀ a, a ≠ J → Tendsto (fun n => (∫ ω in latN d (ρ n) (K n) (rr n), (1 + ‖ω‖) ^ (-(2 * γ a))) /
        bSqP d (γ a) (K n)) atTop (𝓝 0)) →
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
        ElatC d C (rr n) (ρ n) (K n) 0 (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
            o n * (L n + xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v) ∧
        EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
            q * (C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) +
              (C' * max CJ cb⁻¹ * τ ^ 2 + o n) * L n +
              (C' * max CJ cb⁻¹ * τ ^ 2 + o n) * (xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v)) := by
  have hγ' : ∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2 := fun a => by
    by_cases h : a = J
    · subst h; rw [hγJ]; exact ⟨by positivity, le_rfl⟩
    · exact ⟨(hγ a h).1, (hγ a h).2.le⟩
  obtain ⟨C', hC', hpow⟩ := lem_tv_sum_power (d := d) Cd C₀ hCd
  refine ⟨C', hC', fun K ρ L ε' rr bt R τ CJ cb hCJ hcb hK hρ hL hbJ hbt hε' hNJ hNa => ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  set Θ := 2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  set bs : ℕ → Fin q → ℝ := fun n a => bSqP d (γ a) (K n)
  set th : ℕ → Fin q → ℝ := fun n a => varthetaP d (γ a) (K n)
  -- `b_a(K)² → ∞` for `a ≠ J`
  have hbsT : ∀ a, a ≠ J → Tendsto (fun n => bs n a) atTop atTop := fun a ha => by
    have h := integral_wpow_tendsto_atTop (volume : Measure (EuclideanSpace ℝ (Fin d))) (hγ a ha).1
      (by rw [hfin]; linarith [(hγ a ha).2])
    have e : (fun n => bs n a) = (fun K => ∫ x in closedAnnulus 1 K,
        (1 + ‖x‖) ^ (-(2 * γ a)) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ∘ K := by
      funext n; simp only [bs, Function.comp, bSqP_eq]
    rw [e]; exact h.comp hK
  have hbspos : ∀ᶠ n in atTop, ∀ a, a ≠ J → 0 < bs n a := by
    rw [eventually_all]
    intro a
    by_cases ha : a = J
    · exact Eventually.of_forall fun _ h => absurd ha h
    · exact ((hbsT a ha).eventually_gt_atTop 0).mono fun n hn _ => hn
  -- `E_diag`
  have hthJ : ∀ᶠ n in atTop, th n J ≤ Θ := Eventually.of_forall fun n => by
    simp only [th, hγJ]; exact vartheta_bdd_crit hd _
  have hth : ∀ a, a ≠ J → Tendsto (fun n => th n a / bs n a) atTop (𝓝 0) := fun a ha =>
    (vartheta_isLittleO (d := d) (hγ a ha).1 (hγ a ha).2).comp hK
  obtain ⟨o₁, ho₁, hE₁⟩ := dir_sum_ediag_le J th bs bt L ε' (R := R) (τ := τ) hC' hCJ hcb hthJ hbJ
    ((hL.eventually_ge_atTop 0)) hbt hbspos hth hε'
  -- `E_lat`
  set lat : ℕ → Fin q → ℝ := fun n a => ∫ ω in (closedAnnulus (1 / 2) (2 * K n) : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * γ a + 1))
  set sh : ℕ → Fin q → ℝ := fun n a => ∫ ω in latN d (ρ n) (K n) (rr n), (1 + ‖ω‖) ^ (-(2 * γ a))
  set P : ℕ → Fin q → ℝ := fun n a => C * C₀ ^ 2 * q * (lat n a + sh n a)
  have hlatJ : Tendsto (fun n => lat n J / L n) atTop (𝓝 0) := by
    have hb : ∀ n, 0 ≤ lat n J ∧ lat n J ≤ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball 0 1) * ((1 / 4 : ℝ) ^ (-(1 : ℝ)) / 1) := fun n => by
      refine ⟨setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω, ?_⟩
      have h := integral_wpow_half_crit_bdd (volume : Measure (EuclideanSpace ℝ (Fin d))) one_pos (2 * K n)
      rw [hfin] at h
      simpa only [lat, hγJ, show 2 * ((d : ℝ) / 2) + 1 = d + 1 by ring] using h
    set B0 := d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * ((1 / 4 : ℝ) ^ (-(1 : ℝ)) / 1)
    have hinv : Tendsto (fun n => B0 * (L n)⁻¹) atTop (𝓝 (B0 * 0)) := (hL.inv_tendsto_atTop).const_mul B0
    rw [mul_zero] at hinv
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [hL.eventually_gt_atTop 0] with n hn
      exact div_nonneg (hb n).1 hn.le
    · filter_upwards [hL.eventually_gt_atTop 0] with n hn
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hb n).2 (inv_nonneg.2 hn.le)
  have hlata : ∀ a, a ≠ J → Tendsto (fun n => lat n a / bs n a) atTop (𝓝 0) := fun a ha => by
    have h := tendsto_integral_wpow_half_ratio (volume : Measure (EuclideanSpace ℝ (Fin d))) (hγ a ha).1
      (by rw [hfin]; linarith [(hγ a ha).2]) one_pos
    have e : (fun n => lat n a / bs n a) = (fun K => (∫ x in closedAnnulus (1 / 2) (2 * K),
        (1 + ‖x‖) ^ (-(2 * γ a + 1)) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) /
        ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ a)) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ∘ K := by
      funext n; simp only [lat, bs, Function.comp, bSqP_eq]
    rw [e]; exact h.comp hK
  have hPJ : Tendsto (fun n => P n J / L n) atTop (𝓝 0) := by
    have h := (hlatJ.add hNJ).const_mul (C * C₀ ^ 2 * q)
    rw [add_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards with n
    simp only [P, sh, add_div, mul_div_assoc, mul_add]
  have hPa : ∀ a, a ≠ J → Tendsto (fun n => P n a / bt n a ^ 2) atTop (𝓝 0) := fun a ha => by
    -- `P/b̃² ≤ c_b⁻¹ P/b`
    have h := ((hlata a ha).add (hNa a ha)).const_mul (C * C₀ ^ 2 * q * cb⁻¹)
    rw [add_zero, mul_zero] at h
    have hP0 : ∀ n, 0 ≤ P n a := fun n => by
      have h1 : 0 ≤ lat n a := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω
      have h2 : 0 ≤ sh n a := setIntegral_nonneg (latN_isCompact _ _ _).isClosed.measurableSet
        fun ω _ => wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      simp only [P]; positivity
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hP0 n) (sq_nonneg _)) ?_ h
    filter_upwards [hbt, hbspos] with n hbn hbpn
    have hb := hbpn a ha
    have hbt2 : 0 < bt n a ^ 2 := by have := hbn a ha; nlinarith
    have hle : P n a / bt n a ^ 2 ≤ P n a / (cb * bs n a) :=
      div_le_div_of_nonneg_left (hP0 n) (by positivity) (hbn a ha)
    refine hle.trans (le_of_eq ?_)
    simp only [P, sh, bs]
    field_simp
  have hbt0 : ∀ᶠ n in atTop, ∀ a, a ≠ J → bt n a ≠ 0 := by
    filter_upwards [hbt, hbspos] with n hbn hbpn a ha h
    have := hbn a ha; have := hbpn a ha; rw [h] at *; nlinarith
  obtain ⟨o₂, ho₂, hE₂⟩ := dir_sum_le_littleO J P bt L (hL.eventually_gt_atTop 0) hPJ hPa hbt0
  -- combine: `o = max o₁ o₂` would do; we use `|o₁| + |o₂|`
  refine ⟨fun n => |o₁ n| + |o₂ n|, by simpa using ho₁.abs.add ho₂.abs, ?_⟩
  filter_upwards [hE₁, hE₂, hK.eventually_ge_atTop 2, hL.eventually_ge_atTop 0] with n h1 h2 hK2 hLn v hv
  have hX : 0 ≤ xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hLX : 0 ≤ L n + xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v := by linarith
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  constructor
  · have hl := elat_power_le (d := d) hC C₀ (fun a => |v a|) γ (r := rr n) (K := K n) (hρ n)
    have e : C * C₀ ^ 2 * q * ∑ a, |v a| ^ 2 * (lat n a + sh n a) = ∑ a, v a ^ 2 * P n a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [P, sq_abs]; ring
    have h2v := h2 v hv
    calc _ ≤ _ := hl
      _ = ∑ a, v a ^ 2 * P n a := e
      _ ≤ o₂ n * (L n + _) := h2v
      _ ≤ (|o₁ n| + |o₂ n|) * (L n + _) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hLX
  · have hd' := hpow q (fun a => |v a|) γ hγ' R τ (ε' n) (ρ n) (K n) (hρ n) hK2
    have h1v := h1 v hv
    have hmono : (C' * max CJ cb⁻¹ * τ ^ 2 + o₁ n) * L n +
        (C' * max CJ cb⁻¹ * τ ^ 2 + o₁ n) * (xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v) ≤
        (C' * max CJ cb⁻¹ * τ ^ 2 + (|o₁ n| + |o₂ n|)) * L n +
        (C' * max CJ cb⁻¹ * τ ^ 2 + (|o₁ n| + |o₂ n|)) * (xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v) := by
      have ho : o₁ n ≤ |o₁ n| + |o₂ n| := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_right ho hLn, mul_le_mul_of_nonneg_right ho hX]
    calc _ ≤ _ := hd'
      _ ≤ _ := h1v
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hmono hq
        linarith

end MLEJets.Part1Lower
