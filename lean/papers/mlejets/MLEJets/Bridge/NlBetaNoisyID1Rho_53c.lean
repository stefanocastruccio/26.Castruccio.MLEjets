import MLEJets.Bridge.NlBetaNoisyID1Pow_53c

/-!
# The excision radius of (ID1)

The excision radius `ρₙ` of `band_of_nearID_53c` (Construction 2 uses the annulus `{ρₙ ≤ |ω| ≤ K'ₙ}`) must grow
slowly: `ρₙ^d(1+log(1+K'ₙ))² = o(K'^d_n)` and `ρₙ^d = o(b_{γ_a}(K'ₙ)²)`. Such a radius always exists.

* `log_poly_le_53c`: `1 + log(1+N) ≤ (2 + 1/ε)N^ε` for `N ≥ 1`.
* **`rho_sat_53c`**: for `N → ∞` and finitely many `bₐ → ∞`, `ρₙ = Φₙ^{1/(2d)}`, `Φₙ = min(1+log(1+Nₙ), minₐbₐ(n))`,
  satisfies `ρ → ∞`, `ρ ≤ N`, `Mρ^d(1+log(1+N))² ≤ N^d` and `Mρ^d ≤ bₐ` eventually, for every `M`.
* **`nlbeta_c_eta0_paper_J_53c`**: `nlbeta_c_eta0_paper_I_53c` with the excision radius constructed: compared with
  `nlbeta_c_eta0_paper_A_52u`, the input (ID1) is replaced by `QuNearF3w` (`ass:F`(iii) at every point of `Θ'`) and
  a quasi-uniform design (fill distance `≤ C_hK_n^{-1/d}` on a set with interior, `m` with
  `closeExp d m < 1 − d/(2β₀)`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `1 + log(1+N) ≤ (2 + 1/ε)N^ε` for `N ≥ 1`, `ε > 0`. -/
lemma log_poly_le_53c {N ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    1 + Real.log (1 + N) ≤ (2 + 1 / ε) * N ^ ε := by
  have hN0 : 0 < N := by linarith
  have h1 : Real.log (1 + N) ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) hN0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log N ≤ N ^ ε / ε := Real.log_le_rpow_div hN0.le hε
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hNe : 1 ≤ N ^ ε := Real.one_le_rpow hN hε.le
  have h4 : N ^ ε / ε = 1 / ε * N ^ ε := by ring
  have h5 : 0 ≤ 1 / ε := by positivity
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **A slowly growing excision radius exists** (see the module docstring). -/
theorem rho_sat_53c (hd : 1 ≤ d) {ι : Type*} [Fintype ι] (i0 : ι) (pr : ι → Prop) [DecidablePred pr]
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (b : ι → ℕ → ℝ) (hb : ∀ a, pr a → Tendsto (b a) atTop atTop) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ (∀ᶠ n in atTop, ρ n ≤ N n) ∧
      (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + N n)) ^ 2 ≤ N n ^ d) ∧
      (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, pr a → M * ρ n ^ d ≤ b a n) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set T : ℕ → ℝ := fun n => 1 + Real.log (1 + N n) with hTdef
  have hTt : Tendsto T atTop atTop := by
    have h1 : Tendsto (fun n => 1 + N n) atTop atTop := tendsto_atTop_add_const_left _ _ hN
    exact tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h1)
  set g : ι → ℕ → ℝ := fun a n => if pr a then b a n else T n
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i0, Finset.mem_univ _⟩
  set Φ : ℕ → ℝ := fun n => min (T n) (Finset.univ.inf' hne fun a => g a n)
  have hΦT : ∀ n, Φ n ≤ T n := fun n => min_le_left _ _
  have hΦb : ∀ n a, pr a → Φ n ≤ b a n := fun n a ha => by
    have : Finset.univ.inf' hne (fun a => g a n) ≤ g a n := Finset.inf'_le _ (Finset.mem_univ a)
    simp only [g, ha, ite_true] at this
    exact (min_le_right _ _).trans this
  have hΦt : Tendsto Φ atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hg : ∀ a, ∀ᶠ n in atTop, M ≤ g a n := fun a => by
      by_cases ha : pr a
      · simpa [g, ha] using (hb a ha).eventually_ge_atTop M
      · simpa [g, ha] using hTt.eventually_ge_atTop M
    filter_upwards [hTt.eventually_ge_atTop M, Filter.eventually_all.2 hg] with n h1 h2
    exact le_min h1 ((Finset.le_inf'_iff _ _).2 fun a _ => h2 a)
  set e : ℝ := 1 / (2 * d)
  have he : 0 < e := by positivity
  refine ⟨fun n => (max (Φ n) 0) ^ e, ?_, ?_, ?_, ?_⟩
  · exact (tendsto_rpow_atTop he).comp (tendsto_atTop_mono (fun n => le_max_left _ _) hΦt)
  · -- `ρ ≤ N`
    have hev := rpow_le_const_mul_rpow_ev_53c (a := 1 / 2) (b := 1) (by norm_num)
      (by positivity : (0 : ℝ) < 1 / (2 + 1 / (1 / 2 : ℝ)))
    filter_upwards [hΦt.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hN.eventually hev] with n h1 hN1 hN2
    have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
    rw [hm]
    have h2 : Φ n ^ e ≤ Φ n := Real.rpow_le_self_of_one_le h1 (by
      simp only [e]; rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
    have h3 := log_poly_le_53c hN1 (by norm_num : (0 : ℝ) < 1 / 2)
    have h4 : (2 + 1 / (1 / 2 : ℝ)) * N n ^ (1 / 2 : ℝ) ≤ N n := by
      rw [Real.rpow_one] at hN2
      have hc : (0 : ℝ) < 2 + 1 / (1 / 2 : ℝ) := by norm_num
      have := mul_le_mul_of_nonneg_left hN2 hc.le
      rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
      exact this
    calc Φ n ^ e ≤ Φ n := h2
      _ ≤ T n := hΦT n
      _ ≤ _ := h3.trans h4
  · -- `Mρ^d(1+log(1+N))² ≤ N^d`
    intro M
    set M' : ℝ := max M 0 + 1
    have hM' : 0 < M' := by positivity
    set Cε : ℝ := 2 + 1 / ((d : ℝ) / 4)
    have hCε : 0 < Cε := by positivity
    have hev := rpow_le_const_mul_rpow_ev_53c (a := 3 * ((d : ℝ) / 4)) (b := (d : ℝ)) (by linarith)
      (by positivity : (0 : ℝ) < 1 / (M' * Cε ^ 3))
    filter_upwards [hΦt.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hN.eventually hev] with n h1 hN1 hN2
    have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
    rw [hm]
    have hT1 : 1 ≤ T n := by
      have : 0 ≤ Real.log (1 + N n) := Real.log_nonneg (by linarith)
      simp only [T]; linarith
    have hρd : (Φ n ^ e) ^ d ≤ T n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : e * (d : ℝ) = 1 / 2 := by simp only [e]; field_simp
      rw [this]
      calc Φ n ^ (1 / 2 : ℝ) ≤ Φ n := Real.rpow_le_self_of_one_le h1 (by norm_num)
        _ ≤ T n := hΦT n
    have hT3 : T n ^ 3 ≤ Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by
      have h := log_poly_le_53c hN1 (by positivity : (0 : ℝ) < (d : ℝ) / 4)
      have h' : T n ≤ Cε * N n ^ ((d : ℝ) / 4) := h
      calc T n ^ 3 ≤ (Cε * N n ^ ((d : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ (by linarith) h' 3
        _ = Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by
            rw [mul_pow, ← Real.rpow_natCast (N n ^ _), ← Real.rpow_mul (by linarith)]
            congr 2
            push_cast
            ring
    have hNd : N n ^ (d : ℝ) = N n ^ d := Real.rpow_natCast _ _
    have hpos : 0 ≤ (Φ n ^ e) ^ d := by
      have : 0 ≤ Φ n ^ e := Real.rpow_nonneg (by linarith) _
      positivity
    calc M * (Φ n ^ e) ^ d * T n ^ 2 ≤ M' * (Φ n ^ e) ^ d * T n ^ 2 := by
          have : M ≤ M' := by simp only [M']; linarith [le_max_left M 0]
          have : 0 ≤ (Φ n ^ e) ^ d * T n ^ 2 := by positivity
          nlinarith
      _ ≤ M' * T n * T n ^ 2 := by
          have : 0 ≤ T n ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left hρd hM'.le
          nlinarith
      _ = M' * T n ^ 3 := by ring
      _ ≤ M' * (Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4))) := mul_le_mul_of_nonneg_left hT3 hM'.le
      _ ≤ N n ^ d := by
          rw [← hNd]
          have h5 := mul_le_mul_of_nonneg_left hN2 (by positivity : (0 : ℝ) ≤ M' * Cε ^ 3)
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h5
          calc M' * (Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4))) = M' * Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by ring
            _ ≤ _ := h5
  · -- `Mρ^d ≤ bₐ`
    intro M
    filter_upwards [hΦt.eventually_ge_atTop (max 1 (M ^ 2))] with n h1 a ha
    have hΦ1 : 1 ≤ Φ n := (le_max_left _ _).trans h1
    have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
    rw [hm]
    have hρd : (Φ n ^ e) ^ d = Real.sqrt (Φ n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      congr 1; simp only [e]; field_simp
    rw [hρd]
    have hs : M ≤ Real.sqrt (Φ n) := by
      have : M ≤ |M| := le_abs_self M
      have h2 : |M| ≤ Real.sqrt (Φ n) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans h1)
      linarith
    have hs0 : 0 ≤ Real.sqrt (Φ n) := Real.sqrt_nonneg _
    have hss : Real.sqrt (Φ n) * Real.sqrt (Φ n) = Φ n := Real.mul_self_sqrt (by linarith)
    have : M * Real.sqrt (Φ n) ≤ Φ n := by nlinarith
    exact this.trans (hΦb n a ha)

set_option maxHeartbeats 2000000 in
/-- **A slowly growing excision radius**, `rho_sat_53c` with also `ρ^d(1+log N+log(1+ρ))²/N^d → 0`. -/
theorem rho_sat2_53c (hd : 1 ≤ d) {ι : Type*} [Fintype ι] (i0 : ι) (pr : ι → Prop) [DecidablePred pr]
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (b : ι → ℕ → ℝ) (hb : ∀ a, pr a → Tendsto (b a) atTop atTop) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ (∀ᶠ n in atTop, ρ n ≤ N n) ∧
      (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + N n)) ^ 2 ≤ N n ^ d) ∧
      (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, pr a → M * ρ n ^ d ≤ b a n) ∧
      Tendsto (fun n => ρ n ^ d * (1 + Real.log (N n) + Real.log (1 + ρ n)) ^ 2 / N n ^ d) atTop (𝓝 0) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set T : ℕ → ℝ := fun n => 1 + Real.log (1 + N n) with hTdef
  have hTt : Tendsto T atTop atTop := by
    have h1 : Tendsto (fun n => 1 + N n) atTop atTop := tendsto_atTop_add_const_left _ _ hN
    exact tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h1)
  set g : ι → ℕ → ℝ := fun a n => if pr a then b a n else T n
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i0, Finset.mem_univ _⟩
  set Φ : ℕ → ℝ := fun n => min (T n) (Finset.univ.inf' hne fun a => g a n)
  have hΦT : ∀ n, Φ n ≤ T n := fun n => min_le_left _ _
  have hΦb : ∀ n a, pr a → Φ n ≤ b a n := fun n a ha => by
    have : Finset.univ.inf' hne (fun a => g a n) ≤ g a n := Finset.inf'_le _ (Finset.mem_univ a)
    simp only [g, ha, ite_true] at this
    exact (min_le_right _ _).trans this
  have hΦt : Tendsto Φ atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hg : ∀ a, ∀ᶠ n in atTop, M ≤ g a n := fun a => by
      by_cases ha : pr a
      · simpa [g, ha] using (hb a ha).eventually_ge_atTop M
      · simpa [g, ha] using hTt.eventually_ge_atTop M
    filter_upwards [hTt.eventually_ge_atTop M, Filter.eventually_all.2 hg] with n h1 h2
    exact le_min h1 ((Finset.le_inf'_iff _ _).2 fun a _ => h2 a)
  set e : ℝ := 1 / (2 * d)
  have he : 0 < e := by positivity
  refine ⟨fun n => (max (Φ n) 0) ^ e, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tendsto_rpow_atTop he).comp (tendsto_atTop_mono (fun n => le_max_left _ _) hΦt)
  · -- `ρ ≤ N`
    have hev := rpow_le_const_mul_rpow_ev_53c (a := 1 / 2) (b := 1) (by norm_num)
      (by positivity : (0 : ℝ) < 1 / (2 + 1 / (1 / 2 : ℝ)))
    filter_upwards [hΦt.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hN.eventually hev] with n h1 hN1 hN2
    have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
    rw [hm]
    have h2 : Φ n ^ e ≤ Φ n := Real.rpow_le_self_of_one_le h1 (by
      simp only [e]; rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
    have h3 := log_poly_le_53c hN1 (by norm_num : (0 : ℝ) < 1 / 2)
    have h4 : (2 + 1 / (1 / 2 : ℝ)) * N n ^ (1 / 2 : ℝ) ≤ N n := by
      rw [Real.rpow_one] at hN2
      have hc : (0 : ℝ) < 2 + 1 / (1 / 2 : ℝ) := by norm_num
      have := mul_le_mul_of_nonneg_left hN2 hc.le
      rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
      exact this
    calc Φ n ^ e ≤ Φ n := h2
      _ ≤ T n := hΦT n
      _ ≤ _ := h3.trans h4
  · -- `Mρ^d(1+log(1+N))² ≤ N^d`
    intro M
    set M' : ℝ := max M 0 + 1
    have hM' : 0 < M' := by positivity
    set Cε : ℝ := 2 + 1 / ((d : ℝ) / 4)
    have hCε : 0 < Cε := by positivity
    have hev := rpow_le_const_mul_rpow_ev_53c (a := 3 * ((d : ℝ) / 4)) (b := (d : ℝ)) (by linarith)
      (by positivity : (0 : ℝ) < 1 / (M' * Cε ^ 3))
    filter_upwards [hΦt.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hN.eventually hev] with n h1 hN1 hN2
    have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
    rw [hm]
    have hT1 : 1 ≤ T n := by
      have : 0 ≤ Real.log (1 + N n) := Real.log_nonneg (by linarith)
      simp only [T]; linarith
    have hρd : (Φ n ^ e) ^ d ≤ T n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : e * (d : ℝ) = 1 / 2 := by simp only [e]; field_simp
      rw [this]
      calc Φ n ^ (1 / 2 : ℝ) ≤ Φ n := Real.rpow_le_self_of_one_le h1 (by norm_num)
        _ ≤ T n := hΦT n
    have hT3 : T n ^ 3 ≤ Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by
      have h := log_poly_le_53c hN1 (by positivity : (0 : ℝ) < (d : ℝ) / 4)
      have h' : T n ≤ Cε * N n ^ ((d : ℝ) / 4) := h
      calc T n ^ 3 ≤ (Cε * N n ^ ((d : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ (by linarith) h' 3
        _ = Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by
            rw [mul_pow, ← Real.rpow_natCast (N n ^ _), ← Real.rpow_mul (by linarith)]
            congr 2
            push_cast
            ring
    have hNd : N n ^ (d : ℝ) = N n ^ d := Real.rpow_natCast _ _
    have hpos : 0 ≤ (Φ n ^ e) ^ d := by
      have : 0 ≤ Φ n ^ e := Real.rpow_nonneg (by linarith) _
      positivity
    calc M * (Φ n ^ e) ^ d * T n ^ 2 ≤ M' * (Φ n ^ e) ^ d * T n ^ 2 := by
          have : M ≤ M' := by simp only [M']; linarith [le_max_left M 0]
          have : 0 ≤ (Φ n ^ e) ^ d * T n ^ 2 := by positivity
          nlinarith
      _ ≤ M' * T n * T n ^ 2 := by
          have : 0 ≤ T n ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left hρd hM'.le
          nlinarith
      _ = M' * T n ^ 3 := by ring
      _ ≤ M' * (Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4))) := mul_le_mul_of_nonneg_left hT3 hM'.le
      _ ≤ N n ^ d := by
          rw [← hNd]
          have h5 := mul_le_mul_of_nonneg_left hN2 (by positivity : (0 : ℝ) ≤ M' * Cε ^ 3)
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h5
          calc M' * (Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4))) = M' * Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by ring
            _ ≤ _ := h5
  · -- `Mρ^d ≤ bₐ`
    intro M
    filter_upwards [hΦt.eventually_ge_atTop (max 1 (M ^ 2))] with n h1 a ha
    have hΦ1 : 1 ≤ Φ n := (le_max_left _ _).trans h1
    have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
    rw [hm]
    have hρd : (Φ n ^ e) ^ d = Real.sqrt (Φ n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      congr 1; simp only [e]; field_simp
    rw [hρd]
    have hs : M ≤ Real.sqrt (Φ n) := by
      have : M ≤ |M| := le_abs_self M
      have h2 : |M| ≤ Real.sqrt (Φ n) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans h1)
      linarith
    have hs0 : 0 ≤ Real.sqrt (Φ n) := Real.sqrt_nonneg _
    have hss : Real.sqrt (Φ n) * Real.sqrt (Φ n) = Φ n := Real.mul_self_sqrt (by linarith)
    have : M * Real.sqrt (Φ n) ≤ Φ n := by nlinarith
    exact this.trans (hΦb n a ha)
  · -- `ρ^d(1+log N+log(1+ρ))²/N^d → 0`
    set Cε : ℝ := 2 + 1 / ((d : ℝ) / 4)
    have hCε : 0 < Cε := by positivity
    have hexp : 0 < (d : ℝ) / 4 := by positivity
    have hlim : Tendsto (fun n => 4 * Cε ^ 3 * N n ^ (-((d : ℝ) / 4))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp).comp hN).const_mul (4 * Cε ^ 3)
    have hρle : ∀ᶠ n in atTop, (max (Φ n) 0) ^ e ≤ N n := by
      have hev := rpow_le_const_mul_rpow_ev_53c (a := 1 / 2) (b := 1) (by norm_num)
        (by positivity : (0 : ℝ) < 1 / (2 + 1 / (1 / 2 : ℝ)))
      filter_upwards [hΦt.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hN.eventually hev] with n h1 hN1 hN2
      have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
      rw [hm]
      have h2 : Φ n ^ e ≤ Φ n := Real.rpow_le_self_of_one_le h1 (by
        simp only [e]; rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
      have h3 := log_poly_le_53c hN1 (by norm_num : (0 : ℝ) < 1 / 2)
      have h4 : (2 + 1 / (1 / 2 : ℝ)) * N n ^ (1 / 2 : ℝ) ≤ N n := by
        rw [Real.rpow_one] at hN2
        have hc : (0 : ℝ) < 2 + 1 / (1 / 2 : ℝ) := by norm_num
        have := mul_le_mul_of_nonneg_left hN2 hc.le
        rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
        exact this
      calc Φ n ^ e ≤ Φ n := h2
        _ ≤ T n := hΦT n
        _ ≤ _ := h3.trans h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hN.eventually_ge_atTop 1] with n hN1
      have : 0 ≤ (max (Φ n) 0) ^ e := Real.rpow_nonneg (le_max_right _ _) _
      have : 0 < N n ^ d := by have : 0 < N n := by linarith
                               positivity
      positivity
    · filter_upwards [hΦt.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hρle] with n h1 hN1 hρN
      have hm : max (Φ n) 0 = Φ n := max_eq_left (by linarith)
      have hN0 : 0 < N n := by linarith
      have hT1 : 1 ≤ T n := by
        have : 0 ≤ Real.log (1 + N n) := Real.log_nonneg (by linarith)
        simp only [T]; linarith
      have hρd : ((max (Φ n) 0) ^ e) ^ d ≤ T n := by
        rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have : e * (d : ℝ) = 1 / 2 := by simp only [e]; field_simp
        rw [this]
        calc Φ n ^ (1 / 2 : ℝ) ≤ Φ n := Real.rpow_le_self_of_one_le h1 (by norm_num)
          _ ≤ T n := hΦT n
      have hρ0 : 0 ≤ (max (Φ n) 0) ^ e := Real.rpow_nonneg (le_max_right _ _) _
      have hL1 : Real.log (N n) ≤ Real.log (1 + N n) := Real.log_le_log hN0 (by linarith)
      have hL2 : Real.log (1 + (max (Φ n) 0) ^ e) ≤ Real.log (1 + N n) :=
        Real.log_le_log (by linarith) (by linarith)
      have hL0 : 0 ≤ Real.log (N n) := Real.log_nonneg hN1
      have hL3 : 0 ≤ Real.log (1 + (max (Φ n) 0) ^ e) := Real.log_nonneg (by linarith)
      have hS : 1 + Real.log (N n) + Real.log (1 + (max (Φ n) 0) ^ e) ≤ 2 * T n := by
        simp only [T]; linarith
      have hS0 : 0 ≤ 1 + Real.log (N n) + Real.log (1 + (max (Φ n) 0) ^ e) := by linarith
      have hT3 : T n ^ 3 ≤ Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by
        have h' : T n ≤ Cε * N n ^ ((d : ℝ) / 4) := log_poly_le_53c hN1 hexp
        calc T n ^ 3 ≤ (Cε * N n ^ ((d : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ (by linarith) h' 3
          _ = Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4)) := by
              rw [mul_pow, ← Real.rpow_natCast (N n ^ _), ← Real.rpow_mul (by linarith)]
              congr 2
              push_cast
              ring
      have hNd : (0 : ℝ) < N n ^ d := by positivity
      rw [div_le_iff₀ hNd]
      have hNdr : N n ^ d = N n ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
      have hkey : N n ^ (-((d : ℝ) / 4)) * N n ^ (d : ℝ) = N n ^ (3 * ((d : ℝ) / 4)) := by
        rw [← Real.rpow_add hN0]; ring_nf
      have hP : ((max (Φ n) 0) ^ e) ^ d * (1 + Real.log (N n) + Real.log (1 + (max (Φ n) 0) ^ e)) ^ 2 ≤
          4 * T n ^ 3 := by
        have hsq : (1 + Real.log (N n) + Real.log (1 + (max (Φ n) 0) ^ e)) ^ 2 ≤ (2 * T n) ^ 2 :=
          pow_le_pow_left₀ hS0 hS 2
        have : 0 ≤ ((max (Φ n) 0) ^ e) ^ d := by positivity
        calc _ ≤ T n * (2 * T n) ^ 2 := mul_le_mul hρd hsq (by positivity) (by linarith)
          _ = 4 * T n ^ 3 := by ring
      calc ((max (Φ n) 0) ^ e) ^ d * (1 + Real.log (N n) + Real.log (1 + (max (Φ n) 0) ^ e)) ^ 2
          ≤ 4 * T n ^ 3 := hP
        _ ≤ 4 * (Cε ^ 3 * N n ^ (3 * ((d : ℝ) / 4))) := by linarith
        _ = 4 * Cε ^ 3 * N n ^ (-((d : ℝ) / 4)) * N n ^ d := by rw [hNdr, mul_assoc, hkey]; ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, (ID1) derived** (see the module docstring): every maximiser
of the likelihood over the paper's raw `Θ × {η₀} × S` expands with the natural norming, under `NlBetaAss_52m`,
`QuNearF3w` (`ass:F`(iii) at every point of `Θ'`), locations in a bounded set, a quasi-uniform design,
`ass:infoeps` and `cor:far`(c). -/
theorem nlbeta_c_eta0_paper_J_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- a quasi-uniform design: fill distance `≤ C_h max(Kₙ,1)^{-1/d}` on `D₂` (Construction 2 at `K' = N_n`)
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_I_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hfar hb hdes
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  have hNT : Tendsto (fun n => noiseFreq P.β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * P.β0))).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨ρ, hρT, hρK, hρ1, hρ2⟩ := rho_sat_53c hd P.iτ (fun a => a ≠ P.iτ ∧ a ≠ P.iβ) hNT
    (fun a n => bSqP d (γ a) (noiseFreq P.β0 (K n)))
    (fun a _ => (bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hNT)
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hm hCh hfill ρ hρT hρK hρ1 ?_
    hfar hb hdes
  intro M
  filter_upwards [hρ2 M] with n hn a haτ haβ
  exact hn a ⟨haτ, haβ⟩


end NlBetaFamily

end MLEJets.NlBeta
