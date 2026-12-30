import MLEJets.Bridge.PdEnv_56f
import MLEJets.Bridge.DensityUpper_56f

/-!
# the frequency sums and integrals of `prop:density`(b)

`J_n(v) = ∫ s_v²φ_ϱ²` (`ϱ > 0` fixed), `N_n = n^{1/s}`, `ϖ = (2π/L)^d`, `n` the number of locations.

* `locFrac_mono_56f`, `locFrac_scale_56f`: `φ_ϱ' ≤ φ_ϱ` and `φ_ϱ' ≥ (ϱ'/ϱ)φ_ϱ` for `ϱ' ≤ ϱ`.
* **`band_int_56f`**: the bands `|ω| < ρ`, `|ω| > MN_n` carry at most `ζJ_n(v)`.
* **`latt_sum_56f`**: `ϖ∑_kφ_ϱ'(k)²s_v(k)² ≥ ∫_{ρ≤|ω|≤MN_n}φ_ϱ'²s_v² - ζJ_n(v)`, all `ϱ' > 0`.
* **`diag_sum_56f`**: `ϖ∑_k(σ_k-s_v(k))² ≤ ζJ_n(v)` if `|σ_k-s_v(k)| ≤ e_k(s_v) + ε'∑|v_a|w_{γ_a}(k)`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f MLEJets.DensityR56f

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `J_n(v) = ∫ s_v²φ_ϱ²`. -/
def Jl_56f (ϱ : ℝ) (n : ℕ) (v : Fin q → ℝ) : ℝ := ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2

lemma Jl_nonneg_56f (ϱ : ℝ) (n : ℕ) (v : Fin q → ℝ) : 0 ≤ P.Jl_56f σ0sq ϱ n v := integral_nonneg fun ω => by positivity

lemma locFrac_mono_56f (hσ : 0 < σ0sq) {n : ℕ} (hn : 1 ≤ n) {ϱ' ϱ : ℝ} (h0 : 0 < ϱ') (h : ϱ' ≤ ϱ) (ω : E) :
    P.locFrac_56f σ0sq n ϱ' ω ≤ P.locFrac_56f σ0sq n ϱ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hϱ := h0.trans_le h
  unfold locFrac_56f
  have hf := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  refine div_le_div_of_nonneg_left hf.le (by positivity) ?_
  have : σ0sq / ((2 * Real.pi) ^ d * n * ϱ) ≤ σ0sq / ((2 * Real.pi) ^ d * n * ϱ') :=
    div_le_div_of_nonneg_left hσ.le (by positivity) (by gcongr)
  linarith

lemma locFrac_scale_56f (hσ : 0 < σ0sq) {n : ℕ} (hn : 1 ≤ n) {ϱ' ϱ : ℝ} (h0 : 0 < ϱ') (h : ϱ' ≤ ϱ) (ω : E) :
    ϱ' / ϱ * P.locFrac_56f σ0sq n ϱ ω ≤ P.locFrac_56f σ0sq n ϱ' ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hϱ := h0.trans_le h
  unfold locFrac_56f
  have hf := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  set f := Real.exp (P.ℓ P.θ0 P.η0 ω)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : σ0sq / ((2 * Real.pi) ^ d * n * ϱ) = ϱ' / ϱ * (σ0sq / ((2 * Real.pi) ^ d * n * ϱ')) := by field_simp
  have h1 : ϱ' / ϱ ≤ 1 := by rw [div_le_one hϱ]; exact h
  rw [e]
  set τ := σ0sq / ((2 * Real.pi) ^ d * n * ϱ')
  have : 0 < τ := by positivity
  have h2 : 0 ≤ (1 - ϱ' / ϱ) * (f * f) := mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- `∑_a v_a²b_a(MN_n)² ≤ CJ_n(v)`. -/
theorem sumb_le_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) {ϱ : ℝ} (hϱ : 0 < ϱ)
    {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      ∑ a, v a ^ 2 * bSqP d (P.γ a) (M * (n : ℝ) ^ P.s⁻¹) ≤ C * P.Jl_56f σ0sq ϱ n v := by
  obtain ⟨c, hc, hlow⟩ := P.level_low_56f σ0sq hσ hd hnd hϱ
  have hκ := P.kap_pos_56f σ0sq hσ hϱ
  set κ := P.kap_56f σ0sq ϱ
  set t := min 1 (κ / (2 * M)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  set V : Fin q → ℝ := fun a => ∫ ω in (closedAnnulus 0 1 : Set E), GaussianLean.R1.wP (P.γ a) ω ^ 2
  have hV0 : ∀ a, 0 ≤ V a := fun a => integral_nonneg fun ω => sq_nonneg _
  set Vm := ∑ a, V a with hVm
  have hVm0 : 0 ≤ Vm := Finset.sum_nonneg fun a _ => hV0 a
  have hsm := P.sumsq_small_56f σ0sq hσ hd hγd hnd hϱ 1 one_pos
  have hN : Tendsto (fun n : ℕ => (n : ℝ) ^ P.s⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 (P.s_pos_56f hd))).comp tendsto_natCast_atTop_atTop
  refine ⟨((t / 2) ^ d)⁻¹ * (c⁻¹ + Vm + 1), by positivity, ?_⟩
  filter_upwards [hlow, hsm, (hN.const_mul_atTop (mul_pos ht0 hM)).eventually_ge_atTop 1,
    (hN.const_mul_atTop hκ).eventually_ge_atTop 2] with n hn hs1 ht2 hκ2 v
  set N := (n : ℝ) ^ P.s⁻¹
  have hJ0 := P.Jl_nonneg_56f σ0sq ϱ n v
  have hN0 : 0 ≤ N := by positivity
  have hR : t * (M * N) ≤ P.Rn_56f σ0sq ϱ n := by
    unfold Rn_56f
    have h1 : t * (M * N) ≤ κ / (2 * M) * (M * N) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h2 : κ / (2 * M) * (M * N) = κ * N / 2 := by field_simp
    have h3 : 2 ≤ κ * N := hκ2
    show t * (M * N) ≤ κ * N - 1
    linarith
  have hb : ∀ a, bSqP d (P.γ a) (M * N) ≤ ((t / 2) ^ d)⁻¹ * (annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) + Vm) := by
    intro a
    have h1 := MLEJets.NlBeta.bSqP_scale (d := d) (P.γ_nonneg a) ht0 ht1 (y := M * N) (by rw [← mul_assoc]; exact ht2)
    have h2 := h1.trans (MLEJets.NlBeta.bSqP_mono hR)
    have h3 : bSqP d (P.γ a) (P.Rn_56f σ0sq ϱ n) = annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) := bSqP_eq _ _
    have h4 : V a ≤ Vm := Finset.single_le_sum (fun a _ => hV0 a) (Finset.mem_univ a)
    rw [h3] at h2
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    change _ - V a ≤ _ at h2
    linarith
  calc ∑ a, v a ^ 2 * bSqP d (P.γ a) (M * N) ≤
      ∑ a, v a ^ 2 * (((t / 2) ^ d)⁻¹ * (annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n) + Vm)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (sq_nonneg _)
    _ = ((t / 2) ^ d)⁻¹ * ((∑ a, v a ^ 2 * annW_56f d (P.γ a) (P.Rn_56f σ0sq ϱ n)) + Vm * ∑ a, v a ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ((t / 2) ^ d)⁻¹ * (c⁻¹ * P.Jl_56f σ0sq ϱ n v + Vm * (1 * P.Jl_56f σ0sq ϱ n v)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left (hs1 v) hVm0)) (by positivity)
        rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hn v
    _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith

/-- `|ω| > MN_n`: at most `ζJ_n(v)` for large `M`. -/
theorem high_band_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hnd : P.NlNondegAt_53x) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∀ ζ > (0 : ℝ), ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      ∫ ω in {ω : E | M * (n : ℝ) ^ P.s⁻¹ < ‖ω‖}, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 ≤ ζ * P.Jl_56f σ0sq ϱ n v := by
  intro ζ hζ
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hs := P.s_pos_56f hd
  have hsd : 0 < P.s - d := by linarith [P.s_gt]
  have hvB := vB_pos_56f d
  set vB := volume.real (ball (0 : E) 1)
  have hC0 : 0 < P.C0 := by
    have h1 := (Real.exp_pos (P.ℓ P.θ0 P.η0 0)).trans_le (P.hi 0)
    simpa using h1
  obtain ⟨CN, hCN, hsN⟩ := P.sumN_le_56f σ0sq hσ hd hnd hϱ
  set K := P.C0 * ((2 * Real.pi) ^ d * ϱ) / σ0sq * (q * P.Cℓ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set C := K * (d * vB / (P.s - d)) * CN with hC
  have hC00 : 0 ≤ C := by positivity
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ C * M ^ (-(P.s - d)) ≤ ζ := by
    have := (tendsto_rpow_neg_atTop hsd).const_mul C
    rw [mul_zero] at this
    obtain ⟨M, h1, h2⟩ := ((eventually_ge_atTop (1 : ℝ)).and (this.eventually (ge_mem_nhds hζ))).exists
    exact ⟨M, h1, h2⟩
  refine ⟨M, hM1, ?_⟩
  filter_upwards [hsN, eventually_ge_atTop 1] with n hnN hn v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set N := (n : ℝ) ^ P.s⁻¹ with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn' _
  have hNs : N ^ P.s = n := Real.rpow_inv_rpow hn'.le hs.ne'
  have hMN : 0 < M * N := by positivity
  set A := {ω : E | M * N < ‖ω‖} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const measurable_norm
  have ht : ∀ a, (d : ℝ) < 2 * P.γ a + P.s := fun a => by linarith [P.γ_nonneg a, P.s_gt]
  set G : E → ℝ := fun ω => ∑ a, K * n * v a ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a + P.s)) with hG
  have hGi : Integrable G := integrable_finsetSum _ fun a _ => (tail_bound_56f (ht a) hMN).1.const_mul _
  have hpt : ∀ ω, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 ≤ G ω := by
    intro ω
    have h1 := P.sv_sq_le_56f v ω
    have hφ0 := P.locFrac_nonneg_56f σ0sq hσ n hϱ.le ω
    have hφ1 := P.locFrac_le_one_56f σ0sq hσ n hϱ.le ω
    have hw : 0 < 1 + ‖ω‖ := by positivity
    have h2 : P.locFrac_56f σ0sq n ϱ ω ^ 2 ≤ n * (P.C0 * ((2 * Real.pi) ^ d * ϱ) / σ0sq) * (1 + ‖ω‖) ^ (-P.s) := by
      have h3 : P.locFrac_56f σ0sq n ϱ ω ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) / (σ0sq / ((2 * Real.pi) ^ d * n * ϱ)) := by
        unfold locFrac_56f
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by have := Real.exp_pos (P.ℓ P.θ0 P.η0 ω); linarith)
      have h4 : Real.exp (P.ℓ P.θ0 P.η0 ω) / (σ0sq / ((2 * Real.pi) ^ d * n * ϱ)) ≤
          P.C0 * (1 + ‖ω‖) ^ (-P.s) / (σ0sq / ((2 * Real.pi) ^ d * n * ϱ)) := by
        have := P.hi ω; gcongr
      calc P.locFrac_56f σ0sq n ϱ ω ^ 2 ≤ P.locFrac_56f σ0sq n ϱ ω := by nlinarith
        _ ≤ _ := h3.trans h4
        _ = _ := by field_simp
    calc _ ≤ (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a))) *
          (n * (P.C0 * ((2 * Real.pi) ^ d * ϱ) / σ0sq) * (1 + ‖ω‖) ^ (-P.s)) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = G ω := by
        simp only [G, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [neg_add, Real.rpow_add hw, hK]; ring
  calc ∫ ω in A, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 ≤ ∫ ω in A, G ω :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) hGi.integrableOn (Eventually.of_forall hpt)
    _ = ∑ a, K * n * v a ^ 2 * ∫ ω in A, (1 + ‖ω‖) ^ (-(2 * P.γ a + P.s)) := by
        rw [integral_finsetSum _ fun a _ => ((tail_bound_56f (ht a) hMN).1.const_mul _).integrableOn]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ a, K * (d * vB / (P.s - d)) * M ^ (-(P.s - d)) * (v a ^ 2 * N ^ ((d : ℝ) - 2 * P.γ a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := (tail_bound_56f (ht a) hMN).2
        have hγ := P.γ_nonneg a
        have e1 : (M * N) ^ ((d : ℝ) - (2 * P.γ a + P.s)) =
            M ^ ((d : ℝ) - (2 * P.γ a + P.s)) * (N ^ ((d : ℝ) - 2 * P.γ a) * (n : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by linarith) hN0.le, show (d : ℝ) - (2 * P.γ a + P.s) = ((d : ℝ) - 2 * P.γ a) + -P.s by ring,
            Real.rpow_add hN0, Real.rpow_neg hN0.le P.s, hNs]
        have e2 : M ^ ((d : ℝ) - (2 * P.γ a + P.s)) ≤ M ^ (-(P.s - d)) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        have e3 : (M * N) ^ ((d : ℝ) - (2 * P.γ a + P.s)) / (2 * P.γ a + P.s - d) ≤
            M ^ (-(P.s - d)) * (N ^ ((d : ℝ) - 2 * P.γ a) * (n : ℝ)⁻¹) / (P.s - d) := by
          rw [e1]
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right e2 (by positivity)) hsd (by linarith)
        calc K * n * v a ^ 2 * ∫ ω in A, (1 + ‖ω‖) ^ (-(2 * P.γ a + P.s)) ≤
              K * n * v a ^ 2 * (d * vB * (M ^ (-(P.s - d)) * (N ^ ((d : ℝ) - 2 * P.γ a) * (n : ℝ)⁻¹) / (P.s - d))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left e3 (by positivity))) (by positivity)
          _ = _ := by field_simp
    _ = K * (d * vB / (P.s - d)) * M ^ (-(P.s - d)) * ∑ a, v a ^ 2 * N ^ ((d : ℝ) - 2 * P.γ a) := by rw [Finset.mul_sum]
    _ ≤ K * (d * vB / (P.s - d)) * M ^ (-(P.s - d)) * (CN * P.Jl_56f σ0sq ϱ n v) := mul_le_mul_of_nonneg_left (hnN v) (by positivity)
    _ = C * M ^ (-(P.s - d)) * P.Jl_56f σ0sq ϱ n v := by simp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (P.Jl_nonneg_56f σ0sq ϱ n v)

/-- **The bands**: for `ζ > 0` there is `M ≥ 1` such that for all `ρ`, eventually, for all `v` and `0 < ϱ' ≤ ϱ`:
`∫ s_v²φ_ϱ'² ≤ ∫_{ρ≤|ω|≤MN_n} s_v²φ_ϱ'² + ζJ_n(v)`. -/
theorem band_int_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∀ ζ > (0 : ℝ), ∃ M : ℝ, 1 ≤ M ∧ ∀ ρ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (v : Fin q → ℝ) (ϱ' : ℝ), 0 < ϱ' → ϱ' ≤ ϱ →
      ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ' ω ^ 2 ≤
        (∫ ω in (closedAnnulus ρ (M * (n : ℝ) ^ P.s⁻¹) : Set E), P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ' ω ^ 2) +
          ζ * P.Jl_56f σ0sq ϱ n v := by
  intro ζ hζ
  obtain ⟨M, hM1, hM⟩ := P.high_band_56f σ0sq hσ hd hnd hϱ (ζ / 2) (by positivity)
  refine ⟨M, hM1, fun ρ => ?_⟩
  set V := volume.real (closedBall (0 : E) ρ) with hV
  set C := q * P.Cℓ ^ 2 * V with hC
  have hC0 : 0 ≤ C := by positivity
  filter_upwards [hM, P.sumsq_small_56f σ0sq hσ hd hγd hnd hϱ (ζ / (2 * (C + 1))) (by positivity), eventually_ge_atTop 1]
    with n h1 h2 hn v ϱ' h0 hle
  have hJ0 := P.Jl_nonneg_56f σ0sq ϱ n v
  set F : E → ℝ := fun ω => P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ' ω ^ 2 with hF
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => by positivity
  have hFi : Integrable F := P.integrable_sv_frac_56f σ0sq hσ hd hn h0 v
  have hGi := P.integrable_sv_frac_56f σ0sq hσ hd hn hϱ v
  set A1 : Set E := closedAnnulus ρ (M * (n : ℝ) ^ P.s⁻¹)
  set A2 : Set E := closedBall 0 ρ
  set A3 : Set E := {ω : E | M * (n : ℝ) ^ P.s⁻¹ < ‖ω‖}
  have hcov : (univ : Set E) ⊆ A1 ∪ (A2 ∪ A3) := by
    intro ω _
    by_cases h3 : M * (n : ℝ) ^ P.s⁻¹ < ‖ω‖
    · exact Or.inr (Or.inr h3)
    · by_cases h4 : ‖ω‖ ≤ ρ
      · exact Or.inr (Or.inl (mem_closedBall_zero_iff.2 h4))
      · exact Or.inl ⟨(not_le.1 h4).le, not_lt.1 h3⟩
  have hsub : ∀ A B : Set E, ∫ ω in A ∪ B, F ω ≤ (∫ ω in A, F ω) + ∫ ω in B, F ω := by
    intro A B
    have h5 : ∫ ω in A ∪ B, F ω ≤ ∫ ω, F ω ∂(volume.restrict A + volume.restrict B) :=
      integral_mono_measure (Measure.restrict_union_le A B) (Eventually.of_forall hF0) (Integrable.add_measure (μ := volume.restrict A) (ν := volume.restrict B) hFi.integrableOn hFi.integrableOn)
    rwa [integral_add_measure hFi.integrableOn hFi.integrableOn] at h5
  have hA2 : ∫ ω in A2, F ω ≤ ζ / 2 * P.Jl_56f σ0sq ϱ n v := by
    have h5 : ∫ ω in A2, F ω ≤ ∫ ω in A2, q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 := by
      refine setIntegral_mono_on hFi.integrableOn (integrableOn_const measure_closedBall_lt_top.ne) isClosed_closedBall.measurableSet fun ω _ => ?_
      have h6 := P.sv_sq_le_const_56f v ω
      have hφ0 := P.locFrac_nonneg_56f σ0sq hσ n h0.le ω
      have hφ1 := P.locFrac_le_one_56f σ0sq hσ n h0.le ω
      refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hφ0 hφ1)).trans h6
    rw [setIntegral_const, smul_eq_mul] at h5
    calc _ ≤ C * ∑ a, v a ^ 2 := h5.trans (le_of_eq (by simp only [C, V, Measure.real]; ring))
      _ ≤ (C + 1) * (ζ / (2 * (C + 1)) * P.Jl_56f σ0sq ϱ n v) := by
          have h7 : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul (by linarith) (h2 v) h7 (by positivity)
      _ = _ := by field_simp
  have hA3 : ∫ ω in A3, F ω ≤ ζ / 2 * P.Jl_56f σ0sq ϱ n v := by
    refine le_trans (integral_mono hFi.integrableOn hGi.integrableOn fun ω => ?_) (h1 v)
    have := P.locFrac_mono_56f σ0sq hσ hn h0 hle ω
    have hφ0 := P.locFrac_nonneg_56f σ0sq hσ n h0.le ω
    simp only [F]; gcongr
  calc ∫ ω, F ω = ∫ ω in univ, F ω := setIntegral_univ.symm
    _ ≤ ∫ ω in A1 ∪ (A2 ∪ A3), F ω := setIntegral_mono_set hFi.integrableOn (Eventually.of_forall hF0) (Eventually.of_forall hcov)
    _ ≤ (∫ ω in A1, F ω) + ((∫ ω in A2, F ω) + ∫ ω in A3, F ω) := (hsub _ _).trans (by have := hsub A2 A3; linarith)
    _ ≤ _ := by linarith

/-- `|∇log f(ω)| ≤ C(1+|ω|)⁻¹` (assumption of `prop:density`). -/
def LogGrad_56f : Prop :=
  Differentiable ℝ (P.ℓ P.θ0 P.η0) ∧ ∃ C : ℝ, ∀ ω : E, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ C * (1 + ‖ω‖)⁻¹

/-- `φ_ϱ` is differentiable with `|∇φ_ϱ| ≤ |∇log f|`. -/
lemma locFrac_grad_56f (hσ : 0 < σ0sq) (hdl : Differentiable ℝ (P.ℓ P.θ0 P.η0)) {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    Differentiable ℝ (P.locFrac_56f σ0sq n ϱ) ∧ ∀ ω : E, ‖fderiv ℝ (P.locFrac_56f σ0sq n ϱ) ω‖ ≤ ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set τ := σ0sq / ((2 * Real.pi) ^ d * n * ϱ) with hτ
  have hτ0 : 0 < τ := by positivity
  have h1 : ∀ y : ℝ, HasDerivAt (fun y => Real.exp y / (Real.exp y + τ)) (τ * Real.exp y / (Real.exp y + τ) ^ 2) y := by
    intro y
    have hy := Real.exp_pos y
    refine ((Real.hasDerivAt_exp y).div ((Real.hasDerivAt_exp y).add_const τ) (by positivity)).congr_deriv ?_
    congr 1; ring
  have h2 : ∀ ω : E, HasFDerivAt (P.locFrac_56f σ0sq n ϱ)
      ((τ * Real.exp (P.ℓ P.θ0 P.η0 ω) / (Real.exp (P.ℓ P.θ0 P.η0 ω) + τ) ^ 2) • fderiv ℝ (P.ℓ P.θ0 P.η0) ω) ω := fun ω =>
    (h1 _).comp_hasFDerivAt ω (hdl ω).hasFDerivAt
  refine ⟨fun ω => (h2 ω).differentiableAt, fun ω => ?_⟩
  rw [(h2 ω).fderiv, norm_smul]
  have hf := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg (Real.exp (P.ℓ P.θ0 P.η0 ω) - τ), mul_pos hτ0 hf]

/-- The envelope system of `φ_ϱs_v`, uniform in `n` and `ϱ`. -/
theorem envSys_frac_56f (hσ : 0 < σ0sq) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) :
    ∃ C₀ Cs : ℝ, 0 ≤ C₀ ∧ 1 ≤ C₀ ∧
      (∀ (K : Set E) (v : Fin q → ℝ), EnvSys K (P.sv_56f v) (powM C₀ (fun b => |v b|) P.γ) (powO C₀ (fun b => |v b|) P.γ) Cs) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ϱ : ℝ, 0 < ϱ → ∀ (K : Set E) (v : Fin q → ℝ),
        EnvSys K (fun ω => P.locFrac_56f σ0sq n ϱ ω * P.sv_56f v ω) (powM C₀ (fun b => |v b|) P.γ) (powO C₀ (fun b => |v b|) P.γ) Cs := by
  obtain ⟨-, hdiff, ⟨Cg, hCg⟩, -, -⟩ := hnd
  obtain ⟨hdl, Cl, hCl⟩ := hlg
  have hCℓ := P.Cℓ_nonneg
  have hCe : (0 : ℝ) ≤ P.Cℓ + 1 := by linarith
  obtain ⟨C₀, Cs, hC₀, hC₀1, H⟩ := envSys_gen_56f d (Cg := |Cg| + (P.Cℓ + 1) * |Cl|) hCe
  have hγ : ∀ a, 0 ≤ P.γ a ∧ P.γ a ≤ (d : ℝ) / 2 := fun a => ⟨P.γ_nonneg a, by linarith [hγd a]⟩
  have hb : ∀ a (ω : E), |P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)| ≤ (P.Cℓ + 1) * GaussianLean.R1.wP (P.γ a) ω := by
    intro a ω
    have h1 := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem a ω
    have e : wN (P.γ a) ‖ω‖ = GaussianLean.R1.wP (P.γ a) ω := by unfold wN GaussianLean.R1.wP; rw [abs_of_nonneg (norm_nonneg ω)]
    rw [e] at h1
    have := wP_nonneg (P.γ a) ω
    linarith
  have hg0 : ∀ a (ω : E), Cg * GaussianLean.R1.wP (P.γ a + 1) ω ≤ |Cg| * GaussianLean.R1.wP (P.γ a + 1) ω := fun a ω =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (wP_nonneg _ _)
  refine ⟨C₀, Cs, hC₀, by linarith, fun K v => ?_, fun n hn ϱ hϱ K v => ?_⟩
  · refine H (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ hγ hdiff hb (fun a ω => ?_) K v
    refine (hCg a ω).trans ((hg0 a ω).trans (mul_le_mul_of_nonneg_right ?_ (wP_nonneg _ _)))
    have : 0 ≤ (P.Cℓ + 1) * |Cl| := by positivity
    linarith
  · obtain ⟨hφd, hφg⟩ := P.locFrac_grad_56f σ0sq hσ hdl hn hϱ
    have hφ0 := fun ω => P.locFrac_nonneg_56f σ0sq hσ n hϱ.le ω
    have hφ1 := fun ω => P.locFrac_le_one_56f σ0sq hσ n hϱ.le ω
    have h := H (fun a ω => P.locFrac_56f σ0sq n ϱ ω * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ hγ
      (fun a => hφd.mul (hdiff a)) (fun a ω => ?_) (fun a ω => ?_) K v
    · have e : (fun ω => ∑ b, v b * (P.locFrac_56f σ0sq n ϱ ω * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))) =
          fun ω => P.locFrac_56f σ0sq n ϱ ω * P.sv_56f v ω := by
        funext ω; unfold sv_56f; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rwa [e] at h
    · rw [abs_mul, abs_of_nonneg (hφ0 ω)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ1 ω)).trans (hb a ω)
    · have e := (((hφd ω).hasFDerivAt).mul ((hdiff a ω).hasFDerivAt)).fderiv
      have e' : fderiv ℝ (fun ω => P.locFrac_56f σ0sq n ϱ ω * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω = _ := e
      rw [e']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφ0 ω)]
      have h1 : P.locFrac_56f σ0sq n ϱ ω * ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω‖ ≤
          |Cg| * GaussianLean.R1.wP (P.γ a + 1) ω :=
        (mul_le_of_le_one_left (norm_nonneg _) (hφ1 ω)).trans ((hCg a ω).trans (hg0 a ω))
      have h2 : ‖fderiv ℝ (P.locFrac_56f σ0sq n ϱ) ω‖ ≤ |Cl| * GaussianLean.R1.wP 1 ω := by
        refine (hφg ω).trans ((hCl ω).trans ?_)
        have : (1 + ‖ω‖)⁻¹ = GaussianLean.R1.wP 1 ω := by unfold GaussianLean.R1.wP; rw [Real.rpow_neg_one]
        rw [this]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (wP_nonneg _ _)
      have h3 : |P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)| * ‖fderiv ℝ (P.locFrac_56f σ0sq n ϱ) ω‖ ≤
          (P.Cℓ + 1) * |Cl| * GaussianLean.R1.wP (P.γ a + 1) ω := by
        refine (mul_le_mul (hb a ω) h2 (norm_nonneg _) (mul_nonneg hCe (wP_nonneg _ _))).trans (le_of_eq ?_)
        rw [wP_add_one]; ring
      calc _ ≤ |Cg| * GaussianLean.R1.wP (P.γ a + 1) ω + (P.Cℓ + 1) * |Cl| * GaussianLean.R1.wP (P.γ a + 1) ω := add_le_add h1 h3
        _ = _ := by ring

/-- **The lattice sums** (`lem:tv-sum`(c) for `φ_ϱ's_v`): for `ζ > 0`, `M ≥ 1` and `ρ ≥ max(1, 2r_L)`, eventually, for all `v`, `ϱ' > 0`:
`∫_{ρ≤|ω|≤MN_n}s_v²φ_ϱ'² - ζJ_n(v) ≤ ϖ∑_kφ_ϱ'(k)²s_v(k)²`. -/
theorem latt_sum_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f)
    {ϱ : ℝ} (hϱ : 0 < ϱ) {L : ℝ} (hL : 0 < L) {M : ℝ} (hM : 1 ≤ M) {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρL : 2 * (√d * (2 * Real.pi / L)) ≤ ρ) :
    ∀ ζ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (v : Fin q → ℝ) (ϱ' : ℝ), 0 < ϱ' →
      (∫ ω in (closedAnnulus ρ (M * (n : ℝ) ^ P.s⁻¹) : Set E), P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ' ω ^ 2) -
          ζ * P.Jl_56f σ0sq ϱ n v ≤
        (2 * Real.pi / L) ^ d * ∑ k ∈ annIdx d (2 * Real.pi / L) ρ (M * (n : ℝ) ^ P.s⁻¹),
          P.locFrac_56f σ0sq n ϱ' (lat L k) ^ 2 * P.sv_56f v (lat L k) ^ 2 := by
  intro ζ hζ
  obtain ⟨C₀, Cs, hC₀, -, -, henv⟩ := P.envSys_frac_56f σ0sq hσ hγd hnd hlg
  obtain ⟨C, hC, hc⟩ := lem_tv_sum_c (d := d) Cs L hL
  set r₀ := √d * (2 * Real.pi / L) with hr₀
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr₀0 : 0 < r₀ := by positivity
  obtain ⟨C', hC', hel⟩ := elat_le_56f (d := d) C C₀ r₀ hC
  obtain ⟨CM, hCM, hb⟩ := P.sumb_le_56f σ0sq hσ hd hγd hnd hϱ (M := M) (by linarith)
  have hγ : ∀ a, 0 ≤ P.γ a ∧ P.γ a ≤ (d : ℝ) / 2 := fun a => ⟨P.γ_nonneg a, by linarith [hγd a]⟩
  set ζ₁ := ζ / (3 * (C' * q * CM + 1)) with hζ₁
  have hden : 0 < 3 * (C' * q * CM + 1) := by positivity
  have hζ₁0 : 0 < ζ₁ := by positivity
  have hN : Tendsto (fun n : ℕ => M * (n : ℝ) ^ P.s⁻¹) atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.2 (P.s_pos_56f hd))).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  have hϑ : ∀ᶠ n : ℕ in atTop, ∀ a, varthetaP d (P.γ a) (M * (n : ℝ) ^ P.s⁻¹) ≤ ζ₁ ^ 2 * bSqP d (P.γ a) (M * (n : ℝ) ^ P.s⁻¹) :=
    eventually_all.2 fun a => hN.eventually (vartheta_small_56f hd (hγ a).1 (hγd a) (ζ₁ ^ 2) (by positivity))
  have hsh : ∀ᶠ n : ℕ in atTop, ∀ a, ∫ ω in latN d ρ (M * (n : ℝ) ^ P.s⁻¹) r₀, (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ζ₁ * bSqP d (P.γ a) (M * (n : ℝ) ^ P.s⁻¹) :=
    eventually_all.2 fun a => shellN_small_56f hd (hγ a).1 (hγd a) hr₀0.le (by linarith : r₀ < ρ) hN ζ₁ hζ₁0
  filter_upwards [hb, hϑ, hsh, hN.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hbn hϑn hshn hK2 hn1 v ϱ' hϱ'
  set K := M * (n : ℝ) ^ P.s⁻¹
  have hJ0 := P.Jl_nonneg_56f σ0sq ϱ n v
  set g : E → ℝ := fun ω => P.locFrac_56f σ0sq n ϱ' ω * P.sv_56f v ω with hg
  have hgm : Measurable g := (P.measurable_locFrac_56f σ0sq n ϱ').mul (P.measurable_sv_56f v)
  have h1 := hc ρ K hρL hρ1 0 g _ _ hgm (continuous_powM (d := d) C₀ (fun b => |v b|) P.γ).measurable
    (continuous_powO (d := d) C₀ (fun b => |v b|) P.γ).measurable (henv n hn1 ϱ' hϱ' _ v)
  have h2 := hel q (fun b => |v b|) P.γ (fun a => abs_nonneg _) hC₀ hγ ζ₁ ρ K hζ₁0 hρ1 hK2
  change _ - ElatC d C r₀ ρ K 0 (powM C₀ (fun b => |v b|) P.γ) (powO C₀ (fun b => |v b|) P.γ) ≤ _ at h1
  have h3 : ∑ a, |v a| ^ 2 * (ζ₁⁻¹ * varthetaP d (P.γ a) K + ζ₁ * bSqP d (P.γ a) K +
      ∫ ω in latN d ρ K r₀, (1 + ‖ω‖) ^ (-(2 * P.γ a))) ≤ 3 * ζ₁ * (CM * P.Jl_56f σ0sq ϱ n v) := by
    calc _ ≤ ∑ a, 3 * ζ₁ * (v a ^ 2 * bSqP d (P.γ a) K) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [sq_abs]
          have e1 : ζ₁⁻¹ * varthetaP d (P.γ a) K ≤ ζ₁ * bSqP d (P.γ a) K := by
            calc ζ₁⁻¹ * varthetaP d (P.γ a) K ≤ ζ₁⁻¹ * (ζ₁ ^ 2 * bSqP d (P.γ a) K) := mul_le_mul_of_nonneg_left (hϑn a) (by positivity)
              _ = _ := by field_simp
          have e2 := hshn a
          have e3 : ζ₁⁻¹ * varthetaP d (P.γ a) K + ζ₁ * bSqP d (P.γ a) K +
              ∫ ω in latN d ρ K r₀, (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤ 3 * ζ₁ * bSqP d (P.γ a) K := by linarith
          calc _ ≤ v a ^ 2 * (3 * ζ₁ * bSqP d (P.γ a) K) := mul_le_mul_of_nonneg_left e3 (sq_nonneg _)
            _ = _ := by ring
      _ = 3 * ζ₁ * ∑ a, v a ^ 2 * bSqP d (P.γ a) K := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbn v) (by positivity)
  have h4 : ElatC d C r₀ ρ K 0 (powM C₀ (fun b => |v b|) P.γ) (powO C₀ (fun b => |v b|) P.γ) ≤ ζ * P.Jl_56f σ0sq ϱ n v := by
    refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
    have e : C' * q * (3 * ζ₁ * (CM * P.Jl_56f σ0sq ϱ n v)) = (C' * q * CM / (C' * q * CM + 1)) * ζ * P.Jl_56f σ0sq ϱ n v := by
      simp only [ζ₁]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hζ.le ?_) hJ0
    rw [div_le_one (by positivity)]; linarith
  have e1 : ∫ ω in (closedAnnulus ρ K : Set E), P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ' ω ^ 2 = ∫ ω in (closedAnnulus ρ K : Set E), (0 + g ω) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [g]; ring)
  have e2 : ∑ k ∈ annIdx d (2 * Real.pi / L) ρ K, P.locFrac_56f σ0sq n ϱ' (lat L k) ^ 2 * P.sv_56f v (lat L k) ^ 2 =
      ∑ k ∈ annIdx d (2 * Real.pi / L) ρ K, (0 + g (lcPt d (2 * Real.pi / L) k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by
      have : lcPt d (2 * Real.pi / L) k = lat L k := rfl
      simp only [g, this]; ring
  rw [e1, e2]
  linarith

/-- **The diagonal errors** (`lem:tv-sum`(b)): for `ζ > 0` there are `ε' > 0` and `ρ₀` such that for `ρ ≥ ρ₀`, eventually, for all `v` and
all `σ_k` with `|σ_k - s_v(k)| ≤ e_k(s_v) + ε'∑_a|v_a|w_{γ_a}(k)`: `ϖ∑_k(σ_k-s_v(k))² ≤ ζJ_n(v)`. -/
theorem diag_sum_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f)
    {ϱ : ℝ} (hϱ : 0 < ϱ) {Cf Mf : ℝ} (hf : DensityRatio P.f0_56f Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {L : ℝ} (hL : 0 < L) {M : ℝ} (hM : 1 ≤ M) :
    ∀ ζ > (0 : ℝ), ∃ ε' > (0 : ℝ), ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∀ᶠ n : ℕ in atTop, ∀ (v : Fin q → ℝ) (σ : (Fin d → ℤ) → ℝ),
      (∀ k ∈ annIdx d (2 * Real.pi / L) ρ (M * (n : ℝ) ^ P.s⁻¹), |σ k - P.sv_56f v (lat L k)| ≤
        ekC P.f0_56f χ (P.sv_56f v) (lat L k) + ε' * ∑ a, |v a| * GaussianLean.R1.wP (P.γ a) (lat L k)) →
      (2 * Real.pi / L) ^ d * ∑ k ∈ annIdx d (2 * Real.pi / L) ρ (M * (n : ℝ) ^ P.s⁻¹), (σ k - P.sv_56f v (lat L k)) ^ 2 ≤
        ζ * P.Jl_56f σ0sq ϱ n v := by
  intro ζ hζ
  obtain ⟨C₀, Cs, hC₀, hC₀1, henv, -⟩ := P.envSys_frac_56f σ0sq hσ hγd hnd hlg
  set aτ := Mf + (d : ℝ) / 2 with haτ
  obtain ⟨C, hC, hc⟩ := lem_tv_sum_b_power (d := d) hf hχ hne (aτ := aτ) le_rfl Cs C₀
  obtain ⟨CM, hCM, hb⟩ := P.sumb_le_56f σ0sq hσ hd hγd hnd hϱ (M := M) (by linarith)
  have hγ : ∀ a, 0 ≤ P.γ a ∧ P.γ a ≤ (d : ℝ) / 2 := fun a => ⟨P.γ_nonneg a, by linarith [hγd a]⟩
  set ζ₁ := ζ / (3 * (C * q * CM + 1)) with hζ₁
  have hζ₁0 : 0 < ζ₁ := by positivity
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tauR (angFT (cplx χ)) aτ R ^ 2 ≤ ζ₁ := by
    have := (tauR_taper_tendsto hχ aτ).pow 2
    rw [zero_pow two_ne_zero] at this
    obtain ⟨R, h1, h2⟩ := ((eventually_gt_atTop (0 : ℝ)).and (this.eventually (ge_mem_nhds hζ₁0))).exists
    exact ⟨R, h1, h2⟩
  refine ⟨Real.sqrt ζ₁, Real.sqrt_pos.2 hζ₁0, max (2 * R) (max (2 * (√d * (2 * Real.pi / L))) 1), fun ρ hρ => ?_⟩
  have hρ1 : 2 * R ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2 : 2 * (√d * (2 * Real.pi / L)) ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have hρ3 : 1 ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  have hN : Tendsto (fun n : ℕ => M * (n : ℝ) ^ P.s⁻¹) atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.2 (P.s_pos_56f hd))).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  have hϑ : ∀ᶠ n : ℕ in atTop, ∀ a, varthetaP d (P.γ a) (M * (n : ℝ) ^ P.s⁻¹) ≤ ζ₁ / R ^ 2 * bSqP d (P.γ a) (M * (n : ℝ) ^ P.s⁻¹) :=
    eventually_all.2 fun a => hN.eventually (vartheta_small_56f hd (hγ a).1 (hγd a) (ζ₁ / R ^ 2) (by positivity))
  filter_upwards [hb, hϑ, hN.eventually_ge_atTop 2] with n hbn hϑn hK2 v σ hσk
  set K := M * (n : ℝ) ^ P.s⁻¹
  have hJ0 := P.Jl_nonneg_56f σ0sq ϱ n v
  have hlc : ∀ k, lcPt d (2 * Real.pi / L) k = lat L k := fun k => rfl
  have h1 := hc L ρ K R hL hR0.le hρ1 hρ2 hρ3 hK2 q (fun b => |v b|) P.γ hγ 0 (P.sv_56f v) (henv _ v) σ
    (fun ω => Real.sqrt ζ₁ * ∑ a, |v a| * GaussianLean.R1.wP (P.γ a) ω) (Real.sqrt ζ₁)
    (fun k hk => by simp only [zero_add, hlc]; exact hσk k hk)
    (fun k _ => by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      unfold powM
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)) hC₀1)
  simp only [zero_add, hlc] at h1
  refine h1.trans ?_
  have hbn0 : ∀ a, 0 ≤ bSqP d (P.γ a) K := fun a => by unfold bSqP; exact integral_nonneg fun ω => sq_nonneg _
  have h3 : ∑ a, |v a| ^ 2 * (R ^ 2 * varthetaP d (P.γ a) K + (tauR (angFT (cplx χ)) aτ R ^ 2 + Real.sqrt ζ₁ ^ 2) * bSqP d (P.γ a) K) ≤
      3 * ζ₁ * (CM * P.Jl_56f σ0sq ϱ n v) := by
    calc _ ≤ ∑ a, 3 * ζ₁ * (v a ^ 2 * bSqP d (P.γ a) K) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [sq_abs, Real.sq_sqrt hζ₁0.le]
          have e1 : R ^ 2 * varthetaP d (P.γ a) K ≤ ζ₁ * bSqP d (P.γ a) K := by
            calc R ^ 2 * varthetaP d (P.γ a) K ≤ R ^ 2 * (ζ₁ / R ^ 2 * bSqP d (P.γ a) K) := mul_le_mul_of_nonneg_left (hϑn a) (by positivity)
              _ = _ := by field_simp
          have e2 := mul_le_mul_of_nonneg_right hR (hbn0 a)
          calc _ ≤ v a ^ 2 * (3 * ζ₁ * bSqP d (P.γ a) K) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            _ = _ := by ring
      _ = 3 * ζ₁ * ∑ a, v a ^ 2 * bSqP d (P.γ a) K := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbn v) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have e : C * q * (3 * ζ₁ * (CM * P.Jl_56f σ0sq ϱ n v)) = (C * q * CM / (C * q * CM + 1)) * ζ * P.Jl_56f σ0sq ϱ n v := by
    simp only [ζ₁]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hζ.le ?_) hJ0
  rw [div_le_one (by positivity)]; linarith

end MLEJets.Bridge.P1ScoreLocal'
