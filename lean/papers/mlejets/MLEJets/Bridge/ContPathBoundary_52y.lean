import Mathlib
import MLEJets.Bridge.ContPathStep2Cont_52y

/-!
# Companion `thm:clt` (continuous path): Lemma `lem:G` in the boundary case `γ_j = d/2`

Companion paper, Lemma `lem:G`, the case `γ_J = d/2` (Matérn `d = 4`, `cor:quad`(a) with the boundary coefficient
`θ₁`): `D_{N,JJ} ≍ log N` and the normalized cross terms `H̃_{N,iJ}` vanish. Port of the grid proofs
(`GridTaper/CompanionBoundaryJ.lean`) to the continuous-path regressors; the grid-specific input `a_sq_lower` is
replaced by its continuous-path version `a_sq_lower_cont_52y` (from (C1), `eta_regressor_52s`); the dyadic-shell
lower bound `dyadic_lower` and the lattice sums `sum_rpow_neg_d_le`, `sum_rpow_ball_le` are generic.

* `a_sq_lower_cont_52y`: `a_j(k)² ≥ |k|^{-2γ_j}(ẽ_j(k̂)²/2 - δ²)` for `|k| ≥ ρ(δ)`;
* **`diag_rate_boundary_52y`**: `D_{N,jj} ≥ c log(N+1)` for `γ_j = d/2`;
* **`normGram_cross_tendsto_52y`**: `H̃_{N,ij} → 0` for `γ_i < d/2 = γ_j`;
* `GcContBd_52y`: the limit matrix (the paper's `G` with the boundary row and column replaced by `e_J`);
  **`normGram_tendsto_52y`** (`H̃_N → G`, all cases `γ_j ≤ d/2`), **`diagRate_52y`** (lower rates, all cases).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix Real Metric
open scoped Topology

namespace MLEJets.ContPathBridgeR52y

open GaussianLean GaussianLean.ContPathR52s

variable {d J : ℕ}

/-- **The limit Gram matrix, all cases**: `G_{ij}` of Lemma `lem:G` when `γ_i, γ_j < d/2`; the boundary rows and
columns (`γ_j = d/2`) are those of the identity. For `γ_j < d/2` for all `j` this is `GcCont_52s e γ`. -/
noncomputable def GcContBd_52y (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun i j =>
  if γ i = d / 2 ∨ γ j = d / 2 then (if i = j then 1 else 0) else GcCont_52s e γ i j

lemma GcContBd_eq_of_interior_52y {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
    (hint : ∀ j, γ j < d / 2) : GcContBd_52y e γ = GcCont_52s e γ := by
  ext i j
  have hi := (hint i).ne
  have hj := (hint j).ne
  simp [GcContBd_52y, hi, hj]

section Value

variable {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `a_j(k)² ≥ |k|^{-2γ_j}(ẽ_j(k̂)²/2 - δ²)` for `|k| ≥ ρ` ((C1) expansion). -/
theorem a_sq_lower_cont_52y (HV : ContBasisValue_52s b e β γ γR) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {L : ℝ} (hL : 0 < L) (j : Fin (J + 1)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ρ > 0, ∀ k : Fin d → ℤ, ρ ≤ ‖freqPt L k‖ →
      ‖freqPt L k‖ ^ (-(2 * γ j)) * ((e j (‖freqPt L k‖⁻¹ • freqPt L k) / e 0 (‖freqPt L k‖⁻¹ • freqPt L k)) ^ 2 / 2
        - δ ^ 2) ≤ contReg_52s b χ (2 * π / L) k j ^ 2 := by
  have ha : 0 < 2 * π / L := by positivity
  obtain ⟨η, hηt, hη⟩ := eta_regressor_52s HV hχ hcs hχ0 ha j
  have hev : ∀ᶠ m in cofinite, |η m| ≤ δ := by
    have := hηt.abs; rw [abs_zero] at this; exact this.eventually (ge_mem_nhds hδ)
  obtain ⟨B, hB⟩ := ((Filter.eventually_cofinite.1 hev).image fun k => ‖freqPt L k‖).bddAbove
  refine ⟨max B 0 + 1, by positivity, fun k hk => ?_⟩
  set x := freqPt L k
  have hkp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hk
  have hηk : |η k| ≤ δ := by
    by_contra hc
    have := hB ⟨k, hc, rfl⟩
    linarith [le_max_left B 0]
  set y := e j (‖x‖⁻¹ • x) / e 0 (‖x‖⁻¹ • x)
  set p := ‖x‖ ^ (-γ j)
  have hp : 0 < p := rpow_pos_of_pos hkp _
  have hy : |contReg_52s b χ (2 * π / L) k j - p * y| ≤ p * δ := by
    have h1 := hη k (norm_pos_iff.1 hkp)
    have e1 : profC_52s e γ j x = p * y := by simp only [profC_52s, p, y]; ring
    rw [e1] at h1
    calc _ ≤ |η k| * p := h1
      _ ≤ δ * p := mul_le_mul_of_nonneg_right hηk hp.le
      _ = p * δ := by ring
  have hy2 : (contReg_52s b χ (2 * π / L) k j - p * y) ^ 2 ≤ (p * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hpp : ‖x‖ ^ (-(2 * γ j)) = p * p := by
    rw [show -(2 * γ j) = -γ j + -γ j by ring, rpow_add hkp]
  rw [hpp]
  nlinarith [sq_nonneg (p * y + 2 * (contReg_52s b χ (2 * π / L) k j - p * y))]

/-- **The logarithmic rate**: `D_{N,jj} ≥ c log(N+1)` when `γ_j = d/2` (dyadic shells). -/
theorem diag_rate_boundary_52y (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j = d / 2) (hne : ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * Real.log ((N : ℝ) + 1) ≤
      gramDiag (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) j := by
  classical
  obtain ⟨y₀, hy₀, hey⟩ := hne
  set w : Freq d → ℝ := fun y => (e j y / e 0 y) ^ 2
  have hwc : ContinuousOn w (sphere 0 1) :=
    ((HV.e_cont j).div (HV.e_cont 0) fun y hy => (HV.e0_pos y hy).ne').pow 2
  have hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y := fun y _ => sq_nonneg _
  have hwe : ∀ y, w (-y) = w y := fun y => by simp only [w, he_even]
  have hwy : 0 < w y₀ := by
    have : e j y₀ / e 0 y₀ ≠ 0 := div_ne_zero hey (HV.e0_pos y₀ hy₀).ne'
    simp only [w]; positivity
  obtain ⟨c₁, hc₁, r₀, hr₀, hdy⟩ := Microergodic.dyadic_lower hd hL hK hwc hw0 hwe hy₀ hwy
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_rpow_neg_d_le hd (a := 2 * π / L) (by positivity) hK
  set lam := Real.log 2
  have hlam : 0 < lam := Real.log_pos (by norm_num)
  set δ := Real.sqrt (c₁ / (4 * lam * (C₂ + 1)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = c₁ / (4 * lam * (C₂ + 1)) := Real.sq_sqrt (by positivity)
  have hδC : δ ^ 2 * C₂ ≤ c₁ / (4 * lam) := by
    rw [hδ2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc₁ hlam]
  obtain ⟨ρ, hρ, hlow⟩ := a_sq_lower_cont_52y HV hχ hcs hχ0 hL j hδ
  set a := max ρ r₀
  have ha0 : 0 < a := lt_of_lt_of_le hρ (le_max_left _ _)
  set X := c₁ / (2 * lam)
  have hX : 0 < X := by positivity
  have hXδ : δ ^ 2 * C₂ ≤ X / 2 := by
    calc δ ^ 2 * C₂ ≤ c₁ / (4 * lam) := hδC
      _ = X / 2 := by simp only [X]; field_simp; ring
  set Q := X * (-Real.log a) - c₁ / 2 - δ ^ 2 * C₂
  refine ⟨X / 4, by positivity, ?_⟩
  have hb : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hℓ : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop := Real.tendsto_log_atTop.comp hb
  filter_upwards [hb.eventually_ge_atTop (max (max K₀ 1) a), hℓ.eventually_ge_atTop (max 0 (-(4 * Q / X)))]
    with N hbN hℓN
  set b' := (N : ℝ) + 1
  set ℓ := Real.log b'
  have hbK : K₀ ≤ b' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbN
  have hb1 : 1 ≤ b' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbN
  have hba : a ≤ b' := le_trans (le_max_right _ _) hbN
  have hℓ0 : 0 ≤ ℓ := le_trans (le_max_left _ _) hℓN
  have hℓQ : -(4 * Q / X) ≤ ℓ := le_trans (le_max_right _ _) hℓN
  set S := (freqSet d L K₀ b').filter (fun k => a ≤ ‖freqPt L k‖)
  have hmemS : ∀ k ∈ S, k ∈ freqSet d L K₀ b' ∧ ρ ≤ ‖freqPt L k‖ ∧ K₀ ≤ ‖freqPt L k‖ ∧ ‖freqPt L k‖ ≤ b' := by
    intro k hk
    simp only [S, Finset.mem_filter] at hk
    obtain ⟨hkK, hak⟩ := hk
    have hkm := (mem_freqSet hL).1 hkK
    exact ⟨hkK, le_trans (le_max_left _ _) hak, hkm.2.1, hkm.2.2⟩
  -- the main term
  have hexp : -(2 * γ j) = -(d : ℝ) := by rw [hj]; ring
  have h1 : (1 / 2) * ∑ k ∈ S, ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k) -
      δ ^ 2 * ∑ k ∈ S, ‖freqPt L k‖ ^ (-(d : ℝ)) ≤ ∑ k ∈ S, contReg_52s b χ (2 * π / L) k j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨-, hρk, -, -⟩ := hmemS k hk
    have := hlow k hρk
    rw [hexp] at this
    calc _ = ‖freqPt L k‖ ^ (-(d : ℝ)) * ((e j (‖freqPt L k‖⁻¹ • freqPt L k) /
          e 0 (‖freqPt L k‖⁻¹ • freqPt L k)) ^ 2 / 2 - δ ^ 2) := by simp only [w]; ring
      _ ≤ _ := this
  have h2 : ∑ k ∈ S, contReg_52s b χ (2 * π / L) k j ^ 2 ≤
      gramDiag (freqSet d L K₀ b') (contReg_52s b χ (2 * π / L)) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (hmemS k hk).1) fun _ _ _ => sq_nonneg _
  have h3 : ∑ k ∈ S, ‖freqPt L k‖ ^ (-(d : ℝ)) ≤ C₂ * (1 + ℓ) :=
    hC₂ b' hbK hb1 S fun k hk => ⟨(hmemS k hk).2.2.1, (hmemS k hk).2.2.2⟩
  -- the dyadic count
  set Mn := ⌊Real.logb 2 (b' / a)⌋₊
  have hba1 : 1 ≤ b' / a := (one_le_div ha0).2 hba
  have hlog0 : 0 ≤ Real.logb 2 (b' / a) := Real.logb_nonneg (by norm_num) hba1
  have hMle : a * 2 ^ Mn ≤ b' := by
    have : (2 : ℝ) ^ Mn ≤ b' / a := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ (Mn : ℝ) ≤ 2 ^ Real.logb 2 (b' / a) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlog0)
        _ = b' / a := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [le_div_iff₀ ha0] at this; linarith
  have h4 := hdy a b' (le_max_right _ _) Mn hMle
  have hMge : Real.logb 2 (b' / a) - 1 ≤ Mn := by linarith [Nat.lt_floor_add_one (Real.logb 2 (b' / a))]
  have hlogb : Real.logb 2 (b' / a) = (ℓ - Real.log a) / lam := by
    rw [Real.logb, Real.log_div (by positivity) ha0.ne']
  rw [hlogb] at hMge
  -- assemble
  have h5 : c₁ / 2 * ((ℓ - Real.log a) / lam - 1) ≤ c₁ / 2 * Mn :=
    mul_le_mul_of_nonneg_left hMge (by positivity)
  have h6 : c₁ / 2 * ((ℓ - Real.log a) / lam - 1) = X * (-Real.log a) - c₁ / 2 + X * ℓ := by
    simp only [X]; field_simp; ring
  have h8 : δ ^ 2 * C₂ * ℓ ≤ X / 2 * ℓ := mul_le_mul_of_nonneg_right hXδ hℓ0
  have h9 : δ ^ 2 * ∑ k ∈ S, ‖freqPt L k‖ ^ (-(d : ℝ)) ≤ δ ^ 2 * (C₂ * (1 + ℓ)) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h10 : -(4 * Q / X) * X ≤ ℓ * X := mul_le_mul_of_nonneg_right hℓQ hX.le
  have h11 : -(4 * Q / X) * X = -(4 * Q) := by field_simp
  have hQ : Q = X * (-Real.log a) - c₁ / 2 - δ ^ 2 * C₂ := rfl
  nlinarith

/-- `D_{N,jj} → ∞` when `γ_j = d/2`. -/
theorem diag_tendsto_boundary_52y (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j = d / 2) (hne : ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    Tendsto (fun N : ℕ => gramDiag (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) j)
      atTop atTop := by
  obtain ⟨c, hc, h⟩ := diag_rate_boundary_52y HV he_even hχ hcs hχ0 hd hL hK j hj hne
  have hℓ : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono' atTop h (hℓ.const_mul_atTop hc)

/-- **Lower rates of `D_{N,jj}`, all cases** `γ_j ≤ d/2`: `c·envRate(d, γ_j, N+1) ≤ D_{N,jj}`. -/
theorem diagRate_52y (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (hγle : ∀ j, γ j ≤ d / 2) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    DiagRateC_52y L K₀ (fun N : ℕ => (N : ℝ) + 1) (contReg_52s b χ (2 * π / L)) γ := by
  intro j
  rcases (hγle j).lt_or_eq with hj | hj
  · exact diag_rate_of_lt_52y HV he_even hχ hcs hχ0 hd hL hK j hj (hne j)
  · obtain ⟨c, hc, h⟩ := diag_rate_boundary_52y HV he_even hχ hcs hχ0 hd hL hK j hj (hne j)
    have h2 : ¬ 2 * γ j < d := by rw [hj]; linarith
    refine ⟨c, hc, h.mono fun N hN => ?_⟩
    simp only [envRate, h2, ite_false]
    exact hN

/-- **The normalized cross terms vanish**: `H̃_{N,ij} → 0` for `γ_i < d/2 = γ_j`. -/
theorem normGram_cross_tendsto_52y {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (i j : Fin (J + 1)) (hi : γ i < d / 2) (hj : γ j = d / 2)
    (hnei : ∃ y ∈ sphere (0 : Freq d) 1, e i y ≠ 0) (hnej : ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    Tendsto (fun N : ℕ => normGram (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) i j)
      atTop (𝓝 0) := by
  have ha : 0 < 2 * π / L := by positivity
  obtain ⟨C, hC⟩ := contReg_C1_52y HD hχ hcs hχ0 (2 * π / L)
  have hs : γ i + γ j < d := by rw [hj]; linarith
  obtain ⟨C₃, hC₃0, hC₃⟩ := sum_rpow_ball_le (d := d) ha (add_nonneg (HV.gamma_nonneg i) (HV.gamma_nonneg j)) hs
  obtain ⟨ci, hci, hri⟩ := diag_rate_of_lt_52y HV he_even hχ hcs hχ0 hd hL hK i hi hnei
  have hJ := diag_tendsto_boundary_52y HV he_even hχ hcs hχ0 hd hL hK j hj hnej
  set K := C ^ 2 * C₃ / Real.sqrt ci
  have hsq : Tendsto (fun N : ℕ => K / Real.sqrt (gramDiag (freqSet d L K₀ ((N : ℝ) + 1))
      (contReg_52s b χ (2 * π / L)) j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hJ)
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [hri, hJ.eventually_gt_atTop 0] with N hN hNj
  set KN := freqSet d L K₀ ((N : ℝ) + 1)
  set a := contReg_52s b χ (2 * π / L)
  have hR : 0 < (N : ℝ) + 1 := by positivity
  set E := ((N : ℝ) + 1) ^ ((d : ℝ) / 2 - γ i)
  have hE : 0 < E := rpow_pos_of_pos hR _
  have h2i : 2 * γ i < d := by linarith
  simp only [envRate, h2i, ite_true] at hN
  -- the numerator
  have hnum : |gramOn KN a i j| ≤ C ^ 2 * C₃ * E := by
    rw [gramOn_apply']
    have h1 : |∑ k ∈ KN, a k i * a k j| ≤ ∑ k ∈ KN, C ^ 2 * ‖freqPt L k‖ ^ (-(γ i + γ j)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkm := (mem_freqSet hL).1 hk
      have hkp : 0 < ‖freqPt L k‖ := lt_of_lt_of_le hK hkm.2.1
      have h1 := hC k i hkp
      have h2 := hC k j hkp
      rw [abs_mul, neg_add, rpow_add hkp]
      calc |a k i| * |a k j| ≤ (C * ‖freqPt L k‖ ^ (-γ i)) * (C * ‖freqPt L k‖ ^ (-γ j)) :=
            mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
    have h2 : ∑ k ∈ KN, ‖freqPt L k‖ ^ (-(γ i + γ j)) ≤ C₃ * ((N : ℝ) + 1) ^ ((d : ℝ) - (γ i + γ j)) := by
      refine hC₃ _ hR.le _ fun k hk => ?_
      have hkm := (mem_freqSet hL).1 hk
      refine ⟨fun h0 => ?_, hkm.2.2⟩
      have h00 : ‖freqPt L k‖ = 0 := by
        rw [h0, norm_eq_zero]; ext i; simp [latticePt]
      linarith [hkm.2.1]
    have h3 : ((N : ℝ) + 1) ^ ((d : ℝ) - (γ i + γ j)) = E := by
      rw [hj, show (d : ℝ) - (γ i + d / 2) = d / 2 - γ i by ring]
    rw [← Finset.mul_sum] at h1
    calc _ ≤ C ^ 2 * ∑ k ∈ KN, ‖freqPt L k‖ ^ (-(γ i + γ j)) := h1
      _ ≤ C ^ 2 * (C₃ * ((N : ℝ) + 1) ^ ((d : ℝ) - (γ i + γ j))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by rw [h3]; ring
  -- the denominator
  have hden : Real.sqrt ci * E ≤ Real.sqrt (gramDiag KN a i) := by
    have e1 : ((N : ℝ) + 1) ^ ((d : ℝ) - 2 * γ i) = E ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul hR.le]; congr 1; push_cast; ring
    rw [← Real.sqrt_sq hE.le, ← Real.sqrt_mul hci.le, ← e1]
    exact Real.sqrt_le_sqrt hN
  have hsci : 0 < Real.sqrt ci := Real.sqrt_pos.2 hci
  have hsj : 0 < Real.sqrt (gramDiag KN a j) := Real.sqrt_pos.2 hNj
  have hpos : 0 < Real.sqrt (gramDiag KN a i) * Real.sqrt (gramDiag KN a j) :=
    mul_pos (lt_of_lt_of_le (mul_pos hsci hE) hden) hsj
  rw [normGram_apply', Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hsj]
  have hK' : K * (Real.sqrt ci * E) = C ^ 2 * C₃ * E := by
    simp only [K]; field_simp
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans hnum
    have h' : 0 ≤ C ^ 2 * C₃ := by positivity
    simp only [K]; positivity
  calc |gramOn KN a i j| * Real.sqrt (gramDiag KN a j)
      ≤ K * (Real.sqrt ci * E) * Real.sqrt (gramDiag KN a j) := by
        rw [hK']; exact mul_le_mul_of_nonneg_right hnum hsj.le
    _ ≤ K * Real.sqrt (gramDiag KN a i) * Real.sqrt (gramDiag KN a j) := by
        gcongr
    _ = _ := by ring

/-- **Lemma `lem:G`, all cases `γ_j ≤ d/2`**: `H̃_N → G` with `G = GcContBd_52y e γ`. -/
theorem normGram_tendsto_52y {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (hγle : ∀ j, γ j ≤ d / 2) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    Tendsto (fun N : ℕ => normGram (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L))) atTop
      (𝓝 (GcContBd_52y e γ)) := by
  have hsymm : ∀ N : ℕ, ∀ i j, normGram (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) j i =
      normGram (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) i j := fun N i j => by
    have := congrFun (congrFun (normGram_transpose (freqSet d L K₀ ((N : ℝ) + 1))
      (contReg_52s b χ (2 * π / L))) i) j
    rwa [Matrix.transpose_apply] at this
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rcases (hγle i).lt_or_eq with hi | hi <;> rcases (hγle j).lt_or_eq with hj | hj
  · have hG : GcContBd_52y e γ i j = GcCont_52s e γ i j := by simp [GcContBd_52y, hi.ne, hj.ne]
    rw [hG]
    exact normGram_entry_tendsto_52s HV he_even hχ hcs hχ0 hd hL hK hne i j hi hj
  · have hij : i ≠ j := fun h => by rw [h] at hi; linarith
    have hG : GcContBd_52y e γ i j = 0 := by simp [GcContBd_52y, hj, hij]
    rw [hG]
    exact normGram_cross_tendsto_52y HD HV he_even hχ hcs hχ0 hd hL hK i j hi hj (hne i) (hne j)
  · have hij : i ≠ j := fun h => by rw [h] at hi; linarith
    have hG : GcContBd_52y e γ i j = 0 := by simp [GcContBd_52y, hi, hij]
    rw [hG]
    exact (normGram_cross_tendsto_52y HD HV he_even hχ hcs hχ0 hd hL hK j i hj hi (hne j) (hne i)).congr
      fun N => hsymm N i j
  · have hij : i = j := HV.gamma_mono.injective (hi.trans hj.symm)
    subst hij
    have hG : GcContBd_52y e γ i i = 1 := by simp [GcContBd_52y, hi]
    rw [hG]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(diag_tendsto_boundary_52y HV he_even hχ hcs hχ0 hd hL hK i hi (hne i)).eventually_gt_atTop 0]
      with N hN
    rw [normGram_apply', gramOn_apply_diag, Real.mul_self_sqrt hN.le, div_self hN.ne']

end Value

end MLEJets.ContPathBridgeR52y
