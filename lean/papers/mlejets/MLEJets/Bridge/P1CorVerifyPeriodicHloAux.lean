import MLEJets.Bridge.P1CorVerifyPeriodicCellsY

/-!
# `cor:verify`(b), periodic designs, part 70: auxiliary facts for the limit `h → 0` of the lower bound

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-486): the parameter limits. Elementary
inputs for `hlo_diag_fam`:

* `decay_of_compact`: a continuous compactly supported function has polynomial decay of every order (the taper
  hypothesis `Decay (cplx χ) N`);
* `card_blocks_mul_pow_le`: `|K|h^d ≤ C_K` for block sets in the Voronoi cell (`0 < h ≤ 1`);
* `tendsto_floor_ratio_ev`: `tendsto_floor_ratio` with an eventual bound on `|K_n|h_n^d`;
* `Ylow_ge`: `Ylow(…) ≥ (αX − β)/ν` from `W ≤ w₀X` (Assumption C);
* `tendsto_atTop_of_rpow_neg_half`: `x_n > 0`, `x_n^{-1/2} → 0` ⇒ `x_n → ∞`;
* `qbil_diag_scale`, `sqrt_le_one_add`, `one_sub_pow_six_ge`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory Filter Topology

/-- A continuous function with compact support decays polynomially of every order. -/
theorem decay_of_compact {V : Type*} [NormedAddCommGroup V] {g : V → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (N : ℝ) : GaussianLean.Poisson.Decay g N := by
  set F : V → ℝ := fun x => ‖g x‖ * (1 + ‖x‖) ^ N
  have hFc : Continuous F := by
    refine hg.norm.mul (Continuous.rpow_const (by fun_prop) fun x => Or.inl ?_)
    have := norm_nonneg x; linarith
  have hFs : HasCompactSupport F := by
    have : HasCompactSupport fun x => ‖g x‖ := hgc.norm
    exact this.mul_right
  obtain ⟨C, hC⟩ := hFc.bounded_above_of_compact_support hFs
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hp : 0 < 1 + ‖x‖ := by have := norm_nonneg x; linarith
  have h1 : F x ≤ max C 0 := by
    have := hC x
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have e : ‖g x‖ = F x * (1 + ‖x‖) ^ (-N) := by
    simp only [F]
    rw [mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)

/-- `√x ≤ 1 + x` for `x ≥ 0`. -/
lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1 + x := by
  have h := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x]

/-- `(1 − x)^6 ≥ 1 − 6x` for `0 ≤ x ≤ 1`. -/
lemma one_sub_pow_six_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 - 6 * x ≤ (1 - x) ^ 6 := by
  have := one_add_mul_le_pow (a := -x) (by linarith) 6
  simp only [Nat.cast_ofNat] at this
  linarith

/-- `x_n > 0` eventually and `x_n^{-1/2} → 0` ⇒ `x_n → ∞`. -/
lemma tendsto_atTop_of_rpow_neg_half {x : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < x n)
    (h : Tendsto (fun n => x n ^ (-(1 : ℝ) / 2)) atTop (𝓝 0)) : Tendsto x atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb : 0 < M' ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hM' _
  filter_upwards [hpos, h.eventually (gt_mem_nhds hb)] with n hn hlt
  by_contra hcon
  push Not at hcon
  have hle : x n ≤ M' := hcon.le.trans (le_max_left _ _)
  have := Real.rpow_le_rpow_of_nonpos hn hle (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  linarith

/-- `Q_M(w ⊙ e_c) = w_c² M_cc`. -/
lemma qbil_diag_scale {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (w : Fin q → ℝ) (c : Fin q) :
    qbil M (fun a => w a * (Pi.single c (1 : ℝ) : Fin q → ℝ) a) (fun a => w a * (Pi.single c (1 : ℝ) : Fin q → ℝ) a) =
      w c ^ 2 * M c c := by
  have e : (fun a => w a * (Pi.single c (1 : ℝ) : Fin q → ℝ) a) = w c • (Pi.single c (1 : ℝ) : Fin q → ℝ) := by
    funext a
    by_cases hEq : a = c
    · subst hEq; simp
    · simp [hEq]
  rw [e]
  unfold qbil
  have := qbil_single M c c
  unfold qbil at this
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ a, ∑ b, w c * (Pi.single c (1 : ℝ) : Fin q → ℝ) a * (w c * (Pi.single c (1 : ℝ) : Fin q → ℝ) b) * M a b
      = w c ^ 2 * ∑ a, ∑ b, (Pi.single c (1 : ℝ) : Fin q → ℝ) a * (Pi.single c (1 : ℝ) : Fin q → ℝ) b * M a b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = _ := by rw [this]

/-- **The lower bound of the block sum in terms of `X` alone**: with `W ≤ w₀X`,
`(αX − Bl/((1+η')²(1+δ)))/ν ≤ Ylow(X, W, …)`, `α = ((1 − C_sh(1−c')w₀)/(1+η')² − (1+δ⁻¹)pε'²q(2^γ)²w₀)/(1+δ)`. -/
lemma Ylow_ge {X W Bl ν η' δ ε' Csh c' pc qc γ w0 : ℝ} (hν : 0 < ν) (hη' : 0 ≤ η') (hδ : 0 < δ) (hc' : c' ≤ 1)
    (hCsh : 0 ≤ Csh) (hpc : 0 ≤ pc) (hqc : 0 ≤ qc) (hW : W ≤ w0 * X) :
    ((((1 - Csh * (1 - c') * w0) / (1 + η') ^ 2 - (1 + δ⁻¹) * pc * (ε' ^ 2 * (qc * ((2 ^ γ) ^ 2 * w0)))) /
        (1 + δ)) * X - Bl / ((1 + η') ^ 2 * (1 + δ))) / ν ≤
      Ylow X W Bl ν η' δ ε' Csh c' pc qc γ := by
  unfold Ylow
  have h1 : 0 < 1 + η' := by linarith
  have h2 : 0 < 1 + δ := by linarith
  have hδi : 0 ≤ 1 + δ⁻¹ := by have := inv_pos.2 hδ; linarith
  have key : (((((1 - Csh * (1 - c') * w0) / (1 + η') ^ 2 - (1 + δ⁻¹) * pc * (ε' ^ 2 * (qc * ((2 ^ γ) ^ 2 * w0)))) /
        (1 + δ)) * X - Bl / ((1 + η') ^ 2 * (1 + δ))) / ν) =
      ((X - Csh * (1 - c') * W - Bl) / (ν * (1 + η') ^ 2) -
        (1 + δ⁻¹) * pc * (ε' ^ 2 * (qc * ((2 ^ γ) ^ 2 * W) / ν))) / (1 + δ) -
      ((Csh * (1 - c') * (w0 * X - W)) / (ν * (1 + η') ^ 2) +
        (1 + δ⁻¹) * pc * (ε' ^ 2 * (qc * ((2 ^ γ) ^ 2 * (w0 * X - W)) / ν))) / (1 + δ) := by
    field_simp
    ring
  rw [key]
  have hd : 0 ≤ w0 * X - W := by linarith
  have h3 : 0 ≤ ((Csh * (1 - c') * (w0 * X - W)) / (ν * (1 + η') ^ 2) +
        (1 + δ⁻¹) * pc * (ε' ^ 2 * (qc * ((2 ^ γ) ^ 2 * (w0 * X - W)) / ν))) / (1 + δ) := by
    have : 0 ≤ 1 - c' := by linarith
    positivity
  linarith

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Filter Topology Matrix GaussianLean.Taper
open scoped Real

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Number of blocks**: `|K|h^d ≤ C_K` for `K` a set of lattice frequencies `k_m = (2π/L)m` in the Voronoi cell,
`0 < h ≤ 1` (the hypothesis of `tendsto_floor_ratio`). -/
theorem card_blocks_mul_pow_le {L : ℝ} (hL : 0 < L) : ∃ CK : ℝ, ∀ h, 0 < h → h ≤ 1 →
    ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ P.cell h) → (K.card : ℝ) * h ^ d ≤ CK := by
  obtain ⟨R, hR, hcell⟩ := P.exists_cell_radius
  refine ⟨(R * L / π + 3) ^ d, fun h hh hh1 K hK => ?_⟩
  set M : ℤ := ⌈R / h / (2 * π / L)⌉
  have ha : 0 < 2 * π / L := by positivity
  have hx0 : 0 ≤ R / h / (2 * π / L) := by positivity
  have hM0 : 0 ≤ M := Int.ceil_nonneg hx0
  have hsub : K ⊆ Finset.Icc (-fun _ => M) (fun _ => M) := by
    intro m hm
    have hm' := hcell h hh _ (hK m hm)
    have hb : ∀ i, |(m i : ℝ)| ≤ R / h / (2 * π / L) := by
      intro i
      have h1 : |(WithLp.ofLp (lat L m)) i| ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
        rw [WithLp.toLp_ofLp]
        exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (lat L m) i)
      have h2 : (WithLp.ofLp (lat L m)) i = 2 * π / L * m i := rfl
      rw [h2, abs_mul, abs_of_pos ha] at h1
      rw [le_div_iff₀ ha, mul_comm]
      exact h1.trans hm'
    rw [Finset.mem_Icc]
    have h3 : (R / h / (2 * π / L)) ≤ (M : ℝ) := Int.le_ceil _
    constructor
    · intro i
      have := (abs_le.1 (hb i)).1
      show -M ≤ m i
      exact_mod_cast (show (-(M : ℝ)) ≤ m i by linarith)
    · intro i
      have := (abs_le.1 (hb i)).2
      show m i ≤ M
      exact_mod_cast (show (m i : ℝ) ≤ M by linarith)
  have hcard : (K.card : ℝ) ≤ ((2 * M + 1 : ℤ) : ℝ) ^ d := by
    have h1 := Finset.card_le_card hsub
    rw [Pi.card_Icc] at h1
    simp only [Pi.neg_apply, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have e : (M + 1 - -M).toNat = (2 * M + 1).toNat := by congr 1; ring
    rw [e] at h1
    have h2 : ((2 * M + 1).toNat : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ 2 * M + 1 := by linarith
      exact_mod_cast Int.toNat_of_nonneg this
    calc (K.card : ℝ) ≤ (((2 * M + 1).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast [h2]; rfl
  have hMle : ((2 * M + 1 : ℤ) : ℝ) * h ≤ R * L / π + 3 := by
    have h3 : (M : ℝ) < R / h / (2 * π / L) + 1 := Int.ceil_lt_add_one _
    push_cast
    have e : R / h / (2 * π / L) * h = R * L / (2 * π) := by field_simp
    have h4 : (M : ℝ) * h ≤ R * L / (2 * π) + 1 := by
      have := mul_le_mul_of_nonneg_right h3.le hh.le
      rw [add_mul, e, one_mul] at this; linarith
    have e2 : R * L / π = 2 * (R * L / (2 * π)) := by field_simp
    nlinarith
  have hM1 : (0 : ℝ) ≤ ((2 * M + 1 : ℤ) : ℝ) := by
    have : (0 : ℝ) ≤ M := by exact_mod_cast hM0
    push_cast; linarith
  calc (K.card : ℝ) * h ^ d ≤ ((2 * M + 1 : ℤ) : ℝ) ^ d * h ^ d :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (((2 * M + 1 : ℤ) : ℝ) * h) ^ d := by rw [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hM1 hh.le) hMle d

end MLEJets.Periodic.PerPattern

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology MLEJets.Periodic

variable {d : ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

/-- `tendsto_floor_ratio` with the bound `|K_n|h_n^d ≤ C_K` only eventually. -/
theorem tendsto_floor_ratio_ev {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {r Nd : ℝ}
    (hNr : (d : ℝ) + P.s < Nd - r) {Kc : ℕ → ℕ} {CK : ℝ} (hK : ∀ᶠ n in atTop, (Kc n : ℝ) * h n ^ d ≤ CK)
    {κ : ℝ} (hκ : 0 < κ) (If : ℝ) :
    Tendsto (fun n => h n ^ (Nd - r) * (Kc n * (If / (κ * h n ^ P.s)))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => |If| / κ * CK * h n ^ (Nd - r - d - P.s)) atTop (𝓝 0) := by
    have := (PerPattern.tendsto_rpow_of_tendsto_zero hh0 (by linarith : 0 < Nd - r - d - P.s)).const_mul
      (|If| / κ * CK)
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK] with n hKn
  have hn := hh n
  have e : h n ^ (Nd - r) = h n ^ (Nd - r - d - P.s) * h n ^ d * h n ^ P.s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn, ← Real.rpow_add hn]; ring_nf
  have hs : 0 < h n ^ P.s := by positivity
  rw [Real.norm_eq_abs, e]
  have hK0 : 0 ≤ (Kc n : ℝ) := Nat.cast_nonneg _
  have eq : h n ^ (Nd - r - d - P.s) * h n ^ d * h n ^ P.s * (Kc n * (If / (κ * h n ^ P.s))) =
      If / κ * (Kc n * h n ^ d) * h n ^ (Nd - r - d - P.s) := by field_simp
  rw [eq, abs_mul, abs_mul, abs_div, abs_of_pos hκ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Kc n * h n ^ d),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ h n ^ (Nd - r - d - P.s))]
  have : |If| / κ * (Kc n * h n ^ d) ≤ |If| / κ * CK := mul_le_mul_of_nonneg_left hKn (by positivity)
  exact mul_le_mul_of_nonneg_right this (by positivity)

end MLEJets.Bridge.P1ScoreFamily
