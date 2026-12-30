import MLEJets.Bridge.P1CorVerifyPeriodicB2

/-!
# `cor:verify`(b), periodic designs, part 74: the `p = 2` example

The pattern `ex2` (`Λ = 2ℤ`, offsets `0, 1`, `d = 1`: the grid `hℤ` read as two interleaved sublattices), the domain
`D = (0, 1)` (an open ball of `ℝ¹`), `h_n = 1/(n+1)`, and the full periodic design
`T_h = {h(x_r + 2λ)} ∩ D = {h, 2h, …, nh}` (`j ↦ h(j+1)`, `r_j = (j+1) mod 2`, `λ_j = ⌊(j+1)/2⌋`). All design and
domain hypotheses of `cor_verify_b_periodic_B2` are discharged here (`ex2_design_facts`); what remains for a family
`P` in `d = 1` are the model hypotheses of the paper (`ass:B` (B2), Assumption C for `Ĩ^per`, `Δ_h → 0`,
`Δ_hĨ^per_hΔ_h → Γ^per ≻ 0`).

* `ex2_tpt`, `norm_E1`, `exD`, `exh`, `exr`, `exlam`, `exx`;
* **`ex2_design_facts`**; **`cor_verify_b_ex2`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory Filter Topology Metric

local notation "E1" => EuclideanSpace ℝ (Fin 1)

lemma ex2_tpt (h : ℝ) (r : Fin 2) (l : Fin 1 → ℤ) : ex2.tpt h r l 0 = h * ((r : ℕ) + 2 * (l 0 : ℝ)) := by
  fin_cases r <;>
    simp [PerPattern.tpt, ex2, Matrix.mulVec, dotProduct, GaussianLean.intVec]

lemma norm_E1 (v : Fin 1 → ℝ) : ‖(WithLp.toLp 2 v : E1)‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The domain `D = (0, 1)`. -/
def exD : Set E1 := ball (WithLp.toLp 2 fun _ => (1 / 2 : ℝ)) (1 / 2)

/-- `h_n = 1/(n+1)`. -/
def exh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The offset index of the design point `h(j+1)`. -/
def exr (n : ℕ) (j : Fin n) : Fin 2 := ⟨(j.1 + 1) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The lattice index of the design point `h(j+1)`. -/
def exlam (n : ℕ) (j : Fin n) : Fin 1 → ℤ := fun _ => (((j.1 + 1) / 2 : ℕ) : ℤ)

/-- The design `x_{n,j} = h_n(j+1)`, `j < n`. -/
def exx (n : ℕ) (j : Fin n) : E1 := WithLp.toLp 2 (ex2.tpt (exh n) (exr n j) (exlam n j))

lemma exx_coord (n : ℕ) (j : Fin n) : ex2.tpt (exh n) (exr n j) (exlam n j) 0 = exh n * ((j.1 : ℝ) + 1) := by
  rw [ex2_tpt]
  congr 1
  have h := Nat.mod_add_div (j.1 + 1) 2
  have h2 : (((j.1 + 1) % 2 : ℕ) : ℝ) + 2 * (((j.1 + 1) / 2 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
    exact_mod_cast h
  show (((j.1 + 1) % 2 : ℕ) : ℝ) + 2 * (((((j.1 + 1) / 2 : ℕ) : ℤ)) : ℝ) = (j.1 : ℝ) + 1
  rw [Int.cast_natCast]; exact h2

lemma mem_exD (v : Fin 1 → ℝ) : (WithLp.toLp 2 v : E1) ∈ exD ↔ 0 < v 0 ∧ v 0 < 1 := by
  rw [exD, mem_ball, dist_eq_norm, ← WithLp.toLp_sub, norm_E1]
  simp only [Pi.sub_apply]
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma exh_pos (n : ℕ) : 0 < exh n := by unfold exh; positivity

lemma exh_le_one (n : ℕ) : exh n ≤ 1 := by
  unfold exh
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma exh_tendsto : Tendsto exh atTop (𝓝 0) := by
  unfold exh
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The design and domain facts of the `p = 2` example**: `D` bounded, `|∂D| = 0`, `|D̄| > 0`, the design is the
full periodic design `T_h ∩ D` (injective, in `D`, every pattern point of `D` is a design point). -/
theorem ex2_design_facts :
    Bornology.IsBounded exD ∧ volume (frontier exD) = 0 ∧ 0 < (volume (closure exD)).toReal ∧
    (∀ n, Function.Injective (exx n)) ∧
    (∀ n j, exx n j = WithLp.toLp 2 (ex2.tpt (exh n) (exr n j) (exlam n j))) ∧
    (∀ n j, exx n j ∈ exD) ∧
    (∀ n r₀ l, (WithLp.toLp 2 (ex2.tpt (exh n) r₀ l) : E1) ∈ interior exD →
      ∃ j, exr n j = r₀ ∧ exlam n j = l) := by
  refine ⟨isBounded_ball, ?_, ?_, ?_, fun n j => rfl, ?_, ?_⟩
  · rw [exD, frontier_ball _ (by norm_num)]
    exact Measure.addHaar_sphere volume _ _
  · rw [exD, closure_ball _ (by norm_num)]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num)).ne'
      measure_closedBall_lt_top.ne
  · intro n i j hij
    have h1 := congrArg (fun v : E1 => v 0) hij
    simp only [exx] at h1
    change ex2.tpt (exh n) (exr n i) (exlam n i) 0 = ex2.tpt (exh n) (exr n j) (exlam n j) 0 at h1
    rw [exx_coord, exx_coord] at h1
    have h2 := mul_left_cancel₀ (exh_pos n).ne' h1
    have h3 : (i.1 : ℝ) = j.1 := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  · intro n j
    rw [exx, mem_exD, exx_coord]
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hj : (j.1 : ℝ) + 1 ≤ n := by
      have := j.2
      have : j.1 + 1 ≤ n := this
      exact_mod_cast this
    unfold exh
    constructor
    · positivity
    · rw [div_mul_eq_mul_div, one_mul, div_lt_one hn]; linarith
  · intro n r₀ l hmem
    have hint : interior exD = exD := isOpen_ball.interior_eq
    rw [hint, mem_exD, ex2_tpt] at hmem
    obtain ⟨h1, h2⟩ := hmem
    set k : ℤ := (r₀ : ℕ) + 2 * l 0 with hk
    have hkR : ((r₀ : ℕ) : ℝ) + 2 * (l 0 : ℝ) = (k : ℝ) := by rw [hk]; push_cast; ring
    rw [hkR] at h1 h2
    have hn : (0 : ℝ) < n + 1 := by positivity
    unfold exh at h1 h2
    rw [div_mul_eq_mul_div, one_mul] at h1 h2
    have hk0 : (0 : ℝ) < k := by
      by_contra hc; push Not at hc
      have : (k : ℝ) / (n + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hn.le
      linarith
    have hk1 : (k : ℝ) < n + 1 := by rwa [div_lt_one hn] at h2
    have hk0' : 0 < k := by exact_mod_cast hk0
    have hk1' : k < (n : ℤ) + 1 := by exact_mod_cast hk1
    have hr2 : (r₀ : ℕ) < 2 := r₀.2
    refine ⟨⟨(k - 1).toNat, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      simp only [exr]
      omega
    · funext i
      fin_cases i
      simp only [exlam]
      have hl : l ⟨0, by norm_num⟩ = l 0 := rfl
      rw [hl]
      omega

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic
open GaussianLean.Skeleton GaussianLean.Skeleton.LK

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N 1)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **`cor:verify`(b) for the `p = 2` example** (`Λ = 2ℤ`, offsets `0, 1`, `D = (0,1)`, `h_n = 1/(n+1)`, design
`{h, …, nh}` = the full periodic design): `Δ_hI_hΔ_h → Γ^per` and `ass:info`, for any family in `d = 1` satisfying
`ass:B`(B2), Assumption C for `Ĩ^per`, `Δ_h → 0` and `Δ_hĨ^per_hΔ_h → Γ^per ≻ 0`. -/
theorem cor_verify_b_ex2 {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E1, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E1, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E1, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E1, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in ex2.cell (exh n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E1)‖ ^ 2 ≤
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a b *
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E1)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin ((fun n : ℕ => n) n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ (fun n => n) exx (ex2_design_facts.2.2.2.1) n a b *
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model (fun n => n) exx (ex2_design_facts.2.2.2.1) Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨hDb, hfr, hD0, hx, hxe, hxD, hfull⟩ := ex2_design_facts
  exact P.cor_verify_b_periodic_B2 one_pos ex2 ex2_distinct hDb hfr hD0 hCB hdf hbf hdg hbg (fun n => n) exx
    ex2_design_facts.2.2.2.1 exh exh_pos exh_le_one exh_tendsto exr exlam hxe hxD hfull hC hΔ hΓ hW Θ Dset O
    trE2 kl₁ kl₂

end MLEJets.Bridge.P1ScoreFamily
