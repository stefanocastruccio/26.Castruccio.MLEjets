import MLEJets.GridTaper.CompanionMaternJ0

/-!
# A Matérn witness of the companion model `GridModelPaper` with two basis functions (`J = 1`, `4 ≤ d ≤ 7`)

For `d ≥ 4` the second jet term of the Matérn density is no longer negligible (`γ₁ = 2 ≤ d/2`), and the companion
estimator needs two basis functions. With the known reference range `α_r = a' > 0` (the lower end of the range set
`H'`, `α_r < α₀`) the basis is

  `b_j(ω) = (α_r² + |ω|²)^{-(p+j)}`, `j = 0, 1`, `p = ν + d/2`,

and the Matérn density `f = e^{ϑ₀}(α₀² + |ω|²)^{-p}` is `μ₀b₀ + μ₁b₁ + R̃` with

  `μ₀ = e^{ϑ₀}`, `μ₁ = -p e^{ϑ₀}(α₀² - α_r²)`, `R̃ = e^{ϑ₀} R₂(p; α₀² - α_r², α_r² + |ω|²)`

(the library remainder `mwR` after two terms), so `μ₁/μ₀` identifies the range: `α₀² = α_r² - μ₁/(pμ₀)`.

* `mwR_symbol_mul`: the library radial bound `mwR_symbol` for `c · R_n` (general).
* `assC_bJ1`: Assumption `ass:C` for `b₀, b₁`, `e ≡ 1`, `β = p`, `γ = (0, 2)`, `γR = 4`, `T = [[1, -pα_r²], [0, 1]]`.
* `assAB_fC1`: Assumptions `ass:A`–`ass:B` with the remainder bound `‖D^k R̃‖ ≤ C|ω|^{-2p-4-k}`.
* **`gridModel_matern_J1`**: `GridModelPaper` for the Matérn density with `J = 1`, `4 ≤ d ≤ 7`.
* `range_eq_mu`: `α₀² = α_r² - μ₁/(pμ₀)`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory GaussianLean.Poisson
open MLEJets.Bridge Microergodic GaussianLean.MaternKernel Metric

noncomputable section

namespace GaussianLean

/-- **Radial symbol bound for a multiple of the jet remainder**: `F(ω) = c R_n(s; A, B + |ω|²)` off the origin
gives `‖D^kF(ω)‖ ≤ 3|c|K|ω|^{-2s-2n-k}`, `k ≤ 2`, `|ω| ≥ R₀`. -/
theorem mwR_symbol_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) (n : ℕ) {s S A B R₀ : ℝ}
    (hs : 0 ≤ s) (hS : s ≤ S) (hB : 0 ≤ B) (hAB : 0 < A + B) (hR : 1 ≤ R₀) (hA : -(R₀ ^ 2 / 2) ≤ A)
    {F : V → ℝ} (hF : ∀ y : V, y ≠ 0 → F y = c * mwR n s A (B + ‖y‖ ^ 2)) :
    ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, R₀ ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k F ξ‖ ≤ 3 * (|c| * mwK n S A) * ‖ξ‖ ^ (-(2 * s + 2 * n) - k) := by
  obtain ⟨h1, h2, b0, b1, b2⟩ := mwR_profile n hs hS hB hAB hR hA
  have key : ∀ (x K' y : ℝ), |x| ≤ K' * y * 1 → |c * x| ≤ |c| * K' * y * 1 := fun x K' y h => by
    rw [abs_mul, mul_assoc |c|, mul_assoc |c|]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h) (abs_nonneg c)
  have := mw_radial_symbol (w := fun _ => 1) (e := fun r => c * mwR n s A (B + r ^ 2))
    (e1 := fun r => c * (-2 * s * r * mwR n (s + 1) A (B + r ^ 2)))
    (e2 := fun r => c * (-2 * s * mwR n (s + 1) A (B + r ^ 2) + 4 * s * (s + 1) * r ^ 2 * mwR n (s + 2) A (B + r ^ 2)))
    hF (fun r hr => (h1 r hr).const_mul c) (fun r hr => (h2 r hr).const_mul c) hR (fun _ _ => zero_le_one)
    (fun r hr => key _ _ _ (b0 r hr)) (fun r hr => key _ _ _ (b1 r hr)) (fun r hr => key _ _ _ (b2 r hr))
  intro k hk ξ hξ
  simpa [mul_assoc] using this k hk ξ hξ

end GaussianLean

namespace MLEJets.Bridge.MaternGrid

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d)

lemma sq_rpow_norm {V : Type*} [NormedAddCommGroup V] (y : V) (x : ℝ) : (‖y‖ ^ 2) ^ x = ‖y‖ ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num

/-- The two-function companion basis `b_j(ω) = (α_r² + |ω|²)^{-(p+j)}`, `α_r = a'`. -/
def bJ1 : Fin 2 → Freq d → ℝ := fun j ω => (P.a' ^ 2 + ‖ω‖ ^ 2) ^ (-(P.pw + (j : ℕ)))

/-- `e ≡ 1`. -/
def eJ1 : Fin 2 → Freq d → ℝ := fun _ _ => 1

/-- `γ = (0, 2)`. -/
def γJ1 : Fin 2 → ℝ := fun j => 2 * ((j : ℕ) : ℝ)

/-- `A = α₀² - α_r² > 0`. -/
def Ar : ℝ := P.α0 ^ 2 - P.a' ^ 2

lemma a'_lt_α0 : P.a' < P.α0 := (P.mem_H P.η0_mem).1

lemma Ar_pos : 0 < P.Ar := by
  have h1 := P.a'_pos; have h2 := P.a'_lt_α0
  unfold Ar; nlinarith

/-- `μ = (e^{ϑ₀}, -p e^{ϑ₀}(α₀² - α_r²))`. -/
def μJ1 : Fin 2 → ℝ := ![exp (P.ϑ0.ofLp 0), -(P.pw * exp (P.ϑ0.ofLp 0) * P.Ar)]

/-- **The range from the estimand**: `α₀² = α_r² - μ₁/(pμ₀)`. -/
lemma range_eq_mu (hν : 0 < P.pw) : P.α0 ^ 2 = P.a' ^ 2 - P.μJ1 1 / (P.pw * P.μJ1 0) := by
  simp only [μJ1, Matrix.cons_val_one, Matrix.cons_val_zero, Ar]
  have := exp_pos (P.ϑ0.ofLp 0)
  field_simp
  ring

/-- `T = [[1, -pα_r²], [0, 1]]`. -/
def TJ1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(P.pw * P.a' ^ 2); 0, 1]

lemma base_pos (ω : Freq d) : 0 < P.a' ^ 2 + ‖ω‖ ^ 2 := by have := P.a'_pos; positivity

lemma bJ1_pos (j : Fin 2) (ω : Freq d) : 0 < P.bJ1 j ω := Real.rpow_pos_of_pos (P.base_pos ω) _

lemma bJ1_le (j : Fin 2) (ω : Freq d) : P.bJ1 j ω ≤ (P.a' ^ 2) ^ (-(P.pw + (j : ℕ))) :=
  Real.rpow_le_rpow_of_nonpos (by have := P.a'_pos; positivity) (by nlinarith [norm_nonneg ω])
    (by have := P.pw_nonneg; have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _; linarith)

lemma bJ1_zero_eq (ω : Freq d) : P.bJ1 0 ω = maternKernel P.pw P.a' (WithLp.ofLp ω) := by
  simp only [bJ1, maternKernel, MaternKernel.sq_eq_norm, WithLp.toLp_ofLp, Fin.val_zero, CharP.cast_eq_zero,
    add_zero]

/-- The expansion of `b₀`: `b₀ - |ω|^{-2p} + pα_r²|ω|^{-2p-2} = R₂(p; α_r², |ω|²)`. -/
lemma bJ1_sub_jet0 (y : Freq d) (hy : y ≠ 0) :
    P.bJ1 0 y - ∑ i, P.TJ1 0 i * jetTerm (eJ1 i) (2 * P.pw + γJ1 i) y = mwR 2 P.pw (P.a' ^ 2) (0 + ‖y‖ ^ 2) := by
  simp only [Fin.sum_univ_two, TJ1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, jetTerm, eJ1, γJ1, bJ1, mwR, mwc,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero, zero_add,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, mul_zero, one_mul, mul_one, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, div_one, sq_rpow_norm]
  ring_nf

/-- The expansion of `b₁`: `b₁ - |ω|^{-2p-2} = R₁(p+1; α_r², |ω|²)`. -/
lemma bJ1_sub_jet1 (y : Freq d) (hy : y ≠ 0) :
    P.bJ1 1 y - ∑ i, P.TJ1 1 i * jetTerm (eJ1 i) (2 * P.pw + γJ1 i) y =
      mwR 1 (P.pw + 1) (P.a' ^ 2) (0 + ‖y‖ ^ 2) := by
  simp only [Fin.sum_univ_two, TJ1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, jetTerm, eJ1, γJ1, bJ1, mwR, mwc,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero, zero_add,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, mul_zero, one_mul, mul_one, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, div_one, sq_rpow_norm, zero_mul]
  ring_nf

/-- **Assumption `ass:C`** for the two-function Matérn basis (`γ = (0, 2)`, `γR = 4`). -/
theorem assC_bJ1 (hd : 0 < d) : AssC P.bJ1 eJ1 P.pw γJ1 4 where
  meas j := by
    refine Continuous.measurable ?_
    exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω => Or.inl (P.base_pos ω).ne'
  bdd := ⟨(P.a' ^ 2) ^ (-(P.pw + 0)) + (P.a' ^ 2) ^ (-(P.pw + 1)), fun j ω => by
    rw [abs_of_pos (P.bJ1_pos j ω)]
    have h0 : (0 : ℝ) < (P.a' ^ 2) ^ (-(P.pw + 0)) := by have := P.a'_pos; positivity
    have h1 : (0 : ℝ) < (P.a' ^ 2) ^ (-(P.pw + 1)) := by have := P.a'_pos; positivity
    have := P.bJ1_le j ω
    fin_cases j
    · simp only [Fin.zero_eta, Fin.val_zero, Nat.cast_zero] at this ⊢; linarith
    · simp only [Fin.mk_one, Fin.val_one, Nat.cast_one] at this ⊢; linarith⟩
  even j ω := by simp only [bJ1, norm_neg]
  b0_asymp := by
    have ha := P.a'_pos
    refine ⟨max (P.a' ^ 2) 1 ^ (-P.pw), (min (P.a' ^ 2) 1 / 2) ^ (-P.pw),
      Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _, fun ω => ?_⟩
    rw [P.bJ1_zero_eq]
    have hlo := maternKernel_lo (d := d) P.pw_nonneg ha (le_of_eq (abs_of_pos ha).symm)
      (le_of_eq (abs_of_pos ha)) (WithLp.ofLp ω)
    have hhi := maternKernel_hi (d := d) P.pw_nonneg ha (le_of_eq (abs_of_pos ha).symm) (WithLp.ofLp ω)
    simp only [WithLp.toLp_ofLp] at hlo hhi
    exact ⟨hlo, hhi⟩
  e_cont _ := continuousOn_const
  e_even _ _ := rfl
  e_ne _ := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, one_ne_zero⟩
  e0_pos _ _ := one_pos
  expansion := by
    have ha := P.a'_pos
    refine ⟨P.TJ1, 3 * mwK 2 P.pw (P.a' ^ 2) + 3 * mwK 1 (P.pw + 1) (P.a' ^ 2), fun j => ?_, fun i j h => ?_, ?_⟩
    · fin_cases j <;> simp [TJ1]
    · fin_cases i <;> fin_cases j <;> simp_all [TJ1, Fin.lt_def]
    intro j k hk ω hω
    have hK2 := mwK_nonneg 2 P.pw_nonneg (P.a' ^ 2)
    have hK1 := mwK_nonneg 1 (by linarith [P.pw_nonneg] : (0 : ℝ) ≤ P.pw + 1) (P.a' ^ 2)
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * P.pw + 4) - (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    fin_cases j
    · have H := mwR_symbol (V := Freq d) 2 (s := P.pw) (S := P.pw) (A := P.a' ^ 2) (B := 0) (R₀ := 1)
        P.pw_nonneg le_rfl le_rfl (by positivity) le_rfl (by have := sq_nonneg P.a'; linarith)
        (P.bJ1_sub_jet0) k hk ω hω
      have e : -(2 * P.pw + 2 * ((2 : ℕ) : ℝ)) - (k : ℝ) = -(2 * P.pw + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith
    · have H := mwR_symbol (V := Freq d) 1 (s := P.pw + 1) (S := P.pw + 1) (A := P.a' ^ 2) (B := 0) (R₀ := 1)
        (by linarith [P.pw_nonneg]) le_rfl le_rfl (by positivity) le_rfl (by have := sq_nonneg P.a'; linarith)
        (P.bJ1_sub_jet1) k hk ω hω
      have e : -(2 * (P.pw + 1) + 2 * ((1 : ℕ) : ℝ)) - (k : ℝ) = -(2 * P.pw + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith

/-- The remainder of the Matérn density in the two-function basis: `R̃ = e^{ϑ₀}R₂(p; α₀² - α_r², α_r² + |ω|²)`. -/
lemma fC_sub_eq (y : Freq d) :
    P.fC y - ∑ j, P.μJ1 j * P.bJ1 j y = exp (P.ϑ0.ofLp 0) * mwR 2 P.pw P.Ar (P.a' ^ 2 + ‖y‖ ^ 2) := by
  have hf : P.fC y = exp (P.ϑ0.ofLp 0) * (P.α0 ^ 2 + ‖y‖ ^ 2) ^ (-P.pw) := by
    rw [P.fC_eq, P.bM_eq]; rfl
  have hb : P.Ar + (P.a' ^ 2 + ‖y‖ ^ 2) = P.α0 ^ 2 + ‖y‖ ^ 2 := by unfold Ar; ring
  rw [hf]
  simp only [Fin.sum_univ_two, μJ1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, bJ1, mwR, mwc,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero, hb,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, zero_add, mul_one, one_mul, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, div_one]
  have e : -P.pw - 1 = -(P.pw + 1) := by ring
  rw [e]
  ring

/-- **Assumptions `ass:A`–`ass:B`** for the Matérn density in the two-function basis (`γR = 4`). -/
theorem assAB_fC1 : AssAB P.fC P.bJ1 P.μJ1 P.pw 4 where
  meas := P.assAB_fC.meas
  asymp := P.assAB_fC.asymp
  rem_bdd := by
    obtain ⟨c₁, c₂, hc₁, hb⟩ := P.assAB_fC.asymp
    refine ⟨c₂ + |P.μJ1 0| * (P.a' ^ 2) ^ (-(P.pw + 0)) + |P.μJ1 1| * (P.a' ^ 2) ^ (-(P.pw + 1)), fun ω => ?_⟩
    have hpos : 0 ≤ (1 + ‖ω‖) ^ (-(2 * P.pw)) := by positivity
    have hle1 : (1 + ‖ω‖) ^ (-(2 * P.pw)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.pw_nonneg])
    have hc₂ : 0 ≤ c₂ := by
      have h := (hb 0).1.trans (hb 0).2
      have : 0 < (1 + ‖(0 : Freq d)‖) ^ (-(2 * P.pw)) := by positivity
      nlinarith [mul_pos hc₁ this]
    have hf0 : 0 ≤ P.fC ω := le_trans (by positivity) (hb ω).1
    have hf : |P.fC ω| ≤ c₂ := by
      rw [abs_of_nonneg hf0]; exact (hb ω).2.trans (by nlinarith)
    have h0 := P.bJ1_le 0 ω
    have h1 := P.bJ1_le 1 ω
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
    have hb0 := P.bJ1_pos 0 ω
    have hb1 := P.bJ1_pos 1 ω
    rw [Fin.sum_univ_two]
    calc |P.fC ω - (P.μJ1 0 * P.bJ1 0 ω + P.μJ1 1 * P.bJ1 1 ω)|
        ≤ |P.fC ω| + |P.μJ1 0| * |P.bJ1 0 ω| + |P.μJ1 1| * |P.bJ1 1 ω| := by
          rw [← abs_mul, ← abs_mul]
          have := abs_sub (P.fC ω) (P.μJ1 0 * P.bJ1 0 ω + P.μJ1 1 * P.bJ1 1 ω)
          have := abs_add_le (P.μJ1 0 * P.bJ1 0 ω) (P.μJ1 1 * P.bJ1 1 ω)
          linarith
      _ ≤ _ := by
          rw [abs_of_pos hb0, abs_of_pos hb1]
          gcongr
  rem_symbol := by
    refine ⟨3 * (|exp (P.ϑ0.ofLp 0)| * mwK 2 P.pw P.Ar), fun k hk ω hω => ?_⟩
    have H := mwR_symbol_mul (V := Freq d) (exp (P.ϑ0.ofLp 0)) 2 (s := P.pw) (S := P.pw) (A := P.Ar)
      (B := P.a' ^ 2) (R₀ := 1) P.pw_nonneg le_rfl (sq_nonneg _) (by have := P.Ar_pos; positivity) le_rfl
      (by have := P.Ar_pos; linarith) (F := fun ω => P.fC ω - ∑ j, P.μJ1 j * P.bJ1 j ω)
      (fun y _ => P.fC_sub_eq y) k hk ω hω
    have e : -(2 * P.pw + 2 * ((2 : ℕ) : ℝ)) - (k : ℝ) = -(2 * P.pw + 4) - k := by push_cast; ring
    rwa [e] at H
  mu0_pos := by simp only [μJ1, Matrix.cons_val_zero]; exact exp_pos _

/-- The companion design with two basis functions on the MLE-jets grid. -/
def compDesign1 (L K₀ c : ℝ) (χ : Freq d → ℝ) : GridDesign d 1 where
  L := L
  K₀ := K₀
  c := c
  h := P.h
  n := P.N
  pts := P.m
  χ := χ
  b := P.bJ1

/-- **The companion model with two basis functions holds for the Matérn density** (`4 ≤ d ≤ 7`, known `ν`):
basis `b_j = (α_r² + |ω|²)^{-(p+j)}`, estimand `μ = (e^{ϑ₀}, -pe^{ϑ₀}(α₀² - α_r²))`, `e ≡ 1`, `β = p`,
`γ = (0, 2)`, `γR = 4`. -/
theorem gridModel_matern_J1 (hd4 : 4 ≤ d) (hd7 : d ≤ 7) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4 where
  design := by
    have H := P.design_compDesign (b := P.bM) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    exact ⟨H.L_pos, H.K0_pos, H.c_pos, H.c_lt_one, H.h_pos, H.h_tendsto, H.chi_smooth, H.chi_compact, H.chi_cube,
      H.pts_inj, H.pts_cover, H.chi_hit⟩
  basis := P.assC_bJ1 (by omega)
  density := P.assAB_fC1
  d_pos := by omega
  two_beta := by unfold pw; have := P.ν_pos; linarith
  gamma_zero := by simp [γJ1]
  gamma_mono := fun i j h => by
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h
    simp only [γJ1]; linarith
  gamma_le j := by
    have hj : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
    simp only [γJ1]; linarith
  gammaR := by
    have : (d : ℝ) ≤ 7 := by exact_mod_cast hd7
    linarith

end MaternParams

end MLEJets.Bridge.MaternGrid
