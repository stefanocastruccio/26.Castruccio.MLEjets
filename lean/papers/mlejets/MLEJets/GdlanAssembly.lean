/-
`thm:gdlan`(a) (`supp/part1.tex`, proof l.376-385): the assembly of the universal information limit
`ΔₙIₙΔₙ → Γ` from
* the trace identity `2vᵀIₙv = n v_τ² + 2v_τ ∫s_θ dμ_T + tr{(Πs_θΠ)²}` (`eq:infotrace`, `lem:gdhs`(a)),
* the middle-term bound `|∫s_θ dμ_T| ≤ C|v_θ|(1 + n^{1/2})` (`lem:gdhs`(d)),
* the upper bound (`gd-thm:bound`(c)) and the lower bound (`pa-eq:single` and the limits of `gd-thm:lower`) for
  `t_n(w) = tr{(Πs_wΠ)²}`, both with the SAME constant `c_D = |D|/{d(2π)^d}` times `(∫σ_w²) log n = wᵀ𝒜w log n`,
  uniformly in the direction `w` (errors `ε|w|² log n` for every `ε > 0`, eventually in `n`).
Conclusion: `Δₙ IₙΔₙ → Γ` entrywise, with the paper's `Δₙ = diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`,
`κ_j = c_D 𝒜_jj / 2` (`= |D|𝒜_jj/{2d(2π)^d}`), and `Γ = diag(1, Γ_𝒜)`, `(Γ_𝒜)_{jk} = 𝒜_jk/(𝒜_jj𝒜_kk)^{1/2}`
(off-diagonal entries included, by polarisation). This checks the constants and the normalisation of the paper's
statement; the analytic inputs are the named hypotheses `hid`, `hm`, `hup`, `hlo`.
Index `none` is `τ`, `some j` is `θ_j`.
-/
import Mathlib
import GaussianLean.Matrices.QuadFormPolarTendsto

open Filter Topology Matrix Real

namespace MLEJets

variable {q : ℕ}

/-- The paper's `Γ = diag(1, Γ_𝒜)`. -/
noncomputable def gdlanGamma (A : Matrix (Fin q) (Fin q) ℝ) : Matrix (Option (Fin q)) (Option (Fin q)) ℝ :=
  Matrix.of fun a b => match a, b with
    | none, none => 1
    | some j, some k => A j k / √(A j j * A k k)
    | _, _ => 0

/-- The paper's norming `Δₙ = diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`, `κ_j = c_D 𝒜_jj/2`. -/
noncomputable def gdlanDelta (cD : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) : Option (Fin q) → ℝ
  | none => √(2 / n)
  | some j => 1 / √(cD * A j j / 2 * Real.log n)

lemma gdlanGamma_isSymm (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.IsSymm) : (gdlanGamma A).IsSymm := by
  ext a b
  have hs : ∀ j k, A k j = A j k := fun j k => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) k
  rcases a with _ | j <;> rcases b with _ | k <;> simp [gdlanGamma, Matrix.transpose_apply, hs, mul_comm]

lemma quad_scaled {ι : Type*} [Fintype ι] (I : Matrix ι ι ℝ) (d u : ι → ℝ) :
    u ⬝ᵥ (Matrix.of fun a b => d a * I a b * d b) *ᵥ u = (fun a => d a * u a) ⬝ᵥ I *ᵥ (fun a => d a * u a) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma quad_option {M : Matrix (Option (Fin q)) (Option (Fin q)) ℝ} (u : Option (Fin q) → ℝ) :
    u ⬝ᵥ M *ᵥ u = u none * (M none none * u none + ∑ k, M none (some k) * u (some k))
      + ∑ j, u (some j) * (M (some j) none * u none + ∑ k, M (some j) (some k) * u (some k)) := by
  simp [dotProduct, mulVec, Fintype.sum_option]

lemma gamma_quad (A : Matrix (Fin q) (Fin q) ℝ) (u : Option (Fin q) → ℝ) :
    u ⬝ᵥ gdlanGamma A *ᵥ u = u none ^ 2
      + ∑ j, ∑ k, u (some j) * (A j k / √(A j j * A k k)) * u (some k) := by
  rw [quad_option]
  simp only [gdlanGamma, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The normalisation: `c_D (wᵀ𝒜w) log n = 2 u_θᵀΓ_𝒜u_θ` for `w_j = u_j/(κ_j log n)^{1/2}`. -/
lemma gdlan_norm_identity {cD L : ℝ} (hcD : 0 < cD) (hL : 0 < L) (A : Matrix (Fin q) (Fin q) ℝ)
    (hAd : ∀ j, 0 < A j j) (u : Fin q → ℝ) :
    cD * ((fun j => 1 / √(cD * A j j / 2 * L) * u j) ⬝ᵥ A *ᵥ (fun j => 1 / √(cD * A j j / 2 * L) * u j)) * L
      = 2 * ∑ j, ∑ k, u j * (A j k / √(A j j * A k k)) * u k := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  set a := √(cD * L / 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = cD * L / 2 := Real.sq_sqrt (by positivity)
  have hsj : 0 < √(A j j) := Real.sqrt_pos.2 (hAd j)
  have hsk : 0 < √(A k k) := Real.sqrt_pos.2 (hAd k)
  have e1 : ∀ i, √(cD * A i i / 2 * L) = a * √(A i i) := fun i => by
    rw [ha, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e2 : √(A j j * A k k) = √(A j j) * √(A k k) := Real.sqrt_mul (hAd j).le _
  rw [e1 j, e1 k, e2]
  field_simp
  rw [ha2]
  ring

/-- **`thm:gdlan`(a), assembly.** From the trace identity, the middle-term bound and the upper and lower bounds on
`t_n(w) = tr{(Πs_wΠ)²}` with the same constant `c_D wᵀ𝒜w log n`, uniformly in `w`, the matrix `Mₙ = ΔₙIₙΔₙ`
converges entrywise to `Γ`. -/
theorem gdlan_a_assembly {cD : ℝ} (hcD : 0 < cD) (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.IsSymm)
    (hAd : ∀ j, 0 < A j j)
    (I : ℕ → Matrix (Option (Fin q)) (Option (Fin q)) ℝ) (hI : ∀ n, (I n).IsSymm)
    (m t : ℕ → (Fin q → ℝ) → ℝ)
    (hid : ∀ᶠ n : ℕ in atTop, ∀ v : Option (Fin q) → ℝ,
      2 * (v ⬝ᵥ I n *ᵥ v) = n * v none ^ 2 + 2 * v none * m n (fun j => v (some j)) + t n (fun j => v (some j)))
    {C : ℝ} (hm : ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ, |m n w| ≤ C * √(∑ j, w j ^ 2) * (1 + √n))
    (hup : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      t n w ≤ cD * (w ⬝ᵥ A *ᵥ w) * Real.log n + ε * (∑ j, w j ^ 2) * Real.log n)
    (hlo : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      cD * (w ⬝ᵥ A *ᵥ w) * Real.log n - ε * (∑ j, w j ^ 2) * Real.log n ≤ t n w)
    (a b : Option (Fin q)) :
    Tendsto (fun n => gdlanDelta cD A n a * I n a b * gdlanDelta cD A n b) atTop (𝓝 (gdlanGamma A a b)) := by
  set M : ℕ → Matrix (Option (Fin q)) (Option (Fin q)) ℝ :=
    fun n => Matrix.of fun a b => gdlanDelta cD A n a * I n a b * gdlanDelta cD A n b with hMdef
  have hMs : ∀ n, (M n).IsSymm := fun n => by
    ext a b
    have := congrFun (congrFun (hI n) a) b
    simp only [Matrix.transpose_apply] at this
    simp only [hMdef, Matrix.transpose_apply, Matrix.of_apply]
    rw [this]; ring
  refine GaussianLean.tendsto_entries_of_quadForm M (gdlanGamma A) hMs (gdlanGamma_isSymm A hA) ?_ a b
  intro u
  -- notation
  set K : ℝ := ∑ j, u (some j) ^ 2 / (cD * A j j / 2) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (by have := hAd j; positivity)
  set T : ℝ := u ⬝ᵥ gdlanGamma A *ᵥ u
  -- eventually, `n ≥ 3` so `log n > 0`
  have hL : ∀ᶠ n : ℕ in atTop, 1 < Real.log n := by
    have := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact this.eventually (eventually_gt_atTop 1)
  -- the two error terms
  set e1 : ℕ → ℝ := fun n => 2 * gdlanDelta cD A n none * u none *
    m n (fun j => gdlanDelta cD A n (some j) * u (some j))
  set e2 : ℕ → ℝ := fun n =>
    t n (fun j => gdlanDelta cD A n (some j) * u (some j))
      - cD * ((fun j => gdlanDelta cD A n (some j) * u (some j)) ⬝ᵥ A *ᵥ
          (fun j => gdlanDelta cD A n (some j) * u (some j))) * Real.log n
  -- size of `w = Δ_θ u_θ`
  have hw : ∀ n : ℕ, 0 < Real.log n →
      ∑ j, (gdlanDelta cD A n (some j) * u (some j)) ^ 2 = K / Real.log n := by
    intro n hn
    rw [hK, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gdlanDelta]
    have hk : 0 < cD * A j j / 2 * Real.log n := by have := hAd j; positivity
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hk.le]
    field_simp
  -- identity: `2 q_n(u) = 2T + e1 + e2`
  have hrep : ∀ᶠ n in atTop, 2 * (u ⬝ᵥ M n *ᵥ u) = 2 * T + e1 n + e2 n := by
    filter_upwards [hid, hL, eventually_gt_atTop 0] with n hn hLn hn0
    simp only [hMdef]
    rw [quad_scaled, hn]
    have hτ : (n : ℝ) * (gdlanDelta cD A n none * u none) ^ 2 = 2 * u none ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn0
      simp only [gdlanDelta]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hθ := gdlan_norm_identity hcD (by linarith : (0 : ℝ) < Real.log n) A hAd (fun j => u (some j))
    rw [hτ]
    simp only [e1, e2, T, gamma_quad, gdlanDelta]
    linarith [hθ]
  -- e1 → 0
  have he1 : Tendsto e1 atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop,
        |e1 n| ≤ 2 * (2 * √2) * |u none| * |C| * √K * (1 / √(Real.log n)) := by
      filter_upwards [hm, hL, eventually_gt_atTop 0] with n hn hLn hn0
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have hLpos : 0 < Real.log n := by linarith
      have hmb := hn (fun j => gdlanDelta cD A n (some j) * u (some j))
      rw [hw n hLpos] at hmb
      have hsq : √(K / Real.log n) = √K * (1 / √(Real.log n)) := by
        rw [Real.sqrt_div hK0, div_eq_mul_one_div]
      rw [hsq] at hmb
      -- `√(2/n)(1+√n) ≤ 2√2`
      have hd : √(2 / n) * (1 + √n) ≤ 2 * √2 := by
        have h1 : √(2 / (n : ℝ)) = √2 / √n := Real.sqrt_div' 2 (by positivity)
        have hsn : 1 ≤ √(n : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hn'
        rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [Real.sqrt_nonneg 2]
      have hD0 : 0 ≤ √(2 / (n : ℝ)) := Real.sqrt_nonneg _
      have hm0 : 0 ≤ |C| * (√K * (1 / √(Real.log n))) * (1 + √n) :=
        by positivity
      simp only [e1, gdlanDelta]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hD0, abs_two]
      have hmC : |m n (fun j => gdlanDelta cD A n (some j) * u (some j))| ≤
          |C| * (√K * (1 / √(Real.log n))) * (1 + √n) := by
        refine hmb.trans ?_
        have : C ≤ |C| := le_abs_self C
        have h2 : 0 ≤ √K * (1 / √(Real.log n)) * (1 + √n) := by positivity
        nlinarith
      simp only [gdlanDelta] at hmC
      calc 2 * √(2 / ↑n) * |u none| * |m n fun j => 1 / √(cD * A j j / 2 * Real.log ↑n) * u (some j)|
          ≤ 2 * √(2 / ↑n) * |u none| * (|C| * (√K * (1 / √(Real.log n))) * (1 + √n)) := by
            gcongr
        _ = 2 * (√(2 / n) * (1 + √n)) * |u none| * |C| * √K * (1 / √(Real.log n)) := by ring
        _ ≤ 2 * (2 * √2) * |u none| * |C| * √K * (1 / √(Real.log n)) := by gcongr
    have hlim : Tendsto (fun n : ℕ => 2 * (2 * √2) * |u none| * |C| * √K * (1 / √(Real.log n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := (tendsto_inv_atTop_zero.comp h1).const_mul (2 * (2 * √2) * |u none| * |C| * √K)
      simpa [one_div, Function.comp] using h2
    exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbound) hlim
  -- e2 → 0
  have he2 : Tendsto e2 atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε' := ε / (2 * (K + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    filter_upwards [hup ε' hε'0, hlo ε' hε'0, hL] with n hu hl hLn
    have hLpos : 0 < Real.log n := by linarith
    have hu' := hu (fun j => gdlanDelta cD A n (some j) * u (some j))
    have hl' := hl (fun j => gdlanDelta cD A n (some j) * u (some j))
    rw [hw n hLpos] at hu' hl'
    have hKL : ε' * (K / Real.log n) * Real.log n = ε' * K := by field_simp
    rw [hKL] at hu' hl'
    have hlt : ε' * K < ε := by
      rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_lt]
    simp only [e2]
    constructor <;> linarith
  have h2q : Tendsto (fun n => 2 * (u ⬝ᵥ M n *ᵥ u)) atTop (𝓝 (2 * T)) := by
    have := (tendsto_const_nhds (x := 2 * T)).add he1 |>.add he2
    simp only [add_zero] at this
    exact this.congr' (hrep.mono fun n hn => hn.symm)
  have := h2q.const_mul (1 / 2 : ℝ)
  simpa [← mul_assoc] using this

end MLEJets
