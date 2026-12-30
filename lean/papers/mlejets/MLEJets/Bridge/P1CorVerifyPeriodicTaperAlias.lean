import MLEJets.Bridge.P1CorVerifyPeriodicTaper
import MLEJets.Bridge.P1CorVerifyPeriodicAlias

/-!
# `cor:verify`(b), periodic designs, part 17: only the alias `q = 0` of a tapered fibre matters

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-467): the fibre of a tapered vector is
`(h^d|det B|)^{-1}Σ_qe^{…}𝓕χ(-(ω-k)_q)e_r`; for `ω` in the cell and `k` well inside it, `|(ω-k)_q| ≥ c/h` for
`q ≠ 0`, so the aliases `q ≠ 0` contribute `O(h^{N-r})` (`𝓕χ` decays at order `N`, `d < r ≤ N`).

General:
* `summable_tsum_le_of_ennreal`: a real nonnegative family with `Σ'ofReal z ≤ ofReal K` is summable with `Σ'z ≤ K`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* `norm_als_toLp_ge`: `|ω_q| ≥ π/(h‖Bᵀ‖_F^{1/2})` for `ω` in the cell and `q ≠ 0` (from `als_dot_ge`);
* `als_sub`: `(ω-k)_q = ω_q - k`; `als_zero`: `ω_0 = ω`;
* **`norm_als_sub_ge`**: `|(ω-k)_q| ≥ c₀/h`, `c₀ = π/(2‖Bᵀ‖_F^{1/2})`, for `ω` in the cell, `|k| ≤ c₀/h`, `q ≠ 0`;
* **`tail_als_le`**: `Σ_{q≠0}b_q ≤ C(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}` when `b_q ≤ C(1+|(ω-k)_q|)^{-N}`;
* **`hasSum_sub_zero_le`**: for `HasSum g S` with `‖g_q‖ ≤ C(1+|(ω-k)_q|)^{-N}` (`q ≠ 0`), `‖S - g_0‖` is at most the
  same bound;
* **`taper_fibre_approx`**: the tapered fibre: `‖h^d|det B|·c - e^{…}𝓕χ(-(ω-k))‖ ≤ C_χ(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`,
  with `c` the fibre coefficient of `taper_fibre`;
* `rpow_c0_eq`: `(c₀/h)^{-(N-r)} = c₀^{-(N-r)}h^{N-r}` (the bound is `O(h^{N-r})`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

/-- A real nonnegative family with `Σ'ofReal z ≤ ofReal K` (`K ≥ 0`) is summable, with `Σ'z ≤ K`. -/
lemma summable_tsum_le_of_ennreal {ι : Type*} {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) {K : ℝ} (hK : 0 ≤ K)
    (h : ∑' i, ENNReal.ofReal (z i) ≤ ENNReal.ofReal K) : Summable z ∧ ∑' i, z i ≤ K := by
  have hu : ∀ u : Finset ι, ∑ i ∈ u, z i ≤ K := by
    intro u
    rw [← ENNReal.ofReal_le_ofReal_iff hK, ENNReal.ofReal_sum_of_nonneg fun i _ => hz i]
    exact (sum_le_tsum u).trans h
  exact ⟨summable_of_sum_le (fun i => hz i) hu, Real.tsum_le_of_sum_le (fun i => hz i) hu⟩

namespace MLEJets.Periodic.PerPattern

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|ω_q| ≥ π/(h‖Bᵀ‖_F^{1/2})` for `ω` in the cell and `q ≠ 0`. -/
lemma norm_als_toLp_ge {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) {q : Fin d → ℤ} (hq : q ≠ 0) :
    π / h / √(frob P.Bᵀ) ≤ ‖(WithLp.toLp 2 (P.als h ω q) : E)‖ := by
  have h1 := P.als_dot_ge hh hω hq
  rw [← norm_toLp_sq] at h1
  have hF := frob_pos P.Bᵀ
  rw [div_le_iff₀ (Real.sqrt_pos.2 hF)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hF.le]
  rw [div_le_iff₀ hF] at h1
  linarith

lemma als_sub (h : ℝ) (ω k : Fin d → ℝ) (q : Fin d → ℤ) : P.als h (ω - k) q = P.als h ω q - k := by
  simp only [als]; abel

lemma als_zero (h : ℝ) (ω : Fin d → ℝ) : P.als h ω 0 = ω := by
  have h0 : GaussianLean.intVec (0 : Fin d → ℤ) = 0 := funext fun _ => by simp [GaussianLean.intVec]
  simp [als, dual, h0]

/-- **The aliases `q ≠ 0` of `ω - k` are far**: `|(ω-k)_q| ≥ c₀/h`, `c₀ = π/(2‖Bᵀ‖_F^{1/2})`, for `ω` in the cell and
`|k| ≤ c₀/h`. -/
theorem norm_als_sub_ge {h : ℝ} (hh : 0 < h) {ω k : Fin d → ℝ} (hω : ω ∈ P.cell h)
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) {q : Fin d → ℤ} (hq : q ≠ 0) :
    π / (2 * √(frob P.Bᵀ)) / h ≤ ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖ := by
  rw [als_sub, WithLp.toLp_sub]
  have h1 := P.norm_als_toLp_ge hh hω hq
  have h2 := norm_sub_norm_le (WithLp.toLp 2 (P.als h ω q) : E) (WithLp.toLp 2 k)
  have hF := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
  have e : π / h / √(frob P.Bᵀ) = 2 * (π / (2 * √(frob P.Bᵀ)) / h) := by
    field_simp
  linarith

/-- **The alias tail**: for `ω` in the cell, `|k| ≤ c₀/h`, `0 < h ≤ 1`, `d < r ≤ N` and `0 ≤ b_q ≤ C(1+|(ω-k)_q|)^{-N}`
(`q ≠ 0`), `Σ_{q≠0}b_q` converges and is at most `C(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
theorem tail_als_le {h r N C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N) (hC : 0 ≤ C)
    {ω k : Fin d → ℝ} (hω : ω ∈ P.cell h) (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h)
    (b : (Fin d → ℤ) → ℝ) (hb0 : ∀ q, 0 ≤ b q)
    (hb : ∀ q, q ≠ 0 → b q ≤ C * (1 + ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) ^ (-N)) :
    Summable (fun q => if q = 0 then 0 else b q) ∧
    ∑' q, (if q = 0 then 0 else b q) ≤
      C * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  set c₀ := π / (2 * √(frob P.Bᵀ)) / h with hc₀
  have hF := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
  have hc0 : 0 < c₀ := by positivity
  set y : E := WithLp.toLp 2 (ω - k)
  set z : (Fin d → ℤ) → ℝ := fun q => (1 + ‖y + P.dualE h q‖) ^ (-r)
  have hz0 : ∀ q, 0 ≤ z q := fun q => by positivity
  have hK0 : 0 ≤ √(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d :=
    mul_nonneg (by positivity) (GaussianLean.foldOneConst_nonneg zero_le_one)
  obtain ⟨hzs, hzt⟩ := summable_tsum_le_of_ennreal hz0 hK0 (P.tsum_dualE_rpow_le hh hh1 hr y)
  have hy : ∀ q, (WithLp.toLp 2 (P.als h (ω - k) q) : E) = y + P.dualE h q := fun q => P.toLp_als h _ q
  have hterm : ∀ q, (if q = 0 then 0 else b q) ≤ C * c₀ ^ (-(N - r)) * z q := by
    intro q
    by_cases hq : q = 0
    · rw [ite_eq_left hq]; have := hz0 q; positivity
    rw [ite_eq_right hq]
    refine (hb q hq).trans ?_
    have hfar := P.norm_als_sub_ge hh hω hk hq
    rw [hy] at hfar ⊢
    set t := 1 + ‖y + P.dualE h q‖
    have ht : c₀ ≤ t := by simp only [t]; linarith
    have ht0 : 0 < t := hc0.trans_le ht
    have e : t ^ (-N) = t ^ (-(N - r)) * t ^ (-r) := by
      rw [← Real.rpow_add ht0]; ring_nf
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (hz0 q)
    exact Real.rpow_le_rpow_of_nonpos hc0 ht (by linarith)
  have hsum : Summable (fun q => if q = 0 then 0 else b q) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> simp [hb0]) hterm (hzs.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' q, (if q = 0 then 0 else b q) ≤ ∑' q, C * c₀ ^ (-(N - r)) * z q :=
        hsum.tsum_le_tsum hterm (hzs.mul_left _)
    _ = C * c₀ ^ (-(N - r)) * ∑' q, z q := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hzt (by positivity)

/-- **Only the alias `q = 0` matters**: for `HasSum g S` with `‖g_q‖ ≤ C(1+|(ω-k)_q|)^{-N}` (`q ≠ 0`), `ω` in the cell,
`|k| ≤ c₀/h`, `‖S - g_0‖ ≤ C(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
theorem hasSum_sub_zero_le {h r N C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N) (hC : 0 ≤ C)
    {ω k : Fin d → ℝ} (hω : ω ∈ P.cell h) (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h)
    {g : (Fin d → ℤ) → ℂ} {S : ℂ} (hS : HasSum g S)
    (hg : ∀ q, q ≠ 0 → ‖g q‖ ≤ C * (1 + ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) ^ (-N)) :
    ‖S - g 0‖ ≤ C * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  classical
  have h1 : HasSum (fun q => g q - if q = 0 then g 0 else 0) (S - g 0) :=
    hS.sub (hasSum_ite_eq 0 (g 0))
  have e : (fun q => g q - if q = 0 then g 0 else 0) = fun q => if q = 0 then 0 else g q := by
    funext q; by_cases hq : q = 0 <;> simp [hq]
  rw [e] at h1
  obtain ⟨hs, ht⟩ := P.tail_als_le hh hh1 hr hrN hC hω hk (fun q => ‖g q‖) (fun q => norm_nonneg _) hg
  have hn : (fun q => ‖if q = 0 then (0 : ℂ) else g q‖) = fun q => if q = 0 then 0 else ‖g q‖ := by
    funext q; by_cases hq : q = 0 <;> simp [hq]
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (by rw [hn]; exact hs)).trans ?_
  rw [hn]; exact ht

/-- `(c₀/h)^{-(N-r)} = c₀^{-(N-r)}h^{N-r}`: the alias tail is `O(h^{N-r})`. -/
lemma rpow_c0_eq {c₀ h s : ℝ} (hc : 0 < c₀) (hh : 0 < h) : (c₀ / h) ^ (-s) = c₀ ^ (-s) * h ^ s := by
  rw [Real.div_rpow hc.le hh.le, Real.rpow_neg hh.le, div_inv_eq_mul]

/-- **The tapered fibre is its `q = 0` alias up to `O(h^{N-r})`**: with `c = Σ_λχ(t_λ)e^{-i⟨ω-k,hBλ⟩}` the fibre
coefficient of `taper_fibre`, for `ω` in the cell, `|k| ≤ c₀/h`, `0 < h ≤ 1`, `d < r ≤ N`, `‖𝓕χ(ξ)‖ ≤ C_χ(1+|ξ|)^{-N}`:
`‖h^d|det B|·c - e^{-i⟨hx_{r₀},-(ω-k)⟩}𝓕χ(-(ω-k))‖ ≤ C_χ(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
theorem taper_fibre_approx {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    (r₀ : Fin p) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N) (hg : Decay χ N)
    (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    {ω k : Fin d → ℝ} (hω : ω ∈ P.cell h) (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) :
    ‖((h ^ d * |P.B.det| : ℝ) : ℂ) * (∑' l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
        Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E),
          WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) * Complex.I))) -
      Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) * Complex.I)) *
        angFT χ (-WithLp.toLp 2 (ω - k))‖ ≤
      Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  have hS := P.hasSum_poisson_sublattice hh r₀ hc hN hg ⟨Cχ, hCχ, hF⟩ (ω - k)
  have h0 := P.hasSum_sub_zero_le hh hh1 hr hrN hCχ hω hk hS ?_
  · simpa only [P.als_zero] using h0
  intro q _
  rw [norm_mul]
  have hu : ‖Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E),
      -WithLp.toLp 2 (P.als h (ω - k) q)⟫ : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul]
  refine (hF _).trans_eq ?_
  rw [norm_neg]

end MLEJets.Periodic.PerPattern
