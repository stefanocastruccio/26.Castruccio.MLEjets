import MLEJets.Bridge.P1CorVerifyPeriodicPoissonMat
import MLEJets.Bridge.P1CorVerifyPeriodicLower

/-!
# `cor:verify`(b), periodic designs, part 15: the fibres of the tapered vectors (Poisson over `hΛ`)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-467): the tapered vectors on sublattice `r`,
`a^{k,r}_t = χ(t)e^{ik·hλ}` for `t = h(x_r + λ)`, `0` elsewhere; "by Poisson summation over `hΛ`" their fibres are
`φ_{k,r}(ω) = (h^d|det B|)^{-1}Σ_qe^{i⟨hx_r,(ω-k)_q⟩}𝓕χ(-(ω-k)_q)e_r`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* `sum_cf_sublattice`: a coefficient vector supported on sublattice `r₀` has fibre `(Σ_ja_je^{-iω·hBλ_j})e_{r₀}`;
* `sum_design_eq_tsum`: on a design containing every point of `h(x_{r₀} + Λ)` in the support of `χ` (once), the
  design sum is the full lattice sum;
* **`taper_fibre`**: the fibre of the tapered vector, `h^d|det B|·φ_{k,r₀}(ω) = Σ_qe^{…}𝓕χ(-(ω-k)_q)·e_{r₀}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A coefficient vector supported on sublattice `r₀` has fibre `(Σ_ja_je^{-iω·hBλ_j})e_{r₀}`. -/
lemma sum_cf_sublattice (h : ℝ) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (r₀ : Fin p)
    (a : Fin n → ℂ) (ha : ∀ j, r j ≠ r₀ → a j = 0) (ω : Fin d → ℝ) :
    ∑ j, a j • P.cf h (r j) (lam j) ω = Pi.single r₀ (∑ j, a j *
      Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec (lam j))) : ℝ) : ℂ)))) := by
  classical
  ext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cf, Pi.single_apply]
  by_cases hs : s = r₀
  · subst hs
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : s = r j
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ha j (Ne.symm hj), zero_mul, zero_mul]
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : s = r j
    · rw [ha j (hj ▸ hs), zero_mul]
    · rw [ite_eq_right hj, mul_zero]

/-- On a design containing every point of the sublattice `h(x_{r₀} + Λ)` where `F ≠ 0`, each once, the design sum
over the sublattice is the full lattice sum. -/
lemma sum_design_eq_tsum {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (r₀ : Fin p)
    (F : (Fin d → ℤ) → ℂ) (hcov : ∀ l, F l ≠ 0 → ∃ j, r j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, r i = r₀ → r j = r₀ → lam i = lam j → i = j) :
    ∑ j ∈ Finset.univ.filter (fun j => r j = r₀), F (lam j) = ∑' l, F l := by
  classical
  set S := Finset.univ.filter (fun j => r j = r₀)
  rw [tsum_eq_sum (s := S.image lam) (fun l hl => ?_)]
  · rw [Finset.sum_image fun i hi j hj hij =>
      hinj i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij]
  · by_contra hne
    obtain ⟨j, hj, rfl⟩ := hcov l hne
    exact hl (Finset.mem_image_of_mem lam (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))

/-- **The fibre of a tapered vector, by Poisson summation over `hΛ`**: for the tapered vector on sublattice `r₀`,
`a_j = χ(t_j)e^{ik·hBλ_j}` if `r_j = r₀` and `0` otherwise, on a design containing every point of `h(x_{r₀} + Λ)` in the
support of `χ` (each once), the fibre is `Σ_ja_jc_j(ω) = c·e_{r₀}` with `c = Σ_λχ(t_λ)e^{-i⟨ω-k,hBλ⟩}` and
`h^d|det B|·c = Σ_qe^{-i⟨hx_{r₀},-(ω-k)_q⟩}𝓕χ(-(ω-k)_q)` (`(ω-k)_q` the aliases of `ω - k`). -/
theorem taper_fibre {h : ℝ} (hh : 0 < h) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (r₀ : Fin p)
    {χ : E → ℂ} (hc : Continuous χ) {N : ℝ} (hN : (d : ℝ) < N) (hg : Decay χ N) (hF : Decay (angFT χ) N)
    (hcov : ∀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, r j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, r i = r₀ → r j = r₀ → lam i = lam j → i = j) (k ω : Fin d → ℝ) :
    ∑ j, (if r j = r₀ then χ (WithLp.toLp 2 (P.tpt h (r j) (lam j))) *
        Complex.exp (Complex.I * ((k ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec (lam j))) : ℝ) : ℂ)) else 0) •
        P.cf h (r j) (lam j) ω =
      Pi.single r₀ (∑' l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
        Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E), WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) *
          Complex.I))) ∧
    HasSum (fun q : Fin d → ℤ =>
        Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (P.als h (ω - k) q)⟫ : ℝ) : ℂ) *
          Complex.I)) * angFT χ (-WithLp.toLp 2 (P.als h (ω - k) q)))
      ((h ^ d * |P.B.det| : ℝ) * ∑' l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
        Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E), WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) *
          Complex.I))) := by
  classical
  refine ⟨?_, P.hasSum_poisson_sublattice hh r₀ hc hN hg hF (ω - k)⟩
  rw [P.sum_cf_sublattice h r lam r₀ _ (fun j hj => ite_eq_right hj) ω]
  congr 1
  set F : (Fin d → ℤ) → ℂ := fun l => χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
    Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E), WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) *
      Complex.I))
  have hcov' : ∀ l, F l ≠ 0 → ∃ j, r j = r₀ ∧ lam j = l := fun l hl =>
    hcov l (left_ne_zero_of_mul hl)
  rw [← sum_design_eq_tsum r lam r₀ F hcov' hinj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : r j = r₀
  · rw [ite_eq_left hj, ite_eq_left hj, hj]
    simp only [F, mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    rw [inner_toLp_dot, sub_dotProduct]
    push_cast; ring
  · rw [ite_eq_right hj, ite_eq_right hj, zero_mul]

end MLEJets.Periodic.PerPattern
