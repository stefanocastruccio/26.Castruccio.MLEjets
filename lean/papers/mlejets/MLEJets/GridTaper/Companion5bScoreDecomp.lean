import MLEJets.GridTaper.Companion5bDeltaMu
/-!
# Companion Theorem 5(b), score half of HS0, step (a): the exact decomposition of `ŝ^{c₀}(β̃) - s^e`

(supplement `app:unknownbeta`, Proposition `onestep`, step (a).)

With `b = β̃`, `μ̃ = μ̃(b)`, `g_k = ∇m_k(μ̃, b)` (`gT`), `ν_k = B_0(k;β)/B_0(k;b)`, the oracle residual
`e_k = Z_k(β) - a_k(β)ᵀμ`, the second-order Taylor remainder
`R_k = ∑_i μ_i{B_i(β) - B_i(b) - (β-b)∂_βB_i(b)}/B_0(b)` and the pilot-`μ` term
`L_k = (β-b)∑_i(μ̃_i - μ_i)∂_βB_i(b)/B_0(b)`:

* `resid_decomp` (scalar): `Z_k(b) - g_kᵀ(μ, β-b) = ν_k e_k + R_k - L_k`;
* **`scT0_sub_sE_eq`** (exact): `ŝ^{c₀}(b) - s^e = D^{-1/2}∑_k e_k(ν_kQ(c₀)g_k - a^e_k) + D^{-1/2}∑_k(R_k - L_k)Q(c₀)g_k`.

The first sum is the fluctuation/bias term of the paper's step (d) (`e_k = (I_k - EI_k)/B_0 + ϱ_k`), the second the
deterministic-given-`(b, μ̃)` remainders of step (c).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- `ν_k = B_0(k;β)/B_0(k;b)`. -/
def nuK (N : ℕ) (b : ℝ) (m : Fin d → ℤ) : ℝ := Bh D bβ N β 0 m / Bh D bβ N b 0 m

/-- The oracle residual `e_k = Z_k(β) - a_k(β)ᵀμ`. -/
def eK (N : ℕ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ) : ℝ :=
  Zk D bβ N β y m - aE D bβ N μ β m ⬝ᵥ snoc μ 0

/-- The second-order Taylor remainder `R_k = ∑_i μ_i{B_i(β) - B_i(b) - (β-b)∂_βB_i(b)}/B_0(b)`. -/
def remK (N : ℕ) (b : ℝ) (m : Fin d → ℤ) : ℝ :=
  ∑ i, μ i * (Bh D bβ N β i m - Bh D bβ N b i m - (β - b) * dBh D bβ N b i m) / Bh D bβ N b 0 m

/-- The pilot-`μ` term `L_k = (β-b)∑_i(μ̃_i - μ_i)∂_βB_i(b)/B_0(b)`. -/
def pilK (N : ℕ) (b : ℝ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ) : ℝ :=
  (β - b) * ∑ i, (muTilde D bβ N b y i - μ i) * dBh D bβ N b i m / Bh D bβ N b 0 m

end Defs

variable {D : GridDesign d J} {bβ : ℝ → Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}

/-- `gradm ⬝ (v, x) = ∑_i (B_i/B_0) v_i + x·∑_i μ̃_i ∂_βB_i/B_0`. -/
lemma gradm_dot_snoc (N : ℕ) (μt v : Fin (J + 1) → ℝ) (b x : ℝ) (m : Fin d → ℤ) :
    gradm D bβ N μt b m ⬝ᵥ snoc v x =
      ∑ i, Bh D bβ N b i m / Bh D bβ N b 0 m * v i + (∑ i, μt i * dBh D bβ N b i m / Bh D bβ N b 0 m) * x := by
  simp only [gradm, dotProduct, Fin.sum_univ_castSucc, snoc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **The residual decomposition** (scalar, exact): `Z_k(b) - g_kᵀ(μ, β-b) = ν_k e_k + R_k - L_k`. -/
lemma resid_decomp (N : ℕ) (b : ℝ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ)
    (hb : Bh D bβ N b 0 m ≠ 0) (hβ : Bh D bβ N β 0 m ≠ 0) :
    Zk D bβ N b y m - gT D bβ N b y m ⬝ᵥ snoc μ (β - b) =
      nuK D bβ β N b m * eK D bβ μ β N y m + remK D bβ μ β N b m - pilK D bβ μ β N b y m := by
  simp only [gT, gradm_dot_snoc, nuK, eK, remK, pilK, aE_dot_snoc, Zk]
  set I := Complex.normSq (coefVal (D.w N m) y)
  set B0b := Bh D bβ N b 0 m
  set B0 := Bh D bβ N β 0 m
  set μt := muTilde D bβ N b y
  have ha : (withBasis D (bβ β)).a N m ⬝ᵥ μ = ∑ i, Bh D bβ N β i m / B0 * μ i := rfl
  rw [ha]
  have h1 : (∑ i, Bh D bβ N β i m / B0 * μ i) * (B0 / B0b) = ∑ i, μ i * Bh D bβ N β i m / B0b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have h2 : ∑ i, μ i * (Bh D bβ N β i m - Bh D bβ N b i m - (β - b) * dBh D bβ N b i m) / B0b =
      ∑ i, μ i * Bh D bβ N β i m / B0b - ∑ i, Bh D bβ N b i m / B0b * μ i -
        (β - b) * ∑ i, μ i * dBh D bβ N b i m / B0b := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, (μt i - μ i) * dBh D bβ N b i m / B0b =
      ∑ i, μt i * dBh D bβ N b i m / B0b - ∑ i, μ i * dBh D bβ N b i m / B0b := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : B0 / B0b * (I / B0) = I / B0b := by field_simp
  rw [h2, h3]
  linear_combination h1 - h4

lemma smul_decomp {n : ℕ} (e ν R L : ℝ) (u v : Fin n → ℝ) :
    (ν * e + R - L) • u - e • v = e • (ν • u - v) + (R - L) • u := by
  module

/-- **Step (a): the exact decomposition of the score half.**
`ŝ^{c₀}(b) - s^e = D^{-1/2}∑_k e_k(ν_kQ(c₀)g_k - a^e_k) + D^{-1/2}∑_k(R_k - L_k)Q(c₀)g_k`. -/
theorem scT0_sub_sE_eq (N : ℕ) (b : ℝ) (y : Fin (D.n N) → ℝ)
    (hb : ∀ m ∈ D.K N, Bh D bβ N b 0 m ≠ 0) (hβ : ∀ m ∈ D.K N, Bh D bβ N β 0 m ≠ 0) :
    scT0 D bβ μ β N b y - sE D bβ μ β N y =
      invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N, eK D bβ μ β N y m •
          (nuK D bβ β N b m • (Qc (cTrue D μ N) *ᵥ gT D bβ N b y m) - aE D bβ N μ β m) +
      invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N, (remK D bβ μ β N b m - pilK D bβ μ β N b y m) •
          (Qc (cTrue D μ N) *ᵥ gT D bβ N b y m) := by
  unfold scT0 sE
  rw [← mulVec_sub, ← mulVec_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [resid_decomp N b y m (hb m hm) (hβ m hm)]
  exact smul_decomp _ _ _ _ _ _

end Microergodic.C5b
