import MLEJets.GridTaper.Companion5bHSsRem2
/-!
# Companion Theorem 5(b), HSs, step (d): the exact split of the fluctuation term

(supplement `app:unknownbeta`, Proposition `onestep`, step (d).)

With `w_k(b) = ν_k(b)Q(c₀)∇m_k(μ, b) - a^e_k` (deterministic in `b`, `w_k(β) = 0`) and
`ρ_ik(b) = ∂_βB_i(k;b)/B_0(k;b)`:

* `Qc_gT_eq`: `Q(c)g_k = Q(c)∇m_k(μ, b) + (∑_i(μ̃_i-μ_i)ρ_ik(b))e_β`;
* `wK_true`: `w_k(β) = 0`;
* **`flucT_eq`** (exact): `flucT(b) = D^{-1/2}∑_k e_k w_k(b) + e_β·D_ββ^{-1/2}∑_k e_kν_k(b)∑_i(μ̃_i-μ_i)ρ_ik(b)`.

The first term is a `b`-indexed linear statistic of the residuals vanishing at `b = β` (Taylor in `b`: centred
variance bound for the first derivative at `β`, sup bound for the second); the second is
`∑_i [D_ii^{1/2}(μ̃_i-μ_i)]·[D_ββ^{-1/2}D_ii^{-1/2}∑_k e_kν_kρ_ik]` (`muRate_of_score` rate times a centred sum).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- `w_k(b) = ν_k(b)Q(c₀)∇m_k(μ, b) - a^e_k`. -/
def wK (N : ℕ) (b : ℝ) (m : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  nuK D bβ β N b m • (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ b m) - aE D bβ N μ β m

/-- The `μ̃`-part `∑_i(μ̃_i - μ_i)∂_βB_i(k;b)/B_0(k;b)` of the last regressor. -/
def muPart (N : ℕ) (b : ℝ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ) : ℝ :=
  ∑ i, (muTilde D bβ N b y i - μ i) * dBh D bβ N b i m / Bh D bβ N b 0 m

end Defs

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `Q(c)g_k = Q(c)∇m_k(μ, b) + (∑_i(μ̃_i-μ_i)ρ_ik(b))e_β`. -/
lemma Qc_gT_eq (c : ℝ) (N : ℕ) (b : ℝ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ) :
    Qc c *ᵥ gT D bβ N b y m = Qc c *ᵥ gradm D bβ N μ b m +
      Pi.single (M := fun _ : Fin (J + 2) => ℝ) (Fin.last (J + 1)) (muPart D bβ μ N b y m) := by
  funext l
  rw [Pi.add_apply, Qc_mulVec_apply, Qc_mulVec_apply]
  have h0 : (0 : Fin (J + 2)) = Fin.castSucc 0 := rfl
  induction l using Fin.lastCases with
  | last =>
    simp only [gT, gradm, snoc, h0, Fin.snoc_castSucc, Fin.snoc_last, ite_true, Pi.single_eq_same, muPart]
    have : ∑ j, muTilde D bβ N b y j * dBh D bβ N b j m / Bh D bβ N b 0 m =
        ∑ j, μ j * dBh D bβ N b j m / Bh D bβ N b 0 m +
          ∑ i, (muTilde D bβ N b y i - μ i) * dBh D bβ N b i m / Bh D bβ N b 0 m := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  | cast i =>
    have hne : (Fin.castSucc i : Fin (J + 2)) ≠ Fin.last (J + 1) := Fin.castSucc_ne_last i
    simp [hne, gT, gradm, snoc, Fin.snoc_castSucc]

/-- `w_k(β) = 0` (`B_0 > 0` under the model, `Qc_gradm_true_eq`). -/
lemma wK_true (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (N : ℕ) (m : Fin d → ℤ) :
    wK D bβ μ β N β m = 0 := by
  have hB : Bh D bβ N β 0 m ≠ 0 := (Mo.positivity.B0_pos N m).ne'
  funext l
  simp only [wK, nuK, div_self hB, one_smul, Pi.sub_apply, Pi.zero_apply, Qc_gradm_true_eq Mo N m l, sub_self]

/-- **The exact split of the fluctuation term**:
`flucT(b) = D^{-1/2}∑_k e_k w_k(b) + e_β·D_ββ^{-1/2}∑_k e_kν_k(b)∑_i(μ̃_i-μ_i)ρ_ik(b)`. -/
theorem flucT_eq (N : ℕ) (b : ℝ) (y : Fin (D.n N) → ℝ) :
    flucT D bβ μ β N b y = invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N, eK D bβ μ β N y m • wK D bβ μ β N b m +
      Pi.single (M := fun _ : Fin (J + 2) => ℝ) (Fin.last (J + 1))
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
          ∑ m ∈ D.K N, eK D bβ μ β N y m * nuK D bβ β N b m * muPart D bβ μ N b y m) := by
  have e1 : ∀ m, eK D bβ μ β N y m • (nuK D bβ β N b m • (Qc (cTrue D μ N) *ᵥ gT D bβ N b y m) -
      aE D bβ N μ β m) = eK D bβ μ β N y m • wK D bβ μ β N b m +
        Pi.single (M := fun _ : Fin (J + 2) => ℝ) (Fin.last (J + 1))
          (eK D bβ μ β N y m * nuK D bβ β N b m * muPart D bβ μ N b y m) := by
    intro m
    rw [Qc_gT_eq (μ := μ), wK, smul_add]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  unfold flucT
  rw [Finset.sum_congr rfl fun m _ => e1 m, Finset.sum_add_distrib, mulVec_add]
  congr 1
  funext l
  simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.single_apply]
  split_ifs with hl
  · subst hl; rfl
  · simp
/-- **Variance of a linear statistic of the periodogram** (Isserlis + Schur test with the `lem:loc` row sums):
`Var ∑_k c_k|X_k|² ≤ 4ρ∑_k(c_kv_k)²`, `v_k = E|X_k|²`. -/
theorem var_lin_pgram_le {n : ℕ} {ι : Type*} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (K : Finset ι)
    (w : ι → Fin n → ℂ) (c : ι → ℝ) {ρ : ℝ} (hv : ∀ k ∈ K, 0 < coefVar S w k)
    (hrow : ∀ k ∈ K, locRowSum S w K k ≤ ρ) :
    Var[fun x => ∑ k ∈ K, c k * Complex.normSq (coefVal (w k) x.ofLp); multivariateGaussian 0 S] ≤
      4 * (ρ * ∑ k ∈ K, (c k * coefVar S w k) ^ 2) := by
  have hST : Sᵀ = S := hS.1
  rw [variance_sum_normSq_coefVal hS]
  have hC : ∀ k l, ‖coefCov S (w l) (w k)‖ = ‖coefCov S (w k) (w l)‖ := fun k l => by
    rw [← Complex.norm_conj (coefCov S (w k) (w l))]
    congr 1
    simp only [coefCov, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    have : S u t = S t u := by rw [← transpose_apply S u t, hST]
    rw [this]; ring
  have hP : ∀ k l, coefPCov S (w l) (w k) = coefPCov S (w k) (w l) := fun k l => by
    simp only [coefPCov]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    have : S u t = S t u := by rw [← transpose_apply S u t, hST]
    rw [this]; ring
  set W : ι → ι → ℝ := fun k l =>
    (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) / Real.sqrt (coefVar S w k * coefVar S w l)
  have hW0 : ∀ k l, 0 ≤ W k l := fun k l => by positivity
  have hWs : ∀ k l, W k l = W l k := fun k l => by
    simp only [W]; rw [hC k l, hP k l, mul_comm (coefVar S w l)]
  have hterm : ∀ k ∈ K, ∀ l ∈ K, c k * c l * (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2) ≤
      4 * (|c k * coefVar S w k| * |c l * coefVar S w l| * W k l) := by
    intro k hk l hl
    have hvk := hv k hk
    have hvl := hv l hl
    set sq := Real.sqrt (coefVar S w k * coefVar S w l)
    have hs : 0 < sq := Real.sqrt_pos.2 (mul_pos hvk hvl)
    have hs2 : sq * sq = coefVar S w k * coefVar S w l := Real.mul_self_sqrt (mul_pos hvk hvl).le
    have h1 := norm_coefCov_le hS w k l
    have h2 := norm_coefPCov_le hS w k l
    have hX : ‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2 ≤
        4 * sq * (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) := by
      nlinarith [norm_nonneg (coefCov S (w k) (w l)), norm_nonneg (coefPCov S (w k) (w l))]
    have hX0 : 0 ≤ ‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2 := by positivity
    have hcc : c k * c l ≤ |c k| * |c l| := by rw [← abs_mul]; exact le_abs_self _
    have eW : 4 * (|c k * coefVar S w k| * |c l * coefVar S w l| * W k l) =
        |c k| * |c l| * (4 * sq * (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖)) := by
      simp only [W]
      rw [abs_mul, abs_mul, abs_of_pos hvk, abs_of_pos hvl]
      field_simp
      linear_combination (-(|c k| * |c l| * (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖))) * hs2
    rw [eW]
    calc c k * c l * (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2)
        ≤ |c k| * |c l| * (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcc hX0
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  calc ∑ k ∈ K, ∑ l ∈ K, c k * c l * (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2)
      ≤ ∑ k ∈ K, ∑ l ∈ K, 4 * (|c k * coefVar S w k| * |c l * coefVar S w l| * W k l) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hterm k hk l hl
    _ = 4 * ∑ k ∈ K, ∑ l ∈ K, |c k * coefVar S w k| * |c l * coefVar S w l| * W k l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ ≤ 4 * (ρ * ∑ k ∈ K, (c k * coefVar S w k) ^ 2) := by
        gcongr
        exact sum_mul_mul_le_schur K (fun k => c k * coefVar S w k) W hW0 hWs fun k hk => hrow k hk

end Microergodic.C5b
