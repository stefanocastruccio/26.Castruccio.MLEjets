import MLEJets.GridTaper.Companion5bOracleE
/-!
# Companion Theorem 5(b), conclusion (3): the one Gauss–Newton step is a least-squares fit

(supplement `app:unknownbeta`, "The estimator" and Proposition `onestep`, step (a).)

At `θ̃ = (μ̃, β̃)` the model value is `m_k(θ̃) = ∇m_k(θ̃)ᵀ(μ̃, 0)` (the `β`-coordinate of `∇m_k` does not enter), so the
Gauss–Newton step started at `θ̃` is the least-squares fit of `Z_k` on the random regressors `∇m_k(θ̃)`, shifted by
`β̃` in the last coordinate (`gnStep_eq_lsPgram`):

  `θ̂ = (0, …, 0, β̃) + 𝓗(θ̃)⁻¹ ∑_k ∇m_k(θ̃) Z_k`   (whenever `𝓗(θ̃)` is invertible).

This is exact, for every pilot value. Combined with the extended CLT at the truth (`oracleE_clt`), what is left for
conclusion (3) is the comparison of this fit (regressors `∇m_k(θ̃)`, weights `B^h_0(k;β̃)`) with the oracle fit
(regressors `a^e_k`, weights `B^h_0(k;β)`): steps (b)–(d) of Proposition `onestep`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

lemma vecMulVec_self_mulVec {p : ℕ} (g c : Fin p → ℝ) : vecMulVec g g *ᵥ c = (g ⬝ᵥ c) • g := by
  ext i
  simp only [mulVec, vecMulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `H c = ∑_k (g_kᵀc) g_k` for `H = ∑_k g_k g_kᵀ`. -/
lemma gramOn_mulVec {ι : Type*} {p : ℕ} (K : Finset ι) (g : ι → Fin p → ℝ) (c : Fin p → ℝ) :
    gramOn K g *ᵥ c = ∑ k ∈ K, (g k ⬝ᵥ c) • g k := by
  rw [gramOn, sum_mulVec]
  exact Finset.sum_congr rfl fun k _ => vecMulVec_self_mulVec _ _

/-- **A Gauss–Newton step from a point `c` of a linear model is the least-squares fit**:
`c + H⁻¹∑_k g_k(z_k - g_kᵀc) = H⁻¹∑_k g_k z_k` when `H = ∑_k g_k g_kᵀ` is invertible. -/
lemma gn_from_linear {ι : Type*} {p : ℕ} (K : Finset ι) (g : ι → Fin p → ℝ) (z : ι → ℝ) (c : Fin p → ℝ)
    (hH : IsUnit (gramOn K g).det) :
    c + (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, (z k - g k ⬝ᵥ c) • g k = (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, z k • g k := by
  have e : ∑ k ∈ K, (z k - g k ⬝ᵥ c) • g k = ∑ k ∈ K, z k • g k - gramOn K g *ᵥ c := by
    rw [gramOn_mulVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_smul _ _ _
  rw [e, mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]
  abel

lemma snoc_sub_snoc (v v' : Fin (J + 1) → ℝ) (x x' : ℝ) : snoc v x - snoc v' x' = snoc (v - v') (x - x') := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snoc_last]
  · simp [snoc_castSucc]

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ)

/-- `m_k(μ', β̃) = ∇m_k(θ̃)ᵀ(μ', 0)` (at the pilot `β̃` the `β`-direction of `∇m_k` is not used). -/
lemma mk_eq_gradm_dot (N : ℕ) (μt μ' : Fin (J + 1) → ℝ) (βt : ℝ) (m : Fin d → ℤ) :
    mk D bβ N βt μ' βt m = gradm D bβ N μt βt m ⬝ᵥ snoc μ' 0 := by
  rw [gradm, snoc_dot_snoc_zero, mk, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Step (a), exact form**: `θ̂ = (0, …, 0, β̃) + 𝓗(θ̃)⁻¹ ∑_k ∇m_k(θ̃) Z_k` — the one-step estimator is the
least-squares fit of `Z_k = |X^h_k|²/B^h_0(k;β̃)` on the regressors `∇m_k(θ̃)`, shifted by `β̃`. -/
theorem gnStep_eq_lsPgram (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ)
    (hH : IsUnit (gramOn (D.K N) (gradm D bβ N (muTilde D bβ N βt y) βt)).det) :
    gnStep D bβ N βt y = snoc 0 βt +
      lsPgram (D.K N) (D.w N) (gradm D bβ N (muTilde D bβ N βt y) βt) (fun m => Bh D bβ N βt 0 m) y := by
  set μt := muTilde D bβ N βt y
  set g := gradm D bβ N μt βt
  have hm : ∀ m, mk D bβ N βt μt βt m = g m ⬝ᵥ snoc μt 0 := fun m => mk_eq_gradm_dot D bβ N μt μt βt m
  have hgn := gn_from_linear (D.K N) g (fun m => Zk D bβ N βt y m) (snoc μt 0) hH
  have hs : snoc μt βt = snoc μt 0 + snoc 0 βt := by
    rw [← sub_eq_iff_eq_add, snoc_sub_snoc]; simp
  rw [gnStep, lsPgram]
  simp only [← hm] at hgn
  rw [hs, add_comm (snoc μt 0) (snoc 0 βt), add_assoc, hgn]
  rfl

/-- **Normalized least-squares error**: for `H` invertible and a positive diagonal `δ`,
`δ^{1/2}(H⁻¹s - b) = (δ^{-1/2}Hδ^{-1/2})⁻¹ δ^{-1/2}(s - Hb)`. -/
lemma ls_normalized_error {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (hH : IsUnit H.det) (δ : Fin p → ℝ)
    (hδ : ∀ j, 0 < δ j) (s b : Fin p → ℝ) :
    diagonal (fun j => Real.sqrt (δ j)) *ᵥ (H⁻¹ *ᵥ s - b) =
      (diagonal (fun j => (Real.sqrt (δ j))⁻¹) * H * diagonal (fun j => (Real.sqrt (δ j))⁻¹))⁻¹ *ᵥ
        (diagonal (fun j => (Real.sqrt (δ j))⁻¹) *ᵥ (s - H *ᵥ b)) := by
  have hs : ∀ j, Real.sqrt (δ j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (hδ j)).ne'
  have hDD : diagonal (fun j => Real.sqrt (δ j)) * diagonal (fun j => (Real.sqrt (δ j))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; simp [hs j]
  rw [← normalized_inv H hH δ hδ, mulVec_mulVec, Matrix.mul_assoc _ (diagonal _) (diagonal _), hDD,
    Matrix.mul_one, ← mulVec_mulVec, mulVec_sub H⁻¹, mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]

/-- **The one-step error in score form** (step (a) of Proposition `onestep`, exact): for any positive diagonal
normalization `δ` (e.g. `D^e_N`),
`δ^{1/2}(θ̂ - θ) = (δ^{-1/2}𝓗δ^{-1/2})⁻¹ δ^{-1/2} ∑_k ∇m_k(θ̃){Z_k - ∇m_k(θ̃)ᵀ(μ, β - β̃)}`,
`𝓗 = 𝓗(θ̃) = ∑_k ∇m_k(θ̃)∇m_k(θ̃)ᵀ`. -/
theorem gnStep_score_form (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ)
    (hH : IsUnit (gramOn (D.K N) (gradm D bβ N (muTilde D bβ N βt y) βt)).det)
    (δ : Fin (J + 2) → ℝ) (hδ : ∀ j, 0 < δ j) (μ : Fin (J + 1) → ℝ) (β : ℝ) :
    diagonal (fun j => Real.sqrt (δ j)) *ᵥ (gnStep D bβ N βt y - snoc μ β) =
      (diagonal (fun j => (Real.sqrt (δ j))⁻¹) * gramOn (D.K N) (gradm D bβ N (muTilde D bβ N βt y) βt) *
          diagonal (fun j => (Real.sqrt (δ j))⁻¹))⁻¹ *ᵥ
        (diagonal (fun j => (Real.sqrt (δ j))⁻¹) *ᵥ
          ∑ m ∈ D.K N, (Zk D bβ N βt y m - gradm D bβ N (muTilde D bβ N βt y) βt m ⬝ᵥ snoc μ (β - βt)) •
            gradm D bβ N (muTilde D bβ N βt y) βt m) := by
  set g := gradm D bβ N (muTilde D bβ N βt y) βt
  have e1 : gnStep D bβ N βt y - snoc μ β =
      (gramOn (D.K N) g)⁻¹ *ᵥ ∑ m ∈ D.K N, Zk D bβ N βt y m • g m - snoc μ (β - βt) := by
    rw [gnStep_eq_lsPgram D bβ N βt y hH]
    have : snoc μ β = snoc 0 βt + snoc μ (β - βt) := by
      rw [← sub_eq_iff_eq_add', snoc_sub_snoc]; simp
    have hZ : lsPgram (D.K N) (D.w N) g (fun m => Bh D bβ N βt 0 m) y =
        (gramOn (D.K N) g)⁻¹ *ᵥ ∑ m ∈ D.K N, Zk D bβ N βt y m • g m := rfl
    rw [this, hZ]
    abel
  have e2 : ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • g m =
      ∑ m ∈ D.K N, Zk D bβ N βt y m • g m - gramOn (D.K N) g *ᵥ snoc μ (β - βt) := by
    rw [gramOn_mulVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_smul _ _ _
  rw [e1, e2]
  exact ls_normalized_error _ hH δ hδ _ _

end Microergodic.C5b
