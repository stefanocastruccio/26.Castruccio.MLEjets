import MLEJets.Bridge.ThmLkMainPaper_57e
import MLEJets.Bridge.ConvSubGen_56n
noncomputable section
set_option autoImplicit false
namespace RvL2
open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets MLEJets.Bridge MLEJets.Shared56b
variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`thm:lk-main`(a), last sentence**: local asymptotic minimax theorem for EVERY estimator and convolution theorem for
every regular estimator (no joint convergence), along every subsequence with `Γₙ → Γ`; and the same at `(ϑ₀,η)`, (c4). -/
theorem lk_main_bounds (h : LkLoc_56e C R V) :
    (LamMinimaxAt C.toExper C.η₀ ∧ ConvSub_56b C.toExper C.η₀) ∧
    ∀ η, LkNuis_C_56e C R η → LamMinimaxAt C.toExper η ∧ ConvSub_56b C.toExper η :=
  ⟨⟨lamMinimaxAt_η₀_of_cov C.isCovExper_toExper h.gaussCond0, Rv56L.convSub_η₀_of_cov C.isCovExper_toExper h.gaussCond0⟩,
   fun _ hη => ⟨lamMinimaxAt_of_nuisCondEigen C.isCovExper_toExper (hη.condEigen h),
     Rv56L.convSub_of_nuisCondEigen C.isCovExper_toExper (hη.condEigen h)⟩⟩

/-- (c1), "in particular": the eigenvalues of `Γₙ(η)` lie in `[c/2, 2C]` for large `n`. -/
theorem c1_eig {G G' : ℕ → Matrix (Fin q) (Fin q) ℝ} {c K : ℝ} (hc : 0 < c) (hcK : c ≤ K)
    (h : ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, c * (x ⬝ᵥ x) ≤ quad (G n) x ∧ quad (G n) x ≤ K * (x ⬝ᵥ x))
    (hG : ∀ i j, Tendsto (fun n => G' n i j - G n i j) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, c / 2 * (x ⬝ᵥ x) ≤ quad (G' n) x ∧ quad (G' n) x ≤ 2 * K * (x ⬝ᵥ x) := by
  have hs : Tendsto (fun n => ∑ i, ∑ j, |G' n i j - G n i j|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun j _ => (hG i j).abs
    simpa using this
  filter_upwards [h, hs.eventually_le_const (half_pos hc)] with n hn hd x
  have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxi : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    have h1 : ∀ k, x k * x k ≤ x ⬝ᵥ x := fun k =>
      Finset.single_le_sum (f := fun k => x k * x k) (fun i _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [abs_le]; constructor <;> nlinarith [h1 i, h1 j, sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  have he : quad (G' n) x - quad (G n) x = ∑ i, ∑ j, (G' n i j - G n i j) * (x i * x j) := by
    simp only [quad, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hb : |quad (G' n) x - quad (G n) x| ≤ c / 2 * (x ⬝ᵥ x) := by
    rw [he]
    calc _ ≤ ∑ i, ∑ j, |G' n i j - G n i j| * (x ⬝ᵥ x) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxi i j) (abs_nonneg _)))
      _ = (∑ i, ∑ j, |G' n i j - G n i j|) * (x ⬝ᵥ x) := by simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hd hx0
  obtain ⟨a, b⟩ := abs_le.1 hb
  obtain ⟨u, v⟩ := hn x
  have hK : c * (x ⬝ᵥ x) ≤ K * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hcK hx0
  constructor <;> nlinarith
end RvL2
