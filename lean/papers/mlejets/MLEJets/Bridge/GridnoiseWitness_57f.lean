import MLEJets.Bridge.GridnoisePaper_57f
import MLEJets.Bridge.NoisyHypsWitness_52v

/-!
# grids are designs without large gaps; `thm:gridnoise` is not vacuous

* `grid_quasiUnif_57f`: every `GridDesign_56d` satisfies the design condition of `prop:nlorders`;
* `matern_gridnoise_57f`: the Matérn family (`d ≤ 3`) on the grids of the unit cube satisfies every hypothesis of the clauses of
  `thm_gridnoise_paper_57f`, `ass:identeps` included.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton Metric
open GaussianLean.Poisson ProbabilityTheory

variable {d : ℕ}

/-- `h_n ≤ C K_n^{-1/d}` on a grid. -/
lemma grid_mesh_57f (hd : 1 ≤ d) {Dd : Set (EuclideanSpace ℝ (Fin d))} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (G : GridDesign_56d Dd h K m x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, h n ≤ C * (K n : ℝ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨R, hR⟩ := G.bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨2 * |R| + 3, by positivity, ?_⟩
  filter_upwards [(gridnoise_card_57f hd G).eventually_gt_atTop 0] with n hKn
  have hh := G.pos n
  set B : ℕ := ⌈|R| / h n⌉₊
  have hsub : ∀ j, m n j ∈ Finset.Icc (fun _ : Fin d => -(B : ℤ)) (fun _ => (B : ℤ)) := fun j => by
    have hx := hR ((G.grid n _).2 ⟨j, rfl⟩)
    rw [mem_closedBall, dist_zero_right] at hx
    have hi : ∀ i, |(m n j i : ℝ)| ≤ B := fun i => by
      have h1 := (PiLp.norm_apply_le (h n • zE (m n j)) i).trans (hx.trans (le_abs_self R))
      simp only [zE, PiLp.smul_apply, zvec_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at h1
      refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀ hh]; linarith
    rw [Finset.mem_Icc]
    exact ⟨fun i => by have := (abs_le.1 (hi i)).1; exact_mod_cast this, fun i => by have := (abs_le.1 (hi i)).2; exact_mod_cast this⟩
  have hcard : K n ≤ (2 * B + 1) ^ d := by
    have h1 := Finset.card_le_card_of_injOn (s := Finset.univ) (m n) (fun j _ => hsub j) (G.inj n).injOn
    rw [Finset.card_univ, Fintype.card_fin, Pi.card_Icc] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  have hB : (2 * (B : ℝ) + 1) ≤ (2 * |R| + 3) / h n := by
    have h1 : (B : ℝ) < |R| / h n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / h n := by rw [le_div_iff₀ hh]; linarith [G.le_one n]
    have e : (2 * |R| + 3) / h n = 2 * (|R| / h n) + 3 * (1 / h n) := by ring
    rw [e]; linarith
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h3 : (K n : ℝ) ^ (1 / (d : ℝ)) ≤ (2 * |R| + 3) / h n := by
    have h4 : (K n : ℝ) ≤ ((2 * |R| + 3) / h n) ^ d := by
      have : (K n : ℝ) ≤ (2 * (B : ℝ) + 1) ^ d := by exact_mod_cast hcard
      exact this.trans (pow_le_pow_left₀ (by positivity) hB d)
    calc _ ≤ (((2 * |R| + 3) / h n) ^ d) ^ (1 / (d : ℝ)) := rpow_le_rpow hKn.le h4 (by positivity)
      _ = _ := by rw [← rpow_natCast, ← rpow_mul (by positivity), mul_one_div_cancel hd0, rpow_one]
  rw [rpow_neg hKn.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hh] at h3; linarith

/-- **A regular grid is a design without large gaps** (`prop:nlorders`): fill distance `≤ CK_n^{-1/d}` on a ball. -/
theorem grid_quasiUnif_57f (hd : 1 ≤ d) {Dd : Set (EuclideanSpace ℝ (Fin d))} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (G : GridDesign_56d Dd h K m x) : P1ScoreFamily.QuasiUnifK2 Dd K x := by
  refine ⟨gridnoise_mem_57f G, ?_⟩
  have hint : (interior Dd).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h1 : closure Dd = frontier Dd := by rw [frontier, hcon, diff_empty]
    have h2 := G.vol
    rw [h1, G.frontier] at h2; simp at h2
  obtain ⟨y0, hy0⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy0)
  obtain ⟨C, hC, hm⟩ := grid_mesh_57f hd G
  refine ⟨ball y0 (ε / 2), ⟨y0, by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by linarith)⟩, √d * C, ?_⟩
  have h0 : Tendsto (fun n => √d * h n) atTop (𝓝 0) := by simpa using G.tendsto.const_mul (√d)
  filter_upwards [hm, h0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with n h1 h2 y hy
  have hh := G.pos n
  set k : Fin d → ℤ := fun i => ⌊y i / h n⌋
  have hdist : dist (h n • zE k) y ≤ √d * h n := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have : ∀ i, ‖(h n • zE k - y : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ h n ^ 2 := fun i => by
      simp only [zE, PiLp.sub_apply, PiLp.smul_apply, zvec_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have a1 := Int.floor_le (y i / h n)
      have a2 := Int.lt_floor_add_one (y i / h n)
      rw [le_div_iff₀ hh] at a1; rw [div_lt_iff₀ hh] at a2
      refine sq_le_sq' ?_ ?_ <;> simp only [k] <;> nlinarith
    calc _ ≤ ∑ _i : Fin d, h n ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = _ := by simp
  have hk : h n • zE k ∈ Dd := hball (by
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle (h n • zE k) y y0])
  obtain ⟨j, hj⟩ := (G.grid n k).1 hk
  refine ⟨j, ?_⟩
  rw [G.x_eq n]; simp only [hj]
  calc _ ≤ √d * h n := hdist
    _ ≤ √d * (C * (K n : ℝ) ^ (-(1 / (d : ℝ)))) := by gcongr
    _ = _ := by ring

open NoisyScaleR52v in
/-- **`thm:gridnoise` is not vacuous**: for the Matérn family with known smoothness (`d ≤ 3`, any `s = 2β > d`, `γ = 0`) on the grids of the
unit cube, the hypotheses of `thm:nugget` hold with `Γ = I`, the family is `C²`, and `ass:identeps` (the hypothesis of the ML, REML and
profile clauses) holds for all `Θ`, `S`. -/
theorem matern_gridnoise_57f (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    let P := maternNoisyLocal_52v (d := d) s hs hd4
    P.ScoreC2 ∧ (∀ j, 2 * P.γ j ≤ d) ∧
    ∃ (K : ℕ → ℕ) (m : ∀ n, Fin (K n) → Fin d → ℤ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (N : ℕ → ℝ),
      GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ ∧
      GridDesign_56d (Part1Lower.unitCube d) (fun n => 1 / ((n : ℝ) + 1)) K m x ∧ NoiseFreq_56d d s (fun n => 1 / ((n : ℝ) + 1)) N 1 1 ∧
      P.AssCNoise_56d (Part1Lower.unitCube d) σ (fun n => 1 / ((n : ℝ) + 1)) N 1 ∧
      ∀ {R : ℝ} (hR : 0 < R) {Θ : Set (Fin 1 → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
        {Sσ : Set ℝ}, IsCompact Sσ → Sσ ⊆ Ioi 0 →
        let Pe := P1ScoreLocal.RetData.extend (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR
        ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ Pe.noisyLinSet (Pe.natΔ K x σ) σ Θ Sσ n,
          c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
            (multivariateGaussian 0 ((Pe.noisyCov K x (Pe.natΔ K x σ) (Pe.natΔ_pos K x σ) σ hσ).covData.Sig n
              (P1ScoreFamily.noisyLinG (Pe.natΔ K x σ) σ n v) P.η0))
            (multivariateGaussian 0 ((Pe.noisyCov K x (Pe.natΔ K x σ) (Pe.natΔ_pos K x σ) σ hσ).covData.Sig n 0 P.η0))).toReal := by
  intro P
  obtain ⟨K, m, x, N, h1, G, h3, h4, -⟩ := matern_nugget_56d (d := d) s hs hd4 hd hσ
  refine ⟨maternNoisyLocal_scoreC2_52v s hs hd4, fun j => by show 2 * (0 : ℝ) ≤ d; simp, K, m, x, N, h1, G, h3, h4, ?_⟩
  intro R hR Θ hΘc hΘcv hΘU hΘ Sσ hSc hSpos
  exact maternNoisy_Pe_hkl_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd G.bdd (grid_quasiUnif_57f hd G) (gridnoise_card_57f hd G) hSc hSpos

end MLEJets.Bridge
