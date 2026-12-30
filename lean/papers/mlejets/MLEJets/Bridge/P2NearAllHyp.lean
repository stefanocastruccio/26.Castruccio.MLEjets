import MLEJets.Skeleton.Part2

/-!
# Part 2, `prop:nlbeta`(c): the near region on `H = {η₀}`, (P), and Le Cam's first lemma at `η₀`

Skeleton-level reductions for `P2_prop_nlbeta_c` when the nuisance set is `H = H₁ = {η₀}`:

* `P2Model.convex_near`, **`P2Model.hypP_near`**: (P) for the near regions `𝒰ₙ = P2near(2C₀, calU)`,
  `Uₙ = P2near(C₀, U)` and `H = H₁ = {η₀}`, from (P) for `calU`, `U` (convexity, balls, `U⁺ ⊆ calU`), `Lₙ > 0` and
  `Δₙ_β Lₙ → 0`, for every `C₀ > 0`;
* **`P2Model.hypLeCam1_base`**: `P2HypLeCam1 M η₀` (Le Cam's first lemma at the comparison point `η* = η₀`):
  `Lₙ(0,η₀) = 0`;
* **`P2Design.hypNlBetaNear_singleton`**: `P2HypNlBetaNear` on `H = {η₀}` from `HypNlBetaLocal` on `{η₀}` (which gives
  (F2)–(F5) and (B) at `η₀`), (P) as above, and, for every `C₀ ≥ 2`, (F1), (E), (N) on the near region `𝒰ₙ` and (K) on
  `Uₙ`;
* **`P2Design.nlbeta_c_singleton`**: `prop:nlbeta`(c) (`P2_prop_nlbeta_c`) on `H = H₁ = {η₀}`, `η_c = η₀`, with Le
  Cam's lemma discharged.
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology

variable {q r : ℕ}

namespace P2Model

variable (M : P2Model q r)

/-- The slab `{|Δ_β u_β| < t}` is convex, hence so is the near region of a convex set. -/
lemma convex_near (iβ : Fin q) (Lh : ℕ → ℝ) (C0 : ℝ) {U : ℕ → Set (P2Vec q)} (hU : ∀ n, Convex ℝ (U n)) (n : ℕ) :
    Convex ℝ (P2near M iβ Lh C0 U n) := by
  have hs : Convex ℝ {u : P2Vec q | |M.Δ n iβ * u iβ| < C0 / Lh n} := by
    have h := (convex_ball (0 : ℝ) (C0 / Lh n)).linear_preimage
      (M.Δ n iβ • (EuclideanSpace.proj iβ : P2Vec q →L[ℝ] ℝ)).toLinearMap
    convert h using 1
    ext u
    simp [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact (hU n).inter hs

/-- Eventually `|Δₙ_β|·(|T|+1) < c/Lₙ` (`c > 0`) under `Δₙ_β Lₙ → 0`, `Lₙ > 0`. -/
lemma eventually_slab (iβ : Fin q) {Lh : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < Lh n)
    (hΔL : Tendsto (fun n => M.Δ n iβ * Lh n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ∀ᶠ n in atTop, |M.Δ n iβ| * (|T| + 1) < c / Lh n := by
  have hT : 0 < |T| + 1 := by positivity
  have hev := (Metric.tendsto_nhds.1 hΔL) (c / (|T| + 1)) (by positivity)
  filter_upwards [hL, hev] with n hLn hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hLn, lt_div_iff₀ hT] at hn
  rw [lt_div_iff₀ hLn]
  nlinarith

/-- Balls eventually lie in the slab. -/
lemma ball_sub_near (iβ : Fin q) {Lh : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < Lh n)
    (hΔL : Tendsto (fun n => M.Δ n iβ * Lh n) atTop (𝓝 0)) {C0 : ℝ} (hC0 : 0 < C0) {U : ℕ → Set (P2Vec q)}
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ U n) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ P2near M iβ Lh C0 U n := by
  filter_upwards [hU T, M.eventually_slab iβ hL hΔL hC0 T] with n hn hs u hu
  refine ⟨hn hu, ?_⟩
  rw [mem_closedBall_zero_iff] at hu
  have h1 : |u iβ| ≤ |T| + 1 := by
    have := PiLp.norm_apply_le u iβ
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self T]
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hs

/-- **(P) for the near regions on `H = H₁ = {η₀}`**: `𝒰ₙ = P2near(2C₀, calU)`, `Uₙ = P2near(C₀, U)`. -/
theorem hypP_near (iβ : Fin q) {Lh : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < Lh n)
    (hΔL : Tendsto (fun n => M.Δ n iβ * Lh n) atTop (𝓝 0)) {C0 : ℝ} (hC0 : 0 < C0) {U calU : ℕ → Set (P2Vec q)}
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n) :
    M.HypP (P2near M iβ Lh (2 * C0) calU) (P2near M iβ Lh C0 U) {M.η0} {M.η0} where
  calU_convex := M.convex_near iβ Lh _ hconv
  calU_ball := M.ball_sub_near iβ hL hΔL (by linarith) hcalU
  U_ball := M.ball_sub_near iβ hL hΔL hC0 hU
  U_cubes := by
    filter_upwards [hcub, M.eventually_slab iβ hL hΔL hC0 0, hL] with n hn hs hLn x hx
    obtain ⟨k, ⟨y, ⟨hyU, hyβ⟩, hyk⟩, hxk⟩ := hx
    refine ⟨hn ⟨k, ⟨y, hyU, hyk⟩, hxk⟩, ?_⟩
    have hxy : |x iβ - y iβ| ≤ 1 := by
      have h1 := hyk iβ; have h2 := hxk iβ
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [abs_zero, zero_add, mul_one] at hs
    have hsplit : |M.Δ n iβ * x iβ| ≤ |M.Δ n iβ * y iβ| + |M.Δ n iβ| := by
      have : M.Δ n iβ * x iβ = M.Δ n iβ * y iβ + M.Δ n iβ * (x iβ - y iβ) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)).trans (le_of_eq (mul_one _))
    have h2 : 2 * C0 / Lh n = C0 / Lh n + C0 / Lh n := by ring
    rw [h2]
    linarith
  H_compact := isCompact_singleton
  H_convex := convex_singleton _
  η0_mem := rfl
  H1_sub := subset_rfl
  H1_closed := isClosed_singleton
  H1_ne := Set.singleton_nonempty _

/-- **Le Cam's first lemma at `η* = η₀`**: `Lₙ(0,η₀) = 0`, so it is tight from below. -/
theorem hypLeCam1_base : P2HypLeCam1 M M.η0 := fun _ ε hε =>
  ⟨0, Eventually.of_forall fun n => by
    have h : {ω | M.L n 0 M.η0 ω < -0} = (∅ : Set M.Ω) := by
      ext ω; simp [M.L_base n ω]
    rw [h, measure_empty]; exact zero_le⟩

end P2Model

namespace P2Design

variable {M : P2Model q r} (D : P2Design M)

/-- **`P2HypNlBetaNear` on `H = {η₀}`**: from `HypNlBetaLocal nobs {η₀}` ((F2)–(F5), (B) at `η₀`), (P) for
`calU`, `U` with `Lₙ > 0`, `Δₙ_β Lₙ → 0`, and, for every `C₀ ≥ 2`, (F1), (E), (N) on `P2near(2C₀, calU) × {η₀}` and
(K) on `P2near(C₀, U)`. -/
theorem hypNlBetaNear_singleton (nobs : ℕ → ℝ) (iβ : Fin q) {Lh : ℕ → ℝ} {U calU : ℕ → Set (P2Vec q)}
    (hloc : D.HypNlBetaLocal nobs {M.η0}) (hL : ∀ᶠ n in atTop, 0 < Lh n)
    (hΔL : Tendsto (fun n => M.Δ n iβ * Lh n) atTop (𝓝 0))
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n)
    (hrest : D.nlbeta → (D.fill ∨ D.locregBeta) → ∀ C0 : ℝ, 2 ≤ C0 →
      M.HypF1 (P2near M iβ Lh (2 * C0) calU) {M.η0} ∧ M.HypE (P2near M iβ Lh (2 * C0) calU) {M.η0} ∧
      M.HypN (P2near M iβ Lh (2 * C0) calU) {M.η0} ∧ M.HypK (P2near M iβ Lh C0 U)) :
    P2HypNlBetaNear D nobs iβ Lh U calU {M.η0} := by
  intro hb hdes C0 hC0 H1 hH1 hcl hne
  obtain ⟨⟨hF2, hF3, hF4, -⟩, h5, hC⟩ := hloc hb hdes
  have hB := (hC M.η0 rfl).2.2.2.2
  obtain ⟨hF1, hE, hN, hK⟩ := hrest hb hdes C0 hC0
  have hH1' : H1 = {M.η0} := (Set.Nonempty.subset_singleton_iff hne).1 hH1
  subst hH1'
  exact ⟨M.hypP_near iβ hL hΔL (by linarith) hconv hcalU hU hcub, hF1, hF2, hF3, hF4, h5, hE, hN, hK,
    fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hB⟩

/-- **`prop:nlbeta`(c) on `H = H₁ = {η₀}`** (`P2_prop_nlbeta_c` with `η_c = η₀`, Le Cam's lemma discharged by
`hypLeCam1_base`): every maximizer over `Uₙ × {η₀}` is efficient. Named hypotheses: `thm:lk-main` (`tool`),
`cor:far`(c) (`hfar`); the near region as in `hypNlBetaNear_singleton`. -/
theorem nlbeta_c_singleton (nobs : ℕ → ℝ) (tool : P2LkMain M nobs) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U calU : ℕ → Set (P2Vec q)) (hfar : P2HypCorFarNoise D iβ Lh U {M.η0})
    (hnear : P2HypNlBetaNear D nobs iβ Lh U calU {M.η0}) (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 :=
  P2_prop_nlbeta_c D nobs tool iβ Lh U calU {M.η0} {M.η0} M.η0 hfar hnear (M.hypLeCam1_base) hb hdes subset_rfl
    isClosed_singleton rfl

end P2Design

end GaussianLean.Skeleton
