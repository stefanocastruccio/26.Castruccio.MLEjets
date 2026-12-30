import Mathlib
import GaussianLean.GaussianMeasures.LinearImage
import GaussianLean.Densities.Density
import GaussianLean.Matrices.QuadFormBounds

/-!
# Part 3 (regular grids): conditional verification

Class-2 skeleton for `paper/supp/part3.tex` and the main-text statements it proves
(`paper/sections/part3.tex`: `thm:grid`(a)–(f), `cor:closedform`, `cor:matern`).

## Design

* **Statistical conclusions are real Lean definitions** built on Mathlib objects:
  `o_P(1)` is `MeasureTheory.TendstoInMeasure` (outer measure, as the paper's "outer probabilities"),
  weak convergence to `N(0,S)` is `MeasureTheory.TendstoInDistribution` with Mathlib's
  `multivariateGaussian 0 S`, Kullback–Leibler divergences are `InformationTheory.klDiv`, contiguity is
  the sequential definition on the data spaces, maximizers are defined pointwise.  Local parameters live in
  `EuclideanSpace ℝ (Fin q)`.
* **A sequence of experiments** is a structure `P3Model` (data space, laws, covariances `Σₙ(u,η)`, scores,
  information matrices); the log-likelihood ratio `P3Model.L` is **defined pathwise** as the Gaussian log-likelihood
  ratio of the data, `log φ_{Σₙ(u,η)}(yₙ) - log φ_{Σₙ(0,η₀)}(yₙ)` (the paper's definition).  The infinite-dimensional objects of the trace representation (spectra of `I+E`,
  restricted norms, envelope integrals, the Bessel and low-frequency bounds of `sec:lk-hyp`) are *atoms*:
  real numbers or propositions attached to the model, about which nothing is assumed except through the
  hypotheses listed below.  The hypotheses (P), (F1)–(F5), (E), (N), (K), (B) of `sec:lk-hyp` are then
  definitions with the paper's exact quantifier structure (sets `𝒰ₙ`, `Uₙ`, `H`, `H₁`, constants
  independent of `n`, "for every `T` and all large `n`").
* **The tools are named hypotheses about the given model** (never universally quantified over models, so
  they are satisfiable): `P3LkMain` (`thm:lk-main`(a)–(e)), `P3LkField` (`thm:lk-field`), `P3FarBound`
  (the conclusion of `cor:far`), and the grid lemmas `lem:pc-*` as implications between atoms and
  conclusions.
* **Proved here (class 1 pieces):** eventual eigenvalue bounds from `Γₙ → Γ` positive definite;
  continuity of the inverse; the Slutsky step `Xₙ = Γₙ⁻¹Zₙ + o_P(1)`, `Zₙ ⇒ N(0,Γ)` ⟹ `Xₙ ⇒ N(0,Γ⁻¹)`
  (with Mathlib's Slutsky theorem and `map_multivariateGaussian`); "all the hypotheses imply the hypotheses
  of (c) at every `η ∈ H`"; the near/far splitting of maximizers (`cor:lk-near`); uniform convergence on
  compacts plus `O_P(1)` pilots; the change of norming (`lem:pc-norm`, deterministic part); the norming
  equivalence `diag(I)^{-1/2}` vs `diag(J)^{-1/2}` (`rem:pc-info`); the decoupling and raw-coordinate
  estimates of `thm:gammaS`(a), `cor:boundsS`(b); `(Γ⁻¹)_{JJ} = 1` for a decoupled coordinate; and the
  explicit constants of `ex:matern`, `cor:closedform`, `cor:matern`.

Every theorem below depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace GaussianLean.Skeleton

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Matrix

/-! ## 1. Vectors, quadratic forms, matrices -/

/-- Local parameters `u ∈ ℝ^q` (Euclidean norm, as `|u|` in the paper). -/
abbrev P3Vec (q : ℕ) := EuclideanSpace ℝ (Fin q)

/-- A matrix acting on local parameters. -/
noncomputable def P3act {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : P3Vec q →L[ℝ] P3Vec q :=
  toEuclideanCLM (𝕜 := ℝ) A

lemma P3act_apply {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (z : P3Vec q) :
    P3act A z = WithLp.toLp 2 (fun i => ∑ j, A i j * z j) := by
  ext i
  simp [P3act, mulVec, dotProduct]

/-- The quadratic form `u⊤ A u`. -/
noncomputable def P3qf {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (u : P3Vec q) : ℝ :=
  dotProduct (WithLp.ofLp u) (A *ᵥ WithLp.ofLp u)

/-- The diagonal norming matrix `Δ = diag(δ)`. -/
noncomputable def P3diag {q : ℕ} (δ : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal δ

/-- Eigenvalues of a symmetric matrix in `[c, C]`, as two-sided bounds on its quadratic form. -/
def P3EigIn {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (c C : ℝ) : Prop :=
  ∀ u : P3Vec q, c * ‖u‖ ^ 2 ≤ P3qf A u ∧ P3qf A u ≤ C * ‖u‖ ^ 2

lemma P3qf_sub {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (u : P3Vec q) :
    P3qf (A - B) u = P3qf A u - P3qf B u := by
  simp [P3qf, sub_mulVec, dotProduct_sub]

lemma P3qf_abs_le {q : ℕ} (D : Matrix (Fin q) (Fin q) ℝ) (u : P3Vec q) :
    |P3qf D u| ≤ (∑ i, ∑ j, |D i j|) * ‖u‖ ^ 2 := by
  have hu : ∀ i, |(WithLp.ofLp u) i| ≤ ‖u‖ := fun i => by
    simpa using (PiLp.norm_apply_le u i)
  unfold P3qf
  simp only [dotProduct, mulVec, Finset.mul_sum]
  calc |∑ i, ∑ j, WithLp.ofLp u i * (D i j * WithLp.ofLp u j)|
      ≤ ∑ i, ∑ j, |WithLp.ofLp u i * (D i j * WithLp.ofLp u j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D i j| * ‖u‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have h1 := hu i; have h2 := hu j
        have : |WithLp.ofLp u i| * |WithLp.ofLp u j| ≤ ‖u‖ * ‖u‖ :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        nlinarith [abs_nonneg (D i j), abs_nonneg (WithLp.ofLp u i), abs_nonneg (WithLp.ofLp u j)]
    _ = (∑ i, ∑ j, |D i j|) * ‖u‖ ^ 2 := by simp [Finset.sum_mul]

lemma P3qf_smul {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) (u : P3Vec q) :
    P3qf A (t • u) = t ^ 2 * P3qf A u := by
  simp [P3qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma P3qf_continuous {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : Continuous (P3qf A) := by
  unfold P3qf
  simp only [dotProduct, mulVec]
  fun_prop

/-- A positive definite matrix has quadratic form at least `m|u|²`, `m > 0` (compactness of the sphere). -/
lemma P3_posDef_lower {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.PosDef) :
    ∃ m > 0, ∀ u : P3Vec q, m * ‖u‖ ^ 2 ≤ P3qf A u :=
  GaussianLean.posDef_quad_lower A hA

/-- **Eigenvalue bounds from a positive definite limit.** If `Γₙ → Γ` and `Γ` is positive definite,
the eigenvalues of `Γₙ` lie eventually in a fixed `[c, C]`, `c > 0` (the eigenvalue part of (F4)). -/
theorem P3_eig_of_tendsto {q : ℕ} {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hlim : Tendsto Γn atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (Γn n) c C := by
  obtain ⟨m, hm, hlow⟩ := P3_posDef_lower Γ hΓ
  have hent : Tendsto (fun n => ∑ i, ∑ j, |(Γn n - Γ) i j|) atTop (𝓝 0) := by
    have : ∀ i j, Tendsto (fun n => |(Γn n - Γ) i j|) atTop (𝓝 0) := by
      intro i j
      have h1 : Tendsto (fun n => Γn n i j) atTop (𝓝 (Γ i j)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
      have h2 : Tendsto (fun n => Γn n i j - Γ i j) atTop (𝓝 0) := by
        simpa using h1.sub_const (Γ i j)
      simpa [Matrix.sub_apply] using h2.abs
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun j _ => this i j
    simpa using this
  have hev : ∀ᶠ n in atTop, ∑ i, ∑ j, |(Γn n - Γ) i j| ≤ m / 2 :=
    (hent.eventually (ge_mem_nhds (by linarith : (0:ℝ) < m / 2)))
  refine ⟨m / 2, (∑ i, ∑ j, |Γ i j|) + m / 2, by linarith, ?_⟩
  filter_upwards [hev] with n hn u
  have hd := P3qf_abs_le (Γn n - Γ) u
  rw [P3qf_sub] at hd
  have hG := P3qf_abs_le Γ u
  have hu2 : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hb : (∑ i, ∑ j, |(Γn n - Γ) i j|) * ‖u‖ ^ 2 ≤ m / 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hn hu2
  have hl := hlow u
  constructor
  · have := (abs_le.mp hd).1; nlinarith
  · have := (abs_le.mp hd).2; have := (abs_le.mp hG).2; nlinarith

/-- Matrix inversion is continuous at an invertible limit. -/
lemma P3_tendsto_inv {q : ℕ} {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hlim : Tendsto Γn atTop (𝓝 Γ)) (hΓ : Γ.det ≠ 0) :
    Tendsto (fun n => (Γn n)⁻¹) atTop (𝓝 Γ⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : Tendsto (fun n => (Γn n).det) atTop (𝓝 Γ.det) :=
    ((continuous_id.matrix_det).tendsto Γ).comp hlim
  have hadj : Tendsto (fun n => (Γn n).adjugate) atTop (𝓝 Γ.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto Γ).comp hlim
  exact (hdet.inv₀ hΓ).smul hadj

/-- Normalized matrix `Δ A Δ`. -/
noncomputable def P3norm {q : ℕ} (δ : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ := P3diag δ * A * P3diag δ

lemma P3norm_apply {q : ℕ} (δ : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (a b : Fin q) :
    P3norm δ A a b = δ a * A a b * δ b := by
  simp [P3norm, P3diag, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma P3norm_sub {q : ℕ} (δ : Fin q → ℝ) (A B : Matrix (Fin q) (Fin q) ℝ) :
    P3norm δ (A - B) = P3norm δ A - P3norm δ B := by
  simp [P3norm, Matrix.mul_sub, Matrix.sub_mul]

/-- `Δ I Δ = Δ J Δ + Δ(I-J)Δ`: if `Δ(I-J)Δ → 0` and `ΔJΔ → Γ`, then `Γₙ = ΔIΔ → Γ`. -/
lemma P3_Gamma_tendsto {q : ℕ} (δ : ℕ → Fin q → ℝ) (I J : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hIJ : Tendsto (fun n => P3norm (δ n) (I n - J n)) atTop (𝓝 0))
    (hJ : Tendsto (fun n => P3norm (δ n) (J n)) atTop (𝓝 Γ)) :
    Tendsto (fun n => P3norm (δ n) (I n)) atTop (𝓝 Γ) := by
  have := hJ.add hIJ
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  rw [P3norm_sub]; abel

/-! ## 2. Probability: convergence in probability, in distribution, contiguity -/

/-- Deterministic convergence implies convergence in probability. -/
lemma P3_tendstoInMeasure_const {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) {y : ℕ → E} {c : E} (h : Tendsto y atTop (𝓝 c)) :
    TendstoInMeasure P (fun n (_ : Ω) => y n) atTop (fun _ => c) := by
  intro ε hε
  have hev : ∀ᶠ n in atTop, edist (y n) c < ε := (EMetric.tendsto_nhds.mp h) ε hε
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev] with n hn
  have : {x : Ω | ε ≤ edist (y n) c} = ∅ := by
    ext x; simp [not_le.mpr hn]
  simp [this]

/-- Sum of two sequences tending to `0` in probability (proved). -/
lemma P3_tim_add {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω)
    {X Y : ℕ → Ω → E} (hX : TendstoInMeasure P X atTop 0) (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have h := (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hc
  push Not at hc
  have := norm_add_le (X n ω) (Y n ω)
  linarith [hc.1, hc.2]

/-- Adding a deterministic sequence tending to `0` preserves `o_P(1)` (proved). -/
lemma P3_tim_add_det {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω)
    {X : ℕ → Ω → E} {d : ℕ → E} (hX : TendstoInMeasure P X atTop 0) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => X n ω + d n) atTop 0 :=
  P3_tim_add P hX (by
    have := P3_tendstoInMeasure_const P hd
    rw [tendstoInMeasure_iff_norm] at this ⊢
    simpa using this)

/-- **Slutsky step** (used for every "`⇒ N(0,Γ⁻¹)`" of Parts 2–3): if `Zₙ ⇒ N(0,Γ)`, `Γₙ → Γ`
positive definite and `Xₙ = Γₙ⁻¹Zₙ + o_P(1)`, then `Xₙ ⇒ N(0,Γ⁻¹)`.  Proved from Mathlib's Slutsky
theorem and the linear image of a Gaussian (`GaussianLean.map_multivariateGaussian`). -/
theorem P3_asN_of_expansion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {q : ℕ} (Z X : ℕ → Ω → P3Vec q) (Γn : ℕ → Matrix (Fin q) (Fin q) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hZ : TendstoInDistribution Z atTop id (fun _ => P) (multivariateGaussian 0 Γ))
    (hΓn : Tendsto Γn atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hX : TendstoInMeasure P (fun n ω => X n ω - P3act (Γn n)⁻¹ (Z n ω)) atTop 0)
    (hXm : ∀ n, AEMeasurable (X n) P) :
    TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 Γ⁻¹) := by
  let y : ℕ → (Fin q → Fin q → ℝ) := fun n i j => (Γn n)⁻¹ i j
  let c : Fin q → Fin q → ℝ := fun i j => Γ⁻¹ i j
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hinv : Tendsto (fun n => (Γn n)⁻¹) atTop (𝓝 Γ⁻¹) := P3_tendsto_inv hΓn hdet
  have hy : Tendsto y atTop (𝓝 c) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i) j
  let g : P3Vec q × (Fin q → Fin q → ℝ) → P3Vec q :=
    fun p => WithLp.toLp 2 (fun i => ∑ j, p.2 i j * p.1 j)
  have hg : Continuous g := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i
    apply continuous_finsetSum; intro j _
    exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_fst)
  have hW := hZ.continuous_comp_prodMk_of_tendstoInMeasure_const (g := g) hg
    (P3_tendstoInMeasure_const P hy) (fun _ => aemeasurable_const)
  have hgW : ∀ n ω, g (Z n ω, y n) = P3act (Γn n)⁻¹ (Z n ω) := by
    intro n ω; simp [g, y, P3act_apply]
  have hW' : TendstoInDistribution (fun n ω => P3act (Γn n)⁻¹ (Z n ω)) atTop
      (fun z => g (id z, c)) (fun _ => P) (multivariateGaussian 0 Γ) := by
    simpa only [hgW] using hW
  have hX' := tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => P3act (Γn n)⁻¹ (Z n ω)) X _ hW' (by simpa [Pi.sub_def] using hX) hXm
  have hlaw : (multivariateGaussian 0 Γ).map (fun z => g (id z, c)) = multivariateGaussian 0 Γ⁻¹ := by
    have hfun : (fun z => g (id z, c)) = ⇑(toEuclideanCLM (𝕜 := ℝ) Γ⁻¹) := by
      funext z; simpa [g, c, P3act] using (P3act_apply Γ⁻¹ z).symm
    rw [hfun, GaussianLean.map_multivariateGaussian _ _ hΓ.posSemidef]
    congr 1
    have hsymm : Γᵀ = Γ := hΓ.isHermitian.eq
    have hu : IsUnit Γ.det := isUnit_iff_ne_zero.mpr hdet
    rw [transpose_nonsing_inv, hsymm, nonsing_inv_mul _ hu, one_mul]
  refine ⟨hX'.forall_aemeasurable, aemeasurable_id, ?_⟩
  have := hX'.tendsto
  convert this using 2
  apply Subtype.ext
  simpa using hlaw.symm

/-- `O_P(1)`: tightness of a sequence of random vectors (outer probabilities). -/
def P3OP {Ω E : Type*} [MeasurableSpace Ω] [Norm E] (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, P {ω | K < ‖X n ω‖} ≤ ENNReal.ofReal ε

/-- Lower tightness of a real sequence: `P(Xₙ < -K)` is small for large `K`, uniformly in large `n`. -/
def P3LowerTight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, P {ω | X n ω < -K} ≤ ENNReal.ofReal ε

/-- Contiguity of sequences of laws on the data spaces `ℝ^{Nₙ}`. -/
def P3Contig {N : ℕ → ℕ} (P Q : ∀ n, Measure (Fin (N n) → ℝ)) : Prop :=
  ∀ A : ∀ n, Set (Fin (N n) → ℝ), (∀ n, MeasurableSet (A n)) →
    Tendsto (fun n => P n (A n)) atTop (𝓝 0) → Tendsto (fun n => Q n (A n)) atTop (𝓝 0)

/-- Mutual contiguity. -/
def P3MutContig {N : ℕ → ℕ} (P Q : ∀ n, Measure (Fin (N n) → ℝ)) : Prop :=
  P3Contig P Q ∧ P3Contig Q P

/-! ## 3. The experiments -/

/-- A sequence of Gaussian experiments (grid data `n = #G_h`, `h → 0` reindexed by `n`), with jet
`ϑ = ϑ₀ + Δₙu`, `u ∈ ℝ^q`, and nuisance `η ∈ ℝ^r`.  The fields marked *atom* are the objects of the trace
representation of `sec:lk-setting` (spectra, restricted norms, envelope integrals): only their names and
types are fixed here; everything known about them enters through the hypotheses of `sec:lk-hyp`. -/
structure P3Model (q r : ℕ) where
  /-- sample space carrying the data sequence and the field on `D` -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- number of observations at stage `n` -/
  N : ℕ → ℕ
  /-- the data vector at stage `n` -/
  data : ∀ n, Ω → (Fin (N n) → ℝ)
  /-- the true nuisance `η₀` -/
  η0 : P3Vec r
  /-- law of the data sequence at `(ϑ₀, η)` -/
  Q : P3Vec r → ProbabilityMeasure Ω
  /-- law of the `n` observations at `(ϑ₀ + Δₙu, η)` -/
  Pn : ∀ n, P3Vec q → P3Vec r → Measure (Fin (N n) → ℝ)
  Q_data : ∀ n η, (Q η : Measure Ω).map (data n) = Pn n 0 η
  /-- the diagonal of the norming `Δₙ` -/
  Δ : ℕ → Fin q → ℝ
  /-- covariance `Σₙ(ϑ₀ + Δₙu, η)` of the data at `(ϑ₀ + Δₙu, η)` (the Gaussian model of `sec:lk-setting`); the
  log-likelihood ratio `P3Model.L` is defined from it pathwise -/
  Sig : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ
  /-- restricted (REML) log-likelihood ratio, for an unknown mean `Mξ` -/
  Lreml : ℕ → P3Vec q → P3Vec r → Ω → ℝ
  /-- normalized score `Δₙ∇_ϑ ℓₙ(ϑ₀ + Δₙu, η)` -/
  score : ℕ → P3Vec q → P3Vec r → Ω → P3Vec q
  /-- Fisher information for `ϑ` at `(ϑ₀ + Δₙu, η)` -/
  Info : ℕ → P3Vec q → P3Vec r → Matrix (Fin q) (Fin q) ℝ
  /-- index of the noise variance among the coordinates of `ϑ` (none on noise-free grids) -/
  noise : Option (Fin q)
  /-- *atom*: lower and upper ends of the spectrum of `I + E_{u,η}` on `V`, and `σ(R_{u,η})` -/
  specLo : ℕ → P3Vec q → P3Vec r → ℝ
  specHi : ℕ → P3Vec q → P3Vec r → ℝ
  sigR : ℕ → P3Vec q → P3Vec r → ℝ
  /-- *atom*: restricted norm `σ(∂_{u_a}R_{u,η})` -/
  sigD : ℕ → P3Vec q → P3Vec r → Fin q → ℝ
  /-- *atom*: the Bessel bounds (F3) hold at stage `n` for the measure `μ` -/
  bessel : ℕ → Prop
  /-- *atom*: `∫M_a²dμ`, `∫M_a⁴dμ`, `sup_{|ω|≤A} M_a` for the normalized envelopes -/
  envL2 : ℕ → Fin q → ℝ
  envL4 : ℕ → Fin q → ℝ
  envSup : ℕ → Fin q → ℝ → ℝ
  /-- *atom*: the low-frequency bounds (F5) hold at stage `n` with constant `C₀` -/
  lowFreq : ℕ → ℝ → Prop
  /-- *atom*: the envelope bounds (E) hold at `(u,η)` -/
  envE : ℕ → P3Vec q → P3Vec r → Prop
  /-- *atom*: the first-order and second-order nuisance bounds of (N) at `(u,η)` -/
  nuis1 : ℕ → P3Vec q → P3Vec r → Prop
  nuis2 : ℕ → P3Vec q → P3Vec r → Prop
  /-- *atom*: hypothesis (B) at the base point `(ϑ₀, η)` -/
  baseB : P3Vec r → Prop

attribute [instance] P3Model.mΩ

/-- Union of the closed unit cubes `k + [0,1]^q` meeting `U` (`U⁺` of (P)). -/
def P3cubeHull {q : ℕ} (U : Set (P3Vec q)) : Set (P3Vec q) :=
  {x | ∃ k : Fin q → ℤ, (∃ y ∈ U, ∀ i, (k i : ℝ) ≤ y i ∧ y i ≤ k i + 1) ∧ ∀ i, (k i : ℝ) ≤ x i ∧ x i ≤ k i + 1}

namespace P3Model

variable {q r : ℕ} (M : P3Model q r)

/-- The Gaussian log-likelihood ratio of a data vector `y ∈ ℝ^{Nₙ}` (the paper's definition):
`log φ_{Σₙ(u,η)}(y) - log φ_{Σₙ(0,η₀)}(y)`, `φ_Σ` the centred Gaussian density with covariance `Σ`. -/
noncomputable def logLikY (n : ℕ) (u : P3Vec q) (η : P3Vec r) (y : EuclideanSpace ℝ (Fin (M.N n))) : ℝ :=
  Real.log (GaussianLean.Density.mvGaussianPDFReal (M.Sig n u η) y) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal (M.Sig n 0 M.η0) y)

/-- **Log-likelihood ratio, pathwise** `Lₙ(u,η)(ω) = log φ_{Σₙ(u,η)}(yₙ(ω)) - log φ_{Σₙ(0,η₀)}(yₙ(ω))` of the data
`yₙ(ω)`, for every `ω` and every `(u,η)` simultaneously (the paper's definition; for positive definite covariances it
is `log dP_{u,η}/dP₀` of the data, a.e.). -/
noncomputable def L (n : ℕ) (u : P3Vec q) (η : P3Vec r) (ω : M.Ω) : ℝ :=
  M.logLikY n u η (WithLp.toLp 2 (M.data n ω))

/-- `Lₙ(0,η₀) = 0` identically. -/
lemma L_base (n : ℕ) (ω : M.Ω) : M.L n 0 M.η0 ω = 0 := by
  simp [L, logLikY]

/-- Normalized information `Γₙ(η) = Δₙ Iₙ(η) Δₙ`. -/
noncomputable def Γn (n : ℕ) (η : P3Vec r) : Matrix (Fin q) (Fin q) ℝ := P3norm (M.Δ n) (M.Info n 0 η)

/-- Normalized score `Zₙ(η)` at `(ϑ₀, η)`. -/
def Z (n : ℕ) (η : P3Vec r) : M.Ω → P3Vec q := M.score n 0 η

/-- The law `P_{ϑ₀,η}` as a measure. -/
noncomputable abbrev QM (η : P3Vec r) : Measure M.Ω := (M.Q η : Measure M.Ω)

/-- Jet coordinates: all but the noise variance. -/
def jet (a : Fin q) : Prop := M.noise ≠ some a

/-! ### Hypotheses of `sec:lk-hyp`, with their exact quantifier structure -/

/-- (P) Sets.  (`H` has nonempty interior in its affine hull automatically, being convex and nonempty.) -/
structure HypP (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)) : Prop where
  calU_convex : ∀ n, Convex ℝ (calU n)
  calU_ball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n
  U_ball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ U n
  U_cubes : ∀ᶠ n in atTop, P3cubeHull (U n) ⊆ calU n
  H_compact : IsCompact H
  H_convex : Convex ℝ H
  η0_mem : M.η0 ∈ H
  H1_sub : H1 ⊆ H
  H1_closed : IsClosed H1
  H1_ne : H1.Nonempty

/-- (F1) Two-sided bounds on `S × H`. -/
def HypF1 (S : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) : Prop :=
  ∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H,
    c1 ≤ M.specLo n u η ∧ M.specHi n u η ≤ C1 ∧ M.sigR n u η ≤ C1

/-- (F2) Restricted norms: for every `T` and coordinate `a`, `sup_{|u|≤T, η∈H} σ(∂_{u_a}R_{u,η}) → 0`. -/
def HypF2 (H : Set (P3Vec r)) : Prop :=
  ∀ (T : ℝ) (a : Fin q) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ η ∈ H,
    M.sigD n u η a ≤ ε

/-- (F3) Bessel bounds. -/
def HypF3 : Prop := ∀ᶠ n in atTop, M.bessel n

/-- (F4) Normalization: eigenvalues of `Γₙ = Γₙ(η₀)` in `[c,C]`; envelope integrals; noise norming. -/
def HypF4 (nobs : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ (∀ᶠ n in atTop, P3EigIn (M.Γn n M.η0) c C) ∧
    (∀ a, M.jet a → (∀ᶠ n in atTop, M.envL2 n a ≤ C) ∧ Tendsto (fun n => M.envL4 n a) atTop (𝓝 0) ∧
      ∀ A : ℝ, Tendsto (fun n => M.envSup n a A) atTop (𝓝 0)) ∧
    (∀ e, M.noise = some e → (∀ᶠ n in atTop, M.Δ n e ^ 2 * nobs n ≤ C) ∧
      Tendsto (fun n => M.Δ n e) atTop (𝓝 0))

/-- (F5) Low frequencies. -/
def HypF5 : Prop := ∃ C0 : ℝ, ∀ᶠ n in atTop, M.lowFreq n C0

/-- (E) Envelopes on `S × H`. -/
def HypE (S : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H, M.envE n u η

/-- (N) Nuisance bounds (first and second order) on `S × H`. -/
def HypN (S : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H, M.nuis1 n u η ∧ M.nuis2 n u η

/-- (K) Identifiability on `U`: both Kullback–Leibler divergences between `P_{u,η₀}` and `P₀` are at
least `c|u|² - C` (Mathlib's `klDiv` of the laws of the `n` observations). -/
def HypK (U : ℕ → Set (P3Vec q)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
    ENNReal.ofReal (c * ‖u‖ ^ 2 - C) ≤ InformationTheory.klDiv (M.Pn n u M.η0) (M.Pn n 0 M.η0) ∧
    ENNReal.ofReal (c * ‖u‖ ^ 2 - C) ≤ InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n u M.η0)

/-- The ball `{|u| ≤ T}` as a constant sequence of sets. -/
def ball (T : ℝ) : ℕ → Set (P3Vec q) := fun _ => Metric.closedBall 0 T

/-- The **local hypotheses**: (F2)–(F4) and (E) with `H = {η₀}` and `𝒰ₙ = {|u| ≤ T}` for every `T`. -/
def Local (nobs : ℕ → ℝ) : Prop :=
  M.HypF2 {M.η0} ∧ M.HypF3 ∧ M.HypF4 nobs ∧ ∀ T, M.HypE (ball T) {M.η0}

/-- The hypotheses of `thm:lk-main`(c) at `η`. -/
def HypC (nobs : ℕ → ℝ) (η : P3Vec r) : Prop :=
  M.Local nobs ∧ M.HypF5 ∧
  (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ M.specLo n 0 η ∧ M.specHi n 0 η ≤ C1) ∧
  (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ M.η0 η, M.nuis1 n 0 η') ∧ M.baseB η

/-- **All the hypotheses**: (P), (F1)–(F5), (E), (N), (K) and (B) at every `η ∈ H`. -/
def AllHyp (nobs : ℕ → ℝ) (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)) : Prop :=
  M.HypP calU U H H1 ∧ M.HypF1 calU H ∧ M.HypF2 H ∧ M.HypF3 ∧ M.HypF4 nobs ∧ M.HypF5 ∧
  M.HypE calU H ∧ M.HypN calU H ∧ M.HypK U ∧ ∀ η ∈ H, M.baseB η

/-! ### Statistical conclusions -/

/-- **Local asymptotic normality at the base point `(ϑ₀,η)`** with norming `Δₙ` and matrix `Γₙ(η)`:
for every bounded sequence `uₙ`, `log dP_{uₙ,η}/dP_{0,η} = uₙ⊤Zₙ(η) - ½uₙ⊤Γₙ(η)uₙ + o_P(1)` under
`P_{ϑ₀,η}`, and along every subsequence on which `Γₙ(η) → Γ`, `Zₙ(η) ⇒ N(0,Γ)` (equivalent to
`Γₙ^{-1/2}Zₙ ⇒ N(0,I)` when the eigenvalues of `Γₙ` are bounded above and below).  The local
asymptotic minimax and convolution bounds are the Hájek–Le Cam consequences of this property (not
formalized). -/
def LAN (η : P3Vec r) : Prop :=
  (∀ u : ℕ → P3Vec q, (∃ T, ∀ n, ‖u n‖ ≤ T) →
    TendstoInMeasure (M.QM η)
      (fun n ω => M.L n (u n) η ω - M.L n 0 η ω -
        (inner ℝ (u n) (M.Z n η ω) - (1 / 2) * P3qf (M.Γn n η) (u n))) atTop 0) ∧
  (∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun n => M.Γn (φ n) η) atTop (𝓝 Γ) →
    TendstoInDistribution (fun n => M.Z (φ n) η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ))

/-- **Efficient expansion under `P_{ϑ₀,η}`**: an estimator in local coordinates `Tₙ = Δₙ⁻¹(ϑ̂ₙ - ϑ₀)`
satisfies `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` (`Γₙ = Γₙ(η₀)`). -/
def Expand (T : ℕ → M.Ω → P3Vec q) (η : P3Vec r) : Prop :=
  TendstoInMeasure (M.QM η) (fun n ω => T n ω - P3act (M.Γn n M.η0)⁻¹ (M.Z n η ω)) atTop 0

/-- Asymptotic maximizer of `Lik` over `U × H₁`: the maximization property fails with probability
tending to zero (outer probability).  Exact maximizers are a special case (`P3Model.isAsMax_of_max`). -/
def IsAsMax (Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ) (U : ℕ → Set (P3Vec q)) (H1 : Set (P3Vec r))
    (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r) : Prop :=
  Tendsto (fun n => M.QM M.η0 {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧
    ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0)

/-- Exact maximizer of `Lik` over `U × H₁`, at every `n` and `ω`. -/
def IsMax (Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ) (U : ℕ → Set (P3Vec q)) (H1 : Set (P3Vec r))
    (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r) : Prop :=
  ∀ n ω, uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω

lemma isAsMax_of_max {Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ} {U : ℕ → Set (P3Vec q)}
    {H1 : Set (P3Vec r)} {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r}
    (h : M.IsMax Lik U H1 uh eh) : M.IsAsMax Lik U H1 uh eh := by
  unfold IsAsMax
  have : ∀ n, {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧
      ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)} = ∅ := by
    intro n; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact h n ω
  simp only [this, measure_empty]
  exact tendsto_const_nhds

open Classical in
/-- The one-step estimator in local coordinates: `ûₙ = ũₙ + (ΔÎΔ)⁻¹ Δ∇ℓₙ(ũₙ,η*)`, and `ûₙ = ũₙ` if
`ũₙ ∉ 𝒰ₙ` or `Î` is singular. -/
def IsOneStep (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)) (ut : ℕ → M.Ω → P3Vec q)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → M.Ω → P3Vec q) : Prop :=
  ∀ n ω, T n ω = if ut n ω ∈ calU n ∧ (Ihat n ω).det ≠ 0 then
    ut n ω + P3act (P3norm (M.Δ n) (Ihat n ω))⁻¹ (M.score n (ut n ω) ηs ω) else ut n ω

/-- `Î` is admissible: `Δₙ{Î - Iₙ(ũ,η*)}Δₙ → 0` in `P₀`-probability (entrywise). -/
def AdmissibleI (ηs : P3Vec r) (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ) :
    Prop :=
  ∀ i j, TendstoInMeasure (M.QM M.η0)
    (fun n ω => P3norm (M.Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j) atTop 0

end P3Model

/-! ## 4. The tools as named hypotheses about the model -/

/-- **`thm:lk-main` (likelihood theorem)**, for the given model, as a named hypothesis.  Each field is the
corresponding part with its exact hypotheses: (a) LAN under the local hypotheses; (b) uniform local
expansion and the one-step estimator; (c) nuisance stability (c1)–(c5) under the hypotheses of (c) at
`η`; (d1) every (asymptotic) maximizer over `Uₙ × H₁` under all the hypotheses; (e) the same for REML.
*Not in Mathlib*: Gaussian chaos CLT, hypercontractivity, Le Cam theory.  (d1) is read for maximizers
on events of probability tending to one; its proof works on such events (needed for `cor:lk-near`). -/
structure P3LkMain {q r : ℕ} (M : P3Model q r) (nobs : ℕ → ℝ) : Prop where
  a : M.Local nobs → M.LAN M.η0
  b_unif : M.Local nobs → ∀ T : ℝ,
    (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u M.η0 ω - M.Z n M.η0 ω + P3act (M.Γn n M.η0) u‖}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (M.Info n u M.η0) - M.Γn n M.η0) i j| ≤ ε)
  b_onestep : M.Local nobs → ∀ (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)),
    (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
    M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
      (T : ℕ → M.Ω → P3Vec q), P3OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
      M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η
  c : ∀ η, M.HypC nobs η →
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    M.LAN η ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → M.Expand T η)
  d1 : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
      M.Expand uh M.η0
  e : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      M.Expand uh M.η0

/-- **`thm:lk-field` (the field on `D`)**, as a named hypothesis: with `Lfield η` the log-likelihood ratio
of the whole field on `D` (a version continuous in `η`), `FD V` the statement that `V` is measurable
with respect to the σ-algebra `F_D` of the field, and
`fieldEquiv η` the equivalence of the laws of the field at `(ϑ₀,η)` and `(ϑ₀,η₀)`:
(i) `Lₙ(η) → L(η)` in `P₀`-probability; (ii) asymptotic independence of `Zₙ` from `F_D` (characteristic
functions against bounded `F_D`-measurable `V`); (iv) under all the hypotheses, `sup_H|Lₙ - L| → 0` and
every maximizer's nuisance converges in probability to the set of maximizers of `L` on `H₁`.
*Not in Mathlib*: Feldman–Hájek, fourth-moment theorem, conditional expectations of Gaussian chaos. -/
structure P3LkField {q r : ℕ} (M : P3Model q r) (nobs : ℕ → ℝ) (FD : (M.Ω → ℝ) → Prop)
    (Lfield : P3Vec r → M.Ω → ℝ) (fieldEquiv : P3Vec r → Prop) : Prop where
  i : ∀ η, fieldEquiv η →
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lfield η ω) atTop 0
  ii : M.Local nobs → ∀ (u : P3Vec q) (t : ℝ) (V : M.Ω → ℝ), FD V → (∃ B, ∀ ω, |V ω| ≤ B) →
    Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * t * inner ℝ u (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0)) -
      Complex.exp (-(t ^ 2 / 2 * P3qf (M.Γn n M.η0) u)) * ∫ ω, (V ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0)
  iv : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    (∀ η ∈ H, fieldEquiv η) → ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r),
      M.IsAsMax M.L U H1 uh eh →
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lfield η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lfield η' ω ≤ Lfield η ω}) atTop 0

/-- The conclusion of **`cor:far`** on a far region `far ⊆ ℝ^q × ℝ^r` (local coordinates): for every
`K`, `P₀(sup_{far} Lₙ ≥ -K) → 0`. -/
def P3FarBound {q r : ℕ} (M : P3Model q r) (far : ℕ → Set (P3Vec q × P3Vec r)) : Prop :=
  ∀ K : ℝ, Tendsto (fun n => M.QM M.η0 {ω | ∃ p ∈ far n, -K ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0)

namespace P3Model

variable {q r : ℕ} (M : P3Model q r)

/-! ## 5. Logic of the likelihood theory (proved) -/

/-- **"All the hypotheses imply the hypotheses of (c) at every `η ∈ H`"** (`sec:lk-hyp`, last
sentence): proved from the definitions, using `η₀ ∈ H`, convexity of `H` and `0 ∈ 𝒰ₙ`. -/
theorem hypC_of_allHyp {nobs : ℕ → ℝ} {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)}
    (h : M.AllHyp nobs calU U H H1) {η : P3Vec r} (hη : η ∈ H) : M.HypC nobs η := by
  obtain ⟨hP, hF1, hF2, hF3, hF4, hF5, hE, hN, -, hB⟩ := h
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ calU n := by
    filter_upwards [hP.calU_ball 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  refine ⟨⟨?_, hF3, hF4, ?_⟩, hF5, ?_, ?_, hB η hη⟩
  · intro T a ε hε
    filter_upwards [hF2 T a ε hε] with n hn u hu η' hη'
    exact hn u hu η' (by rw [Set.mem_singleton_iff.mp hη']; exact hP.η0_mem)
  · intro T
    filter_upwards [hE, hP.calU_ball T] with n hn hb u hu η' hη'
    exact hn u (hb hu) η' (by rw [Set.mem_singleton_iff.mp hη']; exact hP.η0_mem)
  · obtain ⟨c1, C1, hc1, hev⟩ := hF1
    refine ⟨c1, C1, hc1, ?_⟩
    filter_upwards [hev, h0] with n hn h0n
    exact ⟨(hn 0 h0n η hη).1, (hn 0 h0n η hη).2.1⟩
  · filter_upwards [hN, h0] with n hn h0n η' hη'
    exact (hn 0 h0n η' (hP.H_convex.segment_subset hP.η0_mem hη hη')).1

/-- **`cor:lk-near`, "consequently" part (proved)**: an asymptotic maximizer over `U × H₁` that lies in
the near region `Uₙᵉᵃʳ ⊆ U` with probability tending to one is an asymptotic maximizer over
`Uₙᵉᵃʳ × H₁`. -/
theorem isAsMax_near {Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ} {U Unear : ℕ → Set (P3Vec q)}
    {H1 : Set (P3Vec r)} {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r}
    (hsub : ∀ n, Unear n ⊆ U n) (hmax : M.IsAsMax Lik U H1 uh eh)
    (hin : Tendsto (fun n => M.QM M.η0 {ω | uh n ω ∉ Unear n}) atTop (𝓝 0)) :
    M.IsAsMax Lik Unear H1 uh eh := by
  unfold IsAsMax at *
  have hsum := hmax.add hin
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc
  exact hω ⟨h4, h2, fun u hu η hη => h3 u (hsub n hu) η hη⟩

/-- **Maximizers lie in the near region (proved)**: if `U ⊆ Unear ∪ far`, the far bound holds
(`cor:far`), and the comparison point `(0, ηc) ∈ U × H₁` has a lower-tight log-likelihood ratio
(`ηc = η₀`: `Lₙ(0,η₀) = 0`; `ηc = η*`: `O_P(1)` by `thm:lk-main`(c3) and Le Cam's first lemma), then every
asymptotic maximizer over `U × H₁` lies in `Unear` with probability tending to one. -/
theorem max_in_near {U Unear : ℕ → Set (P3Vec q)} {H1 : Set (P3Vec r)}
    {far : ℕ → Set (P3Vec q × P3Vec r)} {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r}
    {ηc : P3Vec r} (hcov : ∀ n, ∀ u ∈ U n, u ∉ Unear n → ∀ η ∈ H1, (u, η) ∈ far n)
    (h0 : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n) (hηc : ηc ∈ H1)
    (hfar : P3FarBound M far) (hcmp : P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω))
    (hmax : M.IsAsMax M.L U H1 uh eh) :
    Tendsto (fun n => M.QM M.η0 {ω | uh n ω ∉ Unear n}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- split ε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * 3 ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hp := ENNReal.toReal_pos hε.ne' h
      refine ⟨ε.toReal / 3, by positivity, ?_⟩
      have e1 : ENNReal.ofReal (ε.toReal / 3) * 3 = ENNReal.ofReal (ε.toReal / 3 * 3) := by
        rw [ENNReal.ofReal_mul (by positivity)]; simp
      rw [e1, div_mul_cancel₀ _ (by norm_num), ENNReal.ofReal_toReal h]
  obtain ⟨K, hK⟩ := hcmp δ hδ
  have hf := (ENNReal.tendsto_nhds_zero.mp (hfar K)) (ENNReal.ofReal δ) (by simpa using hδ)
  have hm := (ENNReal.tendsto_nhds_zero.mp hmax) (ENNReal.ofReal δ) (by simpa using hδ)
  filter_upwards [hK, hf, hm, h0] with n hKn hfn hmn h0n
  have hsub : {ω | uh n ω ∉ Unear n} ⊆
      {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, M.L n u η ω ≤ M.L n (uh n ω) (eh n ω) ω)}
        ∪ {ω | ∃ p ∈ far n, -K ≤ M.L n p.1 p.2 ω} ∪ {ω | M.L n 0 ηc ω < -K} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases hA : uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, M.L n u η ω ≤ M.L n (uh n ω) (eh n ω) ω
    · by_cases hB : M.L n 0 ηc ω < -K
      · exact Or.inr hB
      · refine Or.inl (Or.inr ⟨(uh n ω, eh n ω), hcov n _ hA.1 hω _ hA.2.1, ?_⟩)
        push Not at hB
        exact hB.trans (hA.2.2 0 h0n ηc hηc)
    · exact Or.inl (Or.inl hA)
  calc M.QM M.η0 {ω | uh n ω ∉ Unear n}
      ≤ M.QM M.η0 _ + M.QM M.η0 _ + M.QM M.η0 _ :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal δ * 3 := by ring
    _ ≤ ε := hδε

/-- The comparison point `(0, η₀)`: `Lₙ(0,η₀) = 0` is lower-tight. -/
lemma lowerTight_base : P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 M.η0 ω) := by
  intro ε hε
  refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
  have : {ω | M.L n 0 M.η0 ω < -1} = ∅ := by
    ext ω; simp [M.L_base n ω]
  simp [this]

/-- **Expansion ⇒ asymptotic normality (proved)**: `Expand T η`, `Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}` and
`Γₙ → Γ` positive definite give `Tₙ ⇒ N(0,Γ⁻¹)` (for measurable `Tₙ`). -/
theorem asN_of_expand {T : ℕ → M.Ω → P3Vec q} {η : P3Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hT : M.Expand T η)
    (hZ : TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ))
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hTm : ∀ n, AEMeasurable (T n) (M.QM η)) :
    TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹) :=
  P3_asN_of_expansion (M.QM η) (fun n => M.Z n η) T (fun n => M.Γn n M.η0) Γ hZ hΓn hΓ hT hTm

/-- The CLT part of LAN along the full sequence when `Γₙ(η) → Γ`. -/
lemma clt_of_LAN {η : P3Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ} (h : M.LAN η)
    (hΓ : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ) :=
  h.2 id Γ strictMono_id hΓ

/-- LAN with the limit matrix: if `Γₙ(η) → Γ`, then for fixed `u`,
`log dP_{u,η}/dP_{0,η} = u⊤Zₙ(η) - ½u⊤Γu + o_P(1)` (proved from `LAN`). -/
lemma LAN_limit {η : P3Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ} (h : M.LAN η)
    (hΓ : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ)) (u : P3Vec q) :
    TendstoInMeasure (M.QM η) (fun n ω => M.L n u η ω - M.L n 0 η ω -
      (inner ℝ u (M.Z n η ω) - (1 / 2) * P3qf Γ u)) atTop 0 := by
  have h1 := h.1 (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩
  -- the deterministic difference ½(u⊤Γₙu - u⊤Γu) → 0
  have hq : Tendsto (fun n => (1 / 2 : ℝ) * P3qf Γ u - (1 / 2) * P3qf (M.Γn n η) u) atTop (𝓝 0) := by
    have hc : Continuous (fun A : Matrix (Fin q) (Fin q) ℝ => P3qf A u) := by
      unfold P3qf; simp only [dotProduct, mulVec]
      fun_prop
    have := ((hc.tendsto Γ).comp hΓ).const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ) * P3qf Γ u)).sub this
  have h3 := P3_tim_add_det (M.QM η) h1 hq
  refine h3.congr_left (fun n => Filter.Eventually.of_forall fun ω => ?_)
  ring

end P3Model

/-! ## 6. Uniform convergence on compacts and `O_P(1)` pilots (used for `thm:onestep`) -/

/-- If `sup_{|u|≤T}|gₙ(u)| → 0` for every `T` (deterministic) and `ũₙ = O_P(1)`, then `gₙ(ũₙ) → 0` in
probability (proved).  Used to show that the Whittle information is an admissible `Î`. -/
theorem P3_oP_of_OP_unif {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {q : ℕ}
    (g : ℕ → P3Vec q → ℝ) (ut : ℕ → Ω → P3Vec q)
    (hg : ∀ T ε, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → |g n u| ≤ ε)
    (hut : P3OP P ut) : TendstoInMeasure P (fun n ω => g n (ut n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with hδt | hδt
  · exact Filter.Eventually.of_forall fun n => by simp [hδt]
  obtain ⟨K, hK⟩ := hut δ.toReal (ENNReal.toReal_pos hδ.ne' hδt)
  filter_upwards [hg K (ε / 2) (by positivity), hK] with n hn hKn
  calc P {ω | ε ≤ ‖g n (ut n ω) - (0 : Ω → ℝ) ω‖} ≤ P {ω | K < ‖ut n ω‖} := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
        by_contra hc
        push Not at hc
        have h1 := hn (ut n ω) hc
        linarith
    _ ≤ ENNReal.ofReal δ.toReal := hKn
    _ = δ := ENNReal.ofReal_toReal hδt


/-! ## 7. Deterministic asymptotics on grids (proved) -/

/-- **Change of norming** (`lem:pc-norm`, deterministic part; also `rem:pc-info`, the norming
`diag(I)^{-1/2}` versus `diag(J)^{-1/2}`).  Let `δ_a = J_{aa}^{-1/2}`, `δ*_a = J*_{aa}^{-1/2}` with positive
diagonals.  If `Δ(J* - J)Δ → 0` and `ΔJΔ → Γ`, then `δ*_a/δ_a → 1` for every `a`, and `Δ*J*Δ* → Γ`. -/
theorem P3_norming_change {q : ℕ} (J Js : ℕ → Matrix (Fin q) (Fin q) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hJpos : ∀ n a, 0 < J n a a) (hJspos : ∀ n a, 0 < Js n a a)
    (hdiff : Tendsto (fun n => P3norm (fun a => (J n a a) ^ (-(1:ℝ)/2)) (Js n - J n)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => P3norm (fun a => (J n a a) ^ (-(1:ℝ)/2)) (J n)) atTop (𝓝 Γ)) :
    (∀ a, Tendsto (fun n => (Js n a a) ^ (-(1:ℝ)/2) / (J n a a) ^ (-(1:ℝ)/2)) atTop (𝓝 1)) ∧
    Tendsto (fun n => P3norm (fun a => (Js n a a) ^ (-(1:ℝ)/2)) (Js n)) atTop (𝓝 Γ) := by
  set δ : ℕ → Fin q → ℝ := fun n a => (J n a a) ^ (-(1:ℝ)/2) with hδ
  set δs : ℕ → Fin q → ℝ := fun n a => (Js n a a) ^ (-(1:ℝ)/2) with hδs
  have hδpos : ∀ n a, 0 < δ n a := fun n a => Real.rpow_pos_of_pos (hJpos n a) _
  have hδspos : ∀ n a, 0 < δs n a := fun n a => Real.rpow_pos_of_pos (hJspos n a) _
  -- δ_a² J_aa = 1
  have hsq : ∀ n a, δ n a * J n a a * δ n a = 1 := by
    intro n a
    have h := hJpos n a
    have e : (J n a a) ^ (-(1:ℝ)/2) * (J n a a) ^ (-(1:ℝ)/2) = (J n a a)⁻¹ := by
      rw [← Real.rpow_add h, show (-(1:ℝ)/2 + -(1:ℝ)/2) = -1 by norm_num, Real.rpow_neg_one]
    calc δ n a * J n a a * δ n a = ((J n a a) ^ (-(1:ℝ)/2) * (J n a a) ^ (-(1:ℝ)/2)) * J n a a := by
          simp only [hδ]; ring
      _ = 1 := by rw [e, inv_mul_cancel₀ h.ne']
  -- x_n := δ_a² J*_aa → 1
  have hx : ∀ a, Tendsto (fun n => δ n a * Js n a a * δ n a) atTop (𝓝 1) := by
    intro a
    have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hdiff a) a
    simp only [P3norm_apply, Matrix.sub_apply, Matrix.zero_apply] at h1
    have : (fun n => δ n a * Js n a a * δ n a) = fun n => δ n a * (Js n a a - J n a a) * δ n a + 1 := by
      funext n; rw [← hsq n a]; ring
    rw [this]; simpa using h1.add_const 1
  -- δ*_a/δ_a = (δ_a² J*_aa)^{-1/2}
  have hratio : ∀ n a, δs n a / δ n a = (δ n a * Js n a a * δ n a) ^ (-(1:ℝ)/2) := by
    intro n a
    have hJ := hJpos n a; have hJs := hJspos n a
    have hd := hδpos n a
    have e1 : δ n a * Js n a a * δ n a = Js n a a / J n a a := by
      have := hsq n a
      field_simp
      nlinarith [this]
    rw [e1, Real.div_rpow hJs.le hJ.le]
  have hr : ∀ a, Tendsto (fun n => δs n a / δ n a) atTop (𝓝 1) := by
    intro a
    have hc : ContinuousAt (fun x : ℝ => x ^ (-(1:ℝ)/2)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have := hc.tendsto.comp (hx a)
    simp only [Real.one_rpow] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]; rw [hratio]
  refine ⟨hr, ?_⟩
  apply tendsto_pi_nhds.mpr; intro a
  apply tendsto_pi_nhds.mpr; intro b
  have hab : Tendsto (fun n => P3norm (δ n) (Js n) a b) atTop (𝓝 (Γ a b)) := by
    have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hdiff a) b
    have h2 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim a) b
    have := h1.add h2
    simp only [Matrix.zero_apply, zero_add] at this
    refine this.congr fun n => ?_
    simp only [P3norm_apply, Matrix.sub_apply]; ring
  have := ((hr a).mul (hr b)).mul hab
  simp only [one_mul] at this
  refine this.congr fun n => ?_
  change δs n a / δ n a * (δs n b / δ n b) * P3norm (δ n) (Js n) a b = P3norm (δs n) (Js n) a b
  rw [P3norm_apply, P3norm_apply]
  have ha := hδpos n a; have hb := hδpos n b
  clear_value δ δs
  field_simp

/-- **Decoupling at a logarithmic rate** (`thm:gammaS`(a), also `cor:closedform`(a) and `rem:ls`):
if `|J_{Jb}| ≤ C√y`, `J_{JJ} ≥ c·x` and `J_{bb} ≥ c·y` with `x → ∞`, `y > 0`, then the normalized entry
`J_{Jb}/(J_{JJ}J_{bb})^{1/2} → 0` (at the rate `x^{-1/2}`; `x = log(1/h)`, `y = h^{-d}` or `h^{2γ_b-d}`). -/
theorem P3_decouple {x y Jab Jaa Jbb : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hx : Tendsto x atTop atTop) (hy : ∀ n, 0 < y n)
    (hab : ∀ᶠ n in atTop, |Jab n| ≤ C * Real.sqrt (y n))
    (haa : ∀ᶠ n in atTop, c * x n ≤ Jaa n) (hbb : ∀ᶠ n in atTop, c * y n ≤ Jbb n) :
    Tendsto (fun n => Jab n / Real.sqrt (Jaa n * Jbb n)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n in atTop, |Jab n / Real.sqrt (Jaa n * Jbb n)| ≤ (|C| / c) * (Real.sqrt (x n))⁻¹ := by
    filter_upwards [hab, haa, hbb, hx.eventually_gt_atTop 0] with n h1 h2 h3 h4
    have hyn := hy n
    have hA : 0 < Jaa n := lt_of_lt_of_le (by positivity) h2
    have hB : 0 < Jbb n := lt_of_lt_of_le (by positivity) h3
    have hs : Real.sqrt (c * x n) * Real.sqrt (c * y n) ≤ Real.sqrt (Jaa n * Jbb n) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (mul_le_mul h2 h3 (by positivity) hA.le)
    have hpos : 0 < Real.sqrt (c * x n) * Real.sqrt (c * y n) := by positivity
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hA hB))]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hA hB))]
    have e : (|C| / c) * (Real.sqrt (x n))⁻¹ * (Real.sqrt (c * x n) * Real.sqrt (c * y n)) =
        |C| * Real.sqrt (y n) := by
      rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
      have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have : 0 < Real.sqrt (x n) := Real.sqrt_pos.mpr h4
      field_simp
      rw [Real.sq_sqrt hc.le]
    calc |Jab n| ≤ C * Real.sqrt (y n) := h1
      _ ≤ |C| * Real.sqrt (y n) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      _ = (|C| / c) * (Real.sqrt (x n))⁻¹ * (Real.sqrt (c * x n) * Real.sqrt (c * y n)) := e.symm
      _ ≤ (|C| / c) * (Real.sqrt (x n))⁻¹ * Real.sqrt (Jaa n * Jbb n) := by
        apply mul_le_mul_of_nonneg_left hs; positivity
  have hlim : Tendsto (fun n => (|C| / c) * (Real.sqrt (x n))⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun n => (Real.sqrt (x n))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp hx).inv_tendsto_atTop
    simpa using this.const_mul (|C| / c)
  exact squeeze_zero_norm' (hbound.mono fun n h => by rwa [Real.norm_eq_abs]) hlim

/-- **`(Γ⁻¹)_{JJ} = 1` for a decoupled coordinate** (`cor:closedform`(a), `cor:boundsS`(a)): if row `J` of
an invertible `Γ` is the unit vector `e_J`, then `(Γ⁻¹)_{JJ} = 1` (indeed column `J` of `Γ⁻¹` is `e_J`). -/
theorem P3_inv_decoupled {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : IsUnit Γ.det) (J : Fin q)
    (hrow : ∀ b, Γ b J = if b = J then 1 else 0) : Γ⁻¹ J J = 1 := by
  have hcol : Γ *ᵥ (Pi.single J 1) = Pi.single J 1 := by
    funext b
    simp [mulVec, dotProduct, Pi.single_apply, hrow b]
  have : Γ⁻¹ *ᵥ (Pi.single J 1) = Pi.single J 1 := by
    conv_lhs => rw [← hcol]
    rw [mulVec_mulVec, nonsing_inv_mul _ hΓ, one_mulVec]
  have h := congrFun this J
  simpa [mulVec, dotProduct, Pi.single_apply] using h

/-- **Raw coordinates** (`cor:boundsS`(b), `rem:raw`): along `e = (-2L, 1)` in `(τᶜ, β)`, the Whittle
information `e⊤Je = 4L²J_{ττ} - 4LJ_{τβ} + J_{ββ}` is `4L²J_{ττ}{1 + O(1/L)}` when `J_{ββ} ≤ K·J_{ττ}`,
`J_{ττ} > 0` and `|J_{τβ}| ≤ (J_{ττ}J_{ββ})^{1/2}`, with `L → ∞`. -/
theorem P3_raw_info {Lh Jtt Jtb Jbb : ℕ → ℝ} {K : ℝ} (hL : Tendsto Lh atTop atTop)
    (htt : ∀ n, 0 < Jtt n) (hbb0 : ∀ n, 0 ≤ Jbb n) (hbb : ∀ n, Jbb n ≤ K * Jtt n)
    (hcs : ∀ n, |Jtb n| ≤ Real.sqrt (Jtt n * Jbb n)) :
    Tendsto (fun n => (4 * Lh n ^ 2 * Jtt n - 4 * Lh n * Jtb n + Jbb n) / (4 * Lh n ^ 2 * Jtt n))
      atTop (𝓝 1) := by
  have hK : 0 ≤ K := by
    have := hbb 0; have := htt 0; have := hbb0 0; nlinarith
  -- |Jtb| ≤ √K Jtt
  have hcs' : ∀ n, |Jtb n| ≤ Real.sqrt K * Jtt n := by
    intro n
    calc |Jtb n| ≤ Real.sqrt (Jtt n * Jbb n) := hcs n
      _ ≤ Real.sqrt (Jtt n * (K * Jtt n)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hbb n) (htt n).le)
      _ = Real.sqrt K * Jtt n := by
          rw [show Jtt n * (K * Jtt n) = K * Jtt n ^ 2 by ring, Real.sqrt_mul hK,
            Real.sqrt_sq (htt n).le]
  have hbound : ∀ᶠ n in atTop, |(4 * Lh n ^ 2 * Jtt n - 4 * Lh n * Jtb n + Jbb n) / (4 * Lh n ^ 2 * Jtt n) - 1|
      ≤ (Real.sqrt K + K) * (Lh n)⁻¹ := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hJ := htt n
    have hLp : 0 < Lh n := by linarith
    have hden : 0 < 4 * Lh n ^ 2 * Jtt n := by positivity
    rw [show (4 * Lh n ^ 2 * Jtt n - 4 * Lh n * Jtb n + Jbb n) / (4 * Lh n ^ 2 * Jtt n) - 1 =
      (-(4 * Lh n * Jtb n) + Jbb n) / (4 * Lh n ^ 2 * Jtt n) by field_simp; ring]
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have h1 : |-(4 * Lh n * Jtb n) + Jbb n| ≤ 4 * Lh n * (Real.sqrt K * Jtt n) + K * Jtt n := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * Lh n), abs_of_nonneg (hbb0 n)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hcs' n) (by positivity)) (hbb n)
    have h2 : 4 * Lh n * (Real.sqrt K * Jtt n) + K * Jtt n ≤
        (Real.sqrt K + K) * (Lh n)⁻¹ * (4 * Lh n ^ 2 * Jtt n) := by
      rw [show (Real.sqrt K + K) * (Lh n)⁻¹ * (4 * Lh n ^ 2 * Jtt n) =
        4 * Lh n * (Real.sqrt K * Jtt n) + 4 * Lh n * K * Jtt n by field_simp]
      have : K * Jtt n ≤ 4 * Lh n * K * Jtt n := by
        have : 0 ≤ K * Jtt n := by positivity
        nlinarith
      linarith
    exact h1.trans h2
  have hlim : Tendsto (fun n => (Real.sqrt K + K) * (Lh n)⁻¹) atTop (𝓝 0) := by
    simpa using hL.inv_tendsto_atTop.const_mul (Real.sqrt K + K)
  have := squeeze_zero_norm' (hbound.mono fun n h => by rwa [Real.norm_eq_abs]) hlim
  simpa using this.add_const 1

/-- **Efficiency of the closed-form estimator in a boundary coordinate** (`cor:closedform`(a)): the
closed-form variance is `{eff(χ) J'ₙ}⁻¹{1+o(1)}`, the bound `{(Γ⁻¹)_{JJ}/J_{JJ}}{1+o(1)} = J_{JJ}⁻¹{1+o(1)}`, and the
two integrals differ by `O(1)` while `J → ∞` (band `|k| ≤ cπ/h` versus the cell `C_h`).  Then
`bound/variance → eff(χ)`. -/
theorem P3_closedform_boundary {var bnd Jn Jp : ℕ → ℝ} {eff B : ℝ} (heff : 0 < eff)
    (hvar : Tendsto (fun n => var n * (eff * Jp n)) atTop (𝓝 1))
    (hbnd : Tendsto (fun n => bnd n * Jn n) atTop (𝓝 1))
    (hJ : Tendsto Jn atTop atTop) (hdiff : ∀ n, |Jp n - Jn n| ≤ B) :
    Tendsto (fun n => bnd n / var n) atTop (𝓝 eff) := by
  have hratio : Tendsto (fun n => Jp n / Jn n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (Jp n - Jn n) / Jn n) atTop (𝓝 0) := by
      have hb : ∀ᶠ n in atTop, ‖(Jp n - Jn n) / Jn n‖ ≤ B * (Jn n)⁻¹ := by
        filter_upwards [hJ.eventually_gt_atTop 0] with n hn
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hdiff n) (inv_nonneg.mpr hn.le)
      exact squeeze_zero_norm' hb (by simpa using hJ.inv_tendsto_atTop.const_mul B)
    have := h1.add_const 1
    simp only [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hJ.eventually_gt_atTop 0] with n hn
    field_simp; ring
  -- bnd/var = eff · (bnd Jn) · (Jp/Jn) / (var eff Jp)
  have hv0 : ∀ᶠ n in atTop, var n * (eff * Jp n) ≠ 0 :=
    hvar.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have := ((hbnd.mul hratio).const_mul eff).div hvar one_ne_zero
  simp only [mul_one, div_one] at this
  refine this.congr' ?_
  filter_upwards [hv0, hJ.eventually_gt_atTop 0] with n hv hn
  have hvn : var n ≠ 0 := left_ne_zero_of_mul hv
  have hJp : Jp n ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hv)
  show eff * (bnd n * Jn n * (Jp n / Jn n)) / (var n * (eff * Jp n)) = bnd n / var n
  field_simp


/-! ## 8. Explicit constants (proved) -/

/-- Whittle information of the leading coefficient on the grid (`cor:closedform`(b), `cor:matern`(a),
`cor:boundsS`(b)): `J_{h,ττ} = |D||C_h|/{2(2π)^d}` with `|C_h| = (2π/h)^d` equals `|D|h^{-d}/2`, so the bound is
`J_{h,ττ}⁻¹ = 2h^d/|D| = 2/n` with `n = |D|h^{-d}`. -/
theorem P3_Jtau (Dv h : ℝ) (d : ℕ) (hD : 0 < Dv) (hh : 0 < h) :
    Dv / (2 * (2 * Real.pi) ^ d) * (2 * Real.pi / h) ^ d = Dv / (2 * h ^ d) ∧
    (Dv / (2 * h ^ d))⁻¹ = 2 / (Dv / h ^ d) := by
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [div_pow]; field_simp
  · field_simp

/-- Mat\'ern range in `d = 4` (`ex:matern`, `thm:gammaS`(b), `cor:boundsS`(a), `cor:matern`(b)): with
`∫_{C_h}s_2² = 2π²β²L` (`|S³| = 2π²`, `L = log(1/h)`), `J_{h,22} = |D|/{2(2π)⁴}·2π²β²L = |D|β²L/(16π²)`; the
bound is its inverse `16π²/(|D|β²L)`; with `n = |D|h^{-4}`, `J_{h,22} = |D|β²(log n - log|D|)/(64π²)`
(main text: `|D|β² log n/(64π²)` to first order, as in Part 1). -/
theorem P3_matern_d4 (Dv β h : ℝ) (hD : 0 < Dv) (hβ : 0 < β) (hh : 0 < h) (hh1 : h < 1) :
    Dv / (2 * (2 * Real.pi) ^ 4) * (2 * Real.pi ^ 2 * β ^ 2 * Real.log (1 / h)) =
      Dv * β ^ 2 * Real.log (1 / h) / (16 * Real.pi ^ 2) ∧
    (Dv * β ^ 2 * Real.log (1 / h) / (16 * Real.pi ^ 2))⁻¹ =
      16 * Real.pi ^ 2 / (Dv * β ^ 2 * Real.log (1 / h)) ∧
    Dv * β ^ 2 * Real.log (1 / h) / (16 * Real.pi ^ 2) =
      Dv * β ^ 2 * (Real.log (Dv / h ^ 4) - Real.log Dv) / (64 * Real.pi ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by field_simp; ring, by rw [inv_div], ?_⟩
  have hl : Real.log (Dv / h ^ 4) - Real.log Dv = 4 * Real.log (1 / h) := by
    rw [Real.log_div hD.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  rw [hl]; field_simp; ring

/-- The closed-form estimator in the Mat\'ern range, `d = 4` (`cor:boundsS`(a), `cor:matern`(b),
`cor:onestepmatern`): variance `16π²/{|D|β² eff(χ) L}` against the bound `16π²/(|D|β²L)`: efficiency
`eff(χ)`, i.e. a variance larger by the factor `1/eff(χ)`. -/
theorem P3_matern_closedform (Dv β L eff : ℝ) (hD : 0 < Dv) (hβ : 0 < β) (hL : 0 < L) (he : 0 < eff) :
    (16 * Real.pi ^ 2 / (Dv * β ^ 2 * L)) / (16 * Real.pi ^ 2 / (Dv * β ^ 2 * eff * L)) = eff := by
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp

/-- `cor:closedform`(b) (`Section F-sec:proofs-cor`): bound `2μ₀²h^d/|D|` for `μ₀`; closed-form variance
`μ₀²κ_χ/H` with `κ_χ = L^d/(|D|eff(χ))` and `H = ½(L/2π)^d·V·h^{-d}` frequencies (`V = |{|u| ≤ cπ}|`).
The efficiency is `eff(χ)·V/(2π)^d`. -/
theorem P3_closedform_leading (μ0 h Dv eff V Lp : ℝ) (d : ℕ) (hμ : 0 < μ0) (hh : 0 < h) (hD : 0 < Dv)
    (he : 0 < eff) (hV : 0 < V) (hLp : 0 < Lp) :
    (2 * μ0 ^ 2 * h ^ d / Dv) /
      (μ0 ^ 2 * (Lp ^ d / (Dv * eff)) / ((1 / 2) * (Lp / (2 * Real.pi)) ^ d * V * (h ^ d)⁻¹)) =
      eff * V / (2 * Real.pi) ^ d := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [div_pow]
  field_simp

/-- The numerical example after `cor:closedform` (`d = 2`, `eff(χ) = 0.36`, `c = 0.8`): the efficiency
`0.36·π(0.8π)²/(2π)²` lies in `(0.180, 0.182)` (paper: `≈ 0.18`), and the ratio of standard deviations
`1/√·` in `(2.34, 2.36)` (paper: `≈ 2.35`, observed `2.4`). -/
theorem P3_closedform_numeric :
    let e := 0.36 * (Real.pi * (0.8 * Real.pi) ^ 2) / (2 * Real.pi) ^ 2
    0.180 < e ∧ e < 0.182 ∧ 2.34 < 1 / Real.sqrt e ∧ 1 / Real.sqrt e < 2.36 := by
  intro e
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : e = 0.0576 * Real.pi := by simp only [e]; field_simp; ring
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hlo : 0.180 < e := by rw [he]; nlinarith
  have hhi : e < 0.182 := by rw [he]; nlinarith
  have hepos : 0 < e := by linarith
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [lt_div_iff₀ (Real.sqrt_pos.mpr hepos)]
    have : Real.sqrt e < Real.sqrt 0.1826 := Real.sqrt_lt_sqrt hepos.le (by linarith)
    have h3 : Real.sqrt 0.1826 < 1 / 2.34 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  · rw [div_lt_iff₀ (Real.sqrt_pos.mpr hepos)]
    have : Real.sqrt 0.1797 < Real.sqrt e := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h3 : 1 / 2.36 < Real.sqrt 0.1797 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith

/-- `cor:matern`(c): for `d ≥ 5`, `J_{h,22} ≍ h^{4-d}`, so the norming `Δ_{h,22} = J_{h,22}^{-1/2}` is of
order `h^{d/2-2}` (the rate for `α²`): `(K h^{4-d})^{-1/2} = K^{-1/2} h^{d/2-2}`. -/
theorem P3_matern_rate (K h d : ℝ) (hK : 0 < K) (hh : 0 < h) :
    (K * h ^ (4 - d)) ^ (-(1:ℝ)/2) = K ^ (-(1:ℝ)/2) * h ^ (d / 2 - 2) := by
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le]
  congr 2; ring


/-! ## 9. Grids: atoms and the named analytic lemmas of `sec:pc-grids` -/

/-- Grid-specific objects of `sec:pc-grids` attached to a model (atoms).  For unknown smoothness the
same fields are read in centered coordinates (Assumptions E–G instead of A–C). -/
structure P3Grid {q r : ℕ} (M : P3Model q r) where
  /-- Whittle information `J_h(ϑ₀ + Δₙu, η)` -/
  Jw : ℕ → P3Vec q → P3Vec r → Matrix (Fin q) (Fin q) ℝ
  /-- Assumptions A–B (resp. E–F) for the model `ϑ ↦ f_{ϑ,η}` -/
  AssAB : P3Vec r → Prop
  /-- Assumptions A–B (resp. K(i)) uniformly on the open convex neighbourhood `Θ'`, `ω`-gradients included -/
  AssABunif : Prop
  /-- first part of Assumption C (resp. G) at `η₀`: `∫_{C_h}(M^h_a)² ≤ C J_{h,aa}` -/
  AssC1 : Prop
  /-- `(M^h_a, Δ_{h,aa})_a` is an envelope system, (e1)–(e4) -/
  envSys : Prop
  /-- folded symbol bounds `|s_a| ≤ CM^h_a`, `|∇s_a| ≤ CM^h_a m₁`, and the density hypotheses of `lem:pc-info` -/
  symb : Prop
  /-- `∫_{C_h}(f_{ϑ,h}/f_{ϑ₀,h} - 1)²` at `ϑ = ϑ₀ + Δₙu` (centered coordinates if the smoothness is unknown),
  nuisance at `η₀` -/
  idInt : ℕ → P3Vec q → ℝ
  /-- Assumption H (nuisance) with the compact set `H` -/
  AssH : Set (P3Vec r) → Prop
  /-- `|∂²_η log f| ≤ C w_{γ'}` on `Θ' × H'` (Assumption J(ii)) -/
  AssH2 : Prop
  /-- Assumption K(ii): separation on the band `B_h`, at the nuisance values considered -/
  bandK : Prop
  /-- Assumption K(iii): identifiability near the truth (for every `C₀`) -/
  AssKiii : Prop

namespace P3Grid

variable {q r : ℕ} {M : P3Model q r} (G : P3Grid M)

/-- The norming is `Δ_h = diag(J_h)^{-1/2}` at the truth. -/
def normJ : Prop :=
  ∀ n a, 0 < G.Jw n 0 M.η0 a a ∧ M.Δ n a = (G.Jw n 0 M.η0 a a) ^ (-(1:ℝ)/2)

/-- Second part of Assumption C (resp. G): `Δ_hJ_hΔ_h → Γ`, positive definite. -/
def AssC2 (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 M.η0)) atTop (𝓝 Γ) ∧ Γ.PosDef

/-- Assumption D (resp. its use in Assumption J(iii)) on `U = Δ⁻¹(Θ - ϑ₀)`:
`∫_{C_h}(f_{ϑ,h}/f_{ϑ₀,h} - 1)² ≥ c|Δ_h⁻¹(ϑ-ϑ₀)|² - C`. -/
def AssD (U : ℕ → Set (P3Vec q)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤ G.idInt n u

/-! Named analytic lemmas (class-2 inputs).  Each is a precise implication between the atoms above and
the hypotheses/conclusions of `sec:lk-hyp`; each cites its paper label. -/

/-- `lem:fold`(3) (resp. `lem:symS`): Assumptions A–B give the folded symbol bounds.
*Assumed*: folding estimates for spectral densities, not in Mathlib. -/
def HypFold : Prop := G.AssAB M.η0 → G.symb

/-- `lem:pc-env` (resp. the envelope paragraph of `app:unknown`). *Assumed*: integrals of envelopes over `C_h`. -/
def HypPcEnv : Prop := G.AssAB M.η0 → G.AssC1 → G.envSys

/-- `lem:pc-info` with `lem:trace`: `Δ(I - J)Δ → 0`. *Assumed*: Christoffel upper bound and tapered
lower bound (`lem:christoffel`, `lem:pc-lower`), not in Mathlib. -/
def HypPcInfo : Prop :=
  G.normJ → G.envSys → G.symb →
    Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0)) atTop (𝓝 0)

/-- `lem:pc-local` with `lem:pc-facts`: Assumptions A–C and `Γₙ → Γ` give the local hypotheses, (F5), and
(B) at `η₀`. *Assumed*: symbol bounds and Christoffel bounds on grids. -/
def HypPcLocal (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  G.AssAB M.η0 → G.AssC1 → G.AssC2 Γ → Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) →
    M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0

/-- Proof of `thm:mle` / `thm:jointmle` / `lem:pc-nuis`: on `𝒰ₙ × H`, (F1), (F2), (E), (N) and (B) at every
`η ∈ H` (for `H = {η₀}` the nuisance parts are void). *Assumed*: `lem:pc-symb`, `lem:pc-facts`(iii),
`lem:pc-nuis`. -/
def HypGlobalVerif (nobs : ℕ → ℝ) (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) : Prop :=
  G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) →
    M.HypF1 calU H ∧ M.HypF2 H ∧ M.HypE calU H ∧ M.HypN calU H ∧ ∀ η ∈ H, M.baseB η

/-- `lem:pc-K` with `lem:kl-main`(a): Assumption D on `U` gives (K) on `U`.
*Assumed*: tapered lower bound `lem:pc-lower` for the symbol `r_u`. -/
def HypPcK (U : ℕ → Set (P3Vec q)) : Prop := G.AssABunif → G.AssD U → M.HypK U

/-- Hypotheses of `thm:lk-main`(c) on grids (paragraph before the proof of `prop:infolimit`):
`lem:pc-local` and `lem:pc-nuis`(i)–(ii) give (c) at every `η ∈ H`. -/
def HypNuisVerif (nobs : ℕ → ℝ) (H : Set (P3Vec r)) : Prop := G.AssH H → ∀ η ∈ H, M.HypC nobs η

/-- Proof of `thm:nuislan`(a), first display: `Δ{J_h(η) - J_h(η₀)}Δ → 0`. *Assumed*: `lem:pc-symb`(c)
and (e2)–(e3). -/
def HypWhittleNuis (H : Set (P3Vec r)) : Prop :=
  G.AssH H → ∀ η ∈ H, Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0)

/-- `prop:uniform`, Whittle part: uniformly on `|u| ≤ T`, `Δ{J_h(θ_u) - I_h(θ_u)}Δ → 0` at `η*`.
*Assumed*: (E) and Cauchy–Schwarz with (e2)–(e3), with `thm:lk-main`(b). -/
def HypUniformWhittle (nobs : ℕ → ℝ) (ηs : P3Vec r) : Prop :=
  M.Local nobs → ∀ (T ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
    |P3norm (M.Δ n) (G.Jw n u ηs - M.Info n u ηs) i j| ≤ ε

end P3Grid

/-- Le Cam's first lemma (as used for `thm:jointbeta`): mutual contiguity of `P_{ϑ₀,η*}` and `P₀`
makes `Lₙ(0,η*)` lower-tight under `P₀`. *Assumed*: Le Cam theory, not in Mathlib. -/
def P3HypLeCam1 {q r : ℕ} (M : P3Model q r) (ηs : P3Vec r) : Prop :=
  P3MutContig (fun n => M.Pn n 0 ηs) (fun n => M.Pn n 0 M.η0) →
    P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηs ω)

namespace P3Model

variable {q r : ℕ} {M : P3Model q r}

/-- (P) for a smaller closed `H₁ ∋ η*` follows from (P) for `H₁ = H` (proved). -/
lemma HypP.with_H1 {calU U : ℕ → Set (P3Vec q)} {H H1 H1' : Set (P3Vec r)} (h : M.HypP calU U H H1)
    (hsub : H1' ⊆ H) (hcl : IsClosed H1') (hne : H1'.Nonempty) : M.HypP calU U H H1' :=
  ⟨h.calU_convex, h.calU_ball, h.U_ball, h.U_cubes, h.H_compact, h.H_convex, h.η0_mem, hsub, hcl, hne⟩

end P3Model

open P3Model P3Grid

variable {q r : ℕ} {M : P3Model q r}

/-! ## 10. Part 3 statements (class 2) -/

/-- **`thm:info`** (and **`thm:infoS`** in centered coordinates): `Δ_h(I_h - J_h)Δ_h → 0`.
Named hypotheses: `HypFold` (`lem:fold`(3)/`lem:symS`), `HypPcEnv`, `HypPcInfo`. -/
theorem P3_thm_info (G : P3Grid M) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) :
    Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0)) atTop (𝓝 0) :=
  hinfo hnorm (henv hA hC1) (hfold hA)

/-- **`thm:lan`** (and **`thm:lanS`**): `Γₙ → Γ`, the local hypotheses hold, and for every `u`,
`log dP_{ϑ₀+Δu}/dP_{ϑ₀} = u⊤Zₙ - ½u⊤Γu + o_P(1)` with `Zₙ ⇒ N(0,Γ)`.
Named hypotheses: those of `P3_thm_info`, `HypPcLocal`, `P3LkMain`(a). -/
theorem P3_thm_lan (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (multivariateGaussian 0 Γ) := by
  have hI := P3_thm_info G hfold henv hinfo hnorm hA hC1
  have hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) :=
    P3_Gamma_tendsto M.Δ (fun n => M.Info n 0 M.η0) (fun n => G.Jw n 0 M.η0) Γ hI hC2.1
  obtain ⟨hL, hF5, hB⟩ := hloc hA hC1 hC2 hΓn
  have hLAN := tool.a hL
  exact ⟨hΓn, hL, hF5, hB, fun u => M.LAN_limit hLAN hΓn u, M.clt_of_LAN hLAN hΓn⟩

/-- **Assembly of all the hypotheses on grids** (proofs of `thm:mle`, `thm:jointmle`, and the fixed
nuisance case): (P), the local hypotheses, (F5), the global verification and (K) from Assumption D at `η₀`
give all the hypotheses of `thm:lk-main`, for any closed `H₁ ⊆ H`. -/
theorem P3_allHyp_grid (G : P3Grid M) (nobs : ℕ → ℝ) (calU U : ℕ → Set (P3Vec q))
    (H H1 : Set (P3Vec r)) (hP : M.HypP calU U H H1) (hL : M.Local nobs) (hF5 : M.HypF5)
    (hglob : G.HypGlobalVerif nobs calU H) (hK : G.HypPcK U) (hAu : G.AssABunif)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    M.AllHyp nobs calU U H H1 := by
  obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob hAu hH
  exact ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN, hK hAu hD, hB⟩

/-- **`thm:mle`**: every maximizer over `Θ` satisfies `Δ_h⁻¹(θ̂-θ₀) = Γₙ⁻¹Zₙ + o_P(1)` and (if measurable)
`⇒ N(0,Γ⁻¹)`; the same expansion for every REML maximizer.
Named hypotheses: those of `P3_thm_lan`, `HypGlobalVerif`, `HypPcK`, `P3LkMain`(d1),(e). -/
theorem P3_thm_mle (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hglob : ∀ calU, G.HypGlobalVerif nobs calU {M.η0})
    (hpcK : ∀ U, G.HypPcK U) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) := by
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ := P3_thm_lan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2
  have hall := P3_allHyp_grid G nobs calU U {M.η0} {M.η0} hP hL hF5 (hglob calU) (hpcK U) hAu
    (Or.inl rfl) hD
  refine ⟨fun uh eh hmax => ?_, fun uh eh hmax => tool.e _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)⟩
  have hexp := tool.d1 _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hC2.2 hm⟩

/-- **`thm:nuislan`** (a)–(c), for every `η ∈ H`: `Δ{J(η)-J(η₀)}Δ → 0`, `Δ{I(η)-J(η₀)}Δ → 0`, `Γₙ(η) → Γ`,
LAN at `(ϑ₀,η)` with `Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}`, and `Zₙ(η) - Zₙ(η₀) → 0` in `P₀`-probability.
Named hypotheses: those of `P3_thm_lan`, `HypNuisVerif`, `HypWhittleNuis`, `P3LkMain`(c). -/
theorem P3_thm_nuislan (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro η hη
  have hI := P3_thm_info G hfold henv hinfo hnorm hA hC1
  obtain ⟨hΓn, -⟩ := P3_thm_lan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2
  obtain ⟨hc1, hc2, -, hc4, -, -⟩ := tool.c η (hnv hH η hη)
  have hIJ : Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) := by
    have := hc1.add hI
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [P3Model.Γn, P3norm_sub]; abel
  have hΓη : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) := by
    have := hc1.add hΓn
    rw [zero_add] at this
    exact this.congr fun n => by abel
  exact ⟨hwn hH η hη, hIJ, hΓη, hc4, M.clt_of_LAN hc4 hΓη, hc2⟩

/-- **`thm:indep`**(a),(b): for `η ∈ H`, `Lₙ(η) → L(η)` in `P₀`-probability and `P_{ϑ₀,η}`, `P₀` are
mutually contiguous; the score is asymptotically independent of the field on `D`.  ((c), convergence of
experiments, is not formalized: Le Cam's theory of experiments is not available.)
Named hypotheses: `P3LkField`(i),(ii), `HypNuisVerif`, `P3LkMain`(c3), and the equivalence of the laws of
the field (Feldman–Hájek, `rem:lk-field`). -/
theorem P3_thm_indep (G : P3Grid M) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs)
    (FD : (M.Ω → ℝ) → Prop) (Lfield : P3Vec r → M.Ω → ℝ) (fieldEquiv : P3Vec r → Prop)
    (field : P3LkField M nobs FD Lfield fieldEquiv) (H : Set (P3Vec r)) (hH : G.AssH H)
    (hnv : G.HypNuisVerif nobs H) (hequiv : ∀ η ∈ H, fieldEquiv η) (hL : M.Local nobs) :
    (∀ η ∈ H, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lfield η ω) atTop 0 ∧
      P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) ∧
    (∀ (u : P3Vec q) (t : ℝ) (V : M.Ω → ℝ), FD V → (∃ B, ∀ ω, |V ω| ≤ B) →
      Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * t * inner ℝ u (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0)) -
        Complex.exp (-(t ^ 2 / 2 * P3qf (M.Γn n M.η0) u)) * ∫ ω, (V ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0)) :=
  ⟨fun η hη => ⟨field.i η (hequiv η hη), (tool.c η (hnv hH η hη)).2.2.1⟩, field.ii hL⟩

/-- **`cor:adaptive`**(a),(b): LAN at every `(ϑ₀,η)`, `η ∈ H`, with the same `Γ`; and an estimator
efficient at `η* ∈ H` is efficient at every `η ∈ H`.
Named hypotheses: those of `P3_thm_nuislan`, `P3LkMain`(c5). -/
theorem P3_cor_adaptive (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    (∀ η ∈ H, M.LAN η ∧ Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ)) ∧
    (∀ ηs ∈ H, ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → ∀ η ∈ H, M.Expand T η) := by
  have h := P3_thm_nuislan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2 H hH hnv hwn
  refine ⟨fun η hη => ⟨(h η hη).2.2.2.1, (h η hη).2.2.1⟩, fun ηs hηs T hT η hη => ?_⟩
  exact (tool.c η (hnv hH η hη)).2.2.2.2.2 ηs (hnv hH ηs hηs) T hT

/-- **`cor:adaptive`(c) / `thm:grid`(b), nuisance fixed at `η* ∈ H` (repaired route)**: under all the
hypotheses with `H₁ = {η*}` — in which (K) is required only at `η₀`, i.e. Assumption D only for the
model at `η₀` — every maximizer over `U × {η*}` is efficient at every `η ∈ H`.  The paper's cited route
(`thm:mle` for the model `ϑ ↦ f_{ϑ,η*}`) needs Assumption D at `η*`, which `ass:global` does not state;
this proof uses `thm:lk-main`(d1) with `H₁ = {η*}` and then (c5) with base `η₀`.
Named hypotheses: `P3LkMain`(d1),(c5). -/
theorem P3_cor_adaptive_c (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (calU U : ℕ → Set (P3Vec q))
    (H : Set (P3Vec r)) (ηs : P3Vec r) (hall : M.AllHyp nobs calU U H {ηs}) :
    ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η := by
  intro uh eh hmax η hη
  have hexp := tool.d1 _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)
  have hP := hall.1
  exact (tool.c η (M.hypC_of_allHyp hall hη)).2.2.2.2.2 M.η0
    (M.hypC_of_allHyp hall hP.η0_mem) uh hexp

/-- **`thm:jointmle`**: every maximizer `(ϑ̂, η̂)` over `Θ × H` has `Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`,
`⇒ N(0,Γ⁻¹)` (if measurable); `sup_H|Lₙ - L| → 0` and `dist(η̂, argmax_H L) → 0` in probability.
Named hypotheses: `P3LkMain`(d1), `P3LkField`(iv), equivalence of the laws of the field. -/
theorem P3_thm_jointmle (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (FD : (M.Ω → ℝ) → Prop) (Lfield : P3Vec r → M.Ω → ℝ) (fieldEquiv : P3Vec r → Prop)
    (field : P3LkField M nobs FD Lfield fieldEquiv) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hall : M.AllHyp nobs calU U H H) (hequiv : ∀ η ∈ H, fieldEquiv η)
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (multivariateGaussian 0 Γ)) :
    ∀ uh eh, M.IsMax M.L U H uh eh →
      M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lfield η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H ∧ ∀ η' ∈ H, Lfield η' ω ≤ Lfield η ω}) atTop 0 := by
  intro uh eh hmax
  have hexp := tool.d1 _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hΓ hm,
    field.iv _ _ _ _ hall hequiv uh eh (M.isAsMax_of_max hmax)⟩

/-! ### Unknown smoothness: near and far regions -/

/-- Near region `{|β-β₀| < C₀/L}` within `U` (centered local coordinates; `β - β₀ = Δ_{ββ}u_β`). -/
def P3near (M : P3Model q r) (iβ : Fin q) (Lh : ℕ → ℝ) (C0 : ℝ) (U : ℕ → Set (P3Vec q)) :
    ℕ → Set (P3Vec q) :=
  fun n => {u | u ∈ U n ∧ |M.Δ n iβ * u iβ| < C0 / Lh n}

/-- Far region `{|β-β₀| ≥ C₀/L} × H`. -/
def P3far (M : P3Model q r) (iβ : Fin q) (Lh : ℕ → ℝ) (C0 : ℝ) (U : ℕ → Set (P3Vec q))
    (H : Set (P3Vec r)) : ℕ → Set (P3Vec q × P3Vec r) :=
  fun n => {p | p.1 ∈ U n ∧ C0 / Lh n ≤ |M.Δ n iβ * p.1 iβ| ∧ p.2 ∈ H}

/-- `cor:far`(a) on grids (with the remark after it for a nuisance): under the bracket bounds
(Assumption K(i)) and the band condition (K(ii)), for every `C₀ ≥ 1`, the far bound holds on
`{|β-β₀| ≥ C₀/L} × H`. *Assumed*: brackets, sparse tapered coefficients, affinity (`sec:toolfar`). -/
def P3HypCorFarGrid (G : P3Grid M) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P3Vec q))
    (H : Set (P3Vec r)) : Prop :=
  G.AssABunif → G.bandK → ∀ C0 : ℝ, 1 ≤ C0 → P3FarBound M (P3far M iβ Lh C0 U H)

/-- `lem:pc-near` (with `lem:pc-nuis` when `H ≠ {η₀}`): all the hypotheses hold on the near region
`{|β-β₀| < C₀/L}` (and `𝒰ₙ` the image of `{|β-β₀| < 2C₀/L} ∩ Θ'`), for every `C₀ ≥ 1` and closed `H₁ ⊆ H`.
*Assumed*: folding for centered coordinates (`lem:foldS`), `lem:pc-K`. -/
def P3HypPcNear (G : P3Grid M) (nobs : ℕ → ℝ) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) : Prop :=
  G.AssAB M.η0 → G.AssC1 → G.AssABunif → G.AssKiii → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) →
    ∀ C0 : ℝ, 1 ≤ C0 → ∀ H1 ⊆ H, IsClosed H1 → H1.Nonempty →
      M.AllHyp nobs (P3near M iβ Lh (2 * C0) calU) (P3near M iβ Lh C0 U) H H1

/-- **`thm:globalmle` / `thm:jointbeta` (and `thm:grid`(c))**: with unknown smoothness, every maximizer
over `Θ × H₁` (`H₁ = {η₀}`, `{η*}` or `H`) has `Δ⁻¹(ϑ̂ᶜ-ϑᶜ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`.  Proof (checked
here): far region by `cor:far`(a) with `C₀ = 1`; the comparison point `(0, ηc)`, `ηc ∈ H₁`, is lower-tight
(by Le Cam's first lemma and (c3), as in the parenthesis of `thm:jointbeta`); every maximizer lies in the
near region with probability → 1 (`max_in_near`); `cor:lk-near` (`isAsMax_near` and (d1)).
Named hypotheses: `P3HypCorFarGrid`, `P3HypPcNear`, `P3HypLeCam1`, `P3LkMain`(c),(d1). -/
theorem P3_thm_jointbeta (G : P3Grid M) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (iβ : Fin q)
    (Lh : ℕ → ℝ) (U calU : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)) (ηc : P3Vec r)
    (hfar : P3HypCorFarGrid G iβ Lh U H) (hnear : P3HypPcNear G nobs iβ Lh U calU H)
    (hlecam : P3HypLeCam1 M ηc)
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hall := hnear hA hC1 hAu hKiii hH 1 le_rfl H1 hH1 hcl ⟨ηc, hηc⟩
  have hfb := hfar hAu hband 1 le_rfl
  -- the comparison point is lower-tight
  have hcmp : P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω) :=
    hlecam (tool.c ηc (M.hypC_of_allHyp hall (hH1 hηc))).2.2.1
  -- every maximizer lies in the near region
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ H1, (u, η) ∈ P3far M iβ Lh 1 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 hηc
    (by intro K; exact hfb K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  exact tool.d1 _ _ _ _ hall uh eh hnearmax

/-- **`thm:globalmle`** (no nuisance): the case `H = H₁ = {η₀}` of `P3_thm_jointbeta`, with the
comparison point `(0,η₀)` (`Lₙ(0,η₀) = 0`), plus `⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_globalmle (G : P3Grid M) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (iβ : Fin q)
    (Lh : ℕ → ℝ) (U calU : ℕ → Set (P3Vec q)) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hfar : P3HypCorFarGrid G iβ Lh U {M.η0}) (hnear : P3HypPcNear G nobs iβ Lh U calU {M.η0})
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (multivariateGaussian 0 Γ)) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hall := hnear hA hC1 hAu hKiii (Or.inl rfl) 1 le_rfl {M.η0} subset_rfl isClosed_singleton
    ⟨M.η0, rfl⟩
  have hfb := hfar hAu hband 1 le_rfl
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ ({M.η0} : Set (P3Vec r)),
      (u, η) ∈ P3far M iβ Lh 1 U {M.η0} n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 rfl (by intro K; exact hfb K) M.lowerTight_base
    (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hexp := tool.d1 _ _ _ _ hall uh eh hnearmax
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- **`thm:onestep`** (with **`prop:uniform`**): for a pilot with `Δ⁻¹(ϑ̃-ϑ₀) = O_P(1)` under `P₀` and
`Î` the exact or the Whittle information at the pilot, the one-step estimator satisfies
`Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under every `P_{ϑ₀,η}` at which the hypotheses of (c) hold.  The
admissibility of the Whittle `Î` is proved here from the uniform convergence of `prop:uniform` and the
`O_P(1)` pilot (`P3_oP_of_OP_unif`).
Named hypotheses: `HypUniformWhittle`, `P3LkMain`(b), the pilot condition (`Castruccio2026`, Theorem 5). -/
theorem P3_thm_onestep (G : P3Grid M) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (ηs : P3Vec r)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hL : M.Local nobs) (hCs : M.HypC nobs ηs) (hunif : G.HypUniformWhittle nobs ηs)
    (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hI : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η, M.HypC nobs η → M.Expand T η := by
  have hadm : M.AdmissibleI ηs ut Ihat := by
    intro i j
    rcases hI with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · exact P3_oP_of_OP_unif (M.QM M.η0) (fun n u => P3norm (M.Δ n) (G.Jw n u ηs - M.Info n u ηs) i j)
        ut (fun T ε hε => (hunif hL T ε hε).mono fun n hn u hu => hn u hu i j) hpilot
  exact tool.b_onestep hL ηs calU hconv hballs hCs ut Ihat T hpilot hadm hT

/-! ## 11. Main-text statements (`paper/sections/part3.tex`) -/

/-- **`thm:grid`(a)**: for every `η ∈ H`, `Δ_h{I_h(η) - J_h(ϑ₀,η₀)}Δ_h → 0`; with the main-text norming
`Δₙ = diag(Iₙ)^{-1/2}`, `Δₙ/Δ_h → 1` and `ΔₙIₙΔₙ → Γ` (so Assumption `ass:info`'s eigenvalue bound holds,
`P3_eig_of_tendsto`), and the model is LAN at every `η ∈ H` with the explicit `Γ`.
Named hypotheses: those of `P3_thm_nuislan`. -/
theorem P3_thm_grid_a (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (hIpos : ∀ n a, 0 < M.Info n 0 M.η0 a a) :
    (∀ η ∈ H, Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      M.LAN η ∧ Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ)) ∧
    (∀ a, Tendsto (fun n => (M.Info n 0 M.η0 a a) ^ (-(1:ℝ)/2) / M.Δ n a) atTop (𝓝 1)) ∧
    Tendsto (fun n => P3norm (fun a => (M.Info n 0 M.η0 a a) ^ (-(1:ℝ)/2)) (M.Info n 0 M.η0)) atTop (𝓝 Γ) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      P3EigIn (P3norm (fun a => (M.Info n 0 M.η0 a a) ^ (-(1:ℝ)/2)) (M.Info n 0 M.η0)) c C := by
  have h := P3_thm_nuislan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2 H hH hnv hwn
  have hI := P3_thm_info G hfold henv hinfo hnorm hA hC1
  have hΔ : ∀ n, M.Δ n = fun a => (G.Jw n 0 M.η0 a a) ^ (-(1:ℝ)/2) := fun n => funext fun a => (hnorm n a).2
  have hch := P3_norming_change (fun n => G.Jw n 0 M.η0) (fun n => M.Info n 0 M.η0) Γ
    (fun n a => (hnorm n a).1) hIpos (by simpa only [hΔ] using hI) (by simpa only [hΔ] using hC2.1)
  refine ⟨fun η hη => ⟨(h η hη).2.1, (h η hη).2.2.2.1, (h η hη).2.2.1⟩, fun a => ?_, hch.2,
    P3_eig_of_tendsto hch.2 hC2.2⟩
  simpa only [hΔ] using hch.1 a

/-- **`thm:grid`(b)**: under `ass:global` (Assumption D at `η₀` only), maximum likelihood with the
nuisance fixed at any `η* ∈ H` is efficient at every `η ∈ H`, and joint maximization over `Θ × H` gives
`Δ⁻¹(ϑ̂-ϑ₀) ⇒ N(0,Γ⁻¹)`.  Named hypotheses: those of `P3_thm_lan`, `HypGlobalVerif`, `HypPcK`,
`P3LkMain`(c),(d1). -/
theorem P3_thm_grid_b (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hP : M.HypP calU U H H) (hglob : G.HypGlobalVerif nobs calU H) (hpcK : G.HypPcK U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) := by
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ := P3_thm_lan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2
  refine ⟨fun ηs hηs => ?_, fun uh eh hmax => ?_⟩
  · have hall := P3_allHyp_grid G nobs calU U H {ηs} (hP.with_H1 (by simpa using hηs)
      isClosed_singleton ⟨ηs, rfl⟩) hL hF5 hglob hpcK hAu hH hD
    exact P3_cor_adaptive_c nobs tool calU U H ηs hall
  · have hall := P3_allHyp_grid G nobs calU U H H hP hL hF5 hglob hpcK hAu hH hD
    have hexp := tool.d1 _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)
    exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hC2.2 hm⟩

/-- **`thm:grid`(d)**: the one-step estimator from an `O_P(1)` pilot (the closed-form estimator of
`Castruccio2026`, Theorem 5, under its conditions and the delta-method condition) is efficient under every
`P_{ϑ₀,η}`, `η ∈ H`: `Δ⁻¹(ϑ̂-ϑ₀) ⇒ N(0,Γ⁻¹)` (if measurable).
Named hypotheses: those of `P3_thm_nuislan`, `HypUniformWhittle`, `P3LkMain`(b), the pilot condition. -/
theorem P3_thm_grid_d (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P3LkMain M nobs) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hI : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro η hη
  have h := P3_thm_nuislan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2 H hH hnv hwn
  obtain ⟨hΓn, hL, -⟩ := P3_thm_lan G nobs Γ tool hfold henv hinfo hloc hnorm hA hC1 hC2
  have hexp := P3_thm_onestep G nobs tool ηs calU hconv hballs hL (hnv hH ηs hηs) hunif ut hpilot
    Ihat hI T hT η (hnv hH η hη)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp (h η hη).2.2.2.2.1 hΓn hC2.2 hm⟩

end

end GaussianLean.Skeleton
