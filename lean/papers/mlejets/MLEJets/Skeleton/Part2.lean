import Mathlib
import GaussianLean.GaussianMeasures.LinearImage
import GaussianLean.Densities.Density
import MLEJets.PaperLemmas
import GaussianLean.Elementary.ScalarOrders
import GaussianLean.Matrices.QuadFormBounds

/-!
# Part 2 (general designs with measurement error): conditional verification

Class-2 skeleton for `paper/supp/part2.tex` and the main-text statements it proves
(`paper/sections/part2.tex`: `thm:part2`(a)–(e); also `thm:grid`(e), proved by `thm:nugget`).

The framework (sections 1–6) is the one of `Skeleton/Part3.lean`, duplicated with the prefix `P2` so that
the two files are independent: statistical conclusions are Mathlib definitions (`TendstoInMeasure`,
`TendstoInDistribution` to `multivariateGaussian`, `klDiv`), the trace-representation objects are atoms
of the model, the hypotheses of `sec:lk-hyp` are definitions with their exact quantifiers, and the tools
(`thm:lk-main`, `thm:lk-field`, `cor:far`) are named hypotheses about the given model.  With measurement
error the noise variance `σ_ε²` is the coordinate `M.noise = some e` of `ϑ`, and `nobs n = n`. The model carries the
covariances `Σₙ(u,η)` (`P2Model.Sig`), and the log-likelihood ratio `P2Model.L` is **defined pathwise** as the Gaussian
log-likelihood ratio of the data, `log φ_{Σₙ(u,η)}(yₙ) - log φ_{Σₙ(0,η₀)}(yₙ)` (the paper's definition).

Proved here (class 1 pieces): the noise-variance identity of `prop:nlnoise` in eigenvalue form; the
decoupling ratios of `prop:nlnoise` and `thm:nugget`(b); the Schur-complement step of `prop:nlboundary`;
the block eigenvalue bound behind Assumption `ass:infoeps`; the order of limits `ε → 0` after `n → ∞` in
`thm:part2`(a); the eventual application of `lem:kl-main`(d) in `prop:nlkl` (with
`GaussianLean.kl_combination`); the explicit constants (`32π²/{|D|β log n}`, the factor `β/2`, the rate
`n^{-d/(4β)} = n^{-1/(2+4ν/d)}`, `J_{εε} = n/(2σ⁴)`); and the logic of the near/far split in
`prop:nlbeta`(c), with the constraint `C₀ ≥ 2` of `cor:far`(c).
-/

namespace GaussianLean.Skeleton

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Matrix

/-! ## 1. Vectors, quadratic forms, matrices -/

/-- Local parameters `u ∈ ℝ^q` (Euclidean norm, as `|u|` in the paper). -/
abbrev P2Vec (q : ℕ) := EuclideanSpace ℝ (Fin q)

/-- A matrix acting on local parameters. -/
noncomputable def P2act {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : P2Vec q →L[ℝ] P2Vec q :=
  toEuclideanCLM (𝕜 := ℝ) A

lemma P2act_apply {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (z : P2Vec q) :
    P2act A z = WithLp.toLp 2 (fun i => ∑ j, A i j * z j) := by
  ext i
  simp [P2act, mulVec, dotProduct]

/-- The quadratic form `u⊤ A u`. -/
noncomputable def P2qf {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (u : P2Vec q) : ℝ :=
  dotProduct (WithLp.ofLp u) (A *ᵥ WithLp.ofLp u)

/-- The diagonal norming matrix `Δ = diag(δ)`. -/
noncomputable def P2diag {q : ℕ} (δ : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal δ

/-- Eigenvalues of a symmetric matrix in `[c, C]`, as two-sided bounds on its quadratic form. -/
def P2EigIn {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (c C : ℝ) : Prop :=
  ∀ u : P2Vec q, c * ‖u‖ ^ 2 ≤ P2qf A u ∧ P2qf A u ≤ C * ‖u‖ ^ 2

lemma P2qf_sub {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (u : P2Vec q) :
    P2qf (A - B) u = P2qf A u - P2qf B u := by
  simp [P2qf, sub_mulVec, dotProduct_sub]

lemma P2qf_abs_le {q : ℕ} (D : Matrix (Fin q) (Fin q) ℝ) (u : P2Vec q) :
    |P2qf D u| ≤ (∑ i, ∑ j, |D i j|) * ‖u‖ ^ 2 := by
  have hu : ∀ i, |(WithLp.ofLp u) i| ≤ ‖u‖ := fun i => by
    simpa using (PiLp.norm_apply_le u i)
  unfold P2qf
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

lemma P2qf_smul {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) (u : P2Vec q) :
    P2qf A (t • u) = t ^ 2 * P2qf A u := by
  simp [P2qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma P2qf_continuous {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : Continuous (P2qf A) := by
  unfold P2qf
  simp only [dotProduct, mulVec]
  fun_prop

/-- A positive definite matrix has quadratic form at least `m|u|²`, `m > 0` (compactness of the sphere). -/
lemma P2_posDef_lower {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.PosDef) :
    ∃ m > 0, ∀ u : P2Vec q, m * ‖u‖ ^ 2 ≤ P2qf A u :=
  GaussianLean.posDef_quad_lower A hA

/-- **Eigenvalue bounds from a positive definite limit.** If `Γₙ → Γ` and `Γ` is positive definite,
the eigenvalues of `Γₙ` lie eventually in a fixed `[c, C]`, `c > 0` (the eigenvalue part of (F4)). -/
theorem P2_eig_of_tendsto {q : ℕ} {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hlim : Tendsto Γn atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P2EigIn (Γn n) c C := by
  obtain ⟨m, hm, hlow⟩ := P2_posDef_lower Γ hΓ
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
  have hd := P2qf_abs_le (Γn n - Γ) u
  rw [P2qf_sub] at hd
  have hG := P2qf_abs_le Γ u
  have hu2 : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hb : (∑ i, ∑ j, |(Γn n - Γ) i j|) * ‖u‖ ^ 2 ≤ m / 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hn hu2
  have hl := hlow u
  constructor
  · have := (abs_le.mp hd).1; nlinarith
  · have := (abs_le.mp hd).2; have := (abs_le.mp hG).2; nlinarith

/-- Matrix inversion is continuous at an invertible limit. -/
lemma P2_tendsto_inv {q : ℕ} {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hlim : Tendsto Γn atTop (𝓝 Γ)) (hΓ : Γ.det ≠ 0) :
    Tendsto (fun n => (Γn n)⁻¹) atTop (𝓝 Γ⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : Tendsto (fun n => (Γn n).det) atTop (𝓝 Γ.det) :=
    ((continuous_id.matrix_det).tendsto Γ).comp hlim
  have hadj : Tendsto (fun n => (Γn n).adjugate) atTop (𝓝 Γ.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto Γ).comp hlim
  exact (hdet.inv₀ hΓ).smul hadj

/-- Normalized matrix `Δ A Δ`. -/
noncomputable def P2norm {q : ℕ} (δ : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ := P2diag δ * A * P2diag δ

lemma P2norm_apply {q : ℕ} (δ : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (a b : Fin q) :
    P2norm δ A a b = δ a * A a b * δ b := by
  simp [P2norm, P2diag, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma P2norm_sub {q : ℕ} (δ : Fin q → ℝ) (A B : Matrix (Fin q) (Fin q) ℝ) :
    P2norm δ (A - B) = P2norm δ A - P2norm δ B := by
  simp [P2norm, Matrix.mul_sub, Matrix.sub_mul]

/-- `Δ I Δ = Δ J Δ + Δ(I-J)Δ`: if `Δ(I-J)Δ → 0` and `ΔJΔ → Γ`, then `Γₙ = ΔIΔ → Γ`. -/
lemma P2_Gamma_tendsto {q : ℕ} (δ : ℕ → Fin q → ℝ) (I J : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hIJ : Tendsto (fun n => P2norm (δ n) (I n - J n)) atTop (𝓝 0))
    (hJ : Tendsto (fun n => P2norm (δ n) (J n)) atTop (𝓝 Γ)) :
    Tendsto (fun n => P2norm (δ n) (I n)) atTop (𝓝 Γ) := by
  have := hJ.add hIJ
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  rw [P2norm_sub]; abel

/-! ## 2. Probability: convergence in probability, in distribution, contiguity -/

/-- Deterministic convergence implies convergence in probability. -/
lemma P2_tendstoInMeasure_const {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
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
lemma P2_tim_add {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω)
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
lemma P2_tim_add_det {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω)
    {X : ℕ → Ω → E} {d : ℕ → E} (hX : TendstoInMeasure P X atTop 0) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => X n ω + d n) atTop 0 :=
  P2_tim_add P hX (by
    have := P2_tendstoInMeasure_const P hd
    rw [tendstoInMeasure_iff_norm] at this ⊢
    simpa using this)

/-- **Slutsky step** (used for every "`⇒ N(0,Γ⁻¹)`" of Parts 2–3): if `Zₙ ⇒ N(0,Γ)`, `Γₙ → Γ`
positive definite and `Xₙ = Γₙ⁻¹Zₙ + o_P(1)`, then `Xₙ ⇒ N(0,Γ⁻¹)`.  Proved from Mathlib's Slutsky
theorem and the linear image of a Gaussian (`GaussianLean.map_multivariateGaussian`). -/
theorem P2_asN_of_expansion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {q : ℕ} (Z X : ℕ → Ω → P2Vec q) (Γn : ℕ → Matrix (Fin q) (Fin q) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hZ : TendstoInDistribution Z atTop id (fun _ => P) (multivariateGaussian 0 Γ))
    (hΓn : Tendsto Γn atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hX : TendstoInMeasure P (fun n ω => X n ω - P2act (Γn n)⁻¹ (Z n ω)) atTop 0)
    (hXm : ∀ n, AEMeasurable (X n) P) :
    TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 Γ⁻¹) := by
  let y : ℕ → (Fin q → Fin q → ℝ) := fun n i j => (Γn n)⁻¹ i j
  let c : Fin q → Fin q → ℝ := fun i j => Γ⁻¹ i j
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hinv : Tendsto (fun n => (Γn n)⁻¹) atTop (𝓝 Γ⁻¹) := P2_tendsto_inv hΓn hdet
  have hy : Tendsto y atTop (𝓝 c) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i) j
  let g : P2Vec q × (Fin q → Fin q → ℝ) → P2Vec q :=
    fun p => WithLp.toLp 2 (fun i => ∑ j, p.2 i j * p.1 j)
  have hg : Continuous g := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i
    apply continuous_finsetSum; intro j _
    exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_fst)
  have hW := hZ.continuous_comp_prodMk_of_tendstoInMeasure_const (g := g) hg
    (P2_tendstoInMeasure_const P hy) (fun _ => aemeasurable_const)
  have hgW : ∀ n ω, g (Z n ω, y n) = P2act (Γn n)⁻¹ (Z n ω) := by
    intro n ω; simp [g, y, P2act_apply]
  have hW' : TendstoInDistribution (fun n ω => P2act (Γn n)⁻¹ (Z n ω)) atTop
      (fun z => g (id z, c)) (fun _ => P) (multivariateGaussian 0 Γ) := by
    simpa only [hgW] using hW
  have hX' := tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => P2act (Γn n)⁻¹ (Z n ω)) X _ hW' (by simpa [Pi.sub_def] using hX) hXm
  have hlaw : (multivariateGaussian 0 Γ).map (fun z => g (id z, c)) = multivariateGaussian 0 Γ⁻¹ := by
    have hfun : (fun z => g (id z, c)) = ⇑(toEuclideanCLM (𝕜 := ℝ) Γ⁻¹) := by
      funext z; simpa [g, c, P2act] using (P2act_apply Γ⁻¹ z).symm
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
def P2OP {Ω E : Type*} [MeasurableSpace Ω] [Norm E] (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, P {ω | K < ‖X n ω‖} ≤ ENNReal.ofReal ε

/-- Lower tightness of a real sequence: `P(Xₙ < -K)` is small for large `K`, uniformly in large `n`. -/
def P2LowerTight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, P {ω | X n ω < -K} ≤ ENNReal.ofReal ε

/-- Contiguity of sequences of laws on the data spaces `ℝ^{Nₙ}`. -/
def P2Contig {N : ℕ → ℕ} (P Q : ∀ n, Measure (Fin (N n) → ℝ)) : Prop :=
  ∀ A : ∀ n, Set (Fin (N n) → ℝ), (∀ n, MeasurableSet (A n)) →
    Tendsto (fun n => P n (A n)) atTop (𝓝 0) → Tendsto (fun n => Q n (A n)) atTop (𝓝 0)

/-- Mutual contiguity. -/
def P2MutContig {N : ℕ → ℕ} (P Q : ∀ n, Measure (Fin (N n) → ℝ)) : Prop :=
  P2Contig P Q ∧ P2Contig Q P

/-! ## 3. The experiments -/

/-- A sequence of Gaussian experiments (data `Y(t)+ε_t`, `t ∈ Tₙ`, or grid data with a nugget), with jet
`ϑ = ϑ₀ + Δₙu`, `u ∈ ℝ^q`, and nuisance `η ∈ ℝ^r`.  The fields marked *atom* are the objects of the trace
representation of `sec:lk-setting` (spectra, restricted norms, envelope integrals): only their names and
types are fixed here; everything known about them enters through the hypotheses of `sec:lk-hyp`. -/
structure P2Model (q r : ℕ) where
  /-- sample space carrying the data sequence and the field on `D` -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- number of observations at stage `n` -/
  N : ℕ → ℕ
  /-- the data vector at stage `n` -/
  data : ∀ n, Ω → (Fin (N n) → ℝ)
  /-- the true nuisance `η₀` -/
  η0 : P2Vec r
  /-- law of the data sequence at `(ϑ₀, η)` -/
  Q : P2Vec r → ProbabilityMeasure Ω
  /-- law of the `n` observations at `(ϑ₀ + Δₙu, η)` -/
  Pn : ∀ n, P2Vec q → P2Vec r → Measure (Fin (N n) → ℝ)
  Q_data : ∀ n η, (Q η : Measure Ω).map (data n) = Pn n 0 η
  /-- the diagonal of the norming `Δₙ` -/
  Δ : ℕ → Fin q → ℝ
  /-- covariance `Σₙ(ϑ₀ + Δₙu, η)` of the data at `(ϑ₀ + Δₙu, η)` (the Gaussian model of `sec:lk-setting`); the
  log-likelihood ratio `P2Model.L` is defined from it pathwise -/
  Sig : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ
  /-- restricted (REML) log-likelihood ratio, for an unknown mean `Mξ` -/
  Lreml : ℕ → P2Vec q → P2Vec r → Ω → ℝ
  /-- normalized score `Δₙ∇_ϑ ℓₙ(ϑ₀ + Δₙu, η)` -/
  score : ℕ → P2Vec q → P2Vec r → Ω → P2Vec q
  /-- Fisher information for `ϑ` at `(ϑ₀ + Δₙu, η)` -/
  Info : ℕ → P2Vec q → P2Vec r → Matrix (Fin q) (Fin q) ℝ
  /-- index of the noise variance among the coordinates of `ϑ` (none on noise-free grids) -/
  noise : Option (Fin q)
  /-- *atom*: lower and upper ends of the spectrum of `I + E_{u,η}` on `V`, and `σ(R_{u,η})` -/
  specLo : ℕ → P2Vec q → P2Vec r → ℝ
  specHi : ℕ → P2Vec q → P2Vec r → ℝ
  sigR : ℕ → P2Vec q → P2Vec r → ℝ
  /-- *atom*: restricted norm `σ(∂_{u_a}R_{u,η})` -/
  sigD : ℕ → P2Vec q → P2Vec r → Fin q → ℝ
  /-- *atom*: the Bessel bounds (F3) hold at stage `n` for the measure `μ` -/
  bessel : ℕ → Prop
  /-- *atom*: `∫M_a²dμ`, `∫M_a⁴dμ`, `sup_{|ω|≤A} M_a` for the normalized envelopes -/
  envL2 : ℕ → Fin q → ℝ
  envL4 : ℕ → Fin q → ℝ
  envSup : ℕ → Fin q → ℝ → ℝ
  /-- *atom*: the low-frequency bounds (F5) hold at stage `n` with constant `C₀` -/
  lowFreq : ℕ → ℝ → Prop
  /-- *atom*: the envelope bounds (E) hold at `(u,η)` -/
  envE : ℕ → P2Vec q → P2Vec r → Prop
  /-- *atom*: the first-order and second-order nuisance bounds of (N) at `(u,η)` -/
  nuis1 : ℕ → P2Vec q → P2Vec r → Prop
  nuis2 : ℕ → P2Vec q → P2Vec r → Prop
  /-- *atom*: hypothesis (B) at the base point `(ϑ₀, η)` -/
  baseB : P2Vec r → Prop

attribute [instance] P2Model.mΩ

/-- Union of the closed unit cubes `k + [0,1]^q` meeting `U` (`U⁺` of (P)). -/
def P2cubeHull {q : ℕ} (U : Set (P2Vec q)) : Set (P2Vec q) :=
  {x | ∃ k : Fin q → ℤ, (∃ y ∈ U, ∀ i, (k i : ℝ) ≤ y i ∧ y i ≤ k i + 1) ∧ ∀ i, (k i : ℝ) ≤ x i ∧ x i ≤ k i + 1}

namespace P2Model

variable {q r : ℕ} (M : P2Model q r)

/-- The Gaussian log-likelihood ratio of a data vector `y ∈ ℝ^{Nₙ}` (the paper's definition):
`log φ_{Σₙ(u,η)}(y) - log φ_{Σₙ(0,η₀)}(y)`, `φ_Σ` the centred Gaussian density with covariance `Σ`. -/
noncomputable def logLikY (n : ℕ) (u : P2Vec q) (η : P2Vec r) (y : EuclideanSpace ℝ (Fin (M.N n))) : ℝ :=
  Real.log (GaussianLean.Density.mvGaussianPDFReal (M.Sig n u η) y) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal (M.Sig n 0 M.η0) y)

/-- **Log-likelihood ratio, pathwise** `Lₙ(u,η)(ω) = log φ_{Σₙ(u,η)}(yₙ(ω)) - log φ_{Σₙ(0,η₀)}(yₙ(ω))` of the data
`yₙ(ω)`, for every `ω` and every `(u,η)` simultaneously (the paper's definition; for positive definite covariances it
is `log dP_{u,η}/dP₀` of the data, a.e.). -/
noncomputable def L (n : ℕ) (u : P2Vec q) (η : P2Vec r) (ω : M.Ω) : ℝ :=
  M.logLikY n u η (WithLp.toLp 2 (M.data n ω))

/-- `Lₙ(0,η₀) = 0` identically. -/
lemma L_base (n : ℕ) (ω : M.Ω) : M.L n 0 M.η0 ω = 0 := by
  simp [L, logLikY]

/-- Normalized information `Γₙ(η) = Δₙ Iₙ(η) Δₙ`. -/
noncomputable def Γn (n : ℕ) (η : P2Vec r) : Matrix (Fin q) (Fin q) ℝ := P2norm (M.Δ n) (M.Info n 0 η)

/-- Normalized score `Zₙ(η)` at `(ϑ₀, η)`. -/
def Z (n : ℕ) (η : P2Vec r) : M.Ω → P2Vec q := M.score n 0 η

/-- The law `P_{ϑ₀,η}` as a measure. -/
noncomputable abbrev QM (η : P2Vec r) : Measure M.Ω := (M.Q η : Measure M.Ω)

/-- Jet coordinates: all but the noise variance. -/
def jet (a : Fin q) : Prop := M.noise ≠ some a

/-! ### Hypotheses of `sec:lk-hyp`, with their exact quantifier structure -/

/-- (P) Sets.  (`H` has nonempty interior in its affine hull automatically, being convex and nonempty.) -/
structure HypP (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)) : Prop where
  calU_convex : ∀ n, Convex ℝ (calU n)
  calU_ball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n
  U_ball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ U n
  U_cubes : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n
  H_compact : IsCompact H
  H_convex : Convex ℝ H
  η0_mem : M.η0 ∈ H
  H1_sub : H1 ⊆ H
  H1_closed : IsClosed H1
  H1_ne : H1.Nonempty

/-- (F1) Two-sided bounds on `S × H`. -/
def HypF1 (S : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) : Prop :=
  ∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H,
    c1 ≤ M.specLo n u η ∧ M.specHi n u η ≤ C1 ∧ M.sigR n u η ≤ C1

/-- (F2) Restricted norms: for every `T` and coordinate `a`, `sup_{|u|≤T, η∈H} σ(∂_{u_a}R_{u,η}) → 0`. -/
def HypF2 (H : Set (P2Vec r)) : Prop :=
  ∀ (T : ℝ) (a : Fin q) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → ∀ η ∈ H,
    M.sigD n u η a ≤ ε

/-- (F3) Bessel bounds. -/
def HypF3 : Prop := ∀ᶠ n in atTop, M.bessel n

/-- (F4) Normalization: eigenvalues of `Γₙ = Γₙ(η₀)` in `[c,C]`; envelope integrals; noise norming. -/
def HypF4 (nobs : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ (∀ᶠ n in atTop, P2EigIn (M.Γn n M.η0) c C) ∧
    (∀ a, M.jet a → (∀ᶠ n in atTop, M.envL2 n a ≤ C) ∧ Tendsto (fun n => M.envL4 n a) atTop (𝓝 0) ∧
      ∀ A : ℝ, Tendsto (fun n => M.envSup n a A) atTop (𝓝 0)) ∧
    (∀ e, M.noise = some e → (∀ᶠ n in atTop, M.Δ n e ^ 2 * nobs n ≤ C) ∧
      Tendsto (fun n => M.Δ n e) atTop (𝓝 0))

/-- (F5) Low frequencies. -/
def HypF5 : Prop := ∃ C0 : ℝ, ∀ᶠ n in atTop, M.lowFreq n C0

/-- (E) Envelopes on `S × H`. -/
def HypE (S : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H, M.envE n u η

/-- (N) Nuisance bounds (first and second order) on `S × H`. -/
def HypN (S : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ η ∈ H, M.nuis1 n u η ∧ M.nuis2 n u η

/-- (K) Identifiability on `U`: both Kullback–Leibler divergences between `P_{u,η₀}` and `P₀` are at
least `c|u|² - C` (Mathlib's `klDiv` of the laws of the `n` observations). -/
def HypK (U : ℕ → Set (P2Vec q)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
    ENNReal.ofReal (c * ‖u‖ ^ 2 - C) ≤ InformationTheory.klDiv (M.Pn n u M.η0) (M.Pn n 0 M.η0) ∧
    ENNReal.ofReal (c * ‖u‖ ^ 2 - C) ≤ InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n u M.η0)

/-- The ball `{|u| ≤ T}` as a constant sequence of sets. -/
def ball (T : ℝ) : ℕ → Set (P2Vec q) := fun _ => Metric.closedBall 0 T

/-- The **local hypotheses**: (F2)–(F4) and (E) with `H = {η₀}` and `𝒰ₙ = {|u| ≤ T}` for every `T`. -/
def Local (nobs : ℕ → ℝ) : Prop :=
  M.HypF2 {M.η0} ∧ M.HypF3 ∧ M.HypF4 nobs ∧ ∀ T, M.HypE (ball T) {M.η0}

/-- The hypotheses of `thm:lk-main`(c) at `η`. -/
def HypC (nobs : ℕ → ℝ) (η : P2Vec r) : Prop :=
  M.Local nobs ∧ M.HypF5 ∧
  (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ M.specLo n 0 η ∧ M.specHi n 0 η ≤ C1) ∧
  (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ M.η0 η, M.nuis1 n 0 η') ∧ M.baseB η

/-- **All the hypotheses**: (P), (F1)–(F5), (E), (N), (K) and (B) at every `η ∈ H`. -/
def AllHyp (nobs : ℕ → ℝ) (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)) : Prop :=
  M.HypP calU U H H1 ∧ M.HypF1 calU H ∧ M.HypF2 H ∧ M.HypF3 ∧ M.HypF4 nobs ∧ M.HypF5 ∧
  M.HypE calU H ∧ M.HypN calU H ∧ M.HypK U ∧ ∀ η ∈ H, M.baseB η

/-! ### Statistical conclusions -/

/-- **Local asymptotic normality at the base point `(ϑ₀,η)`** with norming `Δₙ` and matrix `Γₙ(η)`:
for every bounded sequence `uₙ`, `log dP_{uₙ,η}/dP_{0,η} = uₙ⊤Zₙ(η) - ½uₙ⊤Γₙ(η)uₙ + o_P(1)` under
`P_{ϑ₀,η}`, and along every subsequence on which `Γₙ(η) → Γ`, `Zₙ(η) ⇒ N(0,Γ)` (equivalent to
`Γₙ^{-1/2}Zₙ ⇒ N(0,I)` when the eigenvalues of `Γₙ` are bounded above and below).  The local
asymptotic minimax and convolution bounds are the Hájek–Le Cam consequences of this property (not
formalized). -/
def LAN (η : P2Vec r) : Prop :=
  (∀ u : ℕ → P2Vec q, (∃ T, ∀ n, ‖u n‖ ≤ T) →
    TendstoInMeasure (M.QM η)
      (fun n ω => M.L n (u n) η ω - M.L n 0 η ω -
        (inner ℝ (u n) (M.Z n η ω) - (1 / 2) * P2qf (M.Γn n η) (u n))) atTop 0) ∧
  (∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun n => M.Γn (φ n) η) atTop (𝓝 Γ) →
    TendstoInDistribution (fun n => M.Z (φ n) η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ))

/-- **Efficient expansion under `P_{ϑ₀,η}`**: an estimator in local coordinates `Tₙ = Δₙ⁻¹(ϑ̂ₙ - ϑ₀)`
satisfies `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` (`Γₙ = Γₙ(η₀)`). -/
def Expand (T : ℕ → M.Ω → P2Vec q) (η : P2Vec r) : Prop :=
  TendstoInMeasure (M.QM η) (fun n ω => T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n η ω)) atTop 0

/-- Asymptotic maximizer of `Lik` over `U × H₁`: the maximization property fails with probability
tending to zero (outer probability).  Exact maximizers are a special case (`P2Model.isAsMax_of_max`). -/
def IsAsMax (Lik : ℕ → P2Vec q → P2Vec r → M.Ω → ℝ) (U : ℕ → Set (P2Vec q)) (H1 : Set (P2Vec r))
    (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r) : Prop :=
  Tendsto (fun n => M.QM M.η0 {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧
    ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0)

/-- Exact maximizer of `Lik` over `U × H₁`, at every `n` and `ω`. -/
def IsMax (Lik : ℕ → P2Vec q → P2Vec r → M.Ω → ℝ) (U : ℕ → Set (P2Vec q)) (H1 : Set (P2Vec r))
    (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r) : Prop :=
  ∀ n ω, uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω

lemma isAsMax_of_max {Lik : ℕ → P2Vec q → P2Vec r → M.Ω → ℝ} {U : ℕ → Set (P2Vec q)}
    {H1 : Set (P2Vec r)} {uh : ℕ → M.Ω → P2Vec q} {eh : ℕ → M.Ω → P2Vec r}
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
def IsOneStep (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)) (ut : ℕ → M.Ω → P2Vec q)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → M.Ω → P2Vec q) : Prop :=
  ∀ n ω, T n ω = if ut n ω ∈ calU n ∧ (Ihat n ω).det ≠ 0 then
    ut n ω + P2act (P2norm (M.Δ n) (Ihat n ω))⁻¹ (M.score n (ut n ω) ηs ω) else ut n ω

/-- `Î` is admissible: `Δₙ{Î - Iₙ(ũ,η*)}Δₙ → 0` in `P₀`-probability (entrywise). -/
def AdmissibleI (ηs : P2Vec r) (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ) :
    Prop :=
  ∀ i j, TendstoInMeasure (M.QM M.η0)
    (fun n ω => P2norm (M.Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j) atTop 0

end P2Model

/-! ## 4. The tools as named hypotheses about the model -/

/-- **`thm:lk-main` (likelihood theorem)**, for the given model, as a named hypothesis.  Each field is the
corresponding part with its exact hypotheses: (a) LAN under the local hypotheses; (b) uniform local
expansion and the one-step estimator; (c) nuisance stability (c1)–(c5) under the hypotheses of (c) at
`η`; (d1) every (asymptotic) maximizer over `Uₙ × H₁` under all the hypotheses; (e) the same for REML.
*Not in Mathlib*: Gaussian chaos CLT, hypercontractivity, Le Cam theory.  (d1) is read for maximizers
on events of probability tending to one; its proof works on such events (needed for `cor:lk-near`). -/
structure P2LkMain {q r : ℕ} (M : P2Model q r) (nobs : ℕ → ℝ) : Prop where
  a : M.Local nobs → M.LAN M.η0
  b_unif : M.Local nobs → ∀ T : ℝ,
    (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P2Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u M.η0 ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u‖}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P2norm (M.Δ n) (M.Info n u M.η0) - M.Γn n M.η0) i j| ≤ ε)
  b_onestep : M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
    (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
    M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
      (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
      M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η
  c : ∀ η, M.HypC nobs η →
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    M.LAN η ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T ηs → M.Expand T η)
  d1 : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
      M.Expand uh M.η0
  e : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      M.Expand uh M.η0

/-- **`thm:lk-field` (the field on `D`)**, as a named hypothesis: with `Lfield η` the log-likelihood ratio
of the whole field on `D` (a version continuous in `η`), `FD V` the statement that `V` is measurable
with respect to the σ-algebra `F_D` of the field, and
`fieldEquiv η` the equivalence of the laws of the field at `(ϑ₀,η)` and `(ϑ₀,η₀)`:
(i) `Lₙ(η) → L(η)` in `P₀`-probability; (ii) asymptotic independence of `Zₙ` from `F_D` (characteristic
functions against bounded `F_D`-measurable `V`); (iv) under all the hypotheses, `sup_H|Lₙ - L| → 0` and
every maximizer's nuisance converges in probability to the set of maximizers of `L` on `H₁`.
*Not in Mathlib*: Feldman–Hájek, fourth-moment theorem, conditional expectations of Gaussian chaos. -/
structure P2LkField {q r : ℕ} (M : P2Model q r) (nobs : ℕ → ℝ) (FD : (M.Ω → ℝ) → Prop)
    (Lfield : P2Vec r → M.Ω → ℝ) (fieldEquiv : P2Vec r → Prop) : Prop where
  i : ∀ η, fieldEquiv η →
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lfield η ω) atTop 0
  ii : M.Local nobs → ∀ (u : P2Vec q) (t : ℝ) (V : M.Ω → ℝ), FD V → (∃ B, ∀ ω, |V ω| ≤ B) →
    Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * t * inner ℝ u (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0)) -
      Complex.exp (-(t ^ 2 / 2 * P2qf (M.Γn n M.η0) u)) * ∫ ω, (V ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0)
  iv : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    (∀ η ∈ H, fieldEquiv η) → ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r),
      M.IsAsMax M.L U H1 uh eh →
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lfield η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lfield η' ω ≤ Lfield η ω}) atTop 0

/-- The conclusion of **`cor:far`** on a far region `far ⊆ ℝ^q × ℝ^r` (local coordinates): for every
`K`, `P₀(sup_{far} Lₙ ≥ -K) → 0`. -/
def P2FarBound {q r : ℕ} (M : P2Model q r) (far : ℕ → Set (P2Vec q × P2Vec r)) : Prop :=
  ∀ K : ℝ, Tendsto (fun n => M.QM M.η0 {ω | ∃ p ∈ far n, -K ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0)

namespace P2Model

variable {q r : ℕ} (M : P2Model q r)

/-! ## 5. Logic of the likelihood theory (proved) -/

/-- **"All the hypotheses imply the hypotheses of (c) at every `η ∈ H`"** (`sec:lk-hyp`, last
sentence): proved from the definitions, using `η₀ ∈ H`, convexity of `H` and `0 ∈ 𝒰ₙ`. -/
theorem hypC_of_allHyp {nobs : ℕ → ℝ} {calU U : ℕ → Set (P2Vec q)} {H H1 : Set (P2Vec r)}
    (h : M.AllHyp nobs calU U H H1) {η : P2Vec r} (hη : η ∈ H) : M.HypC nobs η := by
  obtain ⟨hP, hF1, hF2, hF3, hF4, hF5, hE, hN, -, hB⟩ := h
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ calU n := by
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
theorem isAsMax_near {Lik : ℕ → P2Vec q → P2Vec r → M.Ω → ℝ} {U Unear : ℕ → Set (P2Vec q)}
    {H1 : Set (P2Vec r)} {uh : ℕ → M.Ω → P2Vec q} {eh : ℕ → M.Ω → P2Vec r}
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
theorem max_in_near {U Unear : ℕ → Set (P2Vec q)} {H1 : Set (P2Vec r)}
    {far : ℕ → Set (P2Vec q × P2Vec r)} {uh : ℕ → M.Ω → P2Vec q} {eh : ℕ → M.Ω → P2Vec r}
    {ηc : P2Vec r} (hcov : ∀ n, ∀ u ∈ U n, u ∉ Unear n → ∀ η ∈ H1, (u, η) ∈ far n)
    (h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n) (hηc : ηc ∈ H1)
    (hfar : P2FarBound M far) (hcmp : P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω))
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
lemma lowerTight_base : P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 M.η0 ω) := by
  intro ε hε
  refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
  have : {ω | M.L n 0 M.η0 ω < -1} = ∅ := by
    ext ω; simp [M.L_base n ω]
  simp [this]

/-- **Expansion ⇒ asymptotic normality (proved)**: `Expand T η`, `Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}` and
`Γₙ → Γ` positive definite give `Tₙ ⇒ N(0,Γ⁻¹)` (for measurable `Tₙ`). -/
theorem asN_of_expand {T : ℕ → M.Ω → P2Vec q} {η : P2Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hT : M.Expand T η)
    (hZ : TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ))
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hTm : ∀ n, AEMeasurable (T n) (M.QM η)) :
    TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹) :=
  P2_asN_of_expansion (M.QM η) (fun n => M.Z n η) T (fun n => M.Γn n M.η0) Γ hZ hΓn hΓ hT hTm

/-- The CLT part of LAN along the full sequence when `Γₙ(η) → Γ`. -/
lemma clt_of_LAN {η : P2Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ} (h : M.LAN η)
    (hΓ : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ) :=
  h.2 id Γ strictMono_id hΓ

/-- LAN with the limit matrix: if `Γₙ(η) → Γ`, then for fixed `u`,
`log dP_{u,η}/dP_{0,η} = u⊤Zₙ(η) - ½u⊤Γu + o_P(1)` (proved from `LAN`). -/
lemma LAN_limit {η : P2Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ} (h : M.LAN η)
    (hΓ : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ)) (u : P2Vec q) :
    TendstoInMeasure (M.QM η) (fun n ω => M.L n u η ω - M.L n 0 η ω -
      (inner ℝ u (M.Z n η ω) - (1 / 2) * P2qf Γ u)) atTop 0 := by
  have h1 := h.1 (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩
  -- the deterministic difference ½(u⊤Γₙu - u⊤Γu) → 0
  have hq : Tendsto (fun n => (1 / 2 : ℝ) * P2qf Γ u - (1 / 2) * P2qf (M.Γn n η) u) atTop (𝓝 0) := by
    have hc : Continuous (fun A : Matrix (Fin q) (Fin q) ℝ => P2qf A u) := by
      unfold P2qf; simp only [dotProduct, mulVec]
      fun_prop
    have := ((hc.tendsto Γ).comp hΓ).const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ) * P2qf Γ u)).sub this
  have h3 := P2_tim_add_det (M.QM η) h1 hq
  refine h3.congr_left (fun n => Filter.Eventually.of_forall fun ω => ?_)
  ring

end P2Model

/-! ## 6. Uniform convergence on compacts and `O_P(1)` pilots (used for `thm:onestep`) -/

/-- If `sup_{|u|≤T}|gₙ(u)| → 0` for every `T` (deterministic) and `ũₙ = O_P(1)`, then `gₙ(ũₙ) → 0` in
probability (proved).  Used to show that the Whittle information is an admissible `Î`. -/
theorem P2_oP_of_OP_unif {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {q : ℕ}
    (g : ℕ → P2Vec q → ℝ) (ut : ℕ → Ω → P2Vec q)
    (hg : ∀ T ε, 0 < ε → ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → |g n u| ≤ ε)
    (hut : P2OP P ut) : TendstoInMeasure P (fun n ω => g n (ut n ω)) atTop 0 := by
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



/-! ## 7. Finite-dimensional and asymptotic facts (proved) -/

/-- **`prop:nlnoise`, first display (class 1, eigenvalue form).** For the eigenvalues `λ_k ≥ 0` of
`Σ_f` and `s = σ_ε² > 0`: `n/s² - tr{(Σ_f+sI)^{-2}} = ∑ λ_k(λ_k+2s)/{s²(λ_k+s)²} ∈ [0, (2/s²)tr{Σ_f(Σ_f+sI)^{-1}}]`. -/
theorem P2_noise_eigen {n : ℕ} (lam : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (hl : ∀ k, 0 ≤ lam k) :
    (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 = ∑ k, lam k * (lam k + 2 * s) / (s ^ 2 * (lam k + s) ^ 2) ∧
    0 ≤ (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 ∧
    (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 ≤ 2 / s ^ 2 * ∑ k, lam k / (lam k + s) :=
  GaussianLean.noise_eigen_gap lam s hs hl

/-- **`thm:part2`(a), noise part (class 1, eigenvalue form)**: `I_{n,εε} = ½tr{(Σ_f+σ²I)^{-2}} ≤ n/(2σ⁴)`. -/
theorem P2_Ieps_upper {n : ℕ} (lam : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (hl : ∀ k, 0 ≤ lam k) :
    (1 / 2) * ∑ k, 1 / (lam k + s) ^ 2 ≤ (n : ℝ) / (2 * s ^ 2) := by
  have := (P2_noise_eigen lam s hs hl).2.1
  have e : (n : ℝ) / (2 * s ^ 2) = (1 / 2) * ((n : ℝ) / s ^ 2) := by ring
  rw [e]; linarith

/-- **`prop:nlnoise`, `I_{n,εε} = n/(2σ⁴){1 + O(N_n^d/n)}`**: if `tr{Σ_f(Σ^ε)^{-1}} = ∑λ_k/(λ_k+s) ≤ C·N_n^d`
(`lem:nlmass`) and `N_n^d/n → 0`, then `I_{n,εε}/(n/(2σ⁴)) → 1`. -/
theorem P2_Ieps_asymp (n : ℕ → ℕ) (lam : ∀ m, Fin (n m) → ℝ) (s C : ℝ) (Nd : ℕ → ℝ) (hs : 0 < s)
    (hl : ∀ m k, 0 ≤ lam m k) (hn : ∀ m, 0 < n m)
    (hmass : ∀ m, ∑ k, lam m k / (lam m k + s) ≤ C * Nd m) (hNd0 : ∀ m, 0 ≤ Nd m)
    (hNd : Tendsto (fun m => Nd m / n m) atTop (𝓝 0)) :
    Tendsto (fun m => ((1 / 2) * ∑ k, 1 / (lam m k + s) ^ 2) / ((n m : ℝ) / (2 * s ^ 2))) atTop (𝓝 1) := by
  have hb : ∀ m, |((1 / 2) * ∑ k, 1 / (lam m k + s) ^ 2) / ((n m : ℝ) / (2 * s ^ 2)) - 1| ≤
      2 * |C| * (Nd m / n m) := by
    intro m
    obtain ⟨-, h0, h1⟩ := P2_noise_eigen (lam m) s hs (hl m)
    have hnm : (0 : ℝ) < n m := by exact_mod_cast hn m
    have hS : 0 ≤ ∑ k, 1 / (lam m k + s) ^ 2 := Finset.sum_nonneg fun k _ => by
      have := hl m k; positivity
    set S := ∑ k, 1 / (lam m k + s) ^ 2
    set T := ∑ k, lam m k / (lam m k + s)
    have e : ((1 / 2) * S) / ((n m : ℝ) / (2 * s ^ 2)) - 1 = -((n m / s ^ 2 - S) * s ^ 2 / n m) := by
      field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos hnm, abs_mul, abs_of_nonneg h0, abs_of_pos (by positivity : 0 < s ^ 2)]
    rw [div_le_iff₀ hnm]
    have h2 : (n m / s ^ 2 - S) * s ^ 2 ≤ 2 * T := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ s ^ 2)
      calc (n m / s ^ 2 - S) * s ^ 2 ≤ 2 / s ^ 2 * T * s ^ 2 := this
        _ = 2 * T := by field_simp
    have h3 : 2 * T ≤ 2 * |C| * Nd m := by
      have := hmass m
      have : C * Nd m ≤ |C| * Nd m := mul_le_mul_of_nonneg_right (le_abs_self C) (hNd0 m)
      linarith
    calc (n m / s ^ 2 - S) * s ^ 2 ≤ 2 * |C| * Nd m := h2.trans h3
      _ = 2 * |C| * (Nd m / n m) * n m := by field_simp
  have hlim : Tendsto (fun m => 2 * |C| * (Nd m / n m)) atTop (𝓝 0) := by
    simpa using hNd.const_mul (2 * |C|)
  have := squeeze_zero_norm' (Filter.Eventually.of_forall fun m => by
    rw [Real.norm_eq_abs]; exact hb m) hlim
  simpa using this.add_const 1

/-- **Normalized cross term → 0** (`prop:nlnoise`, `thm:nugget`(b)): if `|x| ≤ a`, `0 < b ≤ y·z` and
`a²/b → 0`, then `x/(yz)^{1/2} → 0`. -/
theorem P2_ratio_zero {x a b y z : ℕ → ℝ} (hxa : ∀ᶠ n in atTop, |x n| ≤ a n)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ y n * z n) (hab : Tendsto (fun n => a n ^ 2 / b n) atTop (𝓝 0)) :
    Tendsto (fun n => x n / Real.sqrt (y n * z n)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n in atTop, ‖x n / Real.sqrt (y n * z n)‖ ≤ Real.sqrt (a n ^ 2 / b n) := by
    filter_upwards [hxa, hb] with n h1 h2
    obtain ⟨hb0, hbyz⟩ := h2
    have hyz : 0 < y n * z n := lt_of_lt_of_le hb0 hbyz
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hyz)]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hyz)]
    have ha : 0 ≤ a n := le_trans (abs_nonneg _) h1
    calc |x n| ≤ a n := h1
      _ = Real.sqrt (a n ^ 2 / b n) * Real.sqrt (b n) := by
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hb0.ne', Real.sqrt_sq ha]
      _ ≤ Real.sqrt (a n ^ 2 / b n) * Real.sqrt (y n * z n) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbyz) (Real.sqrt_nonneg _)
  have hlim : Tendsto (fun n => Real.sqrt (a n ^ 2 / b n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hab
    rw [Real.sqrt_zero] at this; exact this
  exact squeeze_zero_norm' hbound hlim

/-- Exponent algebra of `prop:nlnoise`: `(N^{d-γ})²/(N^{d-2γ}·n) = N^d/n`; and for `N = n^{1/(2β)}`,
`2β > d`, `N^d/n = n^{d/(2β)-1} → 0`. -/
theorem P2_exponents (N n d γ : ℝ) (hN : 0 < N) (hn : 0 < n) :
    (N ^ (d - γ)) ^ 2 / (N ^ (d - 2 * γ) * n) = N ^ d / n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, div_mul_eq_div_div]
  congr 1
  rw [← Real.rpow_sub hN]; congr 1; push_cast; ring

theorem P2_Nd_over_n (d β : ℝ) (hd : 0 ≤ d) (hβ : d < 2 * β) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / (2 * β))) ^ d / n) atTop (𝓝 0) := by
  have hβ0 : 0 < β := by linarith
  have key : ∀ n : ℕ, 0 < n → ((n : ℝ) ^ (1 / (2 * β))) ^ d / n = (n : ℝ) ^ (-(1 - d / (2 * β))) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_mul hn'.le, Real.rpow_neg hn'.le, Real.rpow_sub hn', Real.rpow_one]
    rw [show 1 / (2 * β) * d = d / (2 * β) by ring]
    field_simp
  have hexp : 0 < 1 - d / (2 * β) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have := (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (key n hn).symm

/-- **`thm:nugget`(b): decoupling of the noise variance on grids.** With `∫|s_εs_a| ≤ C N^{d-γ}`,
`J_{εε} ≥ c h^{-d}`, `J_{aa} ≥ c N^{d-2γ}` and `N_h h → 0`, the normalized entry is `O((N_h h)^{d/2}) → 0`. -/
theorem P2_nugget_decouple {N h J_ea J_ee J_aa : ℕ → ℝ} {C c d γ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hN : ∀ n, 0 < N n) (hh : ∀ n, 0 < h n) (hNh : Tendsto (fun n => N n * h n) atTop (𝓝 0))
    (hea : ∀ᶠ n in atTop, |J_ea n| ≤ C * N n ^ (d - γ))
    (hee : ∀ᶠ n in atTop, c * (h n) ^ (-d) ≤ J_ee n) (haa : ∀ᶠ n in atTop, c * N n ^ (d - 2 * γ) ≤ J_aa n) :
    Tendsto (fun n => J_ea n / Real.sqrt (J_ee n * J_aa n)) atTop (𝓝 0) := by
  apply P2_ratio_zero (a := fun n => |C| * N n ^ (d - γ)) (b := fun n => c * h n ^ (-d) * (c * N n ^ (d - 2 * γ)))
  · filter_upwards [hea] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (hN n).le _))
  · filter_upwards [hee, haa] with n h1 h2
    have := hN n; have := hh n
    refine ⟨by positivity, mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)⟩
  · have e : ∀ n, (|C| * N n ^ (d - γ)) ^ 2 / (c * h n ^ (-d) * (c * N n ^ (d - 2 * γ))) =
        (C ^ 2 / c ^ 2) * (N n * h n) ^ d := by
      intro n
      have hNn := hN n; have hhn := hh n
      rw [Real.mul_rpow hNn.le hhn.le, mul_pow, sq_abs]
      have e1 : (N n ^ (d - γ)) ^ 2 = N n ^ (d - 2 * γ) * N n ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNn.le, ← Real.rpow_add hNn]; congr 1; push_cast; ring
      have e2 : h n ^ (-d) * h n ^ d = 1 := by
        rw [← Real.rpow_add hhn]; simp
      rw [e1, Real.rpow_neg hhn.le]
      have : 0 < N n ^ (d - 2 * γ) := Real.rpow_pos_of_pos hNn _
      have : 0 < h n ^ d := Real.rpow_pos_of_pos hhn _
      field_simp
    simp_rw [e]
    have hc0 : Tendsto (fun n => (N n * h n) ^ d) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto).comp hNh
      simp only [Function.comp_def, Real.zero_rpow hd.ne'] at this; exact this
    simpa using hc0.const_mul (C ^ 2 / c ^ 2)

/-- **Schur complement** (`prop:nlboundary`, efficient information with `σ_ε²` unknown): for `c > 0`,
`a + 2bt + ct² ≥ a - b²/c`, so `w⊤I w ≥ v⊤Iv - (v⊤I_{·ε})²/I_{εε}` for `w = (v, t)`. -/
theorem P2_schur (a b c t : ℝ) (hc : 0 < c) : a - b ^ 2 / c ≤ a + 2 * b * t + c * t ^ 2 := by
  have : 0 ≤ (c * t + b) ^ 2 / c := by positivity
  have e : a + 2 * b * t + c * t ^ 2 = a - b ^ 2 / c + (c * t + b) ^ 2 / c := by field_simp; ring
  linarith

/-- **Block eigenvalue bound** behind `ass:infoeps` (`prop:nlorders`, last sentence): if the jet block of
`Γₙ` has quadratic form `≥ c|v|²`, `Γ_{εε} = 1`, and the cross terms satisfy `|∑_a v_aΓ_{aε}| ≤ η|v|`
with `η ≤ min(c,1)/2` (they tend to zero by `prop:nlnoise`), then for `w = (v,t)`:
`c|v|² - 2η|v||t| + t² ≥ (min(c,1)/2)(|v|² + t²)`. -/
theorem P2_block_eig (c η a t : ℝ) (hc : 0 < c) (hη : 0 ≤ η) (hηc : η ≤ min c 1 / 2) :
    min c 1 / 2 * (a ^ 2 + t ^ 2) ≤ c * a ^ 2 - 2 * η * |a| * |t| + t ^ 2 := by
  have hm1 : min c 1 ≤ c := min_le_left _ _
  have hm2 : min c 1 ≤ 1 := min_le_right _ _
  have h1 : 2 * |a| * |t| ≤ a ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg (|a| - |t|), sq_abs a, sq_abs t]
  have h2 : 2 * η * |a| * |t| ≤ min c 1 / 2 * (a ^ 2 + t ^ 2) := by
    calc 2 * η * |a| * |t| = η * (2 * |a| * |t|) := by ring
      _ ≤ η * (a ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left h1 hη
      _ ≤ min c 1 / 2 * (a ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_right hηc (by positivity)
  nlinarith [sq_nonneg a, sq_nonneg t]

/-- **Order of limits in `thm:part2`(a)** (boundary coordinate): if for every `ε > 0` there is `C_ε` with
`Iₙ ≤ (1+ε)κLₙ + C_ε` eventually, `κ ≥ 0`, and `Lₙ → ∞` (`Lₙ = d log Nₙ`), then for every `ε > 0`,
`Iₙ ≤ (κ+ε)Lₙ` eventually, i.e. `Iₙ ≤ κLₙ{1+o(1)}` ("let `ε → 0` after `n → ∞`"). -/
theorem P2_limsup_order {I Ln : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hL : Tendsto Ln atTop atTop)
    (h : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, I n ≤ (1 + ε) * κ * Ln n + C) :
    ∀ ε > 0, ∀ᶠ n in atTop, I n ≤ (κ + ε) * Ln n := by
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε / (2 * (κ + 1))) (by positivity)
  filter_upwards [hC, hL.eventually_ge_atTop (2 * |C| / ε), hL.eventually_ge_atTop 0] with n hn h1 h0
  have e1 : (1 + ε / (2 * (κ + 1))) * κ * Ln n ≤ κ * Ln n + ε / 2 * Ln n := by
    have : ε / (2 * (κ + 1)) * κ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  have e2 : C ≤ ε / 2 * Ln n := by
    have := le_abs_self C
    have : 2 * |C| / ε * (ε / 2) = |C| := by field_simp
    nlinarith
  nlinarith

/-- `d log Nₙ = (d/(2β)) log n` for `Nₙ = n^{1/(2β)}` (`thm:part2`(a), the `log n` form of the constants). -/
theorem P2_logN (n d β : ℝ) (hn : 0 < n) :
    d * Real.log (n ^ (1 / (2 * β))) = d / (2 * β) * Real.log n := by
  rw [Real.log_rpow hn]; ring

/-- Mat\'ern constants with a nugget (main text after `thm:part2`, `thm:nugget`): in `d = 4`, `A_J = β²`,
`|S³| = 2π²`, `κ_J = |D|A_J|S³|/{2d(2π)^d} = |D|β²/(64π²)`; the bound `2β/(dκ_J log n)` equals
`32π²/{|D|β log n}`, which is `β/2` times the noise-free bound `64π²/{|D|β² log n}`. -/
theorem P2_matern_nugget (Dv β Ln : ℝ) (hD : 0 < Dv) (hβ : 0 < β) (hL : 0 < Ln) :
    Dv * β ^ 2 * (2 * Real.pi ^ 2) / (2 * 4 * (2 * Real.pi) ^ 4) = Dv * β ^ 2 / (64 * Real.pi ^ 2) ∧
    2 * β / (4 * (Dv * β ^ 2 / (64 * Real.pi ^ 2)) * Ln) = 32 * Real.pi ^ 2 / (Dv * β * Ln) ∧
    (32 * Real.pi ^ 2 / (Dv * β * Ln)) / (64 * Real.pi ^ 2 / (Dv * β ^ 2 * Ln)) = β / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- The nugget rate for the leading coefficient (`thm:part2`, Mat\'ern paragraph): with `β = ν + d/2`,
`d/(4β) = 1/(2 + 4ν/d)`. -/
theorem P2_nugget_rate (d ν : ℝ) (hd : 0 < d) (hν : 0 ≤ ν) : d / (4 * (ν + d / 2)) = 1 / (2 + 4 * ν / d) := by
  field_simp; ring

/-- `J_{h,εε} = n/(2σ⁴)` on the grid (`thm:nugget`(a)): `s_ε → σ_ε^{-2}`, so
`|D|/{2(2π)^d}·|C_h|·σ^{-4} = |D|h^{-d}/(2σ⁴)`. -/
theorem P2_Jeps_grid (Dv h σ2 : ℝ) (d : ℕ) (hD : 0 < Dv) (hh : 0 < h) (hσ : 0 < σ2) :
    Dv / (2 * (2 * Real.pi) ^ d) * (2 * Real.pi / h) ^ d * (σ2⁻¹) ^ 2 = (Dv / h ^ d) / (2 * σ2 ^ 2) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [div_pow]; field_simp

/-- **`prop:nlkl`, combination step (eventual application of `lem:kl-main`(d))**: if (b) gives
`tr(E²) ≥ c₁Q - C₁N'r² - C₁`, (c) gives the noise bound for every `δ ∈ (0,1/4]`, `∫r²dμ ≤ C₂(Q+1)`, and
`N, N' ≤ C·Nₙ^d = o(n)`, then for all large `n`, `tr(E²) ≥ (c₁/4)Q + nr²/32 - C`.  Uses
`GaussianLean.kl_combination` (class 1). -/
theorem P2_nlkl_eventually {T Q I nn N N' r : ℕ → ℝ} {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂)
    (hQ : ∀ n, 0 ≤ Q n) (hnn : ∀ n, 0 < nn n)
    (hb : ∀ n, c₁ * Q n - C₁ * N' n * r n ^ 2 - C₁ ≤ T n)
    (hc : ∀ n δ, 0 < δ → δ ≤ 1 / 4 → (1 / 4) * r n ^ 2 * (nn n - N n / δ) - δ * I n ≤ T n)
    (hI : ∀ n, I n ≤ C₂ * (Q n + 1)) (hI0 : ∀ n, 0 ≤ I n)
    (hN : Tendsto (fun n => N n / nn n) atTop (𝓝 0)) (hN' : Tendsto (fun n => N' n / nn n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (c₁ / 4) * Q n + nn n * r n ^ 2 / 32 - (C₁ / 2 + c₁ / 4) ≤ T n := by
  set δ := min (1 / 4 : ℝ) (c₁ / (2 * C₂))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have e1 : ∀ᶠ n in atTop, N n / nn n < δ / 2 := hN.eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ n in atTop, C₁ * (N' n / nn n) < 1 / 32 := by
    have := hN'.const_mul C₁; rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [e1, e2] with n h1 h2
  have hn := hnn n
  apply GaussianLean.kl_combination (T n) (Q n) (I n) (nn n) (N n) (N' n) (r n) c₁ C₁ C₂ hc₁ hC₂ (hQ n)
    hn.le (hb n) (hc n) (hI n) (hI0 n)
  · rw [div_lt_iff₀ hn] at h1; linarith
  · rw [mul_div_assoc', div_lt_iff₀ hn] at h2; linarith

/-! ## 8. Designs with measurement error: atoms and named analytic lemmas -/

/-- **Assumption `ass:identeps`**, its Kullback–Leibler part, on `U = Δ⁻¹(Θ×S - ϑ^ε₀)`: this is (K). -/
def P2IdentEps {q r : ℕ} (M : P2Model q r) (U : ℕ → Set (P2Vec q)) : Prop := M.HypK U

namespace P2Model

/-- (P) for a smaller closed `H₁` follows from (P) for `H₁ = H` (proved). -/
lemma HypP.with_H1 {q r : ℕ} {M : P2Model q r} {calU U : ℕ → Set (P2Vec q)} {H H1 H1' : Set (P2Vec r)}
    (h : M.HypP calU U H H1) (hsub : H1' ⊆ H) (hcl : IsClosed H1') (hne : H1'.Nonempty) :
    M.HypP calU U H H1' :=
  ⟨h.calU_convex, h.calU_ball, h.U_ball, h.U_cubes, h.H_compact, h.H_convex, h.η0_mem, hsub, hcl, hne⟩

end P2Model

/-- Design-level objects of `sec:nugget` (atoms). -/
structure P2Design {q r : ℕ} (M : P2Model q r) where
  /-- Assumptions `ass:ellip`–`ass:score` (with `|∇_ω log f| ≤ Cw₁` at the truth), uniformly on the
  parameter neighbourhood, the noise variance in a compact subset of `(0,∞)` -/
  AssStd : Prop
  /-- `∫_{|ω| ≤ Nₙ} m_a² dω` (the order of the information about the jet coordinate `a`) -/
  menv : ℕ → Fin q → ℝ
  /-- `ass:nlnondeg` (nondegeneracy of the score symbols) -/
  nondeg : Prop
  /-- fill distance `≤ C₀n^{-1/d}` on a compact `K₂ ⊂ D°` with nonempty interior (locations may repeat) -/
  fill : Prop
  /-- `ass:nlregular` (locally regular design) for the degree `m` given -/
  locreg : Prop
  /-- `ass:nlregular` with the stronger degree condition `2m+2+d > 2(β₊+1)` of `prop:nlbeta` -/
  locregBeta : Prop
  /-- `ass:nlglobal` (global identifiability at high frequencies) -/
  nlglobal : Prop
  /-- `ass:nlbeta` (i)–(iv) (unknown smoothness with noise) -/
  nlbeta : Prop
  /-- Assumption C for the noisy grid Whittle information `J^ε_h` with envelopes `m_aφ_h` (`thm:nugget`) -/
  AssCeps : Prop
  /-- noisy grid Whittle information `J^ε_h` (`thm:nugget`) -/
  Jeps : ℕ → Matrix (Fin q) (Fin q) ℝ

namespace P2Design

variable {q r : ℕ} {M : P2Model q r} (D : P2Design M)

/-- **Assumption `ass:infoeps`** (information of the right order, with noise), with the noise index `e`:
`I_{n,aa} ≥ c∫_{|ω|≤Nₙ}m_a²` for jet coordinates, `I_{n,εε} ≥ cn`, eigenvalues of `Γₙ` in `[c,C]`. -/
def InfoEps (e : Fin q) : Prop :=
  M.noise = some e ∧ ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (∀ a, M.jet a → c * D.menv n a ≤ M.Info n 0 M.η0 a a) ∧ c * n ≤ M.Info n 0 M.η0 e e ∧
    P2EigIn (M.Γn n M.η0) c C

/-- Verification of `thm:lk-main`'s local hypotheses and of (c) at every `η ∈ H` with noise
(`sec:nuggetlan`: (F2)–(F5), (E), (N), (B)). *Assumed*: `lem:gdhs`, `lem:nlsigma`, `eq:tr-noisyk`. -/
def HypNuggetVerif (nobs : ℕ → ℝ) (e : Fin q) (H : Set (P2Vec r)) : Prop :=
  D.AssStd → D.InfoEps e → M.Local nobs ∧ M.HypF5 ∧ ∀ η ∈ H, M.HypC nobs η

/-- Global part of the verification in `sec:nuggetlan` ((F1), (F2), (E), (N), (B) on `𝒰ₙ × H`). -/
def HypNuggetGlobal (nobs : ℕ → ℝ) (e : Fin q) (calU : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) : Prop :=
  D.AssStd → D.InfoEps e →
    M.HypF1 calU H ∧ M.HypF2 H ∧ M.HypE calU H ∧ M.HypN calU H ∧ ∀ η ∈ H, M.baseB η

/-- `prop:nlorders` (fill distance) and `prop:nlregular` (locally regular, incl. random designs w.p.→1),
with `thm:part2`(a) and `prop:nlnoise`: Assumption `ass:infoeps` holds.  (The last step is the block
bound `P2_block_eig`.)  *Assumed*: test-vector constructions 2 and 4, `lem:tv-noise`. -/
def HypNlOrders (e : Fin q) : Prop := D.AssStd → D.nondeg → (D.fill ∨ D.locreg) → D.InfoEps e

/-- `prop:nlkl` (and `prop:nlregular`): Assumption `ass:identeps` holds.  (The combination step is
`P2_nlkl_eventually`.) *Assumed*: `cor:kl-int`, `lem:kl-main`(b),(c). -/
def HypNlKL (U : ℕ → Set (P2Vec q)) : Prop :=
  D.AssStd → D.nondeg → (D.fill ∨ D.locreg) → D.nlglobal → P2IdentEps M U

/-- `thm:nugget`, information: `lem:pc-info` with `F = g_h` gives `Δ_h(I_h - J^ε_h)Δ_h → 0`. -/
def HypNuggetInfo : Prop :=
  D.AssStd → D.AssCeps → Tendsto (fun n => P2norm (M.Δ n) (M.Info n 0 M.η0 - D.Jeps n)) atTop (𝓝 0)

/-- `thm:nugget`, LAN: (F2)–(F4), (E) in the folded representation with `F = g_{0,h}`. -/
def HypNuggetLocal (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  D.AssStd → D.AssCeps → Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) → Γ.PosDef → M.Local nobs

/-- `prop:nlbeta`(a): Assumption `ass:infoeps` in centered coordinates (`Δ_{τᶜτᶜ}^{-2}`, `Δ_{ββ}^{-2} ≍ N_n^d`). -/
def HypNlBetaInfo (e : Fin q) : Prop := D.nlbeta → (D.fill ∨ D.locregBeta) → D.InfoEps e

/-- `prop:nlbeta`(b): verification in centered coordinates on `{|β-β₀| < C₀/L}` for `|u| ≤ T`. -/
def HypNlBetaLocal (nobs : ℕ → ℝ) (H : Set (P2Vec r)) : Prop :=
  D.nlbeta → (D.fill ∨ D.locregBeta) → M.Local nobs ∧ M.HypF5 ∧ ∀ η ∈ H, M.HypC nobs η

end P2Design

/-- Near region `{|β-β₀| < C₀/L}` within `U` (centered local coordinates). -/
def P2near {q r : ℕ} (M : P2Model q r) (iβ : Fin q) (Lh : ℕ → ℝ) (C0 : ℝ) (U : ℕ → Set (P2Vec q)) :
    ℕ → Set (P2Vec q) :=
  fun n => {u | u ∈ U n ∧ |M.Δ n iβ * u iβ| < C0 / Lh n}

/-- Far region `{|β-β₀| ≥ C₀/L} × H`. -/
def P2far {q r : ℕ} (M : P2Model q r) (iβ : Fin q) (Lh : ℕ → ℝ) (C0 : ℝ) (U : ℕ → Set (P2Vec q))
    (H : Set (P2Vec r)) : ℕ → Set (P2Vec q × P2Vec r) :=
  fun n => {p | p.1 ∈ U n ∧ C0 / Lh n ≤ |M.Δ n iβ * p.1 iβ| ∧ p.2 ∈ H}

/-- **`cor:far`(c)** (measurement error, `L = log Nₙ`) as a named hypothesis: under `ass:nlbeta` and
the design hypothesis, for every `C₀ ≥ 2` (the constraint of `cor:far`(b),(c)), the far bound holds on
`{|β-β₀| ≥ C₀/L} × H` (raw parameters, noise variance included). *Assumed*: `sec:toolfar`. -/
def P2HypCorFarNoise {q r : ℕ} {M : P2Model q r} (D : P2Design M) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) : Prop :=
  D.nlbeta → (D.fill ∨ D.locregBeta) → ∀ C0 : ℝ, 2 ≤ C0 → P2FarBound M (P2far M iβ Lh C0 U H)

/-- **`prop:nlbeta`, proof of (b) and of the near region in (c)**: for every `C₀ ≥ 2`, all the hypotheses
of `thm:lk-main` hold on the near region (`𝒰ₙ` the image of `{|β-β₀| < 2C₀/L}`), for every closed `H₁ ⊆ H`. -/
def P2HypNlBetaNear {q r : ℕ} {M : P2Model q r} (D : P2Design M) (nobs : ℕ → ℝ) (iβ : Fin q)
    (Lh : ℕ → ℝ) (U calU : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) : Prop :=
  D.nlbeta → (D.fill ∨ D.locregBeta) → ∀ C0 : ℝ, 2 ≤ C0 → ∀ H1 ⊆ H, IsClosed H1 → H1.Nonempty →
    M.AllHyp nobs (P2near M iβ Lh (2 * C0) calU) (P2near M iβ Lh C0 U) H H1

/-- Le Cam's first lemma (comparison point `(0,η*)`, `η* ∈ H₁`). *Assumed*: Le Cam theory. -/
def P2HypLeCam1 {q r : ℕ} (M : P2Model q r) (ηs : P2Vec r) : Prop :=
  P2MutContig (fun n => M.Pn n 0 ηs) (fun n => M.Pn n 0 M.η0) →
    P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηs ω)

open P2Model P2Design

variable {q r : ℕ} {M : P2Model q r}

/-! ## 9. Part 2 statements (class 2) -/

/-- **`thm:nugget`** (grid with a nugget; also main-text **`thm:grid`(e)**): `Δ_h(I_h - J^ε_h)Δ_h → 0`,
`Γₙ → Γ` (the limit of `Δ_hJ^ε_hΔ_h`), and the model for `(ϑ, σ_ε²)` is LAN with `Zₙ ⇒ N(0,Γ)`.
Parts (a),(b) are `P2_Jeps_grid` and `P2_nugget_decouple`.
Named hypotheses: `HypNuggetInfo`, `HypNuggetLocal`, `P2LkMain`(a). -/
theorem P2_thm_nugget (D : P2Design M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (tool : P2LkMain M nobs) (hinfo : D.HypNuggetInfo) (hloc : D.HypNuggetLocal nobs Γ)
    (hS : D.AssStd) (hC : D.AssCeps)
    (hJ : Tendsto (fun n => P2norm (M.Δ n) (D.Jeps n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.LAN M.η0 ∧
    (∀ u : P2Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P2qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ) := by
  have hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) :=
    P2_Gamma_tendsto M.Δ (fun n => M.Info n 0 M.η0) D.Jeps Γ (hinfo hS hC) hJ
  have hLAN := tool.a (hloc hS hC hΓn hΓ)
  exact ⟨hΓn, hLAN, fun u => M.LAN_limit hLAN hΓn u, M.clt_of_LAN hLAN hΓn⟩

/-- **`thm:part2`(a)** (boundary coordinate and noise variance): if for every `ε > 0` the Bessel and
noisy Christoffel bounds give `I_{n,JJ} ≤ (1+ε)κ_J·d log Nₙ + C_ε` (`gd-lem:bessel`(c), `eq:tr-noisyk`, the
integral split at `Nₙ`), then `I_{n,JJ} ≤ (κ_J + ε)·(d/(2β)) log n` eventually for every `ε > 0` (`Nₙ = n^{1/(2β)}`);
and `I_{n,εε} = ½tr{(Σ^ε)^{-2}} ≤ n/(2σ⁴)` for every design (eigenvalue form).
Named hypothesis: the displayed bound (`hupper`). The van Trees minimax step is not formalized. -/
theorem P2_thm_part2_a (I : ℕ → ℝ) (κ d β : ℝ) (hκ : 0 ≤ κ) (hd : 0 < d) (hβ : 0 < β)
    (hupper : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      I n ≤ (1 + ε) * κ * (d * Real.log ((n : ℝ) ^ (1 / (2 * β)))) + C) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, I n ≤ (κ + ε) * (d / (2 * β) * Real.log n)) ∧
    (∀ (m : ℕ) (lam : Fin m → ℝ) (s : ℝ), 0 < s → (∀ k, 0 ≤ lam k) →
      (1 / 2) * ∑ k, 1 / (lam k + s) ^ 2 ≤ (m : ℝ) / (2 * s ^ 2)) := by
  refine ⟨?_, fun m lam s hs hl => P2_Ieps_upper lam s hs hl⟩
  have hL : Tendsto (fun n : ℕ => d / (2 * β) * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have h' : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, I n ≤ (1 + ε) * κ * (d / (2 * β) * Real.log n) + C := by
    intro ε hε
    obtain ⟨C, hC⟩ := hupper ε hε
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 0] with n hn hn0
    rwa [P2_logN (n : ℝ) d β (by exact_mod_cast hn0)] at hn
  exact P2_limsup_order hκ hL h'

/-- **`thm:part2`(b)** (likelihood theory with noise): under `ass:infoeps`, (i) LAN for `ϑ^ε` with `Γₙ`;
(ii) for every `η ∈ H`, `Γₙ(η) - Γₙ(η₀) → 0`, `Zₙ(η) - Zₙ(η₀) → 0` in probability, mutual contiguity; (iii)
the one-step estimator is efficient under every `P_{ϑ₀,η}`, `η ∈ H`; (iv) under `ass:identeps` as well, every
maximizer over `Θ×{η*}` (`η* ∈ H`) or `Θ×H` satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`.
Named hypotheses: `HypNuggetVerif`, `HypNuggetGlobal`, `P2LkMain`(a),(b),(c),(d1). -/
theorem P2_thm_part2_b (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q) (tool : P2LkMain M nobs)
    (H : Set (P2Vec r)) (hver : D.HypNuggetVerif nobs e H) (hS : D.AssStd) (hI : D.InfoEps e) :
    M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ H, M.Expand T η) ∧
    (∀ (calU U : ℕ → Set (P2Vec q)), M.HypP calU U H H → D.HypNuggetGlobal nobs e calU H →
      P2IdentEps M U →
      (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → M.Expand uh M.η0) ∧
      (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0)) := by
  obtain ⟨hL, hF5, hC⟩ := hver hS hI
  refine ⟨tool.a hL, fun η hη => ?_, fun ηs hηs calU hconv hballs ut Ihat T hut hadm hT η hη => ?_,
    fun calU U hP hglob hK => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := tool.c η (hC η hη)
    exact ⟨h1, h2, h3⟩
  · exact tool.b_onestep hL ηs calU hconv hballs (hC ηs hηs) ut Ihat T hut hadm hT η (hC η hη)
  · obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob hS hI
    have hall : ∀ H1, M.HypP calU U H H1 → M.AllHyp nobs calU U H H1 := fun H1 hP1 =>
      ⟨hP1, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN, hK, hB⟩
    refine ⟨fun ηs hηs uh eh hmax => ?_, fun uh eh hmax => ?_⟩
    · exact tool.d1 _ _ _ _ (hall {ηs} (hP.with_H1 (by simpa using hηs) isClosed_singleton ⟨ηs, rfl⟩))
        uh eh (M.isAsMax_of_max hmax)
    · exact tool.d1 _ _ _ _ (hall H hP) uh eh (M.isAsMax_of_max hmax)

/-- **`thm:part2`(c)** (the noise variance, every design): `I_{n,εε}/(n/(2σ⁴)) → 1` given `lem:nlmass`
and `Nₙ^d/n → 0`; and the normalized cross term `I_{n,aε}/(I_{n,aa}I_{n,εε})^{1/2} → 0` whenever
`|I_{n,aε}| ≤ aₙ`, `I_{n,aa}I_{n,εε} ≥ bₙ`, `aₙ²/bₙ → 0` (with `aₙ ≍ N^{d-γ_a}`, `bₙ ≍ N^{d-2γ_a}n`, this is
`N^d/n → 0`: `P2_exponents`, `P2_Nd_over_n`).  Named hypothesis: `lem:nlmass` (`hmass`). -/
theorem P2_thm_part2_c (n : ℕ → ℕ) (lam : ∀ m, Fin (n m) → ℝ) (s C : ℝ) (Nd : ℕ → ℝ) (hs : 0 < s)
    (hl : ∀ m k, 0 ≤ lam m k) (hn : ∀ m, 0 < n m)
    (hmass : ∀ m, ∑ k, lam m k / (lam m k + s) ≤ C * Nd m) (hNd0 : ∀ m, 0 ≤ Nd m)
    (hNd : Tendsto (fun m => Nd m / n m) atTop (𝓝 0))
    {Iae Iaa Iee a b : ℕ → ℝ} (hxa : ∀ᶠ m in atTop, |Iae m| ≤ a m)
    (hb : ∀ᶠ m in atTop, 0 < b m ∧ b m ≤ Iaa m * Iee m) (hab : Tendsto (fun m => a m ^ 2 / b m) atTop (𝓝 0)) :
    Tendsto (fun m => ((1 / 2) * ∑ k, 1 / (lam m k + s) ^ 2) / ((n m : ℝ) / (2 * s ^ 2))) atTop (𝓝 1) ∧
    Tendsto (fun m => Iae m / Real.sqrt (Iaa m * Iee m)) atTop (𝓝 0) :=
  ⟨P2_Ieps_asymp n lam s C Nd hs hl hn hmass hNd0 hNd, P2_ratio_zero hxa hb hab⟩

/-- **`thm:part2`(d)** (designs without large gaps): with nondegenerate score symbols and a design with
fill distance `O(n^{-1/d})` or locally regular, `ass:infoeps` holds and (b) applies; if moreover
`ass:nlglobal` holds, `ass:identeps` holds and (b) applies to maximum likelihood.
Named hypotheses: `HypNlOrders` (`prop:nlorders`, `prop:nlregular`), `HypNlKL` (`prop:nlkl`), and those
of `P2_thm_part2_b`.  (The sharp boundary constant is `prop:nlboundary`, whose finite-dimensional step is
`P2_schur`.) -/
theorem P2_thm_part2_d (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q) (tool : P2LkMain M nobs)
    (H : Set (P2Vec r)) (hord : D.HypNlOrders e) (hver : D.HypNuggetVerif nobs e H)
    (hS : D.AssStd) (hnd : D.nondeg) (hdes : D.fill ∨ D.locreg) :
    D.InfoEps e ∧ M.LAN M.η0 ∧
    (∀ (U : ℕ → Set (P2Vec q)), D.HypNlKL U → D.nlglobal → P2IdentEps M U) := by
  have hI := hord hS hnd hdes
  exact ⟨hI, (P2_thm_part2_b D nobs e tool H hver hS hI).1, fun U hkl hg => hkl hS hnd hdes hg⟩

/-- **`prop:nlbeta`(c) / `thm:part2`(e)** (unknown smoothness with noise): every maximizer over
`Θ×H₁×S` (`H₁ = H`, `{η*}` or `{η₀}`) satisfies `Δₙ⁻¹(ϑ̂^{c,ε} - ϑ^{c,ε}₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`.  The proof
checked here uses `cor:far`(c) with `C₀ = 2` (allowed: `cor:far`(c) needs `C₀ ≥ 2`) and the near-region
verification with the same `C₀ = 2` (the paper fixes `C₀ ≥ 2`).
Named hypotheses: `P2HypCorFarNoise`, `P2HypNlBetaNear`, `P2HypLeCam1`, `P2LkMain`(c),(d1). -/
theorem P2_prop_nlbeta_c (D : P2Design M) (nobs : ℕ → ℝ) (tool : P2LkMain M nobs) (iβ : Fin q)
    (Lh : ℕ → ℝ) (U calU : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)) (ηc : P2Vec r)
    (hfar : P2HypCorFarNoise D iβ Lh U H) (hnear : P2HypNlBetaNear D nobs iβ Lh U calU H)
    (hlecam : P2HypLeCam1 M ηc) (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta)
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hall := hnear hb hdes 2 le_rfl H1 hH1 hcl ⟨ηc, hηc⟩
  have hfb := hfar hb hdes 2 le_rfl
  have hcmp : P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω) :=
    hlecam (tool.c ηc (M.hypC_of_allHyp hall (hH1 hηc))).2.2.1
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P2near M iβ Lh 2 U n → ∀ η ∈ H1, (u, η) ∈ P2far M iβ Lh 2 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 hηc (by intro K; exact hfb K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P2near M iβ Lh 2 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  exact tool.d1 _ _ _ _ hall uh eh hnearmax

/-- **`prop:nlbeta`(a),(b) / `thm:part2`(e)**: `ass:infoeps` holds in centered coordinates, and the
conclusions of `thm:part2`(b) (LAN, stability in the nuisance, efficiency of the one-step estimator) hold
with the smoothness unknown.  Named hypotheses: `HypNlBetaInfo`, `HypNlBetaLocal`, `P2LkMain`(a),(b),(c). -/
theorem P2_prop_nlbeta_ab (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q) (tool : P2LkMain M nobs)
    (H : Set (P2Vec r)) (hinfo : D.HypNlBetaInfo e) (hloc : D.HypNlBetaLocal nobs H)
    (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    D.InfoEps e ∧ M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ H, M.Expand T η) := by
  obtain ⟨hL, -, hC⟩ := hloc hb hdes
  refine ⟨hinfo hb hdes, tool.a hL, fun η hη => ⟨(tool.c η (hC η hη)).1, (tool.c η (hC η hη)).2.1⟩,
    fun ηs hηs calU hconv hballs ut Ihat T hut hadm hT η hη =>
      tool.b_onestep hL ηs calU hconv hballs (hC ηs hηs) ut Ihat T hut hadm hT η (hC η hη)⟩

end

end GaussianLean.Skeleton
