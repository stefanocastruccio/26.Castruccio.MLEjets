import MLEJets.GaussianPartC
import AsymptoticStats.SmoothGaussian

/-!
# Bridge 1, part (a): the matrix conditions (H1)–(H3) from the hypotheses of `sec:lk-hyp`

The Gaussian likelihood theorems of the library (`likThm_a_of_gaussian`, `AsymptoticStats.smooth_gaussian_partA`)
assume explicit matrix conditions on the whitened perturbations `Eₙ(u)` and derivative matrices `Dₙₐ`:
(H1) `‖Eₙ(uₙ)‖_op → 0`, (H2) `tr(Rₙ²) → 0` for `Rₙ = Eₙ(uₙ) - ∑ₐ uₙₐ Dₙₐ` (bounded `uₙ`), (H3) `tr(Dₙₐ²) ≤ C` and
`‖Dₙₐ‖_op → 0`; in the builder's "smooth" form, (S1) `tr(Dₙₐ²) ≤ C`, `‖Dₙₐ‖ ≤ δₙ → 0` and (S2)
`tr(Rₙ(u)²) ≤ ρₙ(T) → 0` uniformly on `‖u‖ ≤ T`. This file derives them from the paper's hypotheses (F2)–(F4), (E)
(`sec:lk-hyp`, `supp/tool_lik.tex`) stated in **finite-dimensional, whitened matrix form**, and composes with
`likThm_a_of_gaussian` to obtain the conclusion of `LikThm.a`.

## The finite-dimensional representation (`FinRep`)

The paper (`sec:lk-setting`) whitens at `p₀`, `Σ₀^{-1/2}Σ_pΣ₀^{-1/2} = I + E_p`, `E_p = ΠR_pΠ|_V`, with `R_p` a *symbol*
(multiplication by `r_p = f_p/f₀ - 1` on `L²(f₀)`, by the constant `r_n` on the noise summand `ℓ²(Tₙ)`), `Π` the
projection onto the span `V` of the observation vectors, `Z = Σ₀^{-1/2}Y`. Its finite-dimensional form: the frequency
space is a finite set `Fin (K n)` (frequencies `ω_k`, radius `ρ k = |ω_k|`; the noise summand is a block of indices on
which a symbol is constant), and `V ≅ ℝ^{m n}` is the range of an isometry `Φ : ℝ^{m n} → ℝ^{K n}` (`ΦᵀΦ = I`, the
coordinates of `Z`). A symbol is a function `g : Fin (K n) → ℝ` and `ΠGΠ|_V` is the matrix `symMat Φ g = Φᵀ diag(g) Φ`.
Then (these are proved below, not assumed):
* `‖GΠ‖²_HS = tr((diag g Φ)ᵀ(diag g Φ)) = ∑ₖ gₖ² μ⁰ₖ` and `tr(Π|G|Π) = ∑ₖ |gₖ| μ⁰ₖ`, with `μ⁰ₖ = ∑ᵢ Φₖᵢ²` (`specW`):
  the Bessel identity; (F3) for a weight `μ` (`HF3`) is the paper's (F3) verbatim, and holds with `μ = μ⁰`;
* `σ(G) = ‖diag(g)Φ‖_op` (`sig`), and `‖ΠGΠ‖_op ≤ σ(G) ≤ sup|g|` (`norm_symMat_le_sig`, `sig_le_sup`);
* `‖ΠGΠ‖²_HS ≤ ‖GΠ‖²_HS` (`trace_symMat_sq_le`).

The derivatives `∂_{u_a} r` and `∂_{u_a}∂_{u_b} r` are carried as Fréchet derivatives `Dr`, `D2r` (hypothesis (E)
asserts `HasFDerivAt` and the envelope bounds). In the finite form, the noise coordinate `ε` needs no separate treatment:
`r_n = Δ_εε u_ε/σ²_{ε,0}` on the noise block is covered by (E) with the envelope `M_ε = Δ_εε/σ²_{ε,0}` on that block (and
`0` elsewhere), second derivatives `0`; (F4)'s noise clause `Δ_εε² n ≤ C`, `Δ_εε → 0` then gives `∑ M_ε² μ ≤ C` and
`∑ M_ε⁴ μ → 0` (`noise_envelope`).

Norms: matrices carry the spectral norm (`Matrix.Norms.L2Operator`); `‖u‖` on `Fin q → ℝ` is the sup norm (the
paper's `|u|` is Euclidean; constants change by powers of `q`, as recorded in each statement).

## Main results (class 1 unless stated)

* `taylor_two_le`: Taylor's formula with second-order remainder for `C²` functions on segments,
  `|f(u) - f(0) - Df(0)u| ≤ ½ sup_{t∈[0,1]} |D²f(tu)(u,u)|`;
* `lk_bounds_i_symbol`: `lem:lk-bounds`(i) pointwise, `|ϱ_u| ≤ ½(∑ₐ|uₐ|Mₐ)²`;
* `trace_D_sq_le` (S1, trace), `norm_D_le` (S1, operator norm), `trace_gRem_le` (S2, with the explicit bound
  `¼ q³ T⁴ ∑ₐ ∑ₖ Mₐₖ⁴ μₖ`), `tendsto_S2`;
* `conditions_a_of_hyps`: (H1), (H2), (H3), `‖Dₐ‖ → 0`, exactly the hypotheses of `likThm_a_of_gaussian`;
* `likThm_a_of_hyps`: the conclusion `LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X` of `LikThm.a` for the Gaussian
  experiment whose whitened covariances are `I + Φᵀdiag(r_{u,η₀})Φ`, from the local hypotheses in matrix form.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.Skeleton.LK
open scoped Matrix.Norms.L2Operator

/-! ## Taylor's formula with second-order remainder -/

section Taylor

variable {q : ℕ}

/-- A linear functional on `ℝ^q` in coordinates: `L u = ∑ₐ uₐ L(eₐ)`. -/
lemma clm_apply_eq_sum (L : (Fin q → ℝ) →L[ℝ] ℝ) (u : Fin q → ℝ) :
    L u = ∑ a, u a * L (Pi.single a 1) := by
  have hu : u = ∑ a, u a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  calc L u = L (∑ a, u a • (Pi.single a (1 : ℝ) : Fin q → ℝ)) := by rw [← hu]
    _ = _ := by simp [map_sum, map_smul]

/-- **Taylor's formula with second-order remainder** (integrated form of the paper's
`ϱ_u = ∫₀¹(1-t)∑ u_a u_b ∂_a∂_b R_{tu} dt`): if `f` has derivative `Df v` at every point `v = tu`, `t ∈ [0,1]`, and each
partial derivative `v ↦ Df v (eₐ)` has derivative `D2f a v` there, with `|∑ₐ uₐ D2f a (tu) u| ≤ B`, then
`|f u - f 0 - Df 0 u| ≤ B/2`. -/
theorem taylor_two_le (f : (Fin q → ℝ) → ℝ) (Df : (Fin q → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2f : Fin q → (Fin q → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)) (u : Fin q → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (Df (t • u)) (t • u))
    (hf1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, HasFDerivAt (fun v => Df v (Pi.single a 1)) (D2f a (t • u)) (t • u))
    (B : ℝ) (hB : ∀ t ∈ Icc (0 : ℝ) 1, |∑ a, u a * D2f a (t • u) u| ≤ B) :
    |f u - f 0 - Df 0 u| ≤ B / 2 := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u) u t := fun t => by
    simpa using (hasDerivAt_id t).smul_const u
  set g1 : ℝ → ℝ := fun t => ∑ a, u a * Df (t • u) (Pi.single a 1) with hg1def
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (t • u)) (g1 t) t := fun t ht => by
    have := (hf t ht).comp_hasDerivAt t (hl t)
    rwa [clm_apply_eq_sum] at this
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (∑ a, u a * D2f a (t • u) u) t := fun t ht => by
    refine HasDerivAt.fun_sum fun a _ => ?_
    exact ((hf1 t ht a).comp_hasDerivAt t (hl t)).const_mul (u a)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  -- step 1: `|g1 t - g1 0| ≤ B t`
  have step1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖g1 t - g1 0‖ ≤ B * t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := fun t => ∑ a, u a * D2f a (t • u) u)
      (B' := fun _ => B) ?_ ?_ (by simp) ?_ ?_
    · exact fun t ht => ((hg1 t ht).continuousAt.sub continuousAt_const).continuousWithinAt
    · exact fun t ht => ((hg1 t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt
    · intro t; simpa using (hasDerivAt_id t).const_mul B
    · exact fun t ht => by simpa [Real.norm_eq_abs] using hB t (Ico_subset_Icc_self ht)
  -- step 2: `|g t - g 0 - t g1 0| ≤ B t²/2`
  have step2 : ‖f ((1 : ℝ) • u) - f ((0 : ℝ) • u) - 1 * g1 0‖ ≤ B * 1 ^ 2 / 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (f := fun t => f (t • u) - f ((0 : ℝ) • u) - t * g1 0) (f' := fun t => g1 t - g1 0)
      (B := fun t => B * t ^ 2 / 2) (B' := fun t => B * t) ?_ ?_ (by simp) ?_ ?_ (x := 1) (by simp)
    · exact fun t ht => (((hg t ht).continuousAt.sub continuousAt_const).sub
        (continuousAt_id.mul continuousAt_const)).continuousWithinAt
    · intro t ht
      have := ((hg t (Ico_subset_Icc_self ht)).sub_const (f ((0 : ℝ) • u))).sub
        ((hasDerivAt_id t).mul_const (g1 0))
      exact (this.congr_deriv (by simp)).hasDerivWithinAt
    · intro t
      have := ((hasDerivAt_pow 2 t).const_mul B).div_const 2
      convert this using 1; push_cast; ring
    · exact fun t ht => step1 t (Ico_subset_Icc_self ht)
  have e0 : g1 0 = Df 0 u := by rw [clm_apply_eq_sum]; simp [hg1def]
  simpa [Real.norm_eq_abs, e0] using step2

end Taylor

/-! ## Symbols and their compressions -/

section Symbols

variable {K k : ℕ}

/-- The compression `ΠGΠ|_V` of the symbol `G = g` in the coordinates of `Z`: `Φᵀ diag(g) Φ`. -/
noncomputable def symMat (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Φᵀ * diagonal g * Φ

/-- The spectral weights `μ⁰ₖ = ∑ᵢ Φₖᵢ²` (the finite form of the spectral measure of the design). -/
noncomputable def specW (Φ : Matrix (Fin K) (Fin k) ℝ) : Fin K → ℝ := fun j => ∑ i, Φ j i ^ 2

/-- The restricted norm `σ(G) = ‖GΠ‖_op = ‖diag(g)Φ‖_op` (spectral norm). -/
noncomputable def sig (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) : ℝ := ‖diagonal g * Φ‖

variable (Φ : Matrix (Fin K) (Fin k) ℝ)

lemma specW_nonneg (j : Fin K) : 0 ≤ specW Φ j := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma symMat_transpose (g : Fin K → ℝ) : (symMat Φ g)ᵀ = symMat Φ g := by
  simp [symMat, Matrix.transpose_mul, Matrix.mul_assoc]

lemma symMat_isHermitian (g : Fin K → ℝ) : (symMat Φ g).IsHermitian :=
  isHermitian_of_transpose_eq (symMat_transpose Φ g)

lemma symMat_sub (g h : Fin K → ℝ) : symMat Φ (g - h) = symMat Φ g - symMat Φ h := by
  show Φᵀ * diagonal (fun i => g i - h i) * Φ = _
  rw [symMat, symMat, ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma symMat_zero : symMat Φ 0 = 0 := by simp [symMat]

/-- Linearity of the compression in the symbol: `Φᵀ diag(∑ₐ cₐ gₐ) Φ = ∑ₐ cₐ Φᵀ diag(gₐ) Φ`. -/
lemma symMat_lincomb {q : ℕ} (c : Fin q → ℝ) (g : Fin q → Fin K → ℝ) :
    symMat Φ (fun j => ∑ a, c a * g a j) = ∑ a, c a • symMat Φ (g a) := by
  have hd : diagonal (fun j => ∑ a, c a * g a j) = ∑ a, c a • diagonal (g a) := by
    ext i j; simp [diagonal_apply]
  simp only [symMat, hd, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Trace of a compression**: `tr(Φᵀdiag(g)Φ) = ∑ₖ gₖ μ⁰ₖ` (in particular `tr(Π|G|Π) = ∑|g| μ⁰`). -/
lemma trace_symMat (g : Fin K → ℝ) : (symMat Φ g).trace = ∑ j, g j * specW Φ j := by
  simp only [symMat, trace, diag, Matrix.mul_apply, transpose_apply, specW, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [diagonal_apply]; ring

/-- **Bessel identity**: `‖GΠ‖²_HS = tr((diag g Φ)ᵀ(diag g Φ)) = ∑ₖ gₖ² μ⁰ₖ`. -/
lemma hs_sig_eq (g : Fin K → ℝ) :
    ((diagonal g * Φ)ᵀ * (diagonal g * Φ)).trace = ∑ j, g j ^ 2 * specW Φ j := by
  have : (diagonal g * Φ)ᵀ * (diagonal g * Φ) = symMat Φ (fun j => g j ^ 2) := by
    simp only [symMat, Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal g), diagonal_mul_diagonal]; simp [sq]
  rw [this, trace_symMat]

/-- `tr(XᵀX) ≥ 0` for rectangular real matrices. -/
lemma trace_transpose_mul_self_nonneg' {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ (Xᵀ * X).trace := by
  rw [trace]; refine Finset.sum_nonneg fun i _ => ?_
  rw [diag, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => by rw [transpose_apply]; exact mul_self_nonneg _

/-- **Compression decreases the Hilbert–Schmidt norm**: if `ΦᵀΦ = I`, `tr((ΦᵀGΦ)²) ≤ ‖GΠ‖²_HS = ∑ₖ gₖ² μ⁰ₖ`
(`‖ΠGΠ‖_HS ≤ ‖GΠ‖_HS`, `sec:lk-setting`, Norms). -/
lemma trace_symMat_sq_le (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) :
    (symMat Φ g * symMat Φ g).trace ≤ ((diagonal g * Φ)ᵀ * (diagonal g * Φ)).trace := by
  set Y := diagonal g * Φ
  set P := Φ * Φᵀ
  have hYt : Yᵀ = Φᵀ * diagonal g := by simp [Y, Matrix.transpose_mul]
  have e1 : symMat Φ g * symMat Φ g = Yᵀ * P * Y := by
    rw [hYt]; simp only [symMat, P, Y, Matrix.mul_assoc]
  have hP : (1 - P)ᵀ * (1 - P) = 1 - P := by
    have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
    have hPP : P * P = P := by
      simp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φᵀ, hΦ, Matrix.one_mul]
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]; abel
  have h0 := trace_transpose_mul_self_nonneg' ((1 - P) * Y)
  have e2 : ((1 - P) * Y)ᵀ * ((1 - P) * Y) = Yᵀ * Y - Yᵀ * P * Y := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P)ᵀ, hP, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul]
    simp only [P, Matrix.mul_assoc]
  rw [e2, trace_sub] at h0
  rw [e1]; linarith

/-- `‖Φ‖ ≤ 1` for an isometry. -/
lemma norm_le_one_of_iso (hΦ : Φᵀ * Φ = 1) : ‖Φ‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self Φ
  have e : Φᴴ = Φᵀ := by ext i j; simp
  rw [e, hΦ, ← diagonal_one, l2_opNorm_diagonal] at h
  have h1 : ‖(fun _ => (1 : ℝ) : Fin k → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  nlinarith [norm_nonneg Φ]

/-- **`‖ΠGΠ‖_op ≤ σ(G)`**: `‖Φᵀdiag(g)Φ‖ ≤ ‖diag(g)Φ‖` for an isometry `Φ`. -/
lemma norm_symMat_le_sig (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) : ‖symMat Φ g‖ ≤ sig Φ g := by
  have e : Φᵀ = Φᴴ := by ext i j; simp
  calc ‖symMat Φ g‖ = ‖Φᵀ * (diagonal g * Φ)‖ := by rw [symMat, Matrix.mul_assoc]
    _ ≤ ‖Φᵀ‖ * ‖diagonal g * Φ‖ := l2_opNorm_mul _ _
    _ ≤ 1 * ‖diagonal g * Φ‖ := by
        gcongr; rw [e, l2_opNorm_conjTranspose]; exact norm_le_one_of_iso Φ hΦ
    _ = sig Φ g := by rw [one_mul, sig]

/-- **`σ(G) ≤ sup|g|`** (`sec:lk-setting`, Norms). -/
lemma sig_le_sup (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) : sig Φ g ≤ ‖g‖ := by
  calc sig Φ g ≤ ‖(diagonal g : Matrix (Fin K) (Fin K) ℝ)‖ * ‖Φ‖ := l2_opNorm_mul _ _
    _ ≤ ‖g‖ * 1 := by
        rw [l2_opNorm_diagonal]; gcongr; exact norm_le_one_of_iso Φ hΦ
    _ = ‖g‖ := mul_one _

end Symbols

/-! ## The finite-dimensional representation and the hypotheses in matrix form -/

/-- **Finite-dimensional whitened representation** (`sec:lk-setting`, `sec:tr-rep`) of a family of experiments in local
coordinates (`m n` observations, a parameter so that representations at different base points share the
observation space): `K n` frequencies (with radius `ρ`), an isometry `Φ n` (`V ≅ ℝ^{m n}` inside the
frequency space), the symbols `r n u η = r_{u,η}` (with `r_{0,η₀} = 0`), their first and second `u`-derivatives
`Dr`, `D2r` (as Fréchet derivatives: `∂_{u_a} r = Dr · eₐ`, `∂_{u_b}∂_{u_a} r = D2r a · e_b`), the weight `μ` of (F3)
and the normalized envelopes `M` of (F4)/(E). The whitened covariance at `(u,η)` is `I + Φᵀdiag(r_{u,η})Φ`
(`WhitensCov`). -/
structure FinRep (q : ℕ) (N : Type*) (m : ℕ → ℕ) where
  K : ℕ → ℕ
  Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ
  Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1
  η₀ : N
  r : ∀ n, (Fin q → ℝ) → N → Fin (K n) → ℝ
  r_zero : ∀ n j, r n 0 η₀ j = 0
  Dr : ∀ n, (Fin q → ℝ) → N → Fin (K n) → ((Fin q → ℝ) →L[ℝ] ℝ)
  D2r : ∀ n, Fin q → (Fin q → ℝ) → N → Fin (K n) → ((Fin q → ℝ) →L[ℝ] ℝ)
  μ : ∀ n, Fin (K n) → ℝ
  M : ∀ n, Fin q → Fin (K n) → ℝ
  ρ : ∀ n, Fin (K n) → ℝ

namespace FinRep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} (R : FinRep q N m)

/-- The whitened perturbation at `(u, η₀)`: `Eₙ(u) = Φᵀdiag(r_{u,η₀})Φ`. -/
noncomputable def E (n : ℕ) (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ := symMat (R.Φ n) (R.r n u R.η₀)

/-- The `a`-th partial derivative of the symbol at `(u,η)`: `∂_{u_a} r_{u,η}`. -/
noncomputable def dr (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : N) : Fin (R.K n) → ℝ :=
  fun j => R.Dr n u η j (Pi.single a 1)

/-- The derivative matrices `Dₙₐ = B_a = Π(∂_{u_a}R_{0,η₀})Π = Φᵀdiag(∂_{u_a}r_{0,η₀})Φ` (`eq:lk-score`). -/
noncomputable def D (n : ℕ) (a : Fin q) : Matrix (Fin (m n)) (Fin (m n)) ℝ := symMat (R.Φ n) (R.dr n a 0 R.η₀)

/-- `Σ` is whitened by `W` with representation `R`: `W` is invertible, `WWᵀ = Σ(0,η₀)` and
`W⁻¹ Σ(u,η) W⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ` for all `(u,η)` (the identity `Σ₀^{-1/2}Σ_pΣ₀^{-1/2} = I + ΠR_pΠ` of
`sec:lk-setting`, any square root `W` of `Σ₀`). -/
def WhitensCov (Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop :=
  ∀ n, IsUnit (W n).det ∧ W n * (W n)ᵀ = Sig n 0 R.η₀ ∧
    ∀ u η, (W n)⁻¹ * Sig n u η * ((W n)⁻¹)ᵀ = 1 + symMat (R.Φ n) (R.r n u η)

lemma E_eq_of_whitens {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h : R.WhitensCov Sig W) (n : ℕ) (u : Fin q → ℝ) :
    R.E n u = (W n)⁻¹ * Sig n u R.η₀ * ((W n)⁻¹)ᵀ - 1 := by
  rw [(h n).2.2 u R.η₀, E]; abel

lemma E_zero (n : ℕ) : R.E n 0 = 0 := by
  have : R.r n 0 R.η₀ = 0 := funext (R.r_zero n)
  simp [E, this, symMat_zero]

lemma E_symm (n : ℕ) (u : Fin q → ℝ) : (R.E n u)ᵀ = R.E n u := symMat_transpose _ _

lemma D_symm (n : ℕ) (a : Fin q) : (R.D n a)ᵀ = R.D n a := symMat_transpose _ _

/-! ### The hypotheses of `sec:lk-hyp` in matrix form -/

/-- (F2) *Restricted norms*: for every `T`, `a`, `sup{σ(∂_{u_a}R_{u,η}) : ‖u‖ ≤ T, η ∈ H} → 0`. -/
def HF2 (H : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a, sig (R.Φ n) (R.dr n a u η) ≤ ε

/-- (F3) *Bessel bounds*, verbatim: `‖GΠ‖²_HS ≤ ‖G‖²_μ` and `tr(Π|G|Π) ≤ ∫|g| dμ` for every symbol `g` (all large `n`). -/
def HF3 : Prop :=
  ∀ᶠ n in atTop, ∀ g : Fin (R.K n) → ℝ,
    ((diagonal g * R.Φ n)ᵀ * (diagonal g * R.Φ n)).trace ≤ ∑ j, g j ^ 2 * R.μ n j ∧
    (symMat (R.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * R.μ n j

/-- (F4), envelope part, verbatim: `M_a ≥ 0`, `∫M_a² dμ ≤ C`, `∫M_a⁴ dμ → 0`, `sup_{|ω|≤A} M_a → 0` for every `A`.
(The eigenvalue condition of (F4) is not needed for (a), (c1), (c2), (c4) here.) -/
def HF4 : Prop :=
  (∀ n a j, 0 ≤ R.M n a j) ∧ (∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∑ j, R.M n a j ^ 2 * R.μ n j ≤ C) ∧
  (∀ a, Tendsto (fun n => ∑ j, R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0)) ∧
  (∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, R.ρ n j ≤ A → R.M n a j ≤ ε)

/-- (E) *Envelopes* at one point `(n,u,η)`: for every frequency, `r` is differentiable in `u` with derivative `Dr`, each
`∂_{u_a} r` is differentiable with derivative `D2r a`, `|∂_{u_a} r| ≤ M_a` and `|∂_{u_b}∂_{u_a} r| ≤ M_a M_b`. -/
def Ept (n : ℕ) (u : Fin q → ℝ) (η : N) : Prop :=
  ∀ j, HasFDerivAt (fun v => R.r n v η j) (R.Dr n u η j) u ∧
    (∀ a, HasFDerivAt (fun v => R.Dr n v η j (Pi.single a 1)) (R.D2r n a u η j) u) ∧
    (∀ a, |R.Dr n u η j (Pi.single a 1)| ≤ R.M n a j) ∧
    (∀ a b, |R.D2r n a u η j (Pi.single b 1)| ≤ R.M n a j * R.M n b j)

/-- (E) on `𝒰ₙ × H` (all large `n`). -/
def HE (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop := ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, R.Ept n u η

/-- The **local hypotheses** in matrix form: (F2)–(F4) (envelope part) and (E) with `H = {η₀}` and
`𝒰ₙ = {‖u‖ ≤ T}` for every `T`. -/
def LocalM : Prop :=
  R.HF2 {R.η₀} ∧ R.HF3 ∧ R.HF4 ∧ ∀ T : ℝ, R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}

/-- The Bessel identity gives (F3) with `μ = μ⁰ = specW Φ` (`rem:lk-verify`). -/
lemma hF3_specW (h : ∀ n, R.μ n = specW (R.Φ n)) : R.HF3 :=
  Eventually.of_forall fun n g => by
    refine ⟨by rw [hs_sig_eq, h n], by rw [trace_symMat, h n]⟩

/-- Under (F3), `μ⁰ₖ ≤ μₖ` (test with `g = eₖ`), in particular `μ ≥ 0`. -/
lemma specW_le_μ_of_F3 {n : ℕ} (h : ∀ g : Fin (R.K n) → ℝ,
    ((diagonal g * R.Φ n)ᵀ * (diagonal g * R.Φ n)).trace ≤ ∑ j, g j ^ 2 * R.μ n j) (j : Fin (R.K n)) :
    specW (R.Φ n) j ≤ R.μ n j := by
  have := h (Pi.single j 1)
  rw [hs_sig_eq] at this
  have e : ∀ w : Fin (R.K n) → ℝ, ∑ i, (Pi.single j (1 : ℝ) : Fin (R.K n) → ℝ) i ^ 2 * w i = w j := fun w => by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp
  rwa [e, e] at this

/-- **Noise envelope** (finite form of (E)/(F4) for `σ²_ε`): with `M_ε = Δ/σ²` on a noise block of `n'` indices with
`μ = 1` there (`‖0 ⊕ c‖²_μ = c² n'`), `Δ² n' ≤ C` gives `∑ M_ε² μ ≤ C/σ⁴`, and `Δ → 0` gives `∑ M_ε⁴ μ → 0`. -/
lemma noise_envelope (Δ : ℕ → ℝ) (nn : ℕ → ℝ) (σ2 C : ℝ) (hσ : 0 < σ2) (hC : ∀ᶠ n in atTop, Δ n ^ 2 * nn n ≤ C)
    (hΔ : Tendsto Δ atTop (𝓝 0)) (hnn : ∀ n, 0 ≤ nn n) :
    (∀ᶠ n in atTop, (Δ n / σ2) ^ 2 * nn n ≤ C / σ2 ^ 2) ∧
      Tendsto (fun n => (Δ n / σ2) ^ 4 * nn n) atTop (𝓝 0) := by
  refine ⟨hC.mono fun n hn => ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hn (by positivity)
  · have h2 : Tendsto (fun n => (Δ n / σ2) ^ 2) atTop (𝓝 0) := by simpa using (hΔ.div_const σ2).pow 2
    have hb : Tendsto (fun n => (Δ n / σ2) ^ 2 * (C / σ2 ^ 2)) atTop (𝓝 0) := by simpa using h2.mul_const _
    refine squeeze_zero' (Eventually.of_forall fun n => by have := hnn n; positivity) ?_ hb
    filter_upwards [hC] with n hn
    have h' : (Δ n / σ2) ^ 2 * nn n ≤ C / σ2 ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hn (by positivity)
    calc (Δ n / σ2) ^ 4 * nn n = (Δ n / σ2) ^ 2 * ((Δ n / σ2) ^ 2 * nn n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (sq_nonneg _)

/-! ### `lem:lk-bounds`(i), pointwise, and the second-order remainder -/

/-- `(∑ₐ xₐ)⁴ ≤ q³ ∑ₐ xₐ⁴`. -/
lemma sum_pow_four_le (x : Fin q → ℝ) : (∑ a, x a) ^ 4 ≤ (q : ℝ) ^ 3 * ∑ a, x a ^ 4 := by
  have h1 : (∑ a, x a) ^ 2 ≤ q * ∑ a, x a ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h2 : (∑ a, x a ^ 2) ^ 2 ≤ q * ∑ a, x a ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => x a ^ 2)
    simpa [← pow_mul] using this
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (∑ a, x a) ^ 4 = ((∑ a, x a) ^ 2) ^ 2 := by ring
    _ ≤ (q * ∑ a, x a ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = q ^ 2 * (∑ a, x a ^ 2) ^ 2 := by ring
    _ ≤ q ^ 2 * (q * ∑ a, x a ^ 4) := by gcongr
    _ = _ := by ring

/-- **`lem:lk-bounds`(i), pointwise.** If (E) holds at `(n, tu, η₀)` for `t ∈ [0,1]`, then at every frequency
`ϱ_u = r_u - ∑ₐ uₐ ∂_{u_a} r_0` satisfies `|ϱ_u| ≤ ½(∑ₐ|uₐ|Mₐ)²`. -/
theorem lk_bounds_i_symbol (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀)
    (j : Fin (R.K n)) :
    |R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j| ≤ (∑ a, |u a| * R.M n a j) ^ 2 / 2 := by
  have h := taylor_two_le (fun v => R.r n v R.η₀ j) (fun v => R.Dr n v R.η₀ j) (fun a v => R.D2r n a v R.η₀ j) u
    (fun t ht => (hE t ht j).1) (fun t ht a => (hE t ht j).2.1 a) ((∑ a, |u a| * R.M n a j) ^ 2) (fun t ht => ?_)
  · have e : R.Dr n 0 R.η₀ j u = ∑ a, u a * R.dr n a 0 R.η₀ j := clm_apply_eq_sum _ _
    simpa [R.r_zero, e] using h
  · have hb := (hE t ht j).2.2.2
    calc |∑ a, u a * R.D2r n a (t • u) R.η₀ j u|
        ≤ ∑ a, |u a| * ∑ b, |u b| * (R.M n a j * R.M n b j) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul, clm_apply_eq_sum]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb a b) (abs_nonneg _)
      _ = (∑ a, |u a| * R.M n a j) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring

/-- The remainder matrix is the compression of the symbol remainder: `gRem E D n u = Φᵀdiag(ϱ_u)Φ`. -/
lemma gRem_eq (n : ℕ) (u : Fin q → ℝ) :
    gRem R.E R.D n u = symMat (R.Φ n) (fun j => R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j) := by
  have : (fun j => R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j) =
      R.r n u R.η₀ - fun j => ∑ a, u a * R.dr n a 0 R.η₀ j := rfl
  rw [this, symMat_sub, symMat_lincomb]; rfl

/-- **(S2), quantitative.** At every `n` where (E) holds on the segment `[0,u]` (at `η₀`) and (F3) holds,
`tr(Rₙ(u)²) ≤ ¼ ‖u‖⁴ q³ ∑ₐ ∑ₖ Mₐₖ⁴ μₖ`, `Rₙ(u) = Eₙ(u) - ∑ₐ uₐ Dₙₐ` (`lem:lk-bounds`(i): `‖ϱ_u‖²_μ ≤ ¼q|u|⁴∑∫Mₐ⁴`,
here with the sup norm on `u`). -/
theorem trace_gRem_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀)
    (hF3 : ∀ g : Fin (R.K n) → ℝ,
      ((diagonal g * R.Φ n)ᵀ * (diagonal g * R.Φ n)).trace ≤ ∑ j, g j ^ 2 * R.μ n j)
    (hM : ∀ a j, 0 ≤ R.M n a j) :
    (gRem R.E R.D n u * gRem R.E R.D n u).trace ≤
      ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j := by
  set ϱ : Fin (R.K n) → ℝ := fun j => R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j
  rw [gRem_eq]
  refine (trace_symMat_sq_le _ (R.Φ_iso n) ϱ).trans ((hF3 ϱ).trans ?_)
  have hμ : ∀ j, 0 ≤ R.μ n j := fun j => (specW_nonneg _ j).trans (R.specW_le_μ_of_F3 hF3 j)
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := R.lk_bounds_i_symbol n u hE j
  have h2 : ∑ a, |u a| * R.M n a j ≤ ‖u‖ * ∑ a, R.M n a j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u a) (hM a j)
  have h0 : 0 ≤ ∑ a, |u a| * R.M n a j := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hM a j)
  have h4 := sum_pow_four_le (fun a => R.M n a j)
  have hϱ : ϱ j ^ 2 ≤ ‖u‖ ^ 4 * (∑ a, R.M n a j) ^ 4 / 4 := by
    have : |ϱ j| ≤ (‖u‖ * ∑ a, R.M n a j) ^ 2 / 2 :=
      h1.trans (by gcongr)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at hsq; nlinarith [hsq]
  calc ϱ j ^ 2 * R.μ n j ≤ (‖u‖ ^ 4 * (∑ a, R.M n a j) ^ 4 / 4) * R.μ n j :=
        mul_le_mul_of_nonneg_right hϱ (hμ j)
    _ ≤ (‖u‖ ^ 4 * ((q : ℝ) ^ 3 * ∑ a, R.M n a j ^ 4) / 4) * R.μ n j := by gcongr; exact hμ j
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_; ring

/-! ### (S1), (S2), (H1)–(H3) -/

/-- An eventual uniform bound on a sequence of finite families is a bound for all `n` (the first `N` terms are finitely
many). Used to pass from the paper's "for all large `n`" to the builder's `∀ n` form of (H3). -/
lemma exists_forall_le_of_eventually {ι : Type*} [Fintype ι] (f : ℕ → ι → ℝ)
    (h : ∃ C, ∀ᶠ n in atTop, ∀ a, f n a ≤ C) : ∃ C, ∀ n a, f n a ≤ C := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  refine ⟨max C (∑ k ∈ Finset.range N, ∑ a, |f k a|), fun n a => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn a).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    calc f n a ≤ |f n a| := le_abs_self _
      _ ≤ ∑ b, |f n b| := Finset.single_le_sum (f := fun b => |f n b|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)
      _ ≤ ∑ k ∈ Finset.range N, ∑ b, |f k b| :=
          Finset.single_le_sum (f := fun k => ∑ b, |f k b|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (not_le.1 hn))

/-- **(S1), trace part** (`lem:lk-bounds`(ii), first claim, through (F3)): under (F3), (F4) and (E) at `(0,η₀)`,
`tr(Dₙₐ²) ≤ ‖∂_{u_a}R_{0,η₀}Π‖²_HS ≤ ∫ Mₐ² dμ ≤ C` for all large `n`. -/
theorem trace_D_sq_le (hF3 : R.HF3) (hF4 : R.HF4) (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) :
    ∃ C, ∀ᶠ n in atTop, ∀ a, (R.D n a * R.D n a).trace ≤ C := by
  obtain ⟨C, hC⟩ := hF4.2.1
  refine ⟨C, ?_⟩
  filter_upwards [hF3, hE0, hC] with n h3 hE hC a
  have hE' := hE 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl
  have hμ : ∀ j, 0 ≤ R.μ n j := fun j =>
    (specW_nonneg _ j).trans (R.specW_le_μ_of_F3 (fun g => (h3 g).1) j)
  refine (trace_symMat_sq_le _ (R.Φ_iso n) _).trans (((h3 _).1).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (hC a)))
  have hb := (hE' j).2.2.1 a
  have : R.dr n a 0 R.η₀ j ^ 2 ≤ R.M n a j ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact mul_le_mul_of_nonneg_right this (hμ j)

/-- **(S1), operator-norm part** (from (F2) at `u = 0`): `‖Dₙₐ‖_op ≤ σ(∂_{u_a}R_{0,η₀}) → 0`. -/
theorem norm_D_le (hF2 : R.HF2 {R.η₀}) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a, ‖R.D n a‖ ≤ ε := by
  filter_upwards [hF2 0 ε hε] with n hn a
  exact (norm_symMat_le_sig _ (R.Φ_iso n) _).trans (hn 0 (by simp) R.η₀ rfl a)

/-- `‖Dₙₐ‖ → 0` for every `a`. -/
theorem tendsto_norm_D (hF2 : R.HF2 {R.η₀}) (a : Fin q) : Tendsto (fun n => ‖R.D n a‖) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => lt_of_lt_of_le hb (norm_nonneg _),
    fun b hb => ?_⟩
  filter_upwards [R.norm_D_le hF2 (b / 2) (by linarith)] with n hn
  linarith [hn a]

/-- **(S1) in the builder's form**: `δₙ = ∑ₐ ‖Dₙₐ‖ → 0` and `‖Dₙₐ‖ ≤ δₙ` for every `n`. -/
theorem S1_delta (hF2 : R.HF2 {R.η₀}) :
    Tendsto (fun n => ∑ a, ‖R.D n a‖) atTop (𝓝 0) ∧ ∀ n a, ‖R.D n a‖ ≤ ∑ b, ‖R.D n b‖ := by
  refine ⟨by simpa using tendsto_finsetSum Finset.univ fun a _ => R.tendsto_norm_D hF2 a, fun n a => ?_⟩
  exact Finset.single_le_sum (f := fun b => ‖R.D n b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

/-- **(S1) trace part in the builder's form** (`∀ n`). -/
theorem S1_trace (hF3 : R.HF3) (hF4 : R.HF4) (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) :
    ∃ C, ∀ n a, (R.D n a * R.D n a).trace ≤ C :=
  exists_forall_le_of_eventually _ (R.trace_D_sq_le hF3 hF4 hE0)

/-- The (S2) rate `ρₙ(T) = ¼ T⁴ q³ ∑ₐ ∫ Mₐ⁴ dμ`. -/
noncomputable def rateS2 (T : ℝ) (n : ℕ) : ℝ := T ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j

/-- `ρₙ(T) → 0` by (F4). -/
theorem tendsto_rateS2 (hF4 : R.HF4) (T : ℝ) : Tendsto (R.rateS2 T) atTop (𝓝 0) := by
  unfold rateS2
  have := (tendsto_finsetSum Finset.univ fun a _ => hF4.2.2.1 a).const_mul (T ^ 4 * (q : ℝ) ^ 3 / 4)
  simpa using this

/-- **(S2)** (`lem:lk-bounds`(i) and (F3)): under (F3), (F4) and (E) on `{‖u‖ ≤ T} × {η₀}`, for all large `n` and all
`‖u‖ ≤ T`, `tr(Rₙ(u)²) ≤ ρₙ(T)`, with `ρₙ(T) → 0` (`tendsto_rateS2`). -/
theorem S2 (hF3 : R.HF3) (hF4 : R.HF4) (T : ℝ) (hE : R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      (gRem R.E R.D n u * gRem R.E R.D n u).trace ≤ R.rateS2 T n := by
  filter_upwards [hF3, hE] with n h3 hE u hu
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht => by
    refine hE _ ?_ R.η₀ rfl
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg u]
  refine (R.trace_gRem_le n u hseg (fun g => (h3 g).1) (hF4.1 n)).trans ?_
  have hs : 0 ≤ ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) ((specW_nonneg _ j).trans (R.specW_le_μ_of_F3 (fun g => (h3 g).1) j))
  rw [rateS2]
  have : ‖u‖ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (norm_nonneg u) hu 4
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
  gcongr

/-- **(H2)**: `tr(Rₙ(uₙ)²) → 0` for every bounded `uₙ`. -/
theorem H2 (hL : R.LocalM) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => (gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := hu
  refine squeeze_zero' (Eventually.of_forall fun n =>
    trace_gRem_mul_self_nonneg R.D_symm R.E_symm n (u n)) ?_ (R.tendsto_rateS2 hL.2.2.1 T)
  filter_upwards [R.S2 hL.2.1 hL.2.2.1 T (hL.2.2.2 T)] with n hn
  exact hn (u n) (hT n)

/-- **(H1)**: `‖Eₙ(uₙ)‖_op → 0` for every bounded `uₙ` (`‖E‖ ≤ ∑ₐ|uₐ|‖Dₐ‖ + ‖R‖_HS`). -/
theorem H1 (hL : R.LocalM) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => ‖R.E n (u n)‖) atTop (𝓝 0) := by
  have h2 := R.H2 hL u hu
  obtain ⟨T, hT⟩ := hu
  have hb : Tendsto (fun n => T * ∑ a, ‖R.D n a‖ + √(gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace)
      atTop (𝓝 0) := by
    simpa using ((R.S1_delta hL.1).1.const_mul T).add h2.sqrt
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  refine (norm_le_gLin_add_sqrt_trace_gRem R.D_symm R.E_symm n (u n)).trans (add_le_add_left ?_ _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u n) a).trans (hT n))
    (norm_nonneg _)

/-- **`conditions_a_of_hyps`**: the local hypotheses in matrix form give exactly the hypotheses (H1), (H2), (H3),
`‖Dₐ‖ → 0` of `likThm_a_of_gaussian` (and of `IsGaussianExper.partA`). -/
theorem conditions_a_of_hyps (hL : R.LocalM) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖R.E n (u n)‖) atTop (𝓝 0)) ∧
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace) atTop (𝓝 0)) ∧
    (∃ C, ∀ n a, (R.D n a * R.D n a).trace ≤ C) ∧
    (∀ a, Tendsto (fun n => ‖R.D n a‖) atTop (𝓝 0)) :=
  ⟨R.H1 hL, R.H2 hL, R.S1_trace hL.2.1 hL.2.2.1 (hL.2.2.2 0), R.tendsto_norm_D hL.1⟩

/-- **`likThm_a_of_hyps`** (conclusion of `LikThm.a` from the paper's local hypotheses): if `X` is the whitened
Gaussian experiment whose covariance at `(u,η₀)` is `I + Φᵀdiag(r_{u,η₀})Φ` (score and information from
`Dₐ = Φᵀdiag(∂_{u_a}r_{0,η₀})Φ`), then the local hypotheses (F2)–(F4), (E) in matrix form give
`LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X`. -/
theorem likThm_a_of_hyps {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    (hX : IsGaussianExper X R.E R.D) (hL : R.LocalM) :
    LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X := by
  obtain ⟨h1, h2, hC, hn⟩ := R.conditions_a_of_hyps hL
  exact hX.partA h1 h2 hC hn

end FinRep

end MLEJets.Bridge
