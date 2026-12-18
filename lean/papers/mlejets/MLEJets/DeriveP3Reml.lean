import MLEJets.GaussianD1P23
import MLEJets.DeriveP23Sup
import MLEJets.DeriveP23Tail
import MLEJets.DeriveScoreHS

/-!
# The REML inputs of `thm:mle` derived: the contrast experiment as a Gaussian covariance model

`thm:lk-main`(e) for the Part 3 model (`P3_thm_mle_paper`) needs, for the REML criterion `M.Lreml` with contrasts `Aₙ`
(`mₙ × kₙ`, full column rank), (d3) on `H₁` with the REML score `Zᴬ` and information `Γᴬ`, `Zᴬ = O_P(1)` and the
rate of the REML maximizers. The contrast data `Aᵀy ~ N(0, AᵀΣA)` form a Gaussian covariance model, `contrCov C A`
(`Σᴬ = AᵀΣA`, `Σ'ᴬ = AᵀΣ'A`), and the paper's hypotheses for `Σ` transfer to `Σᴬ` **exactly** at the level of the
finite representation: if `V⁻¹ΣV⁻ᵀ = I + ΦᵀdiagrΦ` and `Wᴬ = (AᵀΣ₀A)^{1/2}`, then
`Wᴬ⁻¹ΣᴬWᴬ⁻ᵀ = Q(I + ΦᵀdiagrΦ)Qᵀ = I + (ΦQᵀ)ᵀdiag r(ΦQᵀ)` with the co-isometry `Q = Wᴬ⁻¹AᵀV` (`QQᵀ = I`). So the
contrast representation `FinRep.contr` has the same frequencies, symbols, derivatives, weights and envelopes, and only
the isometry `Φ` changes to `ΦQᵀ` (`finContr_whitens`). Hence (F4), (F5), (E), (N), the joint `C²` are literally the
same; (F1) transfers because the spectrum of a compression `Q(I+E)Qᵀ` lies in that of `I + E` (`eigen_compress`);
(F2) because `‖diag(g)ΦQᵀ‖ ≤ ‖diag(g)Φ‖` (`sig_contr_le`); (F3) because `tr(QXQᵀ) ≤ tr X` for `X ⪰ 0`
(`trace_compress_le`). The one hypothesis that does **not** transfer by this argument is the Kullback–Leibler lower
bound (K) at `η₀`: removing `r₀` coordinates lowers the KL. It is stated here as `P3RemlKL` ((K) for the contrast
data) and derived in `MLEJets.DeriveP3RemlKL` (`p3RemlKL_of_paperHyps`: the eigenvalues of the compressed pencil
interlace those of the full one with shift `r₀`, so the KL loses at most `r₀ · const`).

The REML criterion of the skeleton is an opaque field `M.Lreml`; the link `P3RemlPath` states that it is the contrast
log-likelihood ratio of the data (the definition of REML; the analogue of the pathwise `M.L`).

## Main results

* `contrCov`: the contrast covariance data; `contrCov_isDeriv`, `contrCov_info`, `contrCov_score`.
* `trace_compress_le`, `eigen_compress`, `sig_contr_le`: the compression inequalities.
* `FinRep.contr`, `finContr_whitens`, `paperHyp0_contr`: the representation of the contrast data and `PaperHyp0`.
* `remlOpCond_of_paperHyp0`: the matrix condition `RemlOpCond` of `lem:remlfin` from (F2) at `η₀` (`PaperHyp0`).
* `P3RemlPath` (the REML link), `P3RemlKL` ((K) for the contrasts, derived in `MLEJets.DeriveP3RemlKL`).
* `p3Reml_inputs`: (d3) on `H₁`, `Zᴬ = O_P(1)` and the rate of asymptotic REML maximizers, from `P3IsCovModel`,
  `P3PaperHyp0`, `P3RepMatches`, `P3AllMatches`, `P3RemlPath`, `P3RemlKL` and contiguity at one
  `η₁ ∈ H₁` (through `covPath_inputs_of_far`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ### Compressions by a co-isometry -/

section Compress

variable {k m : ℕ}

/-- **Trace of a compression**: `tr(QXQᵀ) ≤ tr X` for `X ⪰ 0` and `QQᵀ = I`. -/
lemma trace_compress_le {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.PosSemidef) : (Q * X * Qᵀ).trace ≤ X.trace := by
  set P := Qᵀ * Q with hPdef
  have hPP : P * P = P := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Q, hQ, Matrix.one_mul]
  have hPt : Pᵀ = P := by rw [hPdef, transpose_mul, transpose_transpose]
  set R := 1 - P with hRdef
  have hRR : R * R = R := by
    rw [hRdef, sub_mul, mul_sub, mul_sub, hPP, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have hRt : Rᵀ = R := by rw [hRdef, transpose_sub, transpose_one, hPt]
  have e1 : (Q * X * Qᵀ).trace = (P * X).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  have e2 : (R * X * R).trace = X.trace - (P * X).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hRR, hRdef, sub_mul, Matrix.one_mul, trace_sub]
  have h := (hX.mul_mul_conjTranspose_same R).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, hRt, e2] at h
  linarith

/-- `‖Qᵀx‖² = ‖x‖²` for `QQᵀ = I`. -/
lemma dot_transpose_mulVec {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (x : Fin k → ℝ) :
    (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQ, one_mulVec]

/-- **The spectrum of a compression**: if every eigenvalue of `I + X` lies in `[c, C]`, so does every eigenvalue of
`I + QXQᵀ` (`QQᵀ = I`; quadratic forms, `quad_of_eigen`, `eigenvalues_one_add_mem_of_quad`). -/
lemma eigen_compress {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hXc : (Q * X * Qᵀ).IsHermitian) {c C : ℝ}
    (h : ∀ i, c ≤ 1 + hX.eigenvalues i ∧ 1 + hX.eigenvalues i ≤ C) (j : Fin k) :
    c ≤ 1 + hXc.eigenvalues j ∧ 1 + hXc.eigenvalues j ≤ C := by
  refine AsymptoticStats.eigenvalues_one_add_mem_of_quad hXc (fun x => ?_) j
  have hq := quad_of_eigen hX h (Qᵀ *ᵥ x)
  have e2 : (Qᵀ *ᵥ x) ⬝ᵥ ((1 + X) *ᵥ (Qᵀ *ᵥ x)) = x ⬝ᵥ ((1 + Q * X * Qᵀ) *ᵥ x) := by
    rw [add_mulVec, add_mulVec, one_mulVec, one_mulVec, dotProduct_add, dotProduct_add,
      dot_transpose_mulVec hQ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Q, ← mulVec_transpose]
  rw [dot_transpose_mulVec hQ, e2] at hq
  exact hq

open scoped Matrix.Norms.L2Operator in
/-- `‖Qᵀ‖_op ≤ 1` for `QQᵀ = I`. -/
lemma opNorm_transpose_le_one {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) : ‖Qᵀ‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self Qᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hQ] at h
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 :=
    AsymptoticStats.Contrast.opNorm_proj_le_one (Matrix.mul_one 1) transpose_one
  nlinarith [norm_nonneg Qᵀ]

open scoped Matrix.Norms.L2Operator in
/-- **Restricted norms under compression**: `σ(ΦQᵀ, g) ≤ σ(Φ, g)`. -/
lemma sig_contr_le {K : ℕ} (Φ : Matrix (Fin K) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1)
    (g : Fin K → ℝ) : sig (Φ * Qᵀ) g ≤ sig Φ g := by
  unfold sig
  rw [← Matrix.mul_assoc]
  calc ‖diagonal g * Φ * Qᵀ‖ ≤ ‖diagonal g * Φ‖ * ‖Qᵀ‖ := l2_opNorm_mul _ _
    _ ≤ ‖diagonal g * Φ‖ * 1 := by gcongr; exact opNorm_transpose_le_one hQ
    _ = _ := mul_one _

/-- `symMat (ΦQᵀ) g = Q (symMat Φ g) Qᵀ`. -/
lemma symMat_contr {K : ℕ} (Φ : Matrix (Fin K) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin m) ℝ) (g : Fin K → ℝ) :
    symMat (Φ * Qᵀ) g = Q * symMat Φ g * Qᵀ := by
  simp only [symMat, transpose_mul, transpose_transpose, Matrix.mul_assoc]

end Compress

/-! ### The contrast covariance data and its representation -/

section Contrast

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- **The contrast (REML) covariance data** `Σᴬₙ(u,η) = AₙᵀΣₙ(u,η)Aₙ`, `Σ'ᴬ = AₙᵀΣ'Aₙ` (the law of `Aᵀy` under
`N(0,Σ)`; the generic form of `MLEJets.MeanE.MeanData.contrastCov`). -/
noncomputable def contrCov (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) : CovData k q N where
  Sig n u η := (A n)ᵀ * C.Sig n u η * A n
  dSig n η a := (A n)ᵀ * C.dSig n η a * A n
  η₀ := C.η₀
  Sig_pd n u η := AsymptoticStats.posDef_AtSA (C.Sig_pd n u η) (hA n)
  dSig_symm n η a := by simp [transpose_mul, C.dSig_symm, Matrix.mul_assoc]

variable (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)

/-- The information of the contrast data is the REML information `contrInfo`. -/
lemma contrCov_info (n : ℕ) (η : N) : (contrCov C A hA).info n η = MLEJets.RemlFin.contrInfo C A n η := rfl

/-- The score of the contrast data at `Aᵀy` is the REML score `contrScore` of `y`. -/
lemma contrCov_score (n : ℕ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    (contrCov C A hA).score n η (matCLM (A n)ᵀ y) = MLEJets.RemlFin.contrScore C A n η y := rfl

open scoped Matrix.Norms.L2Operator in
/-- `Σ'ᴬ` is the derivative of `Σᴬ` (the congruence `X ↦ AᵀXA` is linear). -/
lemma contrCov_isDeriv (hd : C.IsDeriv) : (contrCov C A hA).IsDeriv := by
  intro n η a
  let L : Matrix (Fin (m n)) (Fin (m n)) ℝ →L[ℝ] Matrix (Fin (k n)) (Fin (k n)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => (A n)ᵀ * X * A n
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd n η a)

end Contrast

namespace FinRep

variable {q : ℕ} {N : Type*} {m k : ℕ → ℕ}

/-- **The representation compressed by co-isometries** `Qₙ` (`QₙQₙᵀ = I`): the isometry `Φ` becomes `ΦQᵀ`, all
other fields (frequencies, symbols and their derivatives, weights, envelopes) are unchanged. -/
noncomputable def contr (F : FinRep q N m) (Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ)
    (hQ : ∀ n, Q n * (Q n)ᵀ = 1) : FinRep q N k where
  K := F.K
  Φ n := F.Φ n * (Q n)ᵀ
  Φ_iso n := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (F.Φ n)ᵀ, F.Φ_iso,
      Matrix.one_mul, hQ]
  η₀ := F.η₀
  r := F.r
  r_zero := F.r_zero
  Dr := F.Dr
  D2r := F.D2r
  μ := F.μ
  M := F.M
  ρ := F.ρ

variable {F : FinRep q N m} {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ} {hQ : ∀ n, Q n * (Q n)ᵀ = 1}

/-- (F1) on `𝒰ₙ × H` transfers to the compression (`eigen_compress`). -/
lemma SpecOn.contr {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c C : ℝ} (h : F.SpecOn 𝒰 H c C) :
    (F.contr Q hQ).SpecOn 𝒰 H c C := by
  filter_upwards [h] with n hn u hu η hη i
  have e : symMat ((F.contr Q hQ).Φ n) ((F.contr Q hQ).r n u η) = Q n * symMat (F.Φ n) (F.r n u η) * (Q n)ᵀ :=
    symMat_contr _ _ _
  have hX := symMat_isHermitian (F.Φ n) (F.r n u η)
  have hXc : (Q n * symMat (F.Φ n) (F.r n u η) * (Q n)ᵀ).IsHermitian := e ▸ symMat_isHermitian _ _
  have := eigen_compress (hQ n) hX hXc (hn u hu η hη) i
  convert this using 3 <;> simp [e]

/-- (F2) on `H` transfers to the compression (`sig_contr_le`). -/
lemma HF2.contr {H : Set N} (h : F.HF2 H) : (F.contr Q hQ).HF2 H := fun T ε hε =>
  (h T ε hε).mono fun n hn u hu η hη a => (sig_contr_le (F.Φ n) (hQ n) _).trans (hn u hu η hη a)

/-- (F3) transfers to the compression (`trace_compress_le`). -/
lemma HF3.contr (h : F.HF3) : (F.contr Q hQ).HF3 := by
  filter_upwards [h] with n hn
  intro (g : Fin (F.K n) → ℝ)
  obtain ⟨h1, h2⟩ := hn g
  have k1 : ((diagonal g * (F.Φ n * (Q n)ᵀ))ᵀ * (diagonal g * (F.Φ n * (Q n)ᵀ))).trace ≤
      ∑ j, g j ^ 2 * F.μ n j := by
    have e : (diagonal g * (F.Φ n * (Q n)ᵀ))ᵀ * (diagonal g * (F.Φ n * (Q n)ᵀ)) =
        Q n * ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)) * (Q n)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [e]
    refine (trace_compress_le (hQ n) ?_).trans h1
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (diagonal g * F.Φ n)
  have k2 : (symMat (F.Φ n * (Q n)ᵀ) fun j => |g j|).trace ≤ ∑ j, |g j| * F.μ n j := by
    have hd : (diagonal fun j => |g j|).PosSemidef := posSemidef_diagonal_iff.2 fun j => abs_nonneg (g j)
    have hps : (symMat (F.Φ n) fun j => |g j|).PosSemidef := by
      have := hd.conjTranspose_mul_mul_same (F.Φ n)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [symMat_contr]
    exact (trace_compress_le (hQ n) hps).trans h2
  exact ⟨k1, k2⟩

/-- The local hypotheses `LocalM` ((F2)–(F4), (E) at `η₀`) transfer to the compression. -/
lemma LocalM.contr (h : F.LocalM) : (F.contr Q hQ).LocalM :=
  ⟨h.1.contr, h.2.1.contr, h.2.2.1, h.2.2.2⟩

end FinRep

/-! ### The whitening of the contrast data -/

section Whiten

open scoped MatrixOrder

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
  (hA : ∀ n, Function.Injective (A n).mulVec) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The square root `Wᴬ = (AᵀΣ₀A)^{1/2}` whitening the contrast data. -/
noncomputable def contrW (n : ℕ) : Matrix (Fin (k n)) (Fin (k n)) ℝ := CFC.sqrt ((contrCov C A hA).Sig n 0 C.η₀)

/-- The co-isometry `Q = (AᵀΣ₀A)^{-1/2}AᵀV` of the compression. -/
noncomputable def contrQ (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) : Matrix (Fin (k n)) (Fin (m n)) ℝ :=
  invSqrt ((contrCov C A hA).Sig n 0 C.η₀) * (A n)ᵀ * V n

/-- Unwhitening: `Σ = V(I + ΦᵀdiagrΦ)Vᵀ`. -/
lemma sig_eq_of_whitens (hW : F.WhitensCov C.Sig V) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    C.Sig n u η = V n * (1 + symMat (F.Φ n) (F.r n u η)) * (V n)ᵀ := by
  obtain ⟨hV, -, h⟩ := hW n
  rw [← h u η]
  have e1 : ((V n)⁻¹)ᵀ * (V n)ᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hV, transpose_one]
  calc C.Sig n u η = V n * (V n)⁻¹ * C.Sig n u η * (((V n)⁻¹)ᵀ * (V n)ᵀ) := by
        rw [e1, mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `QQᵀ = I`. -/
lemma contrQ_mul_transpose (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ) :
    contrQ C A hA V n * (contrQ C A hA V n)ᵀ = 1 := by
  have hVV : V n * (V n)ᵀ = C.Sig n 0 C.η₀ := hη ▸ (hW n).2.1
  set G := (contrCov C A hA).Sig n 0 C.η₀ with hGdef
  have e : contrQ C A hA V n * (contrQ C A hA V n)ᵀ =
      invSqrt G * ((A n)ᵀ * (V n * (V n)ᵀ) * A n) * (invSqrt G)ᵀ := by
    simp only [contrQ, ← hGdef, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [e, hVV]
  exact invSqrt_whiten ((contrCov C A hA).Sig_pd n 0 C.η₀)

/-- **The contrast data are represented by the compressed representation**: `Wᴬ⁻¹ΣᴬWᴬ⁻ᵀ = I + (ΦQᵀ)ᵀdiag r(ΦQᵀ)`. -/
theorem finContr_whitens (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) :
    (F.contr (contrQ C A hA V) (contrQ_mul_transpose C A hA hW hη)).WhitensCov (contrCov C A hA).Sig
      (contrW C A hA) := by
  intro n
  have hG := (contrCov C A hA).Sig_pd n 0 C.η₀
  set G := (contrCov C A hA).Sig n 0 C.η₀ with hGdef
  refine ⟨isUnit_det_sqrt hG, ?_, fun u η => ?_⟩
  · show CFC.sqrt G * (CFC.sqrt G)ᵀ = (contrCov C A hA).Sig n 0 F.η₀
    rw [transpose_sqrt, cfcSqrt_mul_cfcSqrt hG, hη]
  · show (CFC.sqrt G)⁻¹ * ((A n)ᵀ * C.Sig n u η * A n) * ((CFC.sqrt G)⁻¹)ᵀ =
      1 + symMat (F.Φ n * (contrQ C A hA V n)ᵀ) (F.r n u η)
    rw [symMat_contr, sig_eq_of_whitens C hW n u η]
    have hQ := contrQ_mul_transpose C A hA hW hη n
    calc _ = contrQ C A hA V n * (1 + symMat (F.Φ n) (F.r n u η)) * (contrQ C A hA V n)ᵀ := by
          simp only [contrQ, invSqrt, ← hGdef, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ]

/-- **`PaperHyp0` for the contrast data** (with the compressed representation and `Wᴬ`). -/
theorem paperHyp0_contr (h0 : PaperHyp0 C F V) :
    PaperHyp0 (contrCov C A hA) (F.contr (contrQ C A hA V) (contrQ_mul_transpose C A hA h0.whitens h0.η₀_eq))
      (contrW C A hA) where
  η₀_eq := h0.η₀_eq
  whitens := finContr_whitens C A hA h0.whitens h0.η₀_eq
  deriv := contrCov_isDeriv C A hA h0.deriv
  loc := h0.loc.contr

end Whiten

/-! ### `RemlOpCond` from the local hypotheses -/

section OpCond

open scoped Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **The matrix condition of `lem:remlfin` from the paper's local hypotheses**: (F2) at `η₀` (`F.LocalM`) bounds the
whitened derivatives `Dₐ = V⁻¹Σ'ₐV⁻ᵀ = ΦᵀdiagₐΦ` (`dSig_eq_rep`, (E) at `(0,η₀)`) by `σ(∂_{u_a}R) → 0`, with the
factor `B = Vᵀ` of `Σ₀ = VVᵀ`. -/
theorem remlOpCond_of_paperHyp0 {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) : MLEJets.RemlFin.RemlOpCond C := by
  obtain ⟨h2, -, -, hE⟩ := h0.loc
  have hW := h0.whitens.whitensAt
  have hEv : ∀ᶠ n in atTop, F.Ept n 0 F.η₀ := (hE 0).mono fun n hn => hn 0 (by simp) F.η₀ rfl
  have hD : ∀ a, Tendsto (fun n => ‖F.D n a‖) atTop (𝓝 0) := fun a =>
    tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => lt_of_lt_of_le hb (norm_nonneg _),
      fun b hb => (h2 0 (b / 2) (half_pos hb)).mono fun n hn =>
        lt_of_le_of_lt ((norm_symMat_le_sig (F.Φ n) (F.Φ_iso n) _).trans (hn 0 (by simp) F.η₀ rfl a))
          (half_lt_self hb)⟩
  refine ⟨fun n => ∑ a, ‖F.D n a‖, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ fun a _ => hD a
  · filter_upwards [hEv] with n hn
    have hV := (hW n).1
    refine ⟨(V n)ᵀ, by rwa [det_transpose], ?_, fun a => ?_⟩
    · rw [transpose_transpose, (hW n).2.1, h0.η₀_eq]
    · have hd := MLEJets.DeriveScoreHS.dSig_eq_rep h0.deriv hW hn a
      rw [h0.η₀_eq] at hd
      have e : AsymptoticStats.Contrast.whiten (V n)ᵀ (C.dSig n C.η₀ a) = F.D n a := by
        rw [AsymptoticStats.Contrast.whiten, hd, transpose_nonsing_inv, transpose_transpose,
          show ((V n)ᵀ)⁻¹ = ((V n)⁻¹)ᵀ from (transpose_nonsing_inv _).symm]
        rw [show (V n)⁻¹ * (V n * F.D n a * (V n)ᵀ) * ((V n)⁻¹)ᵀ =
            ((V n)⁻¹ * V n) * F.D n a * ((V n)ᵀ * ((V n)⁻¹)ᵀ) by simp only [Matrix.mul_assoc],
          nonsing_inv_mul _ hV, ← transpose_mul, nonsing_inv_mul _ hV, transpose_one, Matrix.one_mul,
          Matrix.mul_one]
      rw [e]
      exact Finset.single_le_sum (f := fun a => ‖F.D n a‖) (fun a _ => norm_nonneg _) (Finset.mem_univ a)

end OpCond

/-! ### Part 3: the REML inputs -/

section P3Reml

open GaussianLean.Skeleton

variable {q r : ℕ} {k : ℕ → ℕ}

/-- **The REML criterion is the contrast log-likelihood ratio of the data** (link, the definition of REML for the
contrasts `Aₙ`; the analogue of the pathwise definition of `M.L`): `M.Lreml n u η ω = log(φ_{AᵀΣₙ(u,η)A}(Aᵀyₙ) /
φ_{AᵀΣₙ(0,η₀)A}(Aᵀyₙ))` for every `ω`. -/
def P3RemlPath (M : P3Model q r) (C : CovData M.N q (P3Vec r)) (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) : Prop :=
  ∀ n (u : P3Vec q) (η : P3Vec r) (ω : M.Ω),
    M.Lreml n u η ω = (contrCov C A hA).logLik n u.ofLp η (matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω)))

/-- **(K) for the contrast data** (the one hypothesis not transferred by the compression argument; derived in
`MLEJets.DeriveP3RemlKL`): under `AllHyp`,
`c‖u‖² - C ≤ 𝒦ᴬₙ(u,η₀)` on `Uₙ`, `𝒦ᴬ = klM` the Gaussian Kullback–Leibler divergence
`KL(N(0,AᵀΣ₀A) ‖ N(0,AᵀΣₙ(u,η₀)A))` in closed form. (It follows from (K) for `Σ` up to the `r₀` removed
coordinates: derived as `p3RemlKL_of_paperHyps` in `MLEJets.DeriveP3RemlKL`, by interlacing.) -/
def P3RemlKL (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r))
    (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - CK ≤ (contrCov C A hA).klM n u.ofLp C.η₀

variable {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **The REML inputs of `thm:mle`(e) derived** (the inputs `hd3A`, `hZA`, `hrateA` of `P3_lkMain_e`, for one
`AllHyp`): (d3) on `H₁` for `M.Lreml` with the REML score `P3RemlScore` and information `contrInfo`, `Zᴬ = O_P(1)`,
and `ûₙ = O_P(1)` for every asymptotic REML maximizer. The contrast data are the Gaussian covariance model
`contrCov hc.cov A` with data `Aᵀyₙ` (law `N(0,AᵀΣ₀A)`, `map_multivariateGaussian_rect`); its `PaperHyp0` and finite
hypotheses come from those of `hc.cov` by compression (`paperHyp0_contr`, `SpecOn.contr`, `HF3.contr`; (F4), (F5),
(E), (N), `C²` unchanged), so (d3) is `lkSupMatWithin_fin`, the far-region bound `lkTailHS_fin`, the
Kullback–Leibler bound on `Uₙ × H` `klM_lower_of_fin` from (K) at `η₀` (`P3RemlKL`), and `EigBdd Γᴬ` from
`lem:remlfin` (`RemlOpCond`, from (F2) at `η₀`, `remlOpCond_of_paperHyp0`); the transport to `Ω` is `covPath_inputs_of_far` with the link `P3RemlPath`.
Contiguity of the contrast laws at one `η₁ ∈ H₁` is assumed (trivial for `H₁ = {η₀}`). -/
theorem p3Reml_inputs (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov A hAinj) (hKA : P3RemlKL M nobs hc.cov A hAinj)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {η₁ : P3Vec r} (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov hc.cov A hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov hc.cov A hAinj).Sig n 0 M.η0)))
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsAsMax M.Lreml U H1 uh eh) :
    UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω)
        (fun n ω => (P3RemlScore M hc.cov A n ω).ofLp)
        (fun n => MLEJets.RemlFin.contrInfo hc.cov A n hc.cov.η₀) H1 ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n ω => ‖(P3RemlScore M hc.cov A n ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖) := by
  have hCv := hc.covLik
  set CA := contrCov hc.cov A hAinj with hCA
  have h0' := paperHyp0_of_p3 hc h0 hM
  have h0A := paperHyp0_contr hc.cov A hAinj h0'
  have hop := remlOpCond_of_paperHyp0 h0'
  -- `EigBdd` of `Γᴬ` (`lem:remlfin`)
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo hc.cov A n hc.cov.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto hc.cov hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  have hEigA := MLEJets.MeanE.eigBdd_of_tendsto_sub hEig hΓA
  -- the finite hypotheses, transferred to the contrast representation
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1, hE', hC2, hmix, -⟩ := hAM.reg calU H h5 hE hN
  have hspec : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hAM.specLo_le n u η i), (hAM.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have h3' : F.HF3 := h3.mono fun n hn => hM.bessel n hn
  -- (d3) for the contrast experiment
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := lkSupMatWithin_fin h0A
    (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball) hP.H_convex
    hP.H_compact hP.η0_mem hP.H1_sub hc₁ hspec.contr h3'.contr (hM.hf4 h4) h5' hw hN1 hE' hC2 hmix
  have hd3E := unifQuadApproxOn_of_lkSupMatCondWithin_comp CA.isCovExper_toExper _ (by simp [hCA]) hH₁ hs
  -- the Kullback–Leibler lower bound
  obtain ⟨cK, CK, hcK, hK⟩ := hKA calU U H H1 hAll
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      c * ‖u‖ ^ 2 - CK ≤ CA.klM n u CA.η₀ := by
    refine ⟨cK, CK, hcK, hK.mono fun n hn u hu => ?_⟩
    have h1 : cK * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK ≤ CA.klM n u CA.η₀ := hn _ hu
    have h2 : cK * ‖u‖ ^ 2 ≤ cK * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_toLp u) 2) hcK.le
    linarith
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have h0H : F.η₀ ∈ H := h0'.η₀_eq ▸ hP.η0_mem
  obtain ⟨cL, CL, hcL, hevL⟩ := klM_lower_of_fin h0A.whitens h0A.η₀_eq hU hP.H_convex h0H hD hc₁ hspec.contr hK'
    h3'.contr h5' hw hN1
  obtain ⟨Kn, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  have hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H1, cL / Kn ^ 2 * ‖u‖ ^ 2 - CL ≤ CA.klM n u.ofLp η :=
    hevL.mono fun n hn v hv η hη =>
      kl_lower_euclid (f := fun u => CA.klM n u η) hcL hK0 hKu (fun u hu => hn u hu η (hP.H1_sub hη)) v hv
  -- the far-region chaos bound
  have ht := lkTailHS_fin h0A (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hP.η0_mem hP.H1_sub hc₁ hspec.contr h3'.contr (hM.hf4 h4) h5' hw hN1 hE' hC2
  -- the contrast data on `Ω`
  set y : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (k n)) := fun n ω => matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω))
    with hy
  have hdm : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (M.data n ω)) (M.QM M.η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hCv.data_meas n)
  have hym : ∀ n, AEMeasurable (y n) (M.QM M.η0) := fun n =>
    (matCLM (A n)ᵀ).continuous.measurable.comp_aemeasurable (hdm n)
  have hlaw : ∀ n, (M.QM M.η0).map (y n) = multivariateGaussian 0 (CA.Sig n 0 CA.η₀) := fun n => by
    rw [show y n = matCLM (A n)ᵀ ∘ (fun ω => WithLp.toLp 2 (M.data n ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (matCLM (A n)ᵀ).continuous.measurable.aemeasurable (hdm n),
      hCv.map_data n, AsymptoticStats.map_multivariateGaussian_rect _ _ (hc.cov.Sig_pd n 0 hc.cov.η₀).posSemidef,
      map_zero, transpose_transpose]
    rfl
  exact covPath_inputs_of_far CA (M.QM M.η0) y hym hlaw hP.U_ball (Lik := M.Lreml)
    (fun n => ae_of_all _ fun ω u η _ => hLreml n u η ω) (Z := P3RemlScore M hc.cov A)
    (fun n => ae_of_all _ fun ω => rfl) (Γ := fun n => MLEJets.RemlFin.contrInfo hc.cov A n hc.cov.η₀)
    (fun n => rfl) hEigA hmax hd3E (by positivity) hkl (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁
    hcontig

end P3Reml

end MLEJets.Bridge
