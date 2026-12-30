import MLEJets.Bridge.IdentifyExper
import AsymptoticStats.UniformLANJoint
import AsymptoticStats.ChaosMoments

/-!
# Matrix-level core of (d1) for the covariance model (no `Exper`-level hypotheses)

Split from `MLEJets.GaussianD1Joint` and `MLEJets.GaussianD1Rate` so that the Part 2/3 composition
(`MLEJets.GaussianD1P23`) can use them without importing `Bridge/ComposeLikThm` (whose import closure, through
`AsymptoticStats.BvM`, makes Lake's traces too large for further importers).

* From `GaussianD1Joint`: `CovData.resA`, `CovData.resMat`, `CovData.resConst`, `CovData.residual_eq`,
  `CovData.residual_eq_whitened`, `LkSupMatCond`, `unifQuadApproxOn_of_lkSupMatCond`.
* From `GaussianD1Rate`: the `p`-th moment cube bounds, `ChaosMoment`, `chaosMoment_one`, `chaosMoment_of`,
  `bddP_of_maxSel_far`, `CovData.Ef`, `CovData.chaosMat`, `CovData.klM`, `CovData.logLik_eq_chaos_sub_kl`,
  `pb_logLik_lt_le`, `cubeMom`, `LkTailMatCond`, `far_chaos_le`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

section JointCore

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.Density
open AsymptoticStats (quadCrit cubeMeasure HasMixedPartials HasMixedPartialsMat UnifQuadApproxOn)
open scoped ENNReal MatrixOrder

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

section QuadForm

variable {k : ℕ}

lemma quadForm_sub' (A B : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    quadForm (A - B) y = quadForm A y - quadForm B y := by
  simp only [quadForm, sub_mulVec, dotProduct_sub]

lemma quadForm_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (D : ι → Matrix (Fin k) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    quadForm (∑ a ∈ s, c a • D a) y = ∑ a ∈ s, c a * quadForm (D a) y := by
  simp only [quadForm, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]

end QuadForm

namespace CovData

variable (C : CovData m q N)

/-- Random part of the remainder, raw coordinates:
`A = Σₙ(0,η)⁻¹ - Σₙ(u,η)⁻¹ - ∑ₐ uₐ Σ₀⁻¹Σ'ₐ(η₀)Σ₀⁻¹`, `Σ₀ = Σₙ(0,η₀)`. -/
noncomputable def resA (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  (C.Sig n 0 η)⁻¹ - (C.Sig n u η)⁻¹ -
    ∑ a, u a • ((C.Sig n 0 C.η₀)⁻¹ * C.dSig n C.η₀ a * (C.Sig n 0 C.η₀)⁻¹)

/-- **Whitened residual matrix** `N = Σ₀^{1/2} A Σ₀^{1/2}`: the remainder's random part is `½(zᵀNz - tr N)` in the
whitened coordinates `z = Σ₀^{-1/2}y ~ N(0,I)`. -/
noncomputable def resMat (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  CFC.sqrt (C.Sig n 0 C.η₀) * C.resA n u η * CFC.sqrt (C.Sig n 0 C.η₀)

/-- **Deterministic part of the remainder** (its `P₀`-mean):
`c = ½tr((Σₙ(0,η)⁻¹ - Σₙ(u,η)⁻¹)Σ₀) - ½(log det Σₙ(u,η) - log det Σₙ(0,η)) + ½uᵀΓₙ(η₀)u`. -/
noncomputable def resConst (n : ℕ) (u : Fin q → ℝ) (η : N) : ℝ :=
  (1 / 2) * (((C.Sig n 0 η)⁻¹ - (C.Sig n u η)⁻¹) * C.Sig n 0 C.η₀).trace -
    (1 / 2) * (Real.log (C.Sig n u η).det - Real.log (C.Sig n 0 η).det) + (1 / 2) * quad (C.info n C.η₀) u

/-- **The remainder in matrix form**:
`Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ(η₀) - ½uᵀΓₙ(η₀)u) = ½(yᵀAy - tr(AΣ₀)) + c` (`A = resA`, `c = resConst`). -/
lemma residual_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.logLik n u η y - C.logLik n 0 η y - quadCrit (C.info n C.η₀) (C.score n C.η₀ y) u =
      (1 / 2) * (quadForm (C.resA n u η) y - (C.resA n u η * C.Sig n 0 C.η₀).trace) + C.resConst n u η := by
  have p1 := mvGaussianPDFReal_pos (C.Sig_pd n u η) y
  have p2 := mvGaussianPDFReal_pos (C.Sig_pd n 0 η) y
  have p0 := mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y
  have hl : C.logLik n u η y - C.logLik n 0 η y =
      Real.log (mvGaussianPDFReal (C.Sig n u η) y) - Real.log (mvGaussianPDFReal (C.Sig n 0 η) y) := by
    simp only [logLik]
    rw [Real.log_div p1.ne' p0.ne', Real.log_div p2.ne' p0.ne']
    ring
  rw [hl, log_mvGaussianPDFReal (C.Sig_pd n u η), log_mvGaussianPDFReal (C.Sig_pd n 0 η)]
  set S₀ := C.Sig n 0 C.η₀
  set D : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun a => S₀⁻¹ * C.dSig n C.η₀ a * S₀⁻¹ with hD
  have hS₀ : S₀⁻¹ * S₀ = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (C.Sig_pd n 0 C.η₀).det_pos.ne')
  have hDtr : ∀ a, (D a * S₀).trace = (S₀⁻¹ * C.dSig n C.η₀ a).trace := fun a => by
    rw [hD]; dsimp only; rw [Matrix.mul_assoc, hS₀, Matrix.mul_one]
  have hq : quadForm (C.resA n u η) y = quadForm (C.Sig n 0 η)⁻¹ y - quadForm (C.Sig n u η)⁻¹ y -
      ∑ a, u a * quadForm (D a) y := by
    rw [resA, quadForm_sub', quadForm_sub', quadForm_sum_smul]
  have htr : (C.resA n u η * S₀).trace = (((C.Sig n 0 η)⁻¹ - (C.Sig n u η)⁻¹) * S₀).trace -
      ∑ a, u a * (S₀⁻¹ * C.dSig n C.η₀ a).trace := by
    rw [resA, Matrix.sub_mul, trace_sub, Finset.sum_mul, trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← hDtr]
  have hz : u ⬝ᵥ C.score n C.η₀ y = (1 / 2) * (∑ a, u a * quadForm (D a) y) -
      (1 / 2) * ∑ a, u a * (S₀⁻¹ * C.dSig n C.η₀ a).trace := by
    simp only [dotProduct, score, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hD]; ring
  rw [hq, htr, quadCrit, hz, resConst, quad]
  simp only [quadForm]
  ring

/-- `Σ₀^{-1/2} Σ₀^{1/2} = I` and `Σ₀^{1/2} Σ₀^{-1/2} = I`. -/
lemma wh_mul_sqrt (n : ℕ) : C.wh n C.η₀ * CFC.sqrt (C.Sig n 0 C.η₀) = 1 :=
  nonsing_inv_mul _ (isUnit_det_sqrt (C.Sig_pd n 0 C.η₀))

lemma sqrt_mul_wh (n : ℕ) : CFC.sqrt (C.Sig n 0 C.η₀) * C.wh n C.η₀ = 1 :=
  mul_nonsing_inv _ (isUnit_det_sqrt (C.Sig_pd n 0 C.η₀))

/-- **The remainder in whitened matrix form**: with `B = Σ₀^{-1/2}` and `N = resMat`,
`Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ(η₀) - ½uᵀΓₙ(η₀)u) = ½((By)ᵀN(By) - tr N) + c`. -/
lemma residual_eq_whitened (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.logLik n u η y - C.logLik n 0 η y - quadCrit (C.info n C.η₀) (C.score n C.η₀ y) u =
      (1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.resMat n u η * C.wh n C.η₀) y - (C.resMat n u η).trace) +
        C.resConst n u η := by
  rw [C.residual_eq]
  have h1 : (C.wh n C.η₀)ᵀ * C.resMat n u η * C.wh n C.η₀ = C.resA n u η := by
    rw [wh, transpose_invSqrt, ← wh, resMat]
    simp only [← Matrix.mul_assoc, C.wh_mul_sqrt, Matrix.one_mul]
    rw [Matrix.mul_assoc, C.sqrt_mul_wh, Matrix.mul_one]
  have h2 : (C.resMat n u η).trace = (C.resA n u η * C.Sig n 0 C.η₀).trace := by
    rw [resMat, trace_mul_comm, ← Matrix.mul_assoc, cfcSqrt_mul_cfcSqrt (C.Sig_pd n 0 C.η₀), trace_mul_comm]
  rw [h1, h2]

end CovData

/-- **The residual matrix condition of (d3)** (the input of `lem:lk-sup` on the joint cube, which the paper derives
from (F2)–(F5), (E), (N)). For a parametrization `φ : ℝ^κ → N` covering `H₁` by the cube `[-T₀,T₀]^κ`: matrix fields
`Np n S w` and scalars `cp n S w` (`S ⊆ Fin q ⊕ κ`, `w = (u,v)`) that are mixed partials (`Np` entrywise) of the
whitened residual matrix `Np n ∅ (u,v) = resMat(u, φ v)` and of the deterministic part `cp n ∅ (u,v) = resConst(u, φ v)`,
the `Np` symmetric, with `∑_S ∫_{[-T,T]^S} (√(2 tr (Np n S)²) + |cp n S|) → 0` for every `T`. -/
structure LkSupMatCond (C : CovData m q N) (H₁ : Set N) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : (κ → ℝ) → N) (T₀ : ℝ)
    (Np : ∀ n, Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (cp : ℕ → Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → ℝ) : Prop where
  /-- `H₁ ⊆ φ([-T₀,T₀]^κ)`. -/
  cover : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-T₀) T₀
  /-- `Np n S = ∂_S (Np n ∅)`, entrywise. -/
  partials_mat : ∀ n, HasMixedPartialsMat (Np n)
  /-- `cp n S = ∂_S (cp n ∅)`. -/
  partials_const : ∀ n, HasMixedPartials (cp n)
  /-- the `Np n S w` are symmetric. -/
  symm : ∀ n S w, (Np n S w)ᵀ = Np n S w
  /-- `Np n ∅ (u,v) = resMat(u, φ v)`. -/
  mat_zero : ∀ n u v, Np n ∅ (Sum.elim u v) = C.resMat n u (φ v)
  /-- `cp n ∅ (u,v) = resConst(u, φ v)`. -/
  const_zero : ∀ n u v, cp n ∅ (Sum.elim u v) = C.resConst n u (φ v)
  /-- `∑_S ∫_{[-T,T]^S} (√(2 tr (Np n S)²) + |cp n S|) → 0` for every `T`. -/
  lim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q ⊕ κ)).powerset,
    (∫⋯∫⁻_S, (fun w => ENNReal.ofReal (Real.sqrt (2 * (Np n S w * Np n S w).trace)) + ‖cp n S w‖ₑ)
      ∂cubeMeasure T) 0) atTop (𝓝 0)

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **(d3) on `H₁` from the residual matrix condition**: for the Gaussian experiment of `C`, `LkSupMatCond` gives
`sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ(η₀) - ½uᵀΓₙ(η₀)u)| = o_P(1)` under `P₀` (`UnifQuadApproxOn`). -/
theorem unifQuadApproxOn_of_lkSupMatCond (hX : IsCovExper X C) {H₁ : Set N} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {φ : (κ → ℝ) → N} {T₀ : ℝ}
    {Np : ∀ n, Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {cp : ℕ → Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → ℝ} (h : LkSupMatCond C H₁ φ T₀ Np cp) :
    UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
      (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁ := by
  have hP : Pb X X.η₀ = fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀) :=
    funext fun n => by simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hP, hX.L_eq, hX.Z_eq, hX.Γ_eq, hX.η₀_eq]
  refine AsymptoticStats.unifQuadApproxOn_of_jointCube_gaussian
    (fun n => (C.Sig_pd n 0 C.η₀).posSemidef) (fun n => C.wh_whiten n C.η₀) h.cover h.partials_mat
    h.partials_const h.symm (fun n y u v => ?_) h.lim
  rw [h.mat_zero, h.const_zero]
  exact C.residual_eq_whitened n u (φ v) y


end JointCore

section RateCore

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.Density
open AsymptoticStats (cubeMeasure cubeBound HasMixedPartials HasMixedPartialsMat)
open scoped ENNReal MatrixOrder

/-! ### `p`-th moments of the cube sup bound -/

section CubeMoments

/-- **Jensen for `t ↦ t^p`** (`p ≥ 1`) on a probability space: `(∫ h)^p ≤ ∫ h^p`. -/
lemma rpow_lintegral_le_lintegral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, h a ∂μ) ^ p ≤ ∫⁻ a, h a ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have key := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hh.pow_const p) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (p := 1 / p) (q := 1 - 1 / p) (by positivity) (by rw [sub_nonneg]; exact div_le_one_of_le₀ hp hp0.le)
    (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at key
  have he : ∀ a, (h a ^ p) ^ (1 / p) = h a := fun a => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  simp only [he] at key
  calc (∫⁻ a, h a ∂μ) ^ p ≤ ((∫⁻ a, h a ^ p ∂μ) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow key hp0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

instance isProbabilityMeasure_restrict_Icc_half :
    IsProbabilityMeasure (volume.restrict (Icc (-(1 / 2) : ℝ) (1 / 2))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **Jensen on the unit cube**: `(∫_{[-½,½]^S} f)^p ≤ ∫_{[-½,½]^S} f^p` (`p ≥ 1`, iterated integral at `x`). -/
lemma rpow_lmarginal_le {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) (S : Finset ι)
    (x : ι → ℝ) :
    ((∫⋯∫⁻_S, f ∂cubeMeasure (1 / 2)) x) ^ p ≤ (∫⋯∫⁻_S, (fun v => f v ^ p) ∂cubeMeasure (1 / 2)) x := by
  unfold lmarginal
  have : IsProbabilityMeasure (Measure.pi fun i : S => cubeMeasure (ι := ι) (1 / 2) i) := by
    unfold cubeMeasure; infer_instance
  exact rpow_lintegral_le_lintegral_rpow (hf.comp measurable_updateFinset).aemeasurable hp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **`p`-th moment of the cube bound** (unit cube `[-½,½]^ι`):
`E(∑_S ∫_S |∂_S G|)^p ≤ 2^{|ι|(p-1)} ∑_S ∫_S E|∂_S G|^p` (power-mean inequality, Jensen, Tonelli). -/
theorem lintegral_cubeBound_rpow_le (P : Measure Ω) [SFinite P] {D : Finset ι → Ω → (ι → ℝ) → ℝ}
    (hD : ∀ S, Measurable (Function.uncurry (D S))) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, cubeBound (fun S => D S ω) (1 / 2) ^ p ∂P ≤
      ((Finset.univ : Finset ι).powerset.card : ℝ≥0∞) ^ (p - 1) *
        ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖D S ω v‖ₑ ^ p ∂P) ∂cubeMeasure (1 / 2)) 0 := by
  have hm : ∀ S, Measurable fun ω => (∫⋯∫⁻_S, (fun v => ‖D S ω v‖ₑ ^ p) ∂cubeMeasure (1 / 2)) 0 := fun S =>
    AsymptoticStats.measurable_lmarginal_param (h := fun ω v => ‖D S ω v‖ₑ ^ p)
      ((hD S).eNorm.pow_const p) _ S 0
  calc ∫⁻ ω, cubeBound (fun S => D S ω) (1 / 2) ^ p ∂P
      ≤ ∫⁻ ω, ((Finset.univ : Finset ι).powerset.card : ℝ≥0∞) ^ (p - 1) *
          ∑ S ∈ (Finset.univ : Finset ι).powerset,
            (∫⋯∫⁻_S, (fun v => ‖D S ω v‖ₑ ^ p) ∂cubeMeasure (1 / 2)) 0 ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp).trans ?_
        gcongr with S
        exact rpow_lmarginal_le (hD S |>.comp measurable_prodMk_left).eNorm hp S 0
    _ = ((Finset.univ : Finset ι).powerset.card : ℝ≥0∞) ^ (p - 1) *
          ∑ S ∈ (Finset.univ : Finset ι).powerset,
            ∫⁻ ω, (∫⋯∫⁻_S, (fun v => ‖D S ω v‖ₑ ^ p) ∂cubeMeasure (1 / 2)) 0 ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun S _ => hm S),
          lintegral_finsetSum _ fun S _ => hm S]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        exact AsymptoticStats.lintegral_lmarginal_swap P (h := fun ω v => ‖D S ω v‖ₑ ^ p)
          ((hD S).eNorm.pow_const p) _ S 0

/-- **Markov on a unit cube, `p`-th moment**: for a random field with jointly measurable mixed partials,
`P(∃ u ∈ [-½,½]^ι, t ≤ |G(u)|) ≤ E(cube bound)^p / t^p`. -/
theorem measure_exists_cube_le (P : Measure Ω) {D : Finset ι → Ω → (ι → ℝ) → ℝ}
    (hF : ∀ ω, HasMixedPartials fun S => D S ω) (hD : ∀ S, Measurable (Function.uncurry (D S)))
    {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ u ∈ Set.univ.pi fun _ : ι => Icc (-(1 / 2) : ℝ) (1 / 2), t ≤ |D ∅ ω u|} ≤
      (∫⁻ ω, cubeBound (fun S => D S ω) (1 / 2) ^ p ∂P) / ENNReal.ofReal t ^ p := by
  have ht' : ENNReal.ofReal t ^ p ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, ht, hp, not_lt.2 hp.le]
  have ht'' : ENNReal.ofReal t ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  calc P {ω | ∃ u ∈ Set.univ.pi fun _ : ι => Icc (-(1 / 2) : ℝ) (1 / 2), t ≤ |D ∅ ω u|}
      ≤ P {ω | ENNReal.ofReal t ^ p ≤ cubeBound (fun S => D S ω) (1 / 2) ^ p} := by
        refine measure_mono fun ω ⟨u, hu, htu⟩ => ?_
        exact ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal htu).trans
          (AsymptoticStats.ofReal_abs_le_sum_lmarginal_cube (hF ω) hu)) hp.le
    _ ≤ _ := meas_ge_le_lintegral_div
        ((AsymptoticStats.measurable_cubeBound hD _).pow_const p).aemeasurable ht' ht''

end CubeMoments

/-! ### Moments of Gaussian chaos -/

section Chaos

/-- **`p`-th moment bound for the second Gaussian chaos** (hypercontractivity; a general Gaussian fact, not in the
library): for every `k`, `X ~ N(0,S)` and symmetric `M`, `E|XᵀMX - tr(MS)|^p ≤ K (2 tr(MSMS))^{p/2}`. It holds for
every `p ≥ 1` with a constant `K = K(p)` (e.g. from the exponential moments of `∑ τᵢ(ζᵢ² - 1)`); for `p = 1`, `K = 1`
it is `AsymptoticStats.lintegral_enorm_quadForm_sub_le` (`chaosMoment_one`). -/
def ChaosMoment (p K : ℝ) : Prop :=
  ∀ (k : ℕ) (S M : Matrix (Fin k) (Fin k) ℝ), S.PosSemidef → Mᵀ = M →
    ∫⁻ x, ‖quadForm M x - (M * S).trace‖ₑ ^ p ∂multivariateGaussian 0 S ≤
      ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (2 * (M * S * M * S).trace)) ^ p

/-- `ChaosMoment 1 1` (Cauchy–Schwarz with the exact variance). -/
theorem chaosMoment_one : ChaosMoment 1 1 := fun k S M hS hM => by
  simpa using AsymptoticStats.lintegral_enorm_quadForm_sub_le S M hS hM

/-- **Whitened form**: under `y ~ N(0,Σ)` with `BΣBᵀ = I` and `M` symmetric,
`E|½((By)ᵀM(By) - tr M)|^p ≤ K (2 tr M²)^{p/2}`. -/
lemma lintegral_enorm_whitenedChaos_rpow_le {p K : ℝ} (hχ : ChaosMoment p K) (hp : 0 ≤ p) {k : ℕ}
    {Sg B M : Matrix (Fin k) (Fin k) ℝ} (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1) (hM : Mᵀ = M) :
    ∫⁻ y, ‖(1 / 2) * (quadForm (Bᵀ * M * B) y - M.trace)‖ₑ ^ p ∂multivariateGaussian 0 Sg ≤
      ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (2 * (M * M).trace)) ^ p := by
  have hA : (Bᵀ * M * B)ᵀ = Bᵀ * M * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hq := hχ k Sg (Bᵀ * M * B) hSg hA
  have htr : (Bᵀ * M * B * Sg).trace = M.trace := by
    rw [AsymptoticStats.trace_transpose_mul_mul_mul, hB, Matrix.mul_one]
  have htr2 : (Bᵀ * M * B * Sg * (Bᵀ * M * B) * Sg).trace = (M * M).trace := by
    rw [show Bᵀ * M * B * Sg * (Bᵀ * M * B) * Sg = Bᵀ * (M * B * Sg * Bᵀ * M) * B * Sg by
        simp only [Matrix.mul_assoc], AsymptoticStats.trace_transpose_mul_mul_mul, hB, Matrix.mul_one,
      show M * B * Sg * Bᵀ * M = M * (B * Sg * Bᵀ) * M by simp only [Matrix.mul_assoc], hB, Matrix.mul_one]
  rw [htr, htr2] at hq
  refine le_trans (lintegral_mono fun y => ?_) hq
  refine ENNReal.rpow_le_rpow ?_ hp
  rw [eNorm_mul]
  refine mul_le_of_le_one_left' ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_one.2 (by norm_num [abs_of_pos])

/-- `ChaosMoment` holds for every `p ≥ 1` with the explicit constant `chaosConst p`
(`AsymptoticStats.chaosMoment_bound`, via the moment generating function). -/
theorem chaosMoment_of {p : ℝ} (hp : 1 ≤ p) : ChaosMoment p (AsymptoticStats.chaosConst p) :=
  AsymptoticStats.chaosMoment_bound (by linarith)

end Chaos

/-! ### The abstract rate argument -/

section Abstract

variable {q : ℕ} {N : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Rate of maximizers from a far-region bound** (end of Step 2 of the proof of (d), any experiment): if `S` is a
selection of maximizers of `Gₙ` over `Uₙ × H₁`, `Gₙ(0,η₁)` is bounded below in probability at a feasible point
(`0 ∈ Uₙ` eventually, `η₁ ∈ H₁`), and for every `M`, `ε` there is `T` with
`Pₙ(∃ u ∈ Uₙ, ‖u‖ > T, ∃ η ∈ H₁, Gₙ(u,η) ≥ -M) ≤ ε` eventually, then `ûₙ = O_P(1)`. -/
theorem bddP_of_maxSel_far {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N} {η₁ : N} (h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n) (hη₁ : η₁ ∈ H₁)
    (hfeas : BddBelowP P (fun n ω => G n 0 η₁ ω))
    (hfar : ∀ (M : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
      P n {ω | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁, -M ≤ G n u η ω} ≤ ε)
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel G P U H₁ S) :
    AsymptoticStats.BddP P (fun n ω => ‖(S n ω).1‖) := by
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M, hM⟩ := hfeas _ hε3
  obtain ⟨T, hT⟩ := hfar M _ hε3
  refine ⟨T, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hS _ hε3, hT, hM, h0] with n h1 h2 h3 h4
  calc P n {ω | T < |‖(S n ω).1‖|}
      ≤ P n ({ω | ¬ IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)} ∪
          {ω | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁, -M ≤ G n u η ω} ∪ {ω | G n 0 η₁ ω < -M}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, mem_union, abs_norm] at hω ⊢
        by_cases hmax : IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)
        · by_cases hlow : G n 0 η₁ ω < -M
          · exact Or.inr hlow
          · left; right
            refine ⟨(S n ω).1, hmax.1, hω, (S n ω).2, hmax.2.1, ?_⟩
            have := hmax.2.2 0 h4 η₁ hη₁
            push Not at hlow
            linarith
        · exact Or.inl (Or.inl hmax)
    _ ≤ P n {ω | ¬ IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)} +
          P n {ω | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁, -M ≤ G n u η ω} + P n {ω | G n 0 η₁ ω < -M} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 h2) h3
    _ = ε := ENNReal.add_thirds ε

end Abstract

/-! ### The covariance model: `Lₙ = 𝒱 - 𝒦` -/

namespace CovData

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)

/-- `Eₙ(u,η) = Σ₀^{-1/2}Σₙ(u,η)Σ₀^{-1/2} - I` (`Σ₀ = Σₙ(0,η₀)`), the perturbation in the whitened coordinates of
the truth. -/
noncomputable def Ef (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.wh n C.η₀ * C.Sig n u η * (C.wh n C.η₀)ᵀ - 1

/-- **Chaos matrix** `Nₙ(u,η) = E(I+E)⁻¹`, `E = Ef n u η`: the random part of `Lₙ(u,η)` is `½(zᵀNz - tr N)`. -/
noncomputable def chaosMat (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.Ef n u η * (1 + C.Ef n u η)⁻¹

/-- **Kullback–Leibler part** `𝒦ₙ(u,η) = ½(log det(I+E) - tr(E(I+E)⁻¹))`, which is `KL(P₀ ‖ P_{u,η})` (the
`P₀`-mean of `-Lₙ(u,η)`). -/
noncomputable def klM (n : ℕ) (u : Fin q → ℝ) (η : N) : ℝ :=
  (1 / 2) * (Real.log (1 + C.Ef n u η).det - (C.chaosMat n u η).trace)

/-- **`Lₙ = 𝒱 - 𝒦`**: `Lₙ(u,η)(y) = ½((By)ᵀN(By) - tr N) - 𝒦ₙ(u,η)` with `B = Σ₀^{-1/2}`, `N = chaosMat`. -/
lemma logLik_eq_chaos_sub_kl (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.logLik n u η y = (1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
      (C.chaosMat n u η).trace) - C.klM n u η := by
  rw [logLik, log_mvGaussianPDFReal_ratio (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u η) (C.wh_whiten n C.η₀) y, quadForm,
    dotProduct_transpose_mul_mul]
  rfl

end CovData

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}
variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **Markov bound for the likelihood ratio** (proved): `P_{ϑ₀,η}(Lₙ(0,η) < -M) ≤ e^{-M}`, since
`P_{ϑ₀,η}(A) = ∫_A e^{Lₙ(0,η)} dP₀`. -/
theorem pb_logLik_lt_le (hX : IsCovExper X C) (η : N) (n : ℕ) (M : ℝ) :
    Pb X η n {ω | X.L n 0 η ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)) := by
  have hmeas : Measurable fun y => C.logLik n 0 η y :=
    Real.measurable_log.comp ((measurable_mvGaussianPDFReal _).div (measurable_mvGaussianPDFReal _))
  have hA : MeasurableSet {y | C.logLik n 0 η y < -M} := measurableSet_lt hmeas measurable_const
  simp only [Pb]
  rw [hX.P_eq, hX.L_eq, multivariateGaussian_eq_withDensity_ratio (C.Sig_pd n 0 C.η₀) (C.Sig_pd n 0 η),
    withDensity_apply _ hA]
  calc ∫⁻ y in {y | C.logLik n 0 η y < -M}, ENNReal.ofReal (mvGaussianPDFReal (C.Sig n 0 η) y /
        mvGaussianPDFReal (C.Sig n 0 C.η₀) y) ∂multivariateGaussian 0 (C.Sig n 0 C.η₀)
      ≤ ∫⁻ y in {y | C.logLik n 0 η y < -M}, ENNReal.ofReal (Real.exp (-M))
          ∂multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
        refine setLIntegral_mono' hA fun y hy => ENNReal.ofReal_le_ofReal ?_
        have hpos := div_pos (mvGaussianPDFReal_pos (C.Sig_pd n 0 η) y)
          (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y)
        exact ((Real.log_lt_iff_lt_exp hpos).1 hy).le
    _ ≤ ENNReal.ofReal (Real.exp (-M)) := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one

/-! ### Step 2: the chaos part on the far region (unit cubes) -/

section Tail

/-- **Cube moment** of a matrix field on the unit cube `[-½,½]^ι`:
`∑_{S ⊆ ι} ∫_{[-½,½]^S} (2 tr M_S(w_S,0)²)^{p/2} dw_S`, the bound on `E sup_{cube}|chaos|^p` up to constants. -/
noncomputable def cubeMom {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (p : ℝ)
    (M : Finset ι → (ι → ℝ) → Matrix (Fin k) (Fin k) ℝ) : ℝ≥0∞ :=
  ∑ S ∈ (Finset.univ : Finset ι).powerset,
    (∫⋯∫⁻_S, (fun w => ENNReal.ofReal (Real.sqrt (2 * (M S w * M S w).trace)) ^ p) ∂cubeMeasure (1 / 2)) 0

/-- **The matrix condition of Step 2** (the input of `lem:lk-sup` on unit cubes, which the paper derives from (F3),
(E), (N), (F1) through `lem:lk-bounds`): the parameter set `Uₙ` is covered by the unit cubes `cⱼ + [-½,½]^q`
(`cⱼ = ctr n j`, sup norm), `H₁ ⊆ φ([-½,½]^κ)`; on each cube, `Np n j S` are symmetric entrywise mixed partials in
`w = (u,v)` of `Np n j ∅ (u,v) = Nₙ(cⱼ + u, φ v)` (the chaos matrix `chaosMat`); and the moments are summable against
the quadratic growth of the Kullback–Leibler part:
`∑_{j : ‖cⱼ‖ ≥ T} cubeMom p (Np n j) / ‖cⱼ‖^{2p}` is small for large `T`, uniformly in large `n`. -/
structure LkTailMatCond (C : CovData m q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (φ : (κ → ℝ) → N) (p : ℝ) (ctr : ℕ → ℕ → Fin q → ℝ)
    (Np : ∀ n, ℕ → Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- `H₁ ⊆ φ([-½,½]^κ)`. -/
  cover_H : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-(1 / 2)) (1 / 2)
  /-- every `u ∈ Uₙ` lies in some cube `cⱼ + [-½,½]^q`. -/
  cover_U : ∀ n, ∀ u ∈ U n, ∃ j, ‖u - ctr n j‖ ≤ 1 / 2
  /-- `Np n j S = ∂_S (Np n j ∅)`, entrywise. -/
  partials : ∀ n j, HasMixedPartialsMat (Np n j)
  /-- the `Np n j S w` are symmetric. -/
  symm : ∀ n j S w, (Np n j S w)ᵀ = Np n j S w
  /-- `Np n j ∅ (u,v) = Nₙ(cⱼ + u, φ v)`. -/
  mat_zero : ∀ n j u v, Np n j ∅ (Sum.elim u v) = C.chaosMat n (ctr n j + u) (φ v)
  /-- the summed tail of the cube moments against `‖cⱼ‖^{2p}` is small, uniformly in large `n`. -/
  tail : ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
    ∑' j, (if T ≤ ‖ctr n j‖ then cubeMom p (Np n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ p else 0) ≤ ε

/-- **The chaos part is small against `c‖u‖²` on the far region** (Step 2): under `LkTailMatCond` and
`ChaosMoment p K` (`p ≥ 1`), for every `c > 0`, `ε > 0` there is `T` with, eventually,
`P₀(∃ u ∈ Uₙ, ‖u‖ > T, ∃ η ∈ H₁, c‖u‖² ≤ |½((By)ᵀNₙ(u,η)(By) - tr Nₙ(u,η))|) ≤ ε`. -/
theorem far_chaos_le {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {φ : (κ → ℝ) → N} {p : ℝ} {ctr : ℕ → ℕ → Fin q → ℝ}
    {Np : ∀ n, ℕ → Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h : LkTailMatCond C U H₁ φ p ctr Np) {K : ℝ} (hχ : ChaosMoment p K) (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
        (C.chaosMat n u η).trace)|} ≤ ε := by
  have hp0 : 0 < p := by linarith
  set cardS : ℝ≥0∞ := ((Finset.univ : Finset (Fin q ⊕ κ)).powerset.card : ℝ≥0∞) ^ (p - 1) with hcardS
  set A : ℝ≥0∞ := cardS * ENNReal.ofReal K with hA
  set a : ℝ≥0∞ := ENNReal.ofReal (c / 4) ^ p with ha
  have hcard_top : cardS ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hA_top : A ≠ ⊤ := ENNReal.mul_ne_top hcard_top ENNReal.ofReal_ne_top
  have ha0 : a ≠ 0 := by
    simp [ha, ENNReal.rpow_eq_zero_iff, hc, hp0, not_lt.2 hp0.le]
  have ha_top : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hk_top : A / a ≠ ⊤ := ENNReal.div_ne_top hA_top ha0
  obtain ⟨T, hT⟩ := h.tail (ε / (A / a)) (ENNReal.div_pos hε.ne' hk_top)
  set T' := max T 1 with hT'
  refine ⟨T' + 1 / 2, ?_⟩
  filter_upwards [hT] with n hn
  set B := C.wh n C.η₀ with hB
  set P := multivariateGaussian 0 (C.Sig n 0 C.η₀) with hPdef
  -- the chaos fields on the cubes
  set F : ℕ → Finset (Fin q ⊕ κ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q ⊕ κ → ℝ) → ℝ := fun j S y w =>
    (1 / 2) * (quadForm (Bᵀ * Np n j S w * B) y - (Np n j S w).trace) + (fun _ _ => (0 : ℝ)) S w with hFdef
  have hF : ∀ j y, HasMixedPartials fun S => F j S y := fun j y =>
    AsymptoticStats.hasMixedPartials_whitenedQuad (h.partials n j) AsymptoticStats.hasMixedPartials_const_zero B y
  have hFm : ∀ j S, Measurable (Function.uncurry (F j S)) := fun j S =>
    (AsymptoticStats.continuous_whitenedQuad (fun a b => (h.partials n j a b).1 S) continuous_const B).measurable
  set E : ℕ → Set (EuclideanSpace ℝ (Fin (m n))) := fun j =>
    {y | T' ≤ ‖ctr n j‖ ∧ ∃ w ∈ Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-(1 / 2) : ℝ) (1 / 2),
      c / 4 * ‖ctr n j‖ ^ 2 ≤ |F j ∅ y w|} with hE
  -- the event is covered by the cube events
  have hsub : {y | ∃ u ∈ U n, T' + 1 / 2 < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n u η * B) y - (C.chaosMat n u η).trace)|} ⊆
      ⋃ j, E j := by
    rintro y ⟨u, hu, hTu, η, hη, hcu⟩
    obtain ⟨j, hj⟩ := h.cover_U n u hu
    obtain ⟨v, hv, rfl⟩ := h.cover_H hη
    have h1 : ‖u‖ - ‖ctr n j‖ ≤ 1 / 2 := (norm_sub_norm_le u (ctr n j)).trans hj
    have h2 : ‖ctr n j‖ - ‖u‖ ≤ 1 / 2 := by
      have := norm_sub_norm_le (ctr n j) u; rw [norm_sub_rev] at this; linarith
    have hT1 : 1 ≤ T' := le_max_right _ _
    refine mem_iUnion.2 ⟨j, by linarith, Sum.elim (u - ctr n j) v, ?_, ?_⟩
    · have := AsymptoticStats.sumElim_mem_cube hj hv
      rwa [max_self] at this
    · simp only [hFdef, add_zero, h.mat_zero, add_sub_cancel]
      refine le_trans ?_ hcu
      have hcn : 0 ≤ ‖ctr n j‖ := norm_nonneg _
      have : ‖ctr n j‖ ≤ 2 * ‖u‖ := by linarith
      calc c / 4 * ‖ctr n j‖ ^ 2 ≤ c / 4 * (2 * ‖u‖) ^ 2 := by gcongr
        _ = c * ‖u‖ ^ 2 := by ring
  -- each cube event
  have hEj : ∀ j, P (E j) ≤ (if T ≤ ‖ctr n j‖ then
      A / a * (cubeMom p (Np n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ p) else 0) := by
    intro j
    by_cases hj : T' ≤ ‖ctr n j‖
    · have hTj : T ≤ ‖ctr n j‖ := (le_max_left _ _).trans hj
      simp only [hTj, ↓reduceIte]
      have hc1 : 1 ≤ ‖ctr n j‖ := (le_max_right _ _).trans hj
      have ht : 0 < c / 4 * ‖ctr n j‖ ^ 2 := by positivity
      set b : ℝ≥0∞ := ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ p with hb
      have hb0 : b ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
      have hb_top : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
      have hmom : ∫⁻ y, cubeBound (fun S => F j S y) (1 / 2) ^ p ∂P ≤ A * cubeMom p (Np n j) := by
        refine (lintegral_cubeBound_rpow_le P (hFm j) hp).trans ?_
        rw [hA, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rw [cubeMom, Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        calc (∫⋯∫⁻_S, (fun v => ∫⁻ y, ‖F j S y v‖ₑ ^ p ∂P) ∂cubeMeasure (1 / 2)) 0
            ≤ (∫⋯∫⁻_S, (fun w => ENNReal.ofReal K *
                ENNReal.ofReal (Real.sqrt (2 * (Np n j S w * Np n j S w).trace)) ^ p) ∂cubeMeasure (1 / 2)) 0 := by
              refine lmarginal_mono (fun w => ?_) 0
              simp only [hFdef, add_zero]
              exact lintegral_enorm_whitenedChaos_rpow_le hχ hp0.le (C.Sig_pd n 0 C.η₀).posSemidef
                (C.wh_whiten n C.η₀) (h.symm n j S w)
          _ = _ := by
              unfold lmarginal
              exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      calc P (E j) ≤ P {y | ∃ w ∈ Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-(1 / 2) : ℝ) (1 / 2),
            c / 4 * ‖ctr n j‖ ^ 2 ≤ |F j ∅ y w|} := measure_mono fun y hy => hy.2
        _ ≤ (∫⁻ y, cubeBound (fun S => F j S y) (1 / 2) ^ p ∂P) /
              ENNReal.ofReal (c / 4 * ‖ctr n j‖ ^ 2) ^ p :=
            measure_exists_cube_le P (hF j) (hFm j) hp0 ht
        _ ≤ A * cubeMom p (Np n j) / (a * b) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            exact ENNReal.div_le_div_right hmom _
        _ = A / a * (cubeMom p (Np n j) / b) := ENNReal.mul_div_mul_comm (Or.inl ha0) (Or.inl ha_top)
    · have : E j = ∅ := by
        ext y; simp only [hE, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h'; exact absurd h' hj
      rw [this, measure_empty]; exact zero_le
  calc P {y | ∃ u ∈ U n, T' + 1 / 2 < ‖u‖ ∧ ∃ η ∈ H₁,
        c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n u η * B) y - (C.chaosMat n u η).trace)|}
      ≤ ∑' j, P (E j) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' j, A / a * (if T ≤ ‖ctr n j‖ then
          cubeMom p (Np n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ p else 0) := by
        refine CompleteLattice.summable.tsum_le_tsum (fun j => (hEj j).trans ?_) CompleteLattice.summable
        split_ifs <;> simp
    _ = A / a * ∑' j, (if T ≤ ‖ctr n j‖ then
          cubeMom p (Np n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ p else 0) := ENNReal.tsum_mul_left
    _ ≤ A / a * (ε / (A / a)) := by gcongr
    _ ≤ ε := ENNReal.mul_div_le

end Tail


end RateCore

end MLEJets.Bridge
