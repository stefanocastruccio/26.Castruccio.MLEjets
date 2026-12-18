import MLEJets.Bridge.L2ScoreSeq

/-!
# The score-remainder bounds of (b) for the `L²(C_h)` representation at `η*`

Mirror of `MLEJets.Bridge.scoreFieldsC1_of_rep` and `MLEJets.DeriveScoreHS.scoreHSBounds_of_rep` for the paper's
representation `V ⊂ L²(νₙ)` (`L2Rep`), whitening the covariances at its base point `R.η₀ = η*` only
(`L2Rep.WhitensAt`): `Σₙ(u,η*) = V(I + ΠR_uΠ)Vᵀ`.

* `cj_apply`, `dirMat_cj_sum`, `hasFDerivAt_cj_entry`, `hasDerivAt_cj_dir`: congruence calculus for matrices
  `Q(K + E(v))Qᵀ` whose entries `E(v)ᵢₗ` are differentiable (general);
* `L2Rep.WhitensAt`, `L2Rep.sig_eq_of_whitensAt`;
* `L2Rep.DσL`, `L2Rep.SL`, `L2Rep.AL`: the derivative fields (`∂ₐΣ = VBₐVᵀ`; entries of `∂S`, `∂Aₐ` are
  `∑ᵢₗ QcᵢQdₗ∫φᵢφₗ∂_u(·) dν`);
* `L2Rep.abs_r_le`, `norm_D2r_le`: symbol bounds from (E);
* `L2Rep.hasFDerivAt_E_entry`, `hasFDerivAt_Bu_entry`, `dirMat_l2MatDer_Dr`, `dirMat_l2MatDer_D2r`: the entries of
  `ΠR_uΠ`, `Π∂ₐR_uΠ` are differentiable under the integral, with the compressions of the derivatives;
* `L2Rep.scoreMatRep`: **`ScoreMatRep`** (`MLEJets.DeriveScoreHSGen`) from `WhitensAt`, `LocalM`, `Reg`, `C.IsDeriv`;
* `L2Rep.scoreFieldsC1`: **`ScoreFieldsC1`** under the continuity of `u ↦ ∂ₖ∂ₐr_u` on balls (the `C²` of (E));
* `L2Rep.scoreUnifHS`: **`ScoreUnifHS`** at `η*` (the uniform Hilbert–Schmidt form of the score condition of (b)),
  adding (c) at `η*` (`NuisCondEigen`) and (c1).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.DeriveScoreHS
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### Congruence calculus -/

section Gen

variable {k : ℕ}

/-- Entries of `QMQᵀ`. -/
lemma cj_apply (Q M : Matrix (Fin k) (Fin k) ℝ) (c d : Fin k) :
    (Q * M * Qᵀ) c d = ∑ i, ∑ l, (Q c i * Q d l) * M i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- `dirMat (∑ᵢₗ QcᵢQdₗ Gᵢₗ) w = Q (dirMat G w) Qᵀ`. -/
lemma dirMat_cj_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : Matrix (Fin k) (Fin k) ℝ)
    (G : Fin k → Fin k → E →L[ℝ] ℝ) (w : E) :
    dirMat (fun c d => ∑ i, ∑ l, (Q c i * Q d l) • G i l) w = Q * dirMat G w * Qᵀ := by
  ext c d
  rw [cj_apply]
  simp [dirMat]

/-- Entries of `Q(K + E(v))Qᵀ` are differentiable when those of `E` are. -/
lemma hasFDerivAt_cj_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q K : Matrix (Fin k) (Fin k) ℝ)
    {Em : E → Matrix (Fin k) (Fin k) ℝ} {G : Fin k → Fin k → E →L[ℝ] ℝ} {u : E}
    (h : ∀ i l, HasFDerivAt (fun v => Em v i l) (G i l) u) (c d : Fin k) :
    HasFDerivAt (fun v => (Q * (K + Em v) * Qᵀ) c d) (∑ i, ∑ l, (Q c i * Q d l) • G i l) u := by
  have e : (fun v => (Q * (K + Em v) * Qᵀ) c d) = fun v => ∑ i, ∑ l, (Q c i * Q d l) * (K i l + Em v i l) :=
    funext fun v => by rw [cj_apply]; rfl
  rw [e]
  exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun l _ =>
    ((h i l).const_add (K i l)).const_mul (Q c i * Q d l)

/-- `∑ᵢₗ Mᵢₗ • eᵢₗ = M`. -/
lemma sum_smul_single (M : Matrix (Fin k) (Fin k) ℝ) : ∑ i, ∑ l, M i l • Matrix.single i l (1 : ℝ) = M := by
  conv_rhs => rw [matrix_eq_sum_single M]
  simp [Matrix.smul_single]

/-- **Directional derivative of a represented covariance**: `Σ(v) = V(I + E(v))Vᵀ` with differentiable entries
`E(v)ᵢₗ` at `u` (derivatives `Gᵢₗ`) gives `t ↦ Σ(u + teₐ)` derivative `V(dirMat G eₐ)Vᵀ` at `0` (spectral norm). -/
lemma hasDerivAt_cj_dir {q : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (Sig Em : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (G : Fin k → Fin k → (Fin q → ℝ) →L[ℝ] ℝ) (u : Fin q → ℝ) (a : Fin q)
    (hrep : ∀ v, Sig v = V * (1 + Em v) * Vᵀ) (hE : ∀ i l, HasFDerivAt (fun v => Em v i l) (G i l) u) :
    HasDerivAt (fun t : ℝ => Sig (u + t • Pi.single a 1)) (V * dirMat G (Pi.single a 1) * Vᵀ) 0 := by
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    (LinearMap.mulRight ℝ Vᵀ).comp (LinearMap.mulLeft ℝ V)
  have hj : ∀ i l, HasDerivAt (fun t : ℝ => Em (u + t • Pi.single a 1) i l) (G i l (Pi.single a 1)) 0 :=
    fun i l => by
      have := (hE i l).comp_hasDerivAt_of_eq (x := (0 : ℝ))
        (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))).const_add u) (by simp)
      rw [one_smul] at this
      exact this
  have hs : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) +
      ∑ i, ∑ l, Em (u + t • Pi.single a 1) i l • Matrix.single i l (1 : ℝ))
      (∑ i, ∑ l, G i l (Pi.single a 1) • Matrix.single i l (1 : ℝ)) 0 :=
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => (hj i l).smul_const _).const_add _
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  have e1 : ((LinearMap.toContinuousLinearMap L) ∘ fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) +
      ∑ i, ∑ l, Em (u + t • Pi.single a 1) i l • Matrix.single i l (1 : ℝ)) =
      fun t => Sig (u + t • Pi.single a 1) := by
    funext t
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hrep, sum_smul_single]
  rw [e1] at h
  convert h using 1
  have e2 : dirMat G (Pi.single a 1) = ∑ i, ∑ l, G i l (Pi.single a 1) • Matrix.single i l (1 : ℝ) := by
    conv_lhs => rw [← sum_smul_single (dirMat G (Pi.single a 1))]
    rfl
  simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, e2]

end Gen

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable (R : L2Rep q N m X)

/-- `Σ` is whitened by `W` with the `L²` representation `R` **at the base point `R.η₀` only** (what (B) at `η*` gives;
the part of `WhitensCov` used by the score analysis of (b)). -/
def WhitensAt (Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop :=
  ∀ n, IsUnit (W n).det ∧ W n * (W n)ᵀ = Sig n 0 R.η₀ ∧ ∀ u, (W n)⁻¹ * Sig n u R.η₀ * ((W n)⁻¹)ᵀ = 1 + R.E n u

variable {R}

lemma whitensAt_of_whitensCov {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h : R.WhitensCov Sig W) : R.WhitensAt Sig W :=
  fun n => ⟨(h n).1, (h n).2.1, fun u => (h n).2.2 u R.η₀⟩

lemma sig_eq_of_whitensAt {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensAt Sig V) (n : ℕ) (u : Fin q → ℝ) :
    Sig n u R.η₀ = V n * (1 + R.E n u) * (V n)ᵀ := by
  rw [← (hW n).2.2 u]
  simpa using (conj_cancel (B := 1) (hW n).1 (Sig n u R.η₀)).symm

variable (R)

/-- `Dσₐ(u) = VBₐ(u)Vᵀ`. -/
noncomputable def DσL (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (a : Fin q) (u : Fin q → ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  V n * R.Bu n a u * (V n)ᵀ

/-- The derivative field of `S(u)`: `∑ᵢₗ QcᵢQdₗ ∫φᵢφₗ∂_ur_u dν`. -/
noncomputable def SL (C : CovData m q N) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ) :
    Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ :=
  fun c d => ∑ i, ∑ l, (qMat C V n c i * qMat C V n d l) • l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l

/-- The derivative field of `Aₐ(u)`: `∑ᵢₗ QcᵢQdₗ ∫φᵢφₗ∂_u∂ₐr_u dν`. -/
noncomputable def AL (C : CovData m q N) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (a : Fin q)
    (u : Fin q → ℝ) : Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ :=
  fun c d => ∑ i, ∑ l, (qMat C V n c i * qMat C V n d l) • l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀) i l

/-! ### Symbol bounds -/

/-- **`|r_u| ≤ ‖u‖∑_bM_b`** from (E) on the segment `[0,u]` (`r_0 = 0`). -/
theorem abs_r_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) (x : X) :
    |R.r n u R.η₀ x| ≤ ‖u‖ * ∑ b, R.M n b x := by
  set ψ : ℝ → ℝ := fun t => R.r n (t • u) R.η₀ x
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u) u t := fun t => by
    simpa using (hasDerivAt_id t).smul_const u
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (R.Dr n (t • u) R.η₀ x u) (Icc 0 1) t := fun t ht => by
    have h := (hE t ht x).1.comp_hasDerivAt t (hl t)
    exact (h : HasDerivAt ψ _ t).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖R.Dr n (t • u) R.η₀ x u‖ ≤ ‖u‖ * ∑ b, R.M n b x := by
    intro t ht
    have hB := (hE t (Ico_subset_Icc_self ht) x).2.2.1
    rw [Real.norm_eq_abs, clm_apply_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm u b) (hB b) (abs_nonneg _) (norm_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.2 zero_le_one)
  simpa [ψ, Real.norm_eq_abs, R.r_zero] using this

/-- `‖∂_u∂ₐr_u‖ ≤ ∑_b MₐM_b` under (E). -/
lemma norm_D2r_le {n : ℕ} {u : Fin q → ℝ} (hE : R.Ept n u R.η₀) (hM : ∀ b x, 0 ≤ R.M n b x) (a : Fin q) (x : X) :
    ‖R.D2r n a u R.η₀ x‖ ≤ ∑ b, R.M n a x * R.M n b x :=
  (norm_clm_pi_le _).trans (Finset.sum_le_sum fun b _ => by
    rw [Real.norm_eq_abs]; exact (hE x).2.2.2 a b)

/-! ### Differentiation of the compressions -/

variable {R}

/-- The common bound of the envelopes, eventually (`Reg`). -/
lemma exists_env_bound (hR : R.Reg) : ∀ᶠ n in atTop, ∃ B : Fin q → ℝ, ∀ a x, R.M n a x ≤ B a :=
  hR.2.2.mono fun n hn => ⟨fun a => (hn a).1.choose, fun a x => (hn a).1.choose_spec x⟩

/-- **Entries of `Eₙ(u) = ΠR_uΠ` are differentiable**, with derivative the compression of `∂_ur_u`. -/
theorem hasFDerivAt_E_entry {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀)
    {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a) (i l : Fin (m n)) :
    HasFDerivAt (fun v => R.E n v i l) (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l) u := by
  have hEu : R.Ept n u R.η₀ := hnb u (Metric.mem_ball_self one_pos)
  have hr0 : BddSymb (R.ν n) (R.r n u R.η₀) (‖u‖ * ∑ b, B b) :=
    ⟨hrm u, ae_of_all _ fun x => (R.abs_r_le n u hseg x).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hB b x) (norm_nonneg _))⟩
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B b) |∑ b, B b| := ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  exact hasFDerivAt_l2Mat_apply (R.ortho n) (F := fun v => R.r n v R.η₀) (F' := fun v => R.Dr n v R.η₀)
    (Metric.ball_mem_nhds u one_pos) (fun v _ => hrm v) hr0 (aesm_Dr hrm hEu) hMb
    (fun x v hv => (R.norm_Dr_le (hnb v hv) x).trans (Finset.sum_le_sum fun b _ => hB b x))
    (fun x v hv => (hnb v hv x).1) i l

/-- **Entries of `Bₐ(u) = Π∂ₐR_uΠ` are differentiable**, with derivative the compression of `∂_u∂ₐr_u`. -/
theorem hasFDerivAt_Bu_entry {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀) {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a)
    (hM : ∀ b x, 0 ≤ R.M n b x) (a : Fin q) (i l : Fin (m n)) :
    HasFDerivAt (fun v => R.Bu n a v i l) (l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀) i l) u := by
  have hEu : R.Ept n u R.η₀ := hnb u (Metric.mem_ball_self one_pos)
  have hd0 : BddSymb (R.ν n) (R.dr n a u R.η₀) (B a) :=
    ⟨aesm_dr hrm hEu a, ae_of_all _ fun x => ((hEu x).2.2.1 a).trans (hB a x)⟩
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B a * B b) |∑ b, B a * B b| :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  exact hasFDerivAt_l2Mat_apply (R.ortho n) (F := fun v => R.dr n a v R.η₀) (F' := fun v => R.D2r n a v R.η₀)
    (Metric.ball_mem_nhds u one_pos) (fun v hv => aesm_dr hrm (hnb v hv) a) hd0
    (aesm_D2r hrm (Metric.ball_mem_nhds u one_pos) hnb a) hMb
    (fun x v hv => (R.norm_D2r_le (hnb v hv) hM a x).trans (Finset.sum_le_sum fun b _ =>
      mul_le_mul (hB a x) (hB b x) (hM b x) ((hM a x).trans (hB a x))))
    (fun x v hv => (hnb v hv x).2.1 a) i l

/-- `dirMat (∫φᵢφₗ∂_ur_u) eₖ = Bₖ(u)`. -/
lemma dirMat_l2MatDer_Dr {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hEu : R.Ept n u R.η₀) {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a) (k : Fin q) :
    dirMat (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀)) (Pi.single k 1) = R.Bu n k u := by
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B b) |∑ b, B b| := ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  ext i l
  exact l2MatDer_apply (R.ortho n) (aesm_Dr hrm hEu) hMb
    (ae_of_all _ fun x => (R.norm_Dr_le hEu x).trans (Finset.sum_le_sum fun b _ => hB b x)) i l _

/-- `dirMat (∫φᵢφₗ∂_u∂ₐr_u) eₖ = Ḃₐₖ(u)`. -/
lemma dirMat_l2MatDer_D2r {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀) {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a)
    (hM : ∀ b x, 0 ≤ R.M n b x) (a k : Fin q) :
    dirMat (l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀)) (Pi.single k 1) = R.Bd n a k u := by
  have hEu : R.Ept n u R.η₀ := hnb u (Metric.mem_ball_self one_pos)
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B a * B b) |∑ b, B a * B b| :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  ext i l
  exact l2MatDer_apply (R.ortho n) (aesm_D2r hrm (Metric.ball_mem_nhds u one_pos) hnb a) hMb
    (ae_of_all _ fun x => (R.norm_D2r_le hEu hM a x).trans (Finset.sum_le_sum fun b _ =>
      mul_le_mul (hB a x) (hB b x) (hM b x) ((hM a x).trans (hB a x)))) i l _

/-- The local data at a point of the cube `[-T,T]^q`, eventually: (E) on the segment and on a ball, bounds. -/
lemma local_data (hL : R.LocalM) (hR : R.Reg) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ qcube q T, (∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) ∧
      (∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀) ∧ ∃ B : Fin q → ℝ, ∀ a x, R.M n a x ≤ B a := by
  filter_upwards [hL.2.2 (|T| + 1), exists_env_bound hR] with n hEn hB u hu
  obtain ⟨h1, h2⟩ := R.ept_seg hEn (mem_closedBall_zero_iff.1 (qcube_subset_ball T hu))
  exact ⟨h1, h2, hB⟩

/-! ### The matrix interface and the `C¹` fields -/

variable {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `S(v) = Q(I + E_v)Qᵀ`. -/
lemma St_eq_l2 (hW : R.WhitensAt C.Sig V) (n : ℕ) (v : Fin q → ℝ) :
    C.St n v R.η₀ = qMat C V n * (1 + R.E n v) * (qMat C V n)ᵀ := by
  rw [CovData.St, sig_eq_of_whitensAt hW n v, qMat]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- `Aₐ(v) = Q(0 + Bₐ(v))Qᵀ`. -/
lemma A_eq_l2 (n : ℕ) (a : Fin q) (v : Fin q → ℝ) :
    C.wh n C.η₀ * R.DσL V n a v * (C.wh n C.η₀)ᵀ = qMat C V n * (0 + R.Bu n a v) * (qMat C V n)ᵀ := by
  simp only [DσL, qMat, zero_add, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **`ScoreMatRep` for the `L²` representation at `η* = R.η₀`.** -/
theorem scoreMatRep (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.Reg) :
    ScoreMatRep C R.η₀ V R.E R.D R.Bu R.Bd (R.DσL V) (R.SL C V) (R.AL C V) := by
  refine ⟨fun n => (hW n).1, fun n u => sig_eq_of_whitensAt hW n u, R.E_zero, fun n a u => rfl,
    fun T => ?_, fun T => ?_, ?_, fun u T hu => R.scoreSeqHyp hL hR u hu⟩
  · filter_upwards [local_data hL hR T] with n hn u hu k
    obtain ⟨-, hnb, B, hB⟩ := hn u hu
    exact (dirMat_cj_sum (qMat C V n) (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀)) (Pi.single k 1)).trans
      (by rw [dirMat_l2MatDer_Dr (hR.1 n) (hnb u (Metric.mem_ball_self one_pos)) hB])
  · filter_upwards [local_data hL hR T] with n hn u hu a k
    obtain ⟨-, hnb, B, hB⟩ := hn u hu
    exact (dirMat_cj_sum (qMat C V n) (l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀)) (Pi.single k 1)).trans
      (by rw [dirMat_l2MatDer_D2r (hR.1 n) hnb hB (hL.2.1.1 n) a k])
  · filter_upwards [local_data hL hR 0] with n hn b
    have h0 : (0 : Fin q → ℝ) ∈ qcube q 0 := fun i _ => ⟨le_rfl, le_rfl⟩
    obtain ⟨hseg, hnb, B, hB⟩ := hn 0 h0
    have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) _ 0 b
      (fun v => sig_eq_of_whitensAt hW n v) (fun i l => hasFDerivAt_E_entry (hR.1 n) hseg hnb hB i l)
    simp only [zero_add] at h1
    rw [(hd n R.η₀ b).unique h1, dirMat_l2MatDer_Dr (hR.1 n) (hnb 0 (Metric.mem_ball_self one_pos)) hB, Bu_zero]

/-- **`ScoreFieldsC1` for the `L²` representation at `η* = R.η₀`**, under the continuity of `u ↦ ∂ₖ∂ₐr_u` on
balls (the `C²` of (E)). -/
theorem scoreFieldsC1 (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.Reg)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T)) :
    ScoreFieldsC1 C R.η₀ (R.DσL V) (R.SL C V) (R.AL C V) := by
  intro T
  filter_upwards [local_data hL hR T, hC2 |T|, local_data hL hR 0] with n hn hc hn0
  have hM := hL.2.1.1 n
  -- a uniform bound on the cube
  have h00 : (0 : Fin q → ℝ) ∈ qcube q 0 := fun i _ => ⟨le_rfl, le_rfl⟩
  obtain ⟨-, -, B, hB⟩ := hn0 0 h00
  have hEc : ∀ u ∈ qcube q T, R.Ept n u R.η₀ := fun u hu => (hn u hu).2.1 u (Metric.mem_ball_self one_pos)
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B b) |∑ b, B b| :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  have hMb2 : ∀ a, BddSymb (R.ν n) (fun _ : X => ∑ b, B a * B b) |∑ b, B a * B b| := fun a =>
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  have hdirE : ∀ u ∈ qcube q T, ∀ i l, HasFDerivAt (fun v => R.E n v i l)
      (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l) u := fun u hu i l =>
    hasFDerivAt_E_entry (hR.1 n) (hn u hu).1 (hn u hu).2.1 hB i l
  refine ⟨fun u hu a => ?_, fun u hu c d => ?_, fun a u hu c d => ?_, fun c d => ?_, fun a c d => ?_,
    fun u _ c d => ?_, fun a u _ c d => ?_⟩
  · have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) _ u a
      (fun v => sig_eq_of_whitensAt hW n v) (hdirE u hu)
    rwa [dirMat_l2MatDer_Dr (hR.1 n) (hEc u hu) hB] at h1
  · have e : (fun v => C.St n v R.η₀ c d) = fun v => (qMat C V n * (1 + R.E n v) * (qMat C V n)ᵀ) c d :=
      funext fun v => by rw [St_eq_l2 hW]
    rw [e]
    exact (hasFDerivAt_cj_entry _ _ (hdirE u hu) c d).hasFDerivWithinAt
  · have e : (fun v => (C.wh n C.η₀ * R.DσL V n a v * (C.wh n C.η₀)ᵀ) c d) =
        fun v => (qMat C V n * (0 + R.Bu n a v) * (qMat C V n)ᵀ) c d := funext fun v => by rw [A_eq_l2]
    rw [e]
    exact (hasFDerivAt_cj_entry _ _ (fun i l => hasFDerivAt_Bu_entry (hR.1 n) (hn u hu).2.1 (hn u hu).2.2.choose_spec
      hM a i l) c d).hasFDerivWithinAt
  · show ContinuousOn (fun u => ∑ i, ∑ l, (qMat C V n c i * qMat C V n d l) •
      l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l) (qcube q T)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => ?_
    exact (continuousOn_l2MatDer (R.ortho n) (F' := fun p => R.Dr n p R.η₀) (s := qcube q T)
      (fun p hp => aesm_Dr (hR.1 n) (hEc p hp))
      hMb (fun x p hp => (R.norm_Dr_le (hEc p hp) x).trans (Finset.sum_le_sum fun b _ => hB b x))
      (fun x => continuousOn_clm_of_basis fun a p hp =>
        ((hEc p hp x).2.1 a).continuousAt.continuousWithinAt) i l).const_smul
      (qMat C V n c i * qMat C V n d l)
  · show ContinuousOn (fun u => ∑ i, ∑ l, (qMat C V n c i * qMat C V n d l) •
      l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀) i l) (qcube q T)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => ?_
    exact (continuousOn_l2MatDer (R.ortho n) (F' := fun p => R.D2r n a p R.η₀) (s := qcube q T)
      (fun p hp => aesm_D2r (hR.1 n) (Metric.ball_mem_nhds p one_pos) (hn p hp).2.1 a) (hMb2 a)
      (fun x p hp => (R.norm_D2r_le (hEc p hp) hM a x).trans (Finset.sum_le_sum fun b _ =>
        mul_le_mul (hB a x) (hB b x) (hM b x) ((hM a x).trans (hB a x))))
      (fun x => (hc a x).mono (qcube_subset_ball T)) i l).const_smul (qMat C V n c i * qMat C V n d l)
  · simp only [SL]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [l2MatDer_symm, mul_comm]
  · simp only [AL]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [l2MatDer_symm, mul_comm]

/-- **`ScoreUnifHS` at `η* = R.η₀` from the `L²` representation at `η*`** (the uniform Hilbert–Schmidt form of
the score condition of (b)): `WhitensAt`, `LocalM`, `Reg`, the `C²` of (E), `C.IsDeriv`, (c) at `η*`
(`NuisCondEigen`) and (c1). -/
theorem scoreUnifHS {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hX : IsCovExper Xp C)
    (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.Reg)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    (hη : NuisCondEigen C R.η₀)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0)) :
    (whitened Xp C).ScoreUnifHS (fun n a => C.Dw n C.η₀ a) R.η₀ :=
  scoreUnifHS_of_C1 hX (scoreFieldsC1 hW hL hR hC2) ((scoreMatRep hd hW hL hR).scoreHSBounds hη hc1)

end L2Rep

end MLEJets.Bridge
