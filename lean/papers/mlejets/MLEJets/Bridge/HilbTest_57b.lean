import Mathlib

/-!
# Compressions to a finite-dimensional subspace and the Hilbert–Schmidt test

`H` a complex Hilbert space, `V ⊂ H` finite-dimensional, `S : V → H` linear (a multiplication operator with `SV ⊂ H`; it need
not be bounded or everywhere defined on `H`).
* `cmp_57b S : V → V`, `ΠSΠ` on `V`; `trC_57b S = tr(ΠSΠ)`, `trSq_57b S = tr(ΠSΠS) = tr((ΠSΠ)²)`;
* `syn_57b x : c ↦ ∑c_kx_k` on `ℓ²(𝒦)`, `gramOp_57b x = X*X`, with their operator norms;
* **`lower_57b`** (`lem:lower`): `tr(ΠSΠS) ≥ g⁻¹∑_k⟨SU_k,U_k⟩²` for unit `U_k ∈ V`, `g ≥ min{‖G_U‖_op, max_k∑_l|⟨U_k,U_l⟩|²}`;
* `noise_57b`: the abstract form of `lem:kl-main`(c).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H} [FiniteDimensional ℂ V]

/-- `ΠSΠ` on `V`. -/
def cmp_57b (S : V →ₗ[ℂ] H) : V →ₗ[ℂ] V := (V.orthogonalProjectionOnto : H →ₗ[ℂ] V) ∘ₗ S

/-- `tr(ΠSΠ)`. -/
def trC_57b (S : V →ₗ[ℂ] H) : ℝ := (LinearMap.trace ℂ V (cmp_57b S)).re

/-- `tr(ΠSΠS) = tr((ΠSΠ)²)`. -/
def trSq_57b (S : V →ₗ[ℂ] H) : ℝ := (LinearMap.trace ℂ V (cmp_57b S ∘ₗ cmp_57b S)).re

/-- `S` is symmetric on `V`. -/
def Symm_57b (S : V →ₗ[ℂ] H) : Prop := ∀ x y : V, ⟪S x, (y : H)⟫_ℂ = ⟪(x : H), S y⟫_ℂ

lemma inner_cmp_57b (S : V →ₗ[ℂ] H) (x y : V) : ⟪x, cmp_57b S y⟫_ℂ = ⟪(x : H), S y⟫_ℂ := by
  show ⟪x, V.orthogonalProjectionOnto (S y)⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

lemma cmp_symm_57b {S : V →ₗ[ℂ] H} (hS : Symm_57b S) (x y : V) : ⟪cmp_57b S x, y⟫_ℂ = ⟪x, cmp_57b S y⟫_ℂ := by
  rw [← inner_conj_symm, inner_cmp_57b, inner_cmp_57b, inner_conj_symm, hS]

lemma trC_eq_57b {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℂ V) (S : V →ₗ[ℂ] H) :
    trC_57b S = ∑ i, (⟪(φ i : H), S (φ i)⟫_ℂ).re := by
  classical
  unfold trC_57b
  rw [LinearMap.trace_eq_sum_inner _ φ, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_cmp_57b]

lemma trSq_eq_57b {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℂ V) {S : V →ₗ[ℂ] H} (hS : Symm_57b S) :
    trSq_57b S = ∑ i, ‖cmp_57b S (φ i)‖ ^ 2 := by
  classical
  unfold trSq_57b
  rw [LinearMap.trace_eq_sum_inner _ φ, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, ← cmp_symm_57b hS, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma trSq_nonneg_57b {S : V →ₗ[ℂ] H} (hS : Symm_57b S) : 0 ≤ trSq_57b S := by
  rw [trSq_eq_57b (stdOrthonormalBasis ℂ V) hS]; positivity

/-- `tr((ΠSΠ)²) = ∑_{ij}|⟨φ_i,Sφ_j⟩|²`. -/
lemma trSq_entries_57b {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℂ V) {S : V →ₗ[ℂ] H} (hS : Symm_57b S) :
    trSq_57b S = ∑ j, ∑ i, ‖⟪(φ i : H), S (φ j)⟫_ℂ‖ ^ 2 := by
  rw [trSq_eq_57b φ hS]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← φ.sum_sq_norm_inner_right]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_cmp_57b]

/-- `tr((ΠSΠ)²) ≥ ∑_i⟨Sφ_i,φ_i⟩²`. -/
lemma trSq_ge_diag_57b {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℂ V) {S : V →ₗ[ℂ] H} (hS : Symm_57b S) :
    ∑ i, (⟪(φ i : H), S (φ i)⟫_ℂ).re ^ 2 ≤ trSq_57b S := by
  rw [trSq_entries_57b φ hS]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ‖⟪(φ j : H), S (φ i)⟫_ℂ‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- `tr((ΠSΠ)²) ≤ ∑_i‖Sφ_i‖² = ‖SΠ‖²_HS`. -/
lemma trSq_le_hs_57b {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℂ V) {S : V →ₗ[ℂ] H} (hS : Symm_57b S) :
    trSq_57b S ≤ ∑ i, ‖S (φ i)‖ ^ 2 := by
  rw [trSq_eq_57b φ hS]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact V.norm_orthogonalProjectionOnto_apply_le _

lemma cmp_add_57b (S T : V →ₗ[ℂ] H) : cmp_57b (S + T) = cmp_57b S + cmp_57b T := by
  unfold cmp_57b; rw [LinearMap.comp_add]

lemma Symm_57b.add {S T : V →ₗ[ℂ] H} (hS : Symm_57b S) (hT : Symm_57b T) : Symm_57b (S + T) := fun x y => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hS, hT]

/-- `tr((Π(S+T)Π)²) ≥ ½tr((ΠSΠ)²) - tr((ΠTΠ)²)`. -/
lemma trSq_add_ge_57b {S T : V →ₗ[ℂ] H} (hS : Symm_57b S) (hT : Symm_57b T) :
    1 / 2 * trSq_57b S - trSq_57b T ≤ trSq_57b (S + T) := by
  set φ := stdOrthonormalBasis ℂ V
  rw [trSq_eq_57b φ hS, trSq_eq_57b φ hT, trSq_eq_57b φ (hS.add hT), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cmp_add_57b, LinearMap.add_apply]
  set a := cmp_57b S (φ i)
  set b := cmp_57b T (φ i)
  have h : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by simpa using norm_sub_le (a + b) b
  nlinarith [sq_nonneg (‖a + b‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b),
    pow_le_pow_left₀ (norm_nonneg a) h 2]

/-- `tr((Π(c+S)Π)²) = nc² + 2c tr(ΠSΠ) + tr((ΠSΠ)²)`, `n = dim V`. -/
lemma trSq_const_add_57b (c : ℝ) (S : V →ₗ[ℂ] H) :
    trSq_57b ((c : ℂ) • V.subtype + S) = Module.finrank ℂ V * c ^ 2 + 2 * c * trC_57b S + trSq_57b S := by
  have h1 : cmp_57b ((c : ℂ) • V.subtype + S) = (c : ℂ) • LinearMap.id + cmp_57b S := by
    rw [cmp_add_57b]; congr 1
    ext x
    show (V.orthogonalProjectionOnto ((c : ℂ) • (x : H)) : H) = _
    rw [map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]; rfl
  unfold trSq_57b trC_57b
  rw [h1]
  have h2 : ((c : ℂ) • LinearMap.id + cmp_57b S) ∘ₗ ((c : ℂ) • LinearMap.id + cmp_57b S) =
      ((c : ℂ) ^ 2) • (LinearMap.id : V →ₗ[ℂ] V) + (2 * (c : ℂ)) • cmp_57b S + cmp_57b S ∘ₗ cmp_57b S := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]
    congr 1; module
  rw [h2, map_add, map_add, map_smul, map_smul, LinearMap.trace_id]
  simp only [smul_eq_mul, Complex.add_re]
  rw [show ((c : ℂ) ^ 2 * (Module.finrank ℂ V : ℂ)) = ((Module.finrank ℂ V * c ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (2 * (c : ℂ)) = ((2 * c : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re, Complex.re_ofReal_mul]

/-! ### Synthesis and Gram operators -/

section Syn

variable {K : Type*} [Fintype K]

/-- `X : c ↦ ∑_kc_kx_k` on `ℓ²(𝒦)`. -/
def syn_57b (x : K → H) : EuclideanSpace ℂ K →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => ∑ k, c k • x k
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [mul_smul, Finset.smul_sum] }

lemma syn_apply_57b (x : K → H) (c : EuclideanSpace ℂ K) : syn_57b x c = ∑ k, c k • x k := rfl

lemma syn_bound_57b (x : K → H) (c : K → ℂ) : ‖∑ k, c k • x k‖ ^ 2 ≤ ‖syn_57b x‖ ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
  have h := (syn_57b x).le_opNorm (WithLp.toLp 2 c)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, syn_apply_57b] at h2

/-- The Gram operator `G_X = X*X` on `ℓ²(𝒦)`. -/
def gramOp_57b [CompleteSpace H] (x : K → H) : EuclideanSpace ℂ K →L[ℂ] EuclideanSpace ℂ K :=
  (ContinuousLinearMap.adjoint (syn_57b x)) ∘L syn_57b x

lemma norm_gramOp_57b [CompleteSpace H] (x : K → H) : ‖gramOp_57b x‖ = ‖syn_57b x‖ ^ 2 := by
  rw [gramOp_57b, ContinuousLinearMap.norm_adjoint_comp_self, sq]

lemma sqrt_gramOp_57b [CompleteSpace H] (x : K → H) : √‖gramOp_57b x‖ = ‖syn_57b x‖ := by
  rw [norm_gramOp_57b, Real.sqrt_sq (norm_nonneg _)]

/-- The entries of `G_X`: `(G_X)_{kl} = ⟨x_k,x_l⟩` (in Mathlib's convention, conjugate linear in the first slot). -/
lemma gramOp_entry_57b [CompleteSpace H] [DecidableEq K] (x : K → H) (k l : K) :
    gramOp_57b x (EuclideanSpace.single l 1) k = ⟪x k, x l⟫_ℂ := by
  have h1 : ∀ k, syn_57b x (EuclideanSpace.single k 1) = x k := fun k => by
    rw [syn_apply_57b, Finset.sum_eq_single k] <;> simp +contextual
  have h : ⟪EuclideanSpace.single k (1 : ℂ), gramOp_57b x (EuclideanSpace.single l 1)⟫_ℂ = ⟪x k, x l⟫_ℂ := by
    rw [gramOp_57b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, h1, h1]
  rw [← h, EuclideanSpace.inner_single_left]; simp

/-- **`lem:lower` (Hilbert–Schmidt test).** -/
theorem lower_57b [CompleteSpace H] {S : V →ₗ[ℂ] H} (hS : Symm_57b S) (U : K → V) (hU : ∀ k, ‖U k‖ = 1) {g : ℝ}
    (hg : ‖gramOp_57b fun k => (U k : H)‖ ≤ g ∨ ∀ k, ∑ l, ‖⟪(U k : H), (U l : H)⟫_ℂ‖ ^ 2 ≤ g) :
    g⁻¹ * ∑ k, (⟪(U k : H), S (U k)⟫_ℂ).re ^ 2 ≤ trSq_57b S := by
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k0⟩⟩
  · simpa using trSq_nonneg_57b hS
  set φ := stdOrthonormalBasis ℂ V
  set T := cmp_57b S with hT
  set σ : K → ℝ := fun k => (⟪(U k : H), S (U k)⟫_ℂ).re with hσ
  have hn : ∀ i, ∀ k, ‖⟪U k, φ i⟫_ℂ‖ = ‖⟪φ i, U k⟫_ℂ‖ := fun i k => norm_inner_symm _ _
  have hPars : ∀ k, ∑ i, ‖⟪U k, φ i⟫_ℂ‖ ^ 2 = 1 := fun k => by
    simp only [hn]; rw [φ.sum_sq_norm_inner_right, hU, one_pow]
  set B : Fin (Module.finrank ℂ V) → V := fun i => ∑ k, ((σ k : ℂ) * ⟪U k, φ i⟫_ℂ) • U k with hB
  -- `‖B‖²_HS ≤ g∑σ²`
  have hBg : ∑ i, ‖B i‖ ^ 2 ≤ g * ∑ k, σ k ^ 2 := by
    rcases hg with hg | hg
    · rw [norm_gramOp_57b] at hg
      have h1 : ∀ i, ‖B i‖ ^ 2 ≤ g * ∑ k, σ k ^ 2 * ‖⟪U k, φ i⟫_ℂ‖ ^ 2 := fun i => by
        have h2 := syn_bound_57b (fun k => (U k : H)) fun k => (σ k : ℂ) * ⟪U k, φ i⟫_ℂ
        have e : ((B i : V) : H) = ∑ k, ((σ k : ℂ) * ⟪U k, φ i⟫_ℂ) • (U k : H) := by simp [hB]
        rw [← e] at h2
        have e2 : ∀ k, ‖(σ k : ℂ) * ⟪U k, φ i⟫_ℂ‖ ^ 2 = σ k ^ 2 * ‖⟪U k, φ i⟫_ℂ‖ ^ 2 := fun k => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [e2] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hg (Finset.sum_nonneg fun k _ => by positivity))
      calc _ ≤ ∑ i, g * ∑ k, σ k ^ 2 * ‖⟪U k, φ i⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
        _ = g * ∑ k, σ k ^ 2 * ∑ i, ‖⟪U k, φ i⟫_ℂ‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.mul_sum]
        _ = _ := by simp only [hPars, mul_one]
    · -- `‖B‖²_HS = ∑σ_kσ_l|⟨U_k,U_l⟩|²`
      have h1 : ((∑ i, ‖B i‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, ((σ k * σ l * ‖⟪U k, U l⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        have h2 : ∀ i, ((‖B i‖ ^ 2 : ℝ) : ℂ) =
            ∑ k, ∑ l, ((σ k : ℂ) * (σ l : ℂ)) * (⟪U k, U l⟫_ℂ * (⟪U l, φ i⟫_ℂ * ⟪φ i, U k⟫_ℂ)) := fun i => by
          have h3 : ((‖B i‖ ^ 2 : ℝ) : ℂ) = ⟪B i, B i⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
          rw [h3, hB]
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        push_cast at h2 ⊢
        simp only [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, φ.sum_inner_mul_inner]
        have : ⟪U k, U l⟫_ℂ * ⟪U l, U k⟫_ℂ = ((‖⟪U k, U l⟫_ℂ‖ : ℝ) : ℂ) ^ 2 := by
          rw [← inner_conj_symm (U l) (U k), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [this]
      have h1' : ∑ i, ‖B i‖ ^ 2 = ∑ k, ∑ l, σ k * σ l * ‖⟪U k, U l⟫_ℂ‖ ^ 2 := by exact_mod_cast h1
      rw [h1']
      have hsy : ∀ k l, ‖⟪U k, U l⟫_ℂ‖ = ‖⟪U l, U k⟫_ℂ‖ := fun k l => norm_inner_symm _ _
      have h4 : ∑ k, ∑ l, σ k * σ l * ‖⟪U k, U l⟫_ℂ‖ ^ 2 ≤
          ∑ k, ∑ l, (σ k ^ 2 * ‖⟪U k, U l⟫_ℂ‖ ^ 2 / 2 + σ l ^ 2 * ‖⟪U l, U k⟫_ℂ‖ ^ 2 / 2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
          rw [← hsy k l]; nlinarith [mul_nonneg (sq_nonneg (σ k - σ l)) (sq_nonneg ‖⟪U k, U l⟫_ℂ‖)]
      have h5 : ∑ k, ∑ l, (σ k ^ 2 * ‖⟪U k, U l⟫_ℂ‖ ^ 2 / 2 + σ l ^ 2 * ‖⟪U l, U k⟫_ℂ‖ ^ 2 / 2) =
          ∑ k, σ k ^ 2 * ∑ l, ‖⟪U k, U l⟫_ℂ‖ ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun k l => σ l ^ 2 * ‖⟪U l, U k⟫_ℂ‖ ^ 2 / 2), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [h5] at h4
      refine h4.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hg k) (sq_nonneg _)
  -- `∑σ² = re∑⟨Bφ_i,Tφ_i⟩`
  have hmain : ∑ k, σ k ^ 2 = ∑ i, (⟪B i, T (φ i)⟫_ℂ).re := by
    have h1 : ∑ i, ⟪B i, T (φ i)⟫_ℂ = ∑ k, (σ k : ℂ) * ⟪U k, T (U k)⟫_ℂ := by
      simp only [hB, sum_inner, inner_smul_left, map_mul, Complex.conj_ofReal, inner_conj_symm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      conv_rhs => rw [← φ.sum_repr' (U k), map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [φ.sum_repr' (U k), map_smul, inner_smul_right]
    rw [← Complex.re_sum, h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul, inner_cmp_57b, sq]
  have hg1 : 0 < g := by
    have h1 : 1 ≤ g := by
      rcases hg with hg | hg
      · rw [norm_gramOp_57b] at hg
        classical
        have h2 := syn_bound_57b (fun k => (U k : H)) (Pi.single k0 1)
        rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hb]) (by simp),
          Finset.sum_eq_single k0 (fun b _ hb => by simp [hb]) (by simp)] at h2
        have : ‖((U k0 : V) : H)‖ = 1 := hU k0
        simp [this] at h2
        nlinarith
      · refine le_trans ?_ (hg k0)
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun l => ‖⟪(U k0 : H), (U l : H)⟫_ℂ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k0))
        have : ‖((U k0 : V) : H)‖ = 1 := hU k0
        simp only [inner_self_eq_norm_sq_to_K, this]; norm_num
    linarith
  have hCS : ∀ i, (⟪B i, T (φ i)⟫_ℂ).re ≤ 1 / 2 * (g⁻¹ * ‖B i‖ ^ 2 + g * ‖T (φ i)‖ ^ 2) := fun i => by
    have h1 : (⟪B i, T (φ i)⟫_ℂ).re ≤ ‖B i‖ * ‖T (φ i)‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : 0 ≤ g⁻¹ * (‖B i‖ - g * ‖T (φ i)‖) ^ 2 := by positivity
    have h3 : g⁻¹ * (‖B i‖ - g * ‖T (φ i)‖) ^ 2 = g⁻¹ * ‖B i‖ ^ 2 + g * ‖T (φ i)‖ ^ 2 - 2 * (‖B i‖ * ‖T (φ i)‖) := by
      field_simp; ring
    linarith
  have hsum : ∑ k, σ k ^ 2 ≤ 1 / 2 * (g⁻¹ * (g * ∑ k, σ k ^ 2) + g * trSq_57b S) := by
    calc ∑ k, σ k ^ 2 ≤ ∑ i, 1 / 2 * (g⁻¹ * ‖B i‖ ^ 2 + g * ‖T (φ i)‖ ^ 2) := by
          rw [hmain]; exact Finset.sum_le_sum fun i _ => hCS i
      _ = 1 / 2 * (g⁻¹ * ∑ i, ‖B i‖ ^ 2 + g * trSq_57b S) := by
          rw [trSq_eq_57b φ hS, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hBg (inv_pos.2 hg1).le
          linarith
  rw [← mul_assoc, inv_mul_cancel₀ hg1.ne', one_mul] at hsum
  rw [inv_mul_le_iff₀ hg1]
  linarith

end Syn

/-- **The noise directions, abstract form** (`lem:kl-main`(c)): `A` symmetric with `0 ≤ ⟨Aw,w⟩ ≤ 1` for unit `w ∈ V`; if for every
unit `w` with `⟨Aw,w⟩ ≤ δ` one has `⟨Sw,w⟩² ≥ m - δq(w)`, `q ≥ 0`, then `tr((ΠSΠ)²) ≥ m(n - tr(A)/δ) - δ∑_iq(w_i)` for an
orthonormal basis `(w_i)`. -/
theorem noise_57b {S A : V →ₗ[ℂ] H} (hS : Symm_57b S) (hA : Symm_57b A)
    (hA0 : ∀ w : V, 0 ≤ (⟪(w : H), A w⟫_ℂ).re) {δ m : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m) (q : V → ℝ) (hq : ∀ w, 0 ≤ q w)
    (h : ∀ w : V, ‖w‖ = 1 → (⟪(w : H), A w⟫_ℂ).re ≤ δ → m - δ * q w ≤ (⟪(w : H), S w⟫_ℂ).re ^ 2) :
    ∃ φ : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      m * (Module.finrank ℂ V - trC_57b A / δ) - δ * ∑ i, q (φ i) ≤ trSq_57b S := by
  have hsym : (cmp_57b A).IsSymmetric := fun x y => cmp_symm_57b hA x y
  set φ := hsym.eigenvectorBasis rfl
  refine ⟨φ, ?_⟩
  refine le_trans ?_ (trSq_ge_diag_57b φ hS)
  set a : Fin (Module.finrank ℂ V) → ℝ := fun i => (⟪(φ i : H), A (φ i)⟫_ℂ).re
  have hn : ∀ i, ‖φ i‖ = 1 := fun i => φ.orthonormal.1 i
  have hi : ∀ i, m * (1 - a i / δ) - δ * q (φ i) ≤ (⟪(φ i : H), S (φ i)⟫_ℂ).re ^ 2 := fun i => by
    have h0 : 0 ≤ a i / δ := div_nonneg (hA0 _) hδ.le
    have hq' := mul_nonneg hδ.le (hq (φ i))
    rcases le_or_gt (a i) δ with h1 | h1
    · have := h (φ i) (hn i) h1
      nlinarith
    · have : 1 < a i / δ := (one_lt_div hδ).2 h1
      nlinarith [sq_nonneg (⟪(φ i : H), S (φ i)⟫_ℂ).re]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hi i)
  rw [trC_eq_57b φ A, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div]
  simp [a]

end MLEJets.TV57b
