import AsymptoticStats.UniformLAN

/-!
# Uniform LAN on a joint cube in `(u, v)`, uniformly in a finite-dimensionally parametrized nuisance

`AsymptoticStats.UniformLAN` bounds `sup_{‖u‖≤T, η∈H₁}|Gₙ(u,η) - Qₙ(u)|` through mixed partials in `u` only, with an
envelope uniform in `η`. Here the nuisance is handled as the paper does in Step 3 of the proof of (d)
(`thm:lk-main`, `source/tool_lik.tex`, with `lem:lk-sup` applied in dimension `q + r`): the set `H₁` of nuisances is
covered by the image `φ([-T₀,T₀]^κ)` of a cube under a parametrization `φ : (κ → ℝ) → N` (`κ = Fin r`), and the
elementary Sobolev bound `ofReal_abs_le_sum_lmarginal_cube` is applied on the **joint** cube in the coordinates
`Fin q ⊕ κ`, i.e. to the remainder `Rₙ(u,v) = Gₙ(u,φ(v)) - Qₙ(u)` as a field on `[-T,T]^{q+r}`. No regularity of `φ`
or of `N` is needed: only the composite `Rₙ(u,v)` must have mixed partials.

**Gaussian version.** Under `Pₙ = N(0,Σₙ)` with a whitening `BₙΣₙBₙᵀ = I`, if the mixed partials of the remainder are
`∂_S Rₙ(w)(y) = ½((Bₙy)ᵀMₙ,S(w)(Bₙy) - tr Mₙ,S(w)) + cₙ,S(w)` with `Mₙ,S(w)` symmetric, then
`E|∂_S Rₙ(w)| ≤ √(2 tr Mₙ,S(w)²) + |cₙ,S(w)|`; the family `(Mₙ,S, cₙ,S)` is required to be a family of mixed partials
entrywise (`HasMixedPartialsMat`), which makes `∂_S Rₙ` a family of mixed partials for every `y`. With `Bₙ = I`,
`Σₙ = I` this is the `N(0,I)` statement `∂_S Rₙ(w)(z) = ½(zᵀMz - tr M) + c`.

## Main results

* `HasMixedPartials.add`, `.const_mul`, `.sum`, `hasMixedPartials_const_zero`: closure under linear combinations.
* `HasMixedPartialsMat`: entrywise mixed partials of a matrix-valued field.
* `hasMixedPartials_whitenedQuad`: `w ↦ ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` has mixed partials if `M` (entrywise) and
  `c` do.
* `unifQuadApproxOn_of_jointCube`: mixed partials of `Rₙ(u,v)` in all `q + r` coordinates with
  `∑_S ∫_{[-T,T]^S} E|∂_S Rₙ| → 0` for every `T` ⇒ `UnifQuadApproxOn P G Z Γ H₁` for `H₁ ⊆ φ([-T₀,T₀]^κ)`.
* `unifQuadApproxOn_of_jointCube_gaussian`: the Gaussian version, with condition
  `∑_S ∫_{[-T,T]^S} (√(2 tr Mₙ,S²) + |cₙ,S|) → 0` for every `T`.
-/

open MeasureTheory Set Filter Function Matrix
open scoped ENNReal Topology

namespace AsymptoticStats

section Closure

variable {ι : Type*} [DecidableEq ι]

/-- The zero family is a family of mixed partials. -/
lemma hasMixedPartials_const_zero : HasMixedPartials (fun (_ : Finset ι) (_ : ι → ℝ) => (0 : ℝ)) :=
  ⟨fun _ => continuous_const, fun _ _ _ _ _ => hasDerivAt_const _ _⟩

/-- Sums of families of mixed partials are families of mixed partials. -/
lemma HasMixedPartials.add {F G : Finset ι → (ι → ℝ) → ℝ} (hF : HasMixedPartials F) (hG : HasMixedPartials G) :
    HasMixedPartials (fun S w => F S w + G S w) :=
  ⟨fun S => (hF.1 S).add (hG.1 S), fun S i hi v t => (hF.2 S i hi v t).add (hG.2 S i hi v t)⟩

/-- Constant multiples of families of mixed partials are families of mixed partials. -/
lemma HasMixedPartials.const_mul {F : Finset ι → (ι → ℝ) → ℝ} (hF : HasMixedPartials F) (a : ℝ) :
    HasMixedPartials (fun S w => a * F S w) :=
  ⟨fun S => continuous_const.mul (hF.1 S), fun S i hi v t => (hF.2 S i hi v t).const_mul a⟩

/-- Finite sums of families of mixed partials are families of mixed partials. -/
lemma HasMixedPartials.sum {α : Type*} {s : Finset α} {F : α → Finset ι → (ι → ℝ) → ℝ}
    (hF : ∀ k ∈ s, HasMixedPartials (F k)) : HasMixedPartials (fun S w => ∑ k ∈ s, F k S w) :=
  ⟨fun S => continuous_finsetSum _ fun k hk => (hF k hk).1 S,
    fun S i hi v t => HasDerivAt.fun_sum fun k hk => (hF k hk).2 S i hi v t⟩

variable [Fintype ι]

/-- **Entrywise mixed partials of a matrix field**: `M S = ∂_S (M ∅)` entry by entry. -/
def HasMixedPartialsMat {k : Type*} (M : Finset ι → (ι → ℝ) → Matrix k k ℝ) : Prop :=
  ∀ a b, HasMixedPartials fun S w => M S w a b

variable {m : ℕ}

/-- `½((By)ᵀM(By) - tr M)` as an explicit linear combination of the entries of `M`. -/
lemma half_quadForm_sub_trace_eq (B M : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (1 / 2) * (GaussianLean.quadForm (Bᵀ * M * B) y - M.trace) =
      ∑ a, ∑ b, (1 / 2) * ((B *ᵥ y.ofLp) a * (B *ᵥ y.ofLp) b - if a = b then 1 else 0) * M a b := by
  have hq : GaussianLean.quadForm (Bᵀ * M * B) y = (B *ᵥ y.ofLp) ⬝ᵥ (M *ᵥ (B *ᵥ y.ofLp)) := by
    rw [GaussianLean.quadForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hq]
  generalize B *ᵥ y.ofLp = x
  simp only [dotProduct, mulVec, trace, diag, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype ι] in
/-- **Whitened Gaussian chaos fields have mixed partials**: for fixed `y`, if `M` has entrywise mixed partials and `c`
has mixed partials, then `S ↦ ½((By)ᵀM_S(By) - tr M_S) + c_S` is a family of mixed partials. -/
lemma hasMixedPartials_whitenedQuad {M : Finset ι → (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {c : Finset ι → (ι → ℝ) → ℝ} (hM : HasMixedPartialsMat M) (hc : HasMixedPartials c)
    (B : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    HasMixedPartials (fun S w =>
      (1 / 2) * (GaussianLean.quadForm (Bᵀ * M S w * B) y - (M S w).trace) + c S w) := by
  simp_rw [half_quadForm_sub_trace_eq]
  exact (HasMixedPartials.sum fun a _ => HasMixedPartials.sum fun b _ => (hM a b).const_mul _).add hc

omit [DecidableEq ι] [Fintype ι] in
/-- Joint continuity of `(y, w) ↦ ½((By)ᵀM(w)(By) - tr M(w)) + c(w)`. -/
lemma continuous_whitenedQuad {M : (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ} {c : (ι → ℝ) → ℝ}
    (hM : ∀ a b, Continuous fun w => M w a b) (hc : Continuous c) (B : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × (ι → ℝ) =>
      (1 / 2) * (GaussianLean.quadForm (Bᵀ * M p.2 * B) p.1 - (M p.2).trace) + c p.2) := by
  have he : (fun p : EuclideanSpace ℝ (Fin m) × (ι → ℝ) =>
      (1 / 2) * (GaussianLean.quadForm (Bᵀ * M p.2 * B) p.1 - (M p.2).trace) + c p.2) =
      fun p => (∑ a, ∑ b, (1 / 2) * ((B *ᵥ p.1.ofLp) a * (B *ᵥ p.1.ofLp) b - if a = b then 1 else 0) *
        M p.2 a b) + c p.2 :=
    funext fun p => by rw [half_quadForm_sub_trace_eq]
  rw [he]
  have hy : ∀ a, Continuous fun y : EuclideanSpace ℝ (Fin m) => (B *ᵥ y.ofLp) a := fun a => by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul ((PiLp.continuous_apply 2 _ b))
  apply Continuous.add _ (hc.comp continuous_snd)
  refine continuous_finsetSum _ fun a _ => ?_
  refine continuous_finsetSum _ fun b _ => ?_
  exact (continuous_const.mul ((((hy a).comp continuous_fst).mul ((hy b).comp continuous_fst)).sub
    continuous_const)).mul ((hM a b).comp continuous_snd)

end Closure

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N : Type*}
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- A point `(u, v)` with `‖u‖ ≤ T` and `v ∈ [-T₀,T₀]^κ` lies in the joint cube `[-max T T₀, max T T₀]^{q ⊕ κ}`. -/
lemma sumElim_mem_cube {u : Fin q → ℝ} {v : κ → ℝ} {T T₀ : ℝ} (hu : ‖u‖ ≤ T)
    (hv : v ∈ Set.univ.pi fun _ : κ => Icc (-T₀) T₀) :
    Sum.elim u v ∈ Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-max T T₀) (max T T₀) := by
  rintro (a | k) _
  · exact Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
      (mem_cube_of_norm_le hu a (Set.mem_univ a))
  · exact Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _) (hv k (Set.mem_univ k))

/-- **Uniform LAN on the joint cube `(u, v)`.** Let the nuisances `H₁` be covered by `φ([-T₀,T₀]^κ)`, and let
`Fₙ S ω` (`S ⊆ Fin q ⊕ κ`) be jointly measurable mixed partials, in all `q + |κ|` coordinates, of the remainder
`Rₙ(u,v)(ω) = Gₙ(u,φ(v))(ω) - (uᵀZₙ(ω) - ½uᵀΓₙu)` (`Fₙ ∅ ω (u,v) = Rₙ(u,v)(ω)`). If
`∑_S ∫_{[-T,T]^S} E|∂_S Rₙ(w_S,0)| dw_S → 0` for every `T`, then `UnifQuadApproxOn P G Z Γ H₁`. -/
theorem unifQuadApproxOn_of_jointCube {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {H₁ : Set N} {φ : (κ → ℝ) → N} {T₀ : ℝ} (hH : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-T₀) T₀)
    {F : ∀ n, Finset (Fin q ⊕ κ) → Ω n → (Fin q ⊕ κ → ℝ) → ℝ}
    (hrem : ∀ n ω u v, F n ∅ ω (Sum.elim u v) = G n u (φ v) ω - quadCrit (Γ n) (Z n ω) u)
    (hF : ∀ n ω, HasMixedPartials fun S => F n S ω) (hmeas : ∀ n S, Measurable (uncurry (F n S)))
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q ⊕ κ)).powerset,
      (∫⋯∫⁻_S, (fun w => ∫⁻ ω, ‖F n S ω w‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifQuadApproxOn P G Z Γ H₁ := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_cube hF hmeas (hlim (max T T₀)) hε) (fun _ => zero_le) fun n => ?_
  refine measure_mono fun ω ⟨u, hu, η, hη, hεu⟩ => ?_
  obtain ⟨v, hv, rfl⟩ := hH hη
  exact ⟨Sum.elim u v, sumElim_mem_cube hu hv, by rwa [hrem]⟩

section Gaussian

open GaussianLean ProbabilityTheory

variable {m : ℕ}

/-- `tr(BᵀXB S) = tr(X (BSBᵀ))`. -/
lemma trace_transpose_mul_mul_mul (B X Sg : Matrix (Fin m) (Fin m) ℝ) :
    (Bᵀ * X * B * Sg).trace = (X * (B * Sg * Bᵀ)).trace := by
  rw [show Bᵀ * X * B * Sg = Bᵀ * (X * B * Sg) by simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **First absolute moment of a whitened Gaussian chaos**: under `y ~ N(0,Σ)` with `BΣBᵀ = I` and `M` symmetric,
`E|½((By)ᵀM(By) - tr M) + c| ≤ √(2 tr M²) + |c|`. -/
lemma lintegral_enorm_whitenedQuad_le {Sg B M : Matrix (Fin m) (Fin m) ℝ} (hSg : Sg.PosSemidef)
    (hB : B * Sg * Bᵀ = 1) (hM : Mᵀ = M) (c : ℝ) :
    ∫⁻ y, ‖(1 / 2) * (quadForm (Bᵀ * M * B) y - M.trace) + c‖ₑ ∂multivariateGaussian 0 Sg ≤
      ENNReal.ofReal (Real.sqrt (2 * (M * M).trace)) + ‖c‖ₑ := by
  have hA : (Bᵀ * M * B)ᵀ = Bᵀ * M * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hq := lintegral_enorm_quadForm_sub_le Sg (Bᵀ * M * B) hSg hA
  have htr : (Bᵀ * M * B * Sg).trace = M.trace := by
    rw [trace_transpose_mul_mul_mul, hB, Matrix.mul_one]
  have htr2 : (Bᵀ * M * B * Sg * (Bᵀ * M * B) * Sg).trace = (M * M).trace := by
    rw [show Bᵀ * M * B * Sg * (Bᵀ * M * B) * Sg = Bᵀ * (M * B * Sg * Bᵀ * M) * B * Sg by
        simp only [Matrix.mul_assoc], trace_transpose_mul_mul_mul, hB, Matrix.mul_one,
      show M * B * Sg * Bᵀ * M = M * (B * Sg * Bᵀ) * M by simp only [Matrix.mul_assoc], hB, Matrix.mul_one]
  rw [htr, htr2] at hq
  calc ∫⁻ y, ‖(1 / 2) * (quadForm (Bᵀ * M * B) y - M.trace) + c‖ₑ ∂multivariateGaussian 0 Sg
      ≤ ∫⁻ y, (‖quadForm (Bᵀ * M * B) y - M.trace‖ₑ + ‖c‖ₑ) ∂multivariateGaussian 0 Sg := by
        refine lintegral_mono fun y => (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [eNorm_mul]
        refine mul_le_of_le_one_left' ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (by norm_num [abs_of_pos])
    _ = ∫⁻ y, ‖quadForm (Bᵀ * M * B) y - M.trace‖ₑ ∂multivariateGaussian 0 Sg + ‖c‖ₑ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add hq le_rfl

/-- **Gaussian version of uniform LAN on the joint cube.** Under `Pₙ = N(0,Σₙ)` with a whitening `BₙΣₙBₙᵀ = I`,
let `Mₙ,S(w)` (symmetric matrices, entrywise mixed partials in `w = (u,v) ∈ ℝ^{Fin q ⊕ κ}`) and `cₙ,S(w)`
(deterministic, mixed partials) describe the remainder through
`Gₙ(u,φ(v))(y) - (uᵀZₙ(y) - ½uᵀΓₙu) = ½((Bₙy)ᵀMₙ,∅(u,v)(Bₙy) - tr Mₙ,∅(u,v)) + cₙ,∅(u,v)`. If `H₁ ⊆ φ([-T₀,T₀]^κ)` and
`∑_S ∫_{[-T,T]^S} (√(2 tr Mₙ,S²) + |cₙ,S|)(w_S,0) dw_S → 0` for every `T`, then `UnifQuadApproxOn`. -/
theorem unifQuadApproxOn_of_jointCube_gaussian {m : ℕ → ℕ}
    {Sg B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hSg : ∀ n, (Sg n).PosSemidef)
    (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1)
    {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {H₁ : Set N} {φ : (κ → ℝ) → N} {T₀ : ℝ} (hH : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-T₀) T₀)
    {M : ∀ n, Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → ℝ}
    (hM : ∀ n, HasMixedPartialsMat (M n)) (hc : ∀ n, HasMixedPartials (c n))
    (hMs : ∀ n S w, (M n S w)ᵀ = M n S w)
    (hrem : ∀ n y u v, G n u (φ v) y - quadCrit (Γ n) (Z n y) u =
      (1 / 2) * (quadForm ((B n)ᵀ * M n ∅ (Sum.elim u v) * B n) y - (M n ∅ (Sum.elim u v)).trace) +
        c n ∅ (Sum.elim u v))
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q ⊕ κ)).powerset,
      (∫⋯∫⁻_S, (fun w => ENNReal.ofReal (Real.sqrt (2 * (M n S w * M n S w).trace)) + ‖c n S w‖ₑ)
        ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifQuadApproxOn (fun n => multivariateGaussian 0 (Sg n)) G Z Γ H₁ := by
  set F : ∀ n, Finset (Fin q ⊕ κ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q ⊕ κ → ℝ) → ℝ := fun n S y w =>
    (1 / 2) * (quadForm ((B n)ᵀ * M n S w * B n) y - (M n S w).trace) + c n S w with hFdef
  refine unifQuadApproxOn_of_jointCube hH (F := F) (fun n y u v => (hrem n y u v).symm)
    (fun n y => hasMixedPartials_whitenedQuad (hM n) (hc n) (B n) y)
    (fun n S => (continuous_whitenedQuad (fun a b => (hM n a b).1 S) ((hc n).1 S) (B n)).measurable)
    fun T => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim T) (fun _ => zero_le)
    fun n => Finset.sum_le_sum fun S _ => lmarginal_mono (fun w => ?_) 0
  exact lintegral_enorm_whitenedQuad_le (hSg n) (hB n) (hMs n S w) _

end Gaussian

end AsymptoticStats
