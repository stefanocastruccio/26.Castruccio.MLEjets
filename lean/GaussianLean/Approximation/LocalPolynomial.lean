import Mathlib

/-!
# Local polynomial reproduction (paper: `gd-lem:lpr`, `lem:nllpr`, conditions (W1)–(W4))

Points live in `ℝᵈ = EuclideanSpace ℝ (Fin d)`. `π_m = polyLe d m` is the span of the monomials
`y ↦ ∏ yᵢ^{αᵢ}`, `|α| ≤ m` (`MultiIdx d m`, `mono`, `polyOf c = ∑ c_α y^α`, `monoVec d m y = P(y)`).
Locations are an arbitrary finite family `t : J → ℝᵈ` (repetitions allowed), `ballIdx t r x = {j : |t_j - x| ≤ r}`.

## Gram (minimal-norm) weights
* `gramMat`, `gramWeight`: `u_j = φ_jᵀ (∑_{j∈S} φ_j φ_jᵀ)⁻¹ v`; `gramWeight_reproduce` (exact reproduction
  `∑ u_j (φ_j ⬝ q) = v ⬝ q`), `abs_gramWeight_le` (`|u_j| ≤ B²/μ` if `λ_min ≥ μ`, `|φ_j|,|v| ≤ B`),
  `measurable_gramWeight` (measurable dependence: `G⁻¹ = det⁻¹ adj`).

## Polynomials, norm equivalence, Markov inequality, norming sets
* `polyLe_comp_affine`: `f ∈ π_m ⇒ f(x + ϱ ·) ∈ π_m`; `polyOf_eq_zero_of_ball` (a polynomial vanishing on the unit
  ball is zero; via `MvPolynomial.funext_set`).
* `exists_coeff_bound`: equivalence of norms on `π_m` (coefficients ≤ `K · sup_{B(0,1)}`).
* `markov_lipschitz`: Markov-type inequality `|f y - f z| ≤ (C/ϱ) sup_{B(x,ϱ)}|f| |y - z|` on `B(x,2ϱ)` (the paper's
  `sup_{B(x,2ϱ)} |∇P| ≤ (C/ϱ) sup_{B(x,ϱ)} |P|`, in Lipschitz form).
* `norming`: with `ϱ = 4 C_m h`, a `2h`-dense set on `B(x,ϱ)` is norming: `sup_{B(x,ϱ)} |f| ≤ 2 max_{t_j ∈ B(x,2ϱ)} |f(t_j)|`;
  `polyOf_eq_zero_of_norming` (injectivity of evaluation).

## `gd-lem:lpr`
* `lprWeight` (minimal Euclidean norm solution), `lprWeight_spec`: support in `B(x,r)`, `r = 8 C_m h`, exact reproduction
  of `π_m`, `(∑_j |u_j|)² ≤ 4 N(x,r)` (the minimal-norm weights are the values `Q(t_j)` of a polynomial with
  `∑ u_j² = Q(x) ≤ 2 max |u_j|`, so no Hahn–Banach is needed); `measurable_lprWeight` (Borel in `x`);
  `card_ballIdx_le`: packing bound `N(x,r) ≤ (1 + 2r/h)^d` for `h`-separated locations.

## `lem:nllpr`
* `nllprWeight` (`u_j = N⁻¹ P((t_j-x)/r)ᵀ G_x⁻¹ P(0)`), `nllprWeight_spec`: support, exact reproduction,
  `|u_j| ≤ D/(c₁ N_x)`, `∑ |u_j| ≤ D/c₁` (`D = dim π_m`) given `λ_min(G_x) ≥ c₁`; `measurable_nllprWeight`.

## (W4)
* `sq_integral_mul_le`: `(∫ u g)² ≤ (∫|u|)(∫|u| g²)`; `sum_sq_integral_le`: `∑_j a_j(g)² ≤ A B ‖g‖₂²` when
  `∫|u_j| ≤ A`, `∑_j |u_j| ≤ B`; `integral_abs_le_of_ball`: `∫|u| ≤ M r^d |B(0,1)|`.
-/

open Matrix Finset


namespace GaussianLean

section Gram

variable {J ι : Type*} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- Unnormalised Gram matrix `∑_{j ∈ S} φ_j φ_jᵀ` of a feature map `φ` over a finite index set `S`. -/
noncomputable def gramMat (φ : J → ι → ℝ) (S : Finset J) : Matrix ι ι ℝ :=
  fun a b => ∑ j ∈ S, φ j a * φ j b

/-- Gram (least-squares / minimal-norm) weights: `u_j = φ_jᵀ G⁻¹ v` for `j ∈ S`, `0` otherwise. -/
noncomputable def gramWeight (φ : J → ι → ℝ) (S : Finset J) (v : ι → ℝ) (j : J) : ℝ :=
  by classical exact if j ∈ S then φ j ⬝ᵥ ((gramMat φ S)⁻¹ *ᵥ v) else 0

lemma gramMat_mulVec (φ : J → ι → ℝ) (S : Finset J) (w : ι → ℝ) (a : ι) :
    (gramMat φ S *ᵥ w) a = ∑ j ∈ S, φ j a * (φ j ⬝ᵥ w) := by
  simp only [mulVec, dotProduct, gramMat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `q ⬝ G w = ∑_{j∈S} (φ_j ⬝ w)(φ_j ⬝ q)`. -/
lemma dotProduct_gramMat_mulVec' (φ : J → ι → ℝ) (S : Finset J) (q w : ι → ℝ) :
    q ⬝ᵥ (gramMat φ S *ᵥ w) = ∑ j ∈ S, (φ j ⬝ᵥ w) * (φ j ⬝ᵥ q) := by
  unfold dotProduct
  simp_rw [gramMat_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  unfold dotProduct
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `w ⬝ G w = ∑_{j∈S} (φ_j ⬝ w)²`. -/
lemma dotProduct_gramMat_mulVec (φ : J → ι → ℝ) (S : Finset J) (w : ι → ℝ) :
    w ⬝ᵥ (gramMat φ S *ᵥ w) = ∑ j ∈ S, (φ j ⬝ᵥ w) ^ 2 := by
  rw [dotProduct_gramMat_mulVec']; simp_rw [sq]

/-- The Gram matrix is invertible as soon as `w ↦ (φ_j ⬝ w)_{j ∈ S}` is injective. -/
lemma isUnit_gramMat {φ : J → ι → ℝ} {S : Finset J}
    (hinj : ∀ w : ι → ℝ, (∀ j ∈ S, φ j ⬝ᵥ w = 0) → w = 0) : IsUnit (gramMat φ S) := by
  rw [← mulVec_injective_iff_isUnit]
  intro w₁ w₂ h
  have h0 : gramMat φ S *ᵥ (w₁ - w₂) = 0 := by rw [mulVec_sub, h, sub_self]
  have hs : ∑ j ∈ S, (φ j ⬝ᵥ (w₁ - w₂)) ^ 2 = 0 := by
    rw [← dotProduct_gramMat_mulVec, h0, dotProduct_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hs
  exact sub_eq_zero.mp (hinj _ fun j hj => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hs j hj))

/-- **Exact reproduction** of the Gram weights: `∑_{j∈S} u_j (φ_j ⬝ q) = v ⬝ q` for every `q`. -/
theorem gramWeight_reproduce {φ : J → ι → ℝ} {S : Finset J} (v : ι → ℝ)
    (hG : IsUnit (gramMat φ S)) (q : ι → ℝ) :
    ∑ j ∈ S, gramWeight φ S v j * (φ j ⬝ᵥ q) = v ⬝ᵥ q := by
  classical
  set w := (gramMat φ S)⁻¹ *ᵥ v
  have hw : gramMat φ S *ᵥ w = v := by
    simp only [w, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), one_mulVec]
  have : ∀ j ∈ S, gramWeight φ S v j = φ j ⬝ᵥ w := fun j hj => by simp [gramWeight, hj, w]
  rw [Finset.sum_congr rfl fun j hj => by rw [this j hj], dotProduct_comm v, ← hw,
    dotProduct_gramMat_mulVec']

lemma gramWeight_of_not_mem {φ : J → ι → ℝ} {S : Finset J} (v : ι → ℝ) {j : J} (hj : j ∉ S) :
    gramWeight φ S v j = 0 := by simp [gramWeight, hj]

/-- Cauchy–Schwarz for `⬝ᵥ`. -/
lemma lpr_dotProduct_sq_le (a b : ι → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [dotProduct, sq] using this

/-- If `λ_min(gramMat) ≥ μ > 0` then `|G⁻¹ v|² ≤ |v|²/μ²`. -/
lemma gram_inv_bound {φ : J → ι → ℝ} {S : Finset J} {μ : ℝ} (hμ : 0 < μ)
    (hlam : ∀ w : ι → ℝ, μ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (gramMat φ S *ᵥ w)) (v : ι → ℝ) :
    ((gramMat φ S)⁻¹ *ᵥ v) ⬝ᵥ ((gramMat φ S)⁻¹ *ᵥ v) ≤ (v ⬝ᵥ v) / μ ^ 2 := by
  have hG : IsUnit (gramMat φ S) := isUnit_gramMat fun w hw => by
    have h1 := hlam w
    rw [dotProduct_gramMat_mulVec, Finset.sum_eq_zero fun j hj => by rw [hw j hj]; ring] at h1
    have h2 : w ⬝ᵥ w = 0 := le_antisymm (by nlinarith) (by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (w i))
    simpa using h2
  set w := (gramMat φ S)⁻¹ *ᵥ v
  have hw : gramMat φ S *ᵥ w = v := by
    simp only [w, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), one_mulVec]
  have h1 := hlam w
  rw [hw] at h1
  have hcs := lpr_dotProduct_sq_le w v
  have hww : 0 ≤ w ⬝ᵥ w := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w i)
  rw [le_div_iff₀ (by positivity)]
  have : (μ * (w ⬝ᵥ w)) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) :=
    le_trans (pow_le_pow_left₀ (by positivity) h1 2) hcs
  rcases hww.eq_or_lt with h | h
  · have : 0 ≤ v ⬝ᵥ v := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (v i)
    rw [← h]; simpa using this
  · nlinarith

/-- **Pointwise bound** on the Gram weights: if `|φ_j|² ≤ B²` on `S`, `|v|² ≤ B²` and
`λ_min(gramMat) ≥ μ`, then `|u_j| ≤ B²/μ`. -/
theorem abs_gramWeight_le {φ : J → ι → ℝ} {S : Finset J} {μ B : ℝ} (hμ : 0 < μ)
    (hlam : ∀ w : ι → ℝ, μ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (gramMat φ S *ᵥ w)) (v : ι → ℝ)
    (hv : v ⬝ᵥ v ≤ B ^ 2) (hφ : ∀ j ∈ S, φ j ⬝ᵥ φ j ≤ B ^ 2) (j : J) :
    |gramWeight φ S v j| ≤ B ^ 2 / μ := by
  classical
  by_cases hj : j ∈ S
  · simp only [gramWeight, hj, ite_true]
    set w := (gramMat φ S)⁻¹ *ᵥ v
    have hw := gram_inv_bound hμ hlam v
    have hcs := lpr_dotProduct_sq_le (φ j) w
    have hww : 0 ≤ w ⬝ᵥ w := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w i)
    have : (φ j ⬝ᵥ w) ^ 2 ≤ (B ^ 2 / μ) ^ 2 := by
      calc (φ j ⬝ᵥ w) ^ 2 ≤ (φ j ⬝ᵥ φ j) * (w ⬝ᵥ w) := hcs
        _ ≤ B ^ 2 * (B ^ 2 / μ ^ 2) := by
          gcongr
          · exact hφ j hj
          · exact hw.trans (by gcongr)
        _ = (B ^ 2 / μ) ^ 2 := by ring
    exact abs_le_of_sq_le_sq' this (by positivity) |> fun h => abs_le.mpr h
  · simp [gramWeight, hj]; positivity

end Gram


section Poly

/-- Multi-indices on `Fin d` of total degree at most `m` (a finite type). -/
abbrev MultiIdx (d m : ℕ) := {α : Fin d → Fin (m + 1) // ∑ i, (α i : ℕ) ≤ m}

/-- The monomial `y ↦ ∏ᵢ yᵢ^{aᵢ}` on `ℝᵈ`. -/
noncomputable def monoN {d : ℕ} (a : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ i, y i ^ a i

/-- The monomial of a multi-index. -/
noncomputable def mono {d m : ℕ} (α : MultiIdx d m) : EuclideanSpace ℝ (Fin d) → ℝ :=
  monoN fun i => (α.1 i : ℕ)

/-- The space `π_m` of real polynomials of total degree at most `m` on `ℝᵈ`, as a subspace of functions. -/
noncomputable def polyLe (d m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range (mono (d := d) (m := m)))

/-- The polynomial with coefficient vector `c` in the monomial basis. -/
noncomputable def polyOf {d m : ℕ} (c : MultiIdx d m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α, c α * mono α y

/-- The vector `P(y)` of all monomials of degree `≤ m`. -/
noncomputable def monoVec (d m : ℕ) (y : EuclideanSpace ℝ (Fin d)) : MultiIdx d m → ℝ := fun α => mono α y

lemma polyOf_eq_dotProduct {d m : ℕ} (c : MultiIdx d m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    polyOf c y = monoVec d m y ⬝ᵥ c := by
  simp [polyOf, monoVec, dotProduct, mul_comm]

lemma mem_polyLe_iff {d m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ polyLe d m ↔ ∃ c : MultiIdx d m → ℝ, f = polyOf c := by
  rw [polyLe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, by ext y; simp [polyOf]⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by ext y; simp [polyOf]⟩

lemma polyOf_mem {d m : ℕ} (c : MultiIdx d m → ℝ) : polyOf c ∈ polyLe d m :=
  mem_polyLe_iff.mpr ⟨c, rfl⟩

lemma monoN_mem {d m : ℕ} (a : Fin d → ℕ) (h : ∑ i, a i ≤ m) : monoN a ∈ polyLe d m := by
  have hle : ∀ i, a i < m + 1 := fun i =>
    Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans h)
  have : monoN a = mono (⟨fun i => ⟨a i, hle i⟩, h⟩ : MultiIdx d m) := rfl
  rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

lemma polyLe_mono {d k m : ℕ} (hkm : k ≤ m) : polyLe d k ≤ polyLe d m := by
  rw [polyLe, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  exact monoN_mem _ (α.2.trans hkm)

lemma polyLe_mul {d k l : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polyLe d k)
    (hg : g ∈ polyLe d l) : f * g ∈ polyLe d (k + l) := by
  have hmul : polyLe d k * polyLe d l ≤ polyLe d (k + l) := by
    rw [polyLe, polyLe, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
    have : mono α * mono β = monoN (fun i => (α.1 i : ℕ) + (β.1 i : ℕ)) := by
      ext y; simp [mono, monoN, pow_add, Finset.prod_mul_distrib]
    show mono α * mono β ∈ _
    rw [this]
    exact monoN_mem _ (by rw [Finset.sum_add_distrib]; exact Nat.add_le_add α.2 β.2)
  exact hmul (Submodule.mul_mem_mul hf hg)

lemma const_mem_polyLe {d m : ℕ} (a : ℝ) : (fun _ => a : EuclideanSpace ℝ (Fin d) → ℝ) ∈ polyLe d m := by
  have h1 : monoN (0 : Fin d → ℕ) ∈ polyLe d m := monoN_mem _ (by simp)
  have : (fun _ => a : EuclideanSpace ℝ (Fin d) → ℝ) = a • monoN (0 : Fin d → ℕ) := by
    ext y; simp [monoN]
  rw [this]; exact Submodule.smul_mem _ _ h1

lemma coord_affine_mem {d : ℕ} (i : Fin d) (a b : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin d) => a + b * z i) ∈ polyLe d 1 := by
  have h1 : monoN (Pi.single i 1 : Fin d → ℕ) ∈ polyLe d 1 := monoN_mem _ (by simp)
  have : (fun z : EuclideanSpace ℝ (Fin d) => a + b * z i) =
      (fun _ => a) + b • monoN (Pi.single i 1 : Fin d → ℕ) := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monoN]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [this]; exact Submodule.add_mem _ (const_mem_polyLe a) (Submodule.smul_mem _ _ h1)

lemma prod_pow_affine_mem {d : ℕ} (a b : Fin d → ℝ) (e : Fin d → ℕ) (s : Finset (Fin d)) :
    (fun z : EuclideanSpace ℝ (Fin d) => ∏ i ∈ s, (a i + b i * z i) ^ e i) ∈ polyLe d (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_polyLe (d := d) (m := 0) 1
  | insert j s hj ih =>
    have hpow : ∀ n : ℕ, (fun z : EuclideanSpace ℝ (Fin d) => (a j + b j * z j) ^ n) ∈ polyLe d n := by
      intro n
      induction n with
      | zero => simpa using const_mem_polyLe (d := d) (m := 0) 1
      | succ n ihn =>
        have := polyLe_mul ihn (coord_affine_mem j (a j) (b j))
        convert this using 1
        ext z; simp [pow_succ]
    have := polyLe_mul (hpow (e j)) ih
    rw [Finset.sum_insert hj]
    convert this using 1
    ext z; simp [Finset.prod_insert hj]

/-- **Affine invariance** of `π_m`: if `f ∈ π_m` then `z ↦ f(x + ϱ z) ∈ π_m`. -/
theorem polyLe_comp_affine {d m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polyLe d m)
    (x : EuclideanSpace ℝ (Fin d)) (ϱ : ℝ) : (fun z => f (x + ϱ • z)) ∈ polyLe d m := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, rfl⟩ := hg
    have := prod_pow_affine_mem (fun i => x i) (fun _ => ϱ) (fun i => (α.1 i : ℕ)) Finset.univ
    exact polyLe_mono α.2 (by simpa [mono, monoN] using this)
  | zero => exact (polyLe d m).zero_mem
  | add g₁ g₂ _ _ h₁ h₂ => exact (polyLe d m).add_mem h₁ h₂
  | smul a g _ h => exact (polyLe d m).smul_mem a h

lemma continuous_mono {d m : ℕ} (α : MultiIdx d m) : Continuous (mono α) := by
  unfold mono monoN; fun_prop

lemma contDiff_mono {d m : ℕ} (α : MultiIdx d m) : ContDiff ℝ 1 (mono α) := by
  unfold mono monoN; fun_prop

lemma continuous_polyOf {d m : ℕ} (c : MultiIdx d m → ℝ) : Continuous (polyOf c) := by
  unfold polyOf
  have := continuous_mono (d := d) (m := m)
  fun_prop

lemma continuous_of_mem_polyLe {d m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polyLe d m) :
    Continuous f := by
  obtain ⟨c, rfl⟩ := mem_polyLe_iff.mp hf; exact continuous_polyOf c

end Poly


section Norming

variable {d m : ℕ}

/-- A polynomial in `π_m` vanishing on the closed unit ball has zero coefficients. -/
theorem polyOf_eq_zero_of_ball {c : MultiIdx d m → ℝ}
    (h : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, polyOf c y = 0) : c = 0 := by
  classical
  let toF : MultiIdx d m → (Fin d →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm fun i => (α.1 i : ℕ)
  have htoF : Function.Injective toF := by
    intro α β hαβ
    apply Subtype.ext; funext i; apply Fin.ext
    have := congrArg (fun f : Fin d →₀ ℕ => f i) hαβ
    simpa [toF] using this
  let p : MvPolynomial (Fin d) ℝ := ∑ α, MvPolynomial.monomial (toF α) (c α)
  have heval : ∀ y : Fin d → ℝ, MvPolynomial.eval y p = polyOf c (WithLp.toLp 2 y) := by
    intro y
    simp only [p, map_sum, MvPolynomial.eval_monomial, polyOf, mono, monoN]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [toF]
  set δ : ℝ := 1 / (d + 1)
  have hδ : 0 < δ := by positivity
  have hp : p = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.Ioo (-δ) δ) (fun _ => Set.Ioo_infinite (by linarith))
      fun y hy => ?_
    rw [heval, map_zero]
    apply h
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_one]
    have hyi : ∀ i, ‖y i‖ ^ 2 ≤ δ ^ 2 := fun i => by
      have := hy i (Set.mem_univ _)
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [this.1, this.2]
    calc ∑ i, ‖(WithLp.toLp 2 y).ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => by simpa using hyi i
      _ = d * δ ^ 2 := by simp
      _ ≤ 1 := by
        simp only [δ]
        rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
        nlinarith
  funext α
  have := congrArg (fun q : MvPolynomial (Fin d) ℝ => q.coeff (toF α)) hp
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
  rw [Finset.sum_eq_single α (fun β _ hβ => by rw [ite_eq_right_iff]; exact fun e => absurd (htoF e).symm hβ) (by simp)] at this
  simpa using this

/-- Evaluation of `polyOf c` on the closed unit ball, as a linear map into continuous functions. -/
noncomputable def evalBall (d m : ℕ) :
    (MultiIdx d m → ℝ) →ₗ[ℝ] C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) where
  toFun c := ⟨fun y => polyOf c y, (continuous_polyOf c).comp continuous_subtypeVal⟩
  map_add' a b := by ext y; simp [polyOf, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by ext y; simp [polyOf, Finset.mul_sum, mul_assoc]

/-- **Equivalence of norms** on `π_m`: the coefficients are controlled by the sup on the unit ball. -/
theorem exists_coeff_bound (d m : ℕ) :
    ∃ K > 0, ∀ (c : MultiIdx d m → ℝ) (M : ℝ),
      (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |polyOf c y| ≤ M) → ‖c‖ ≤ K * M := by
  have hker : LinearMap.ker (evalBall d m) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact polyOf_eq_zero_of_ball fun y hy => by
      simpa [evalBall] using congrArg (fun F => F ⟨y, hy⟩) hc
  obtain ⟨K, hK0, hK⟩ := (evalBall d m).exists_antilipschitzWith hker
  refine ⟨K, by exact_mod_cast hK0, fun c M hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Metric.mem_closedBall_self zero_le_one))
  have h1 := hK.le_mul_dist c 0
  simp only [dist_zero_right, map_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [ContinuousMap.norm_le _ hM0]
  rintro ⟨y, hy⟩
  simpa [evalBall] using hM y hy

/-- All monomials of degree `≤ m` are Lipschitz on the closed ball of radius `2`, with one constant. -/
theorem exists_mono_lipschitz (d m : ℕ) :
    ∃ L : NNReal, ∀ α : MultiIdx d m,
      LipschitzOnWith L (mono α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
  choose L hL using fun α : MultiIdx d m =>
    ((contDiff_mono α).contDiffOn (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨Finset.univ.sup L, fun α => (hL α).weaken (Finset.le_sup (Finset.mem_univ α))⟩

/-- **Markov-type (Bernstein) inequality** for `π_m`, in Lipschitz form: there is `C` (depending on `d`, `m`) with
`|f y - f z| ≤ (C/ϱ) · sup_{B(x,ϱ)}|f| · |y - z|` for `y, z ∈ B(x,2ϱ)`. Proof: equivalence of norms
on the finite-dimensional space `π_m` and the scaling `f ↦ f(x + ϱ ·)`. -/
theorem markov_lipschitz (d m : ℕ) :
    ∃ C > 0, ∀ f ∈ polyLe d m, ∀ (x : EuclideanSpace ℝ (Fin d)) (ϱ M : ℝ), 0 < ϱ →
      (∀ y ∈ Metric.closedBall x ϱ, |f y| ≤ M) →
      ∀ y ∈ Metric.closedBall x (2 * ϱ), ∀ z ∈ Metric.closedBall x (2 * ϱ),
        |f y - f z| ≤ C / ϱ * M * dist y z := by
  obtain ⟨K, hK0, hK⟩ := exists_coeff_bound d m
  obtain ⟨L, hL⟩ := exists_mono_lipschitz d m
  refine ⟨(Fintype.card (MultiIdx d m) + 1) * (L + 1) * K, by positivity, ?_⟩
  intro f hf x ϱ M hϱ hM y hy z hz
  obtain ⟨c, hc⟩ := mem_polyLe_iff.mp (polyLe_comp_affine hf x ϱ)
  have hgM : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |polyOf c w| ≤ M := by
    intro w hw
    rw [← hc]
    apply hM
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hϱ]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    nlinarith
  have hcK := hK c M hgM
  set y' := ϱ⁻¹ • (y - x)
  set z' := ϱ⁻¹ • (z - x)
  have hyx : y = x + ϱ • y' := by simp [y', smul_smul, hϱ.ne']
  have hzx : z = x + ϱ • z' := by simp [z', smul_smul, hϱ.ne']
  have hmem : ∀ w, w ∈ Metric.closedBall x (2 * ϱ) → ϱ⁻¹ • (w - x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hϱ,
      inv_mul_le_iff₀ hϱ]
    linarith
  have hfy : f y = polyOf c y' := by rw [← hc]; exact congrArg f hyx
  have hfz : f z = polyOf c z' := by rw [← hc]; exact congrArg f hzx
  have hdist : dist y' z' = ϱ⁻¹ * dist y z := by
    simp only [y', z', dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hϱ]
    congr 1; abel_nf
  rw [hfy, hfz]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0 (Metric.mem_closedBall_self zero_le_one))
  calc |polyOf c y' - polyOf c z'| = |∑ α, c α * (mono α y' - mono α z')| := by
        simp [polyOf, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ α, |c α * (mono α y' - mono α z')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : MultiIdx d m, (K * M) * ((L + 1) * dist y' z') := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [abs_mul]
        gcongr
        · exact (norm_le_pi_norm c α).trans hcK
        · rw [← Real.dist_eq]
          refine ((hL α).dist_le_mul _ (hmem y hy) _ (hmem z hz)).trans ?_
          gcongr; simp
    _ = Fintype.card (MultiIdx d m) * (L + 1) * K / ϱ * M * dist y z := by
        rw [Finset.sum_const, Finset.card_univ, hdist, nsmul_eq_mul]; field_simp
    _ ≤ (Fintype.card (MultiIdx d m) + 1) * (L + 1) * K / ϱ * M * dist y z := by
        gcongr; linarith

end Norming


section LPR

variable {d m : ℕ}

/-- The Markov constant of `π_m` (at least `1`), see `markov_lipschitz`. -/
noncomputable def markovConst (d m : ℕ) : ℝ := max (Classical.choose (markov_lipschitz d m)) 1

lemma one_le_markovConst : 1 ≤ markovConst d m := le_max_right _ _

lemma markovConst_spec : ∀ f ∈ polyLe d m, ∀ (x : EuclideanSpace ℝ (Fin d)) (ϱ M : ℝ), 0 < ϱ →
      (∀ y ∈ Metric.closedBall x ϱ, |f y| ≤ M) →
      ∀ y ∈ Metric.closedBall x (2 * ϱ), ∀ z ∈ Metric.closedBall x (2 * ϱ),
        |f y - f z| ≤ markovConst d m / ϱ * M * dist y z := by
  intro f hf x ϱ M hϱ hM y hy z hz
  have h := (Classical.choose_spec (markov_lipschitz d m)).2 f hf x ϱ M hϱ hM y hy z hz
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (Metric.mem_closedBall_self hϱ.le))
  exact h.trans (by unfold markovConst; gcongr; exact le_max_left _ _)

/-- **Norming set.** Let `ϱ = 4 C_m h` (`C_m = markovConst d m`). If every point of `B(x,ϱ)` is within `2h` of
some location, then `sup_{B(x,ϱ)} |f| ≤ 2 max_{t_j ∈ B(x,2ϱ)} |f(t_j)|` for every `f ∈ π_m`. -/
theorem norming {J : Type*} (t : J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) {h : ℝ}
    (hh : 0 < h)
    (hfill : ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), ∃ j, dist (t j) y ≤ 2 * h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polyLe d m) {B : ℝ}
    (hB : ∀ j, dist (t j) x ≤ 2 * (4 * markovConst d m * h) → |f (t j)| ≤ B) :
    ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), |f y| ≤ 2 * B := by
  set C := markovConst d m
  have hC : 1 ≤ C := one_le_markovConst
  set ϱ := 4 * C * h
  have hϱ : 0 < ϱ := by positivity
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_closedBall x ϱ).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hϱ.le) ((continuous_of_mem_polyLe hf).abs.continuousOn)
  set M := |f y₀|
  have hM : ∀ y ∈ Metric.closedBall x ϱ, |f y| ≤ M := fun y hy => hmax hy
  have key : ∀ y ∈ Metric.closedBall x ϱ, |f y| ≤ B + M / 2 := by
    intro y hy
    obtain ⟨j, hj⟩ := hfill y hy
    rw [Metric.mem_closedBall] at hy
    have h2h : 2 * h ≤ ϱ := by simp only [ϱ]; nlinarith
    have hjx : dist (t j) x ≤ 2 * ϱ := by linarith [dist_triangle (t j) y x]
    have hL := markovConst_spec f hf x ϱ M hϱ hM y (by rw [Metric.mem_closedBall]; linarith)
      (t j) (by rw [Metric.mem_closedBall]; exact hjx)
    have hM0 : 0 ≤ M := abs_nonneg _
    have : C / ϱ * M * dist y (t j) ≤ M / 2 := by
      rw [dist_comm]
      calc C / ϱ * M * dist (t j) y ≤ C / ϱ * M * (2 * h) := by gcongr
        _ = M / 2 := by simp only [ϱ]; field_simp; ring
    have := hB j hjx
    have habs : |f y| ≤ |f (t j)| + |f y - f (t j)| := by
      have := abs_add_le (f (t j)) (f y - f (t j)); simpa using this
    linarith
  have hM2 : M ≤ 2 * B := by linarith [key y₀ hy₀]
  exact fun y hy => (hM y hy).trans hM2

/-- Under the fill condition of `norming`, evaluation at the locations in `B(x, 8 C_m h)` is injective on `π_m`. -/
theorem polyOf_eq_zero_of_norming {J : Type*} (t : J → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (hfill : ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), ∃ j, dist (t j) y ≤ 2 * h)
    {c : MultiIdx d m → ℝ} (hc : ∀ j, dist (t j) x ≤ 2 * (4 * markovConst d m * h) → polyOf c (t j) = 0) :
    c = 0 := by
  set ϱ := 4 * markovConst d m * h
  have hϱ : 0 < ϱ := by have := (one_le_markovConst (d := d) (m := m)); positivity
  have hvan := norming t x hh hfill (polyOf_mem c) (B := 0) fun j hj => by simp [hc j hj]
  obtain ⟨c', hc'⟩ := mem_polyLe_iff.mp (polyLe_comp_affine (polyOf_mem c) x ϱ)
  have hc'0 : c' = 0 := polyOf_eq_zero_of_ball fun w hw => by
    rw [← hc']
    have := hvan (x + ϱ • w) (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hϱ]
      rw [Metric.mem_closedBall, dist_zero_right] at hw; nlinarith)
    simpa using this
  apply polyOf_eq_zero_of_ball
  intro y _
  have := congrFun hc' (ϱ⁻¹ • (y - x))
  simp only [hc'0, polyOf, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
  rw [smul_smul, mul_inv_cancel₀ hϱ.ne', one_smul, add_sub_cancel] at this
  simpa [polyOf] using this

/-- The set of indices of locations in `B(x, r)`. -/
noncomputable def ballIdx {J : Type*} [Fintype J] (t : J → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset J :=
  by classical exact Finset.univ.filter fun j => dist (t j) x ≤ r

lemma mem_ballIdx {J : Type*} [Fintype J] {t : J → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {j : J} : j ∈ ballIdx t r x ↔ dist (t j) x ≤ r := by
  classical simp [ballIdx]

/-- **Local polynomial reproduction weights** (minimal Euclidean norm solution): the Gram weights of
the monomial vector over the locations in `B(x, r)`. -/
noncomputable def lprWeight {J : Type*} [Fintype J] (d m : ℕ) (t : J → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : J) : ℝ :=
  gramWeight (fun j => monoVec d m (t j)) (ballIdx t r x) (monoVec d m x) j

lemma lprWeight_eq_zero {J : Type*} [Fintype J] {t : J → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {j : J} (hj : r < dist (t j) x) : lprWeight d m t r x j = 0 :=
  gramWeight_of_not_mem _ (by rw [mem_ballIdx]; linarith)

/-- The Gram matrix of the monomials over `S` is invertible once evaluation on `S` is injective on `π_m`. -/
lemma isUnit_gramMat_monoVec {J : Type*} {t : J → EuclideanSpace ℝ (Fin d)} {S : Finset J}
    (hinj : ∀ c : MultiIdx d m → ℝ, (∀ j ∈ S, polyOf c (t j) = 0) → c = 0) :
    IsUnit (gramMat (fun j => monoVec d m (t j)) S) :=
  isUnit_gramMat fun w hw => hinj w fun j hj => by rw [polyOf_eq_dotProduct]; exact hw j hj

/-- Reproduction of `π_m` by Gram weights of the monomial vector. -/
theorem gramWeight_monoVec_reproduce {J : Type*} {t : J → EuclideanSpace ℝ (Fin d)} {S : Finset J}
    (hinj : ∀ c : MultiIdx d m → ℝ, (∀ j ∈ S, polyOf c (t j) = 0) → c = 0)
    (x : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polyLe d m) :
    ∑ j ∈ S, gramWeight (fun j => monoVec d m (t j)) S (monoVec d m x) j * f (t j) = f x := by
  obtain ⟨q, rfl⟩ := mem_polyLe_iff.mp hf
  simp only [polyOf_eq_dotProduct]
  exact gramWeight_reproduce _ (isUnit_gramMat_monoVec hinj) q

/-- **Lemma (local polynomial reproduction, `gd-lem:lpr`)**, pointwise part. Let `C_m = markovConst d m`,
`ϱ = 4 C_m h`, `r = 2ϱ`. If every point of `B(x,ϱ)` is within `2h` of some location, the weights
`lprWeight d m t r x` vanish outside `B(x,r)`, reproduce `π_m` exactly at `x`, and
`(∑_j |u_j|)² ≤ 4 N(x,r)` with `N(x,r) = #{j : |t_j - x| ≤ r}`. -/
theorem lprWeight_spec {J : Type*} [Fintype J] (t : J → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (hfill : ∀ y ∈ Metric.closedBall x (4 * markovConst d m * h), ∃ j, dist (t j) y ≤ 2 * h) :
    let r := 2 * (4 * markovConst d m * h)
    (∀ j, r < dist (t j) x → lprWeight d m t r x j = 0) ∧
    (∀ f ∈ polyLe d m, ∑ j, lprWeight d m t r x j * f (t j) = f x) ∧
    (∑ j, |lprWeight d m t r x j|) ^ 2 ≤ 4 * (ballIdx t r x).card := by
  intro r
  set S := ballIdx t r x
  set φ := fun j => monoVec d m (t j)
  have hinj : ∀ c : MultiIdx d m → ℝ, (∀ j ∈ S, polyOf c (t j) = 0) → c = 0 :=
    fun c hc => polyOf_eq_zero_of_norming t x hh hfill fun j hj => hc j (mem_ballIdx.mpr hj)
  have hout : ∀ j ∉ S, lprWeight d m t r x j = 0 := fun j hj => gramWeight_of_not_mem _ hj
  have hsumS : ∀ F : J → ℝ, ∑ j, lprWeight d m t r x j * F j = ∑ j ∈ S, lprWeight d m t r x j * F j :=
    fun F => (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hout j hj, zero_mul]).symm
  refine ⟨fun j hj => lprWeight_eq_zero hj, fun f hf => ?_, ?_⟩
  · rw [hsumS]; exact gramWeight_monoVec_reproduce hinj x hf
  · -- the weights are the values of the polynomial `Q = polyOf w`, `w = G⁻¹ P(x)`
    set w := (gramMat φ S)⁻¹ *ᵥ monoVec d m x
    have hu : ∀ j ∈ S, lprWeight d m t r x j = polyOf w (t j) := fun j hj => by
      classical
      simp [lprWeight, gramWeight, S, φ, hj, polyOf_eq_dotProduct, w]
    -- `∑ u_j² = Q(x)`
    have hsq : ∑ j ∈ S, lprWeight d m t r x j ^ 2 = polyOf w x := by
      have := gramWeight_monoVec_reproduce hinj x (polyOf_mem w)
      rw [← this]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [sq]; congr 1; exact hu j hj
    set R := Real.sqrt (∑ j ∈ S, lprWeight d m t r x j ^ 2)
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hbound : ∀ j, dist (t j) x ≤ r → |polyOf w (t j)| ≤ R := by
      intro j hj
      have hjS : j ∈ S := mem_ballIdx.mpr hj
      rw [← hu j hjS]
      apply Real.abs_le_sqrt
      exact Finset.single_le_sum (f := fun j => lprWeight d m t r x j ^ 2)
        (fun _ _ => sq_nonneg _) hjS
    have hx := norming t x hh hfill (polyOf_mem w) hbound x
      (Metric.mem_closedBall_self (by have := (one_le_markovConst (d := d) (m := m)); positivity))
    have hRsq : R ^ 2 = polyOf w x := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hsq]
    have hR2 : R ≤ 2 := by
      have : R ^ 2 ≤ 2 * R := by rw [hRsq]; exact (le_abs_self _).trans hx
      nlinarith
    have hl1 : ∑ j, |lprWeight d m t r x j| = ∑ j ∈ S, |lprWeight d m t r x j| := by
      exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hout j hj, abs_zero]).symm
    rw [hl1]
    calc (∑ j ∈ S, |lprWeight d m t r x j|) ^ 2 ≤ S.card * ∑ j ∈ S, |lprWeight d m t r x j| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = S.card * R ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; simp_rw [sq_abs]
      _ ≤ 4 * S.card := by
          have h4 : R ^ 2 ≤ 4 := by nlinarith
          have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
          nlinarith

end LPR

section Measurability

/-- A function `x ↦ F (S x) x` where `S x` ranges in the finitely many subsets of a finite type and each
`{x | j ∈ S x}` is measurable, and each `F s` is measurable, is measurable (piecewise on the finitely many
measurable sets where `S x` is constant). -/
theorem measurable_finset_piecewise {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
    {S : X → Finset J} (hS : ∀ j, MeasurableSet {x | j ∈ S x}) {F : Finset J → X → ℝ}
    (hF : ∀ s, Measurable (F s)) : Measurable fun x => F (S x) x := by
  have hA : ∀ s, MeasurableSet {x | S x = s} := by
    intro s
    have : {x | S x = s} = ⋂ j, {x | j ∈ S x ↔ j ∈ s} := by
      ext x; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j ∈ s
    · have e : {x | j ∈ S x ↔ j ∈ s} = {x | j ∈ S x} := by ext x; simp [hj]
      rw [e]; exact hS j
    · have e : {x | j ∈ S x ↔ j ∈ s} = {x | j ∈ S x}ᶜ := by ext x; simp [hj]
      rw [e]; exact (hS j).compl
  have : (fun x => F (S x) x) = fun x => ∑ s, Set.indicator {x | S x = s} (F s) x := by
    funext x
    rw [Finset.sum_eq_single (S x)]
    · simp
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this]
  exact Finset.measurable_sum _ fun s _ => (hF s).indicator (hA s)

variable {d : ℕ}

lemma measurableSet_mem_ballIdx {J : Type*} [Fintype J] (t : J → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (j : J) : MeasurableSet {x | j ∈ ballIdx t r x} := by
  simp only [mem_ballIdx]
  exact measurableSet_le (by fun_prop) measurable_const

lemma measurable_dotProduct {X ι : Type*} [MeasurableSpace X] [Fintype ι] {a b : X → ι → ℝ}
    (ha : ∀ i, Measurable fun x => a x i) (hb : ∀ i, Measurable fun x => b x i) :
    Measurable fun x => a x ⬝ᵥ b x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => (ha i).mul (hb i)

/-- Gram weights depend measurably on the data: if the features and the right-hand side are measurable
in a parameter, so are the weights (the inverse matrix is `det⁻¹ • adjugate`). -/
lemma measurable_gramWeight {X J ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {φ : X → J → ι → ℝ} (hφ : ∀ j i, Measurable fun x => φ x j i) (S : Finset J) {v : X → ι → ℝ}
    (hv : ∀ i, Measurable fun x => v x i) (j : J) :
    Measurable fun x => gramWeight (φ x) S (v x) j := by
  classical
  by_cases hj : j ∈ S
  · simp only [gramWeight, hj, ite_true]
    have hG : ∀ a b, Measurable fun x => gramMat (φ x) S a b := fun a b =>
      Finset.measurable_sum _ fun k _ => (hφ k a).mul (hφ k b)
    have hdet : Measurable fun x => (gramMat (φ x) S).det := by
      simp only [Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ => Measurable.const_smul ?_ _
      exact Finset.measurable_prod _ fun i _ => hG _ _
    have hadj : ∀ a b, Measurable fun x => (gramMat (φ x) S).adjugate a b := by
      intro a b
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ => Measurable.const_smul ?_ _
      refine Finset.measurable_prod _ fun i _ => ?_
      simp only [Matrix.updateRow_apply]
      split_ifs
      · simp only [Pi.single_apply]; exact measurable_const
      · exact hG _ _
    have hinv : ∀ a b, Measurable fun x => (gramMat (φ x) S)⁻¹ a b := by
      intro a b
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact hdet.inv.mul (hadj a b)
    refine measurable_dotProduct (fun i => hφ j i) fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun b _ => (hinv a b).mul (hv b)
  · simp [gramWeight, hj]

lemma measurable_mono {m : ℕ} (α : MultiIdx d m) : Measurable (mono α) := (continuous_mono α).measurable

/-- The local polynomial reproduction weights `lprWeight` are Borel in `x`. -/
theorem measurable_lprWeight {J : Type*} [Fintype J] (m : ℕ) (t : J → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (j : J) : Measurable fun x => lprWeight d m t r x j := by
  classical
  exact measurable_finset_piecewise (S := ballIdx t r) (measurableSet_mem_ballIdx t r)
    (F := fun s x => gramWeight (fun j => monoVec d m (t j)) s (monoVec d m x) j)
    fun s => measurable_gramWeight (φ := fun _ j => monoVec d m (t j)) (fun _ _ => measurable_const) s
      (fun α => measurable_mono α) j

end Measurability

section Packing

variable {d : ℕ}

lemma volume_real_ball_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    MeasureTheory.volume.real (Metric.ball x s) =
      s ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_ball_of_pos _ _ hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
    MeasureTheory.measureReal_def]

/-- **Packing bound.** If the locations are `h`-separated, the ball `B(x,r)` contains at most
`(1 + 2r/h)^d` of them. -/
theorem card_ballIdx_le {J : Type*} [Fintype J] (t : J → EuclideanSpace ℝ (Fin d)) {h r : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hsep : ∀ i j, i ≠ j → h ≤ dist (t i) (t j))
    (x : EuclideanSpace ℝ (Fin d)) : ((ballIdx t r x).card : ℝ) ≤ (1 + 2 * r / h) ^ d := by
  open MeasureTheory in
  set S := ballIdx t r x
  set V := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hdisj : (S : Set J).PairwiseDisjoint fun j => Metric.ball (t j) (h / 2) := by
    intro i _ j _ hij
    exact Metric.ball_disjoint_ball (by linarith [hsep i j hij])
  have hsub : (⋃ j ∈ S, Metric.ball (t j) (h / 2)) ⊆ Metric.ball x (r + h / 2) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j, hj, hy⟩ := hy
    rw [Metric.mem_ball] at hy ⊢
    have := mem_ballIdx.mp hj
    linarith [dist_triangle y (t j) x]
  have hmeas := measureReal_biUnion_finset (μ := volume) hdisj fun j _ => Metric.isOpen_ball.measurableSet
  have hle : volume.real (⋃ j ∈ S, Metric.ball (t j) (h / 2)) ≤ volume.real (Metric.ball x (r + h / 2)) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  rw [hmeas, Finset.sum_congr rfl fun j _ => volume_real_ball_eq (t j) (by positivity : 0 < h / 2),
    Finset.sum_const, nsmul_eq_mul, volume_real_ball_eq x (by positivity : 0 < r + h / 2)] at hle
  have h1 : (S.card : ℝ) * (h / 2) ^ d ≤ (r + h / 2) ^ d := by
    have := hle; rw [← mul_assoc] at this; exact le_of_mul_le_mul_right this hV
  have h2 : (1 + 2 * r / h) ^ d = (r + h / 2) ^ d / (h / 2) ^ d := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [h2, le_div_iff₀ (by positivity)]; exact h1

/-- `(h + 2ϱ)^d ≤ 3^d (h^d + ϱ^d)` for `h, ϱ ≥ 0`. -/
lemma add_two_mul_pow_le {h ϱ : ℝ} (hh : 0 ≤ h) (hϱ : 0 ≤ ϱ) (d : ℕ) :
    (h + 2 * ϱ) ^ d ≤ 3 ^ d * (h ^ d + ϱ ^ d) := by
  have hm : h + 2 * ϱ ≤ 3 * max h ϱ := by
    rcases le_total h ϱ with hl | hl
    · rw [max_eq_right hl]; linarith
    · rw [max_eq_left hl]; linarith
  calc (h + 2 * ϱ) ^ d ≤ (3 * max h ϱ) ^ d := by gcongr
    _ = 3 ^ d * max h ϱ ^ d := mul_pow _ _ _
    _ ≤ 3 ^ d * (h ^ d + ϱ ^ d) := by
        gcongr
        rcases le_total h ϱ with hl | hl
        · rw [max_eq_right hl]; linarith [pow_nonneg hh d]
        · rw [max_eq_left hl]; linarith [pow_nonneg hϱ d]

end Packing

section Coefficients

open MeasureTheory

/-- Weighted Cauchy–Schwarz: `(∫ u g)² ≤ (∫ |u|)(∫ |u| g²)`. -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {u g : X → ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) (hu1 : Integrable u μ)
    (hug : Integrable (fun x => |u x| * g x ^ 2) μ) :
    (∫ x, u x * g x ∂μ) ^ 2 ≤ (∫ x, |u x| ∂μ) * ∫ x, |u x| * g x ^ 2 ∂μ := by
  set f : X → ℝ := fun x => Real.sqrt |u x|
  set G : X → ℝ := fun x => Real.sqrt |u x| * |g x|
  have hfm : AEStronglyMeasurable f μ := Real.continuous_sqrt.comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hu)
  have hGm : AEStronglyMeasurable G μ := hfm.mul (continuous_abs.comp_aestronglyMeasurable hg)
  have hf2 : ∀ x, f x ^ 2 = |u x| := fun x => Real.sq_sqrt (abs_nonneg _)
  have hG2 : ∀ x, G x ^ 2 = |u x| * g x ^ 2 := fun x => by
    show (Real.sqrt |u x| * |g x|) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have hfL : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hfm]
    simp_rw [hf2]; exact hu1.abs
  have hGL : MemLp G (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hGm]
    simp_rw [hG2]; exact hug
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hfL hGL
  simp only [← mul_assoc, Real.mul_self_sqrt, abs_nonneg] at hH
  have e1 : ∫ a, Real.sqrt |u a| ^ (2 : ℝ) ∂μ = ∫ a, |u a| ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun a => by beta_reduce; rw [Real.rpow_two]; exact hf2 a)
  have e2 : ∫ a, (Real.sqrt |u a| * |g a|) ^ (2 : ℝ) ∂μ = ∫ a, |u a| * g a ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun a => by beta_reduce; rw [Real.rpow_two]; exact hG2 a)
  rw [e1, e2] at hH
  have hA : 0 ≤ ∫ x, |u x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ ∫ x, |u x| * g x ^ 2 ∂μ := integral_nonneg fun _ => by positivity
  calc (∫ x, u x * g x ∂μ) ^ 2 = |∫ x, u x * g x ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ x, |u x| * |g x| ∂μ) ^ 2 := by
        simp_rw [← abs_mul]; gcongr; exact abs_integral_le_integral_abs
    _ ≤ ((∫ x, |u x| ∂μ) ^ (1 / 2 : ℝ) * (∫ x, |u x| * g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫ x, |u x| ∂μ) * ∫ x, |u x| * g x ^ 2 ∂μ := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul hA, ← Real.rpow_mul hB]
        norm_num

/-- **Coefficient bound (W4).** For weights `u_j` with `∫|u_j| ≤ A` and `∑_j |u_j(x)| ≤ B`, the coefficients
`a_j(g) = ∫ u_j g` satisfy `∑_j a_j(g)² ≤ A B ‖g‖₂²`. -/
theorem sum_sq_integral_le {X J : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype J]
    (u : J → X → ℝ) (g : X → ℝ) {A B : ℝ} (hA0 : 0 ≤ A) (hum : ∀ j, AEStronglyMeasurable (u j) μ)
    (hu1 : ∀ j, Integrable (u j) μ) (hA : ∀ j, ∫ x, |u j x| ∂μ ≤ A) (hB : ∀ x, ∑ j, |u j x| ≤ B)
    (hg : MemLp g 2 μ) :
    ∑ j, (∫ x, u j x * g x ∂μ) ^ 2 ≤ A * B * ∫ x, g x ^ 2 ∂μ := by
  have hg2 := hg.integrable_sq
  have hbd : ∀ j x, |u j x| ≤ B := fun j x =>
    (Finset.single_le_sum (f := fun j => |u j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hB x)
  have hug : ∀ j, Integrable (fun x => |u j x| * g x ^ 2) μ := fun j => by
    refine (hg2.const_mul B).mono' ((continuous_abs.comp_aestronglyMeasurable (hum j)).mul (hg.aestronglyMeasurable.pow 2)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (g x))]
    exact mul_le_mul_of_nonneg_right (hbd j x) (sq_nonneg _)
  calc ∑ j, (∫ x, u j x * g x ∂μ) ^ 2
      ≤ ∑ j, (∫ x, |u j x| ∂μ) * ∫ x, |u j x| * g x ^ 2 ∂μ :=
        Finset.sum_le_sum fun j _ => sq_integral_mul_le (hum j) hg.aestronglyMeasurable (hu1 j) (hug j)
    _ ≤ ∑ j, A * ∫ x, |u j x| * g x ^ 2 ∂μ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j)
          (integral_nonneg fun _ => by positivity)
    _ = A * ∫ x, (∑ j, |u j x|) * g x ^ 2 ∂μ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hug j]
        simp_rw [Finset.sum_mul]
    _ ≤ A * ∫ x, B * g x ^ 2 ∂μ := by
        gcongr
        · exact (integrable_finsetSum Finset.univ fun j _ => hug j).congr
            (Filter.Eventually.of_forall fun x => by simp [Finset.sum_mul])
        · exact hg2.const_mul B
        · exact fun x => mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)
    _ = A * B * ∫ x, g x ^ 2 ∂μ := by rw [integral_const_mul]; ring

end Coefficients

section NLLPR

variable {d m : ℕ}

/-- Monomials are bounded by `1` on the closed unit ball. -/
lemma abs_mono_le_one (α : MultiIdx d m) {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ 1) :
    |mono α z| ≤ 1 := by
  simp only [mono, monoN, Finset.abs_prod, abs_pow]
  refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => pow_le_one₀ (abs_nonneg _) ?_
  have := PiLp.norm_apply_le z i
  rw [Real.norm_eq_abs] at this; linarith

/-- `|P(z)|² ≤ D := #{multi-indices}` on the closed unit ball. -/
lemma monoVec_dot_self_le {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ 1) :
    monoVec d m z ⬝ᵥ monoVec d m z ≤ Fintype.card (MultiIdx d m) := by
  simp only [dotProduct, monoVec]
  calc ∑ α, mono α z * mono α z ≤ ∑ _α : MultiIdx d m, (1 : ℝ) :=
        Finset.sum_le_sum fun α _ => by
          have := abs_mono_le_one α hz
          nlinarith [abs_nonneg (mono α z), abs_mul_abs_self (mono α z)]
    _ = _ := by simp

/-- Scaled monomial features `P((t_j - x)/r)`. -/
noncomputable def scaledFeat {J : Type*} (d m : ℕ) (t : J → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : J) : MultiIdx d m → ℝ :=
  monoVec d m (r⁻¹ • (t j - x))

/-- **Small local polynomial reproduction weights** (`lem:nllpr`):
`u_j(x) = N_x⁻¹ P((t_j-x)/r)ᵀ G_x⁻¹ P(0)` with `G_x = N_x⁻¹ ∑_{t_j ∈ B(x,r)} P Pᵀ`
(the factors `N_x` cancel, so this is the Gram weight of the unnormalised Gram matrix). -/
noncomputable def nllprWeight {J : Type*} [Fintype J] (d m : ℕ) (t : J → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : J) : ℝ :=
  gramWeight (scaledFeat d m t r x) (ballIdx t r x) (monoVec d m 0) j

/-- **Lemma `lem:nllpr`, pointwise part.** Let `N = N_x = #{j : |t_j - x| ≤ r} > 0` and suppose the normalised
Gram matrix `G_x = N⁻¹ ∑ P Pᵀ` has `λ_min(G_x) ≥ c₁`. Then the weights `nllprWeight` vanish outside `B(x,r)`,
reproduce `π_m` exactly at `x`, and `|u_j(x)| ≤ D/(c₁ N)`, `∑_j |u_j(x)| ≤ D/c₁`, `D = dim π_m`
(number of multi-indices; `|P| ≤ √D` on the unit ball). -/
theorem nllprWeight_spec {J : Type*} [Fintype J] (t : J → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {r c₁ : ℝ} (hr : 0 < r) (hc₁ : 0 < c₁)
    (hN : 0 < (ballIdx t r x).card)
    (hlam : ∀ w : MultiIdx d m → ℝ, c₁ * (w ⬝ᵥ w) ≤
      ((ballIdx t r x).card : ℝ)⁻¹ * (w ⬝ᵥ (gramMat (scaledFeat d m t r x) (ballIdx t r x) *ᵥ w))) :
    (∀ j, r < dist (t j) x → nllprWeight d m t r x j = 0) ∧
    (∀ f ∈ polyLe d m, ∑ j, nllprWeight d m t r x j * f (t j) = f x) ∧
    (∀ j, |nllprWeight d m t r x j| ≤
      Fintype.card (MultiIdx d m) / (c₁ * (ballIdx t r x).card)) ∧
    ∑ j, |nllprWeight d m t r x j| ≤ Fintype.card (MultiIdx d m) / c₁ := by
  set S := ballIdx t r x
  set φ := scaledFeat d m t r x
  set N : ℝ := ((S.card : ℕ) : ℝ)
  set D : ℝ := ((Fintype.card (MultiIdx d m) : ℕ) : ℝ)
  have hN' : 0 < N := Nat.cast_pos.mpr hN
  have hlam' : ∀ w : MultiIdx d m → ℝ, c₁ * N * (w ⬝ᵥ w) ≤ w ⬝ᵥ (gramMat φ S *ᵥ w) := by
    intro w
    have := hlam w
    rw [le_inv_mul_iff₀ hN'] at this; linarith
  have hG : IsUnit (gramMat φ S) := isUnit_gramMat fun w hw => by
    have h1 := hlam' w
    rw [dotProduct_gramMat_mulVec, Finset.sum_eq_zero fun j hj => by rw [hw j hj]; ring] at h1
    have h0 : 0 ≤ w ⬝ᵥ w := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w i)
    have h2 : w ⬝ᵥ w = 0 := le_antisymm (by
      have : 0 < c₁ * N := by positivity
      nlinarith) h0
    simpa using h2
  have hout : ∀ j ∉ S, nllprWeight d m t r x j = 0 := fun j hj => gramWeight_of_not_mem _ hj
  have hφ : ∀ j ∈ S, φ j ⬝ᵥ φ j ≤ D := fun j hj => by
    apply monoVec_dot_self_le
    have := mem_ballIdx.mp hj
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ← dist_eq_norm, inv_mul_le_iff₀ hr]
    linarith
  have hv : monoVec d m 0 ⬝ᵥ monoVec d m 0 ≤ D := monoVec_dot_self_le (by simp)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hpt : ∀ j, |nllprWeight d m t r x j| ≤ D / (c₁ * N) := by
    intro j
    have := abs_gramWeight_le (φ := φ) (S := S) (μ := c₁ * N) (B := Real.sqrt D) (by positivity)
      hlam' (monoVec d m 0) (by rw [Real.sq_sqrt hD]; exact hv)
      (fun j hj => by rw [Real.sq_sqrt hD]; exact hφ j hj) j
    rwa [Real.sq_sqrt hD] at this
  refine ⟨fun j hj => hout j (by rw [mem_ballIdx]; linarith), fun f hf => ?_, hpt, ?_⟩
  · obtain ⟨q, hq⟩ := mem_polyLe_iff.mp (polyLe_comp_affine hf x r)
    have hft : ∀ j, f (t j) = φ j ⬝ᵥ q := fun j => by
      show _ = monoVec d m (r⁻¹ • (t j - x)) ⬝ᵥ q
      rw [← polyOf_eq_dotProduct, ← hq]
      simp only
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hfx : f x = monoVec d m 0 ⬝ᵥ q := by
      rw [← polyOf_eq_dotProduct, ← hq]; simp
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hout j hj, zero_mul]]
    simp_rw [hft, hfx]
    exact gramWeight_reproduce _ hG q
  · rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hout j hj, abs_zero]]
    calc ∑ j ∈ S, |nllprWeight d m t r x j| ≤ ∑ _j ∈ S, D / (c₁ * N) := Finset.sum_le_sum fun j _ => hpt j
      _ = D / c₁ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; exact mul_comm _ _

/-- The weights `nllprWeight` are Borel in `x`. -/
theorem measurable_nllprWeight {J : Type*} [Fintype J] (t : J → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (j : J) : Measurable fun x => nllprWeight d m t r x j := by
  classical
  have hφ : ∀ (k : J) (α : MultiIdx d m), Measurable fun x => scaledFeat d m t r x k α := by
    intro k α
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin d) => r⁻¹ • (t k - x) :=
      ((continuous_const.sub continuous_id).const_smul r⁻¹).measurable
    exact (measurable_mono α).comp h1
  have hF : ∀ s : Finset J, Measurable fun x => gramWeight (scaledFeat d m t r x) s (monoVec d m 0) j :=
    fun s => measurable_gramWeight (φ := fun x => scaledFeat d m t r x)
      (v := fun _ => monoVec d m 0) hφ s (fun _ => measurable_const) j
  exact measurable_finset_piecewise (measurableSet_mem_ballIdx t r) hF

end NLLPR

section BallIntegral

open MeasureTheory

/-- A Borel function bounded by `M` and vanishing outside `B̄(c,r)` is integrable, with
`∫ |u| ≤ M r^d |B(0,1)|`. -/
theorem integral_abs_le_of_ball {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u)
    (c : EuclideanSpace ℝ (Fin d)) {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ x, |u x| ≤ M) (hsupp : ∀ x, r < dist c x → u x = 0) :
    Integrable u ∧ ∫ x, |u x| ≤ M * (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hdom : ∀ x, |u x| ≤ (Metric.closedBall c r).indicator (fun _ => M) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall c r
    · simp [hx, hM x]
    · rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, not_le, dist_comm] at hx
      simp [hsupp x hx]
  have hint : Integrable ((Metric.closedBall c r).indicator fun _ => M) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine ⟨hint.mono' hu.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hdom x), ?_⟩
  calc ∫ x, |u x| ≤ ∫ x, (Metric.closedBall c r).indicator (fun _ => M) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint
          (Filter.Eventually.of_forall hdom)
    _ = M * (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm,
          Measure.addHaar_real_closedBall _ _ hr, finrank_euclideanSpace_fin]

end BallIntegral

end GaussianLean
