import MLEJets.GridTaper.Companion5bNegligible
import MLEJets.GridTaper.Companion5bRiemannB4
/-!
# Companion Theorem 5(b), HS (Gram part): `Ĥ^c_N →P G_{e,c}` from a normalized regressor perturbation bound

(supplement `app:unknownbeta`, Proposition `onestep`, step (d): "the replacement of `𝓗^c(θ̃)` by `𝓗^c(θ)` ... costs,
in normalized operator norm, ... `= o_P(1)`", and step (e): the normalized centred Gram matrix at the truth tends to
`G_e`.)

* `abs_sum_mul_le_sqrt`: `|∑ f g| ≤ √(∑ f²) √(∑ g²)`;
* `gram_entry_perturb`: `|∑_k y_i y_j - ∑_k x_i x_j| ≤ √E_i√E_j + √E_i√X_j + √X_i√E_j`;
* `normGram_perturb_entry`: for `D^{-1/2}` the normalization of `a`, every entry of
  `D^{-1/2} gram(v) D^{-1/2} - D^{-1/2} gram(a) D^{-1/2}` is at most `E + 2√E`,
  `E = ∑_k ‖D^{-1/2}(v_k - a_k)‖²` (the normalized `a`-columns have mass `≤ 1`);
* **`gram_tendstoInProb_of_perturb`** (general): `D^{-1/2} gram(v_N) D^{-1/2} →P G` from `normGram(a_N) → G` and
  `E_N →P 0`;
* **`hcT_tendsto_of_perturb`**: the Gram half of HS, `Ĥ^c_N →P G_{e,c}`, from RegC2, the model, AssD and
  `∑_k ‖D^{e -1/2}(Q(ĉ)∇m_k(θ̃) - a^e_k)‖² →P 0` (`HSGramPerturb`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

section General

variable {ι : Type*} {p : ℕ}

/-- Cauchy–Schwarz with absolute value: `|∑ f g| ≤ √(∑ f²) √(∑ g²)`. -/
lemma abs_sum_mul_le_sqrt (s : Finset ι) (f g : ι → ℝ) :
    |∑ k ∈ s, f k * g k| ≤ Real.sqrt (∑ k ∈ s, f k ^ 2) * Real.sqrt (∑ k ∈ s, g k ^ 2) := by
  refine abs_le.2 ⟨?_, Real.sum_mul_le_sqrt_mul_sqrt s f g⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => -f k) g
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
  linarith

/-- **Perturbation of a Gram entry**: with `e = y - x`,
`|∑ y_i y_j - ∑ x_i x_j| ≤ √(∑e_i²)√(∑e_j²) + √(∑e_i²)√(∑x_j²) + √(∑x_i²)√(∑e_j²)`. -/
lemma gram_entry_perturb (K : Finset ι) (x y : ι → Fin p → ℝ) (i j : Fin p) :
    |∑ k ∈ K, y k i * y k j - ∑ k ∈ K, x k i * x k j| ≤
      Real.sqrt (∑ k ∈ K, (y k i - x k i) ^ 2) * Real.sqrt (∑ k ∈ K, (y k j - x k j) ^ 2) +
      Real.sqrt (∑ k ∈ K, (y k i - x k i) ^ 2) * Real.sqrt (∑ k ∈ K, x k j ^ 2) +
      Real.sqrt (∑ k ∈ K, x k i ^ 2) * Real.sqrt (∑ k ∈ K, (y k j - x k j) ^ 2) := by
  have e : ∑ k ∈ K, y k i * y k j - ∑ k ∈ K, x k i * x k j =
      ∑ k ∈ K, (y k i - x k i) * (y k j - x k j) + ∑ k ∈ K, (y k i - x k i) * x k j +
        ∑ k ∈ K, x k i * (y k j - x k j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    exact abs_sum_mul_le_sqrt _ _ _

lemma gramOn_apply' (K : Finset ι) (a : ι → Fin p → ℝ) (i j : Fin p) :
    gramOn K a i j = ∑ k ∈ K, a k i * a k j := by
  simp [gramOn, Matrix.sum_apply, vecMulVec_apply]

lemma invSqrtD_conj_apply (K : Finset ι) (a : ι → Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (invSqrtD K a * M * invSqrtD K a) i j =
      (Real.sqrt (gramDiag K a i))⁻¹ * M i j * (Real.sqrt (gramDiag K a j))⁻¹ := by
  simp [invSqrtD, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The normalized columns have mass `≤ 1`. -/
lemma normCol_mass_le (K : Finset ι) (a : ι → Fin p → ℝ) (i : Fin p) :
    ∑ k ∈ K, ((Real.sqrt (gramDiag K a i))⁻¹ * a k i) ^ 2 ≤ 1 := by
  have hg : 0 ≤ gramDiag K a i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [inv_pow, Real.sq_sqrt hg]
  change (gramDiag K a i)⁻¹ * gramDiag K a i ≤ 1
  rcases hg.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [inv_mul_cancel₀ hpos.ne']

/-- **Entrywise perturbation of the normalized Gram matrix**:
`|(D^{-1/2}gram(v)D^{-1/2})_{ij} - (D^{-1/2}gram(a)D^{-1/2})_{ij}| ≤ E + 2√E`, `E = ∑_k ∑_i (D^{-1/2}_{ii}(v_k - a_k)_i)²`. -/
lemma normGram_perturb_entry (K : Finset ι) (a v : ι → Fin p → ℝ) (i j : Fin p) :
    |(invSqrtD K a * gramOn K v * invSqrtD K a) i j - normGram K a i j| ≤
      (∑ k ∈ K, ∑ l, ((Real.sqrt (gramDiag K a l))⁻¹ * (v k l - a k l)) ^ 2) +
        2 * Real.sqrt (∑ k ∈ K, ∑ l, ((Real.sqrt (gramDiag K a l))⁻¹ * (v k l - a k l)) ^ 2) := by
  set s : Fin p → ℝ := fun l => (Real.sqrt (gramDiag K a l))⁻¹
  set E := ∑ k ∈ K, ∑ l, (s l * (v k l - a k l)) ^ 2
  set x : ι → Fin p → ℝ := fun k l => s l * a k l
  set y : ι → Fin p → ℝ := fun k l => s l * v k l
  have hx : ∀ l, ∀ k, y k l - x k l = s l * (v k l - a k l) := fun l k => by simp only [x, y]; ring
  have hEl : ∀ l, ∑ k ∈ K, (y k l - x k l) ^ 2 ≤ E := fun l => by
    simp_rw [hx l]
    exact Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (f := fun l => (s l * (v k l - a k l)) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
  have hXl : ∀ l, Real.sqrt (∑ k ∈ K, x k l ^ 2) ≤ 1 := fun l =>
    Real.sqrt_le_one.2 (normCol_mass_le K a l)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : (invSqrtD K a * gramOn K v * invSqrtD K a) i j = ∑ k ∈ K, y k i * y k j := by
    rw [invSqrtD_conj_apply, gramOn_apply', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [y, s]; ring
  have e2 : normGram K a i j = ∑ k ∈ K, x k i * x k j := by
    rw [normGram, invSqrtD_conj_apply, gramOn_apply', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [x, s]; ring
  rw [e1, e2]
  refine (gram_entry_perturb K x y i j).trans ?_
  have si := Real.sqrt_le_sqrt (hEl i)
  have sj := Real.sqrt_le_sqrt (hEl j)
  have hsE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE0
  have h0 := Real.sqrt_nonneg E
  have a1 : Real.sqrt (∑ k ∈ K, (y k i - x k i) ^ 2) * Real.sqrt (∑ k ∈ K, (y k j - x k j) ^ 2) ≤ E := by
    rw [← hsE]; exact mul_le_mul si sj (Real.sqrt_nonneg _) h0
  have a2 : Real.sqrt (∑ k ∈ K, (y k i - x k i) ^ 2) * Real.sqrt (∑ k ∈ K, x k j ^ 2) ≤ Real.sqrt E := by
    simpa using mul_le_mul si (hXl j) (Real.sqrt_nonneg _) h0
  have a3 : Real.sqrt (∑ k ∈ K, x k i ^ 2) * Real.sqrt (∑ k ∈ K, (y k j - x k j) ^ 2) ≤ Real.sqrt E := by
    simpa using mul_le_mul (hXl i) sj (Real.sqrt_nonneg _) zero_le_one
  linarith

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}

/-- **Random Gram limit by perturbation** (general): if `normGram(a_N) → G` and the normalized regressor
perturbation `E_N = ∑_k ‖D_N^{-1/2}(v_{N,k} - a_{N,k})‖² →P 0`, then `D_N^{-1/2} gram(v_N) D_N^{-1/2} →P G`. -/
theorem gram_tendstoInProb_of_perturb (K : ℕ → Finset ι) (a : ℕ → ι → Fin p → ℝ)
    (v : ∀ N, Ω N → ι → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G))
    (hE : TendstoInProb P atTop (fun N ω => ∑ k ∈ K N, ∑ l,
      ((Real.sqrt (gramDiag (K N) (a N) l))⁻¹ * (v N ω k l - a N k l)) ^ 2) 0) :
    TendstoInProb P atTop
      (fun N ω => toPi (invSqrtD (K N) (a N) * gramOn (K N) (v N ω) * invSqrtD (K N) (a N))) (toPi G) := by
  set E := fun N ω => ∑ k ∈ K N, ∑ l, ((Real.sqrt (gramDiag (K N) (a N) l))⁻¹ * (v N ω k l - a N k l)) ^ 2
  have hφ : TendstoInProb P atTop (fun N ω => E N ω + 2 * Real.sqrt (E N ω)) 0 := by
    have h := hE.continuousAt_comp (g := fun e : ℝ => e + 2 * Real.sqrt e) (by fun_prop)
    simpa using h
  have h1 : IsLittleOP P atTop (fun N ω => toPi (invSqrtD (K N) (a N) * gramOn (K N) (v N ω) *
      invSqrtD (K N) (a N)) - toPi (normGram (K N) (a N))) 1 := by
    refine (tendstoInProb_zero_iff.1 hφ).of_norm_le 1 (Eventually.of_forall fun N ω => ?_)
    have hE0 : 0 ≤ E N ω := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn : ‖E N ω + 2 * Real.sqrt (E N ω)‖ = E N ω + 2 * Real.sqrt (E N ω) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [one_mul, hn]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2
      fun j => ?_
    rw [Real.norm_eq_abs]
    exact normGram_perturb_entry (K N) (a N) (v N ω) i j
  have h2 : IsLittleOP P atTop (fun N (_ : Ω N) => toPi (normGram (K N) (a N)) - toPi G) 1 :=
    tendstoInProb_iff_isLittleOP.1 (tendstoInProb_of_tendsto (f := fun N => toPi (normGram (K N) (a N))) hG)
  rw [tendstoInProb_iff_isLittleOP]
  simpa using h1.add h2

end General

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The normalized perturbation of the centred random regressors from the extended regressors at the truth:
`E_N = ∑_{k ∈ 𝒦_N} ‖D^{e -1/2}(Q(ĉ)∇m_k(θ̃) - a^e_k)‖²`. -/
def hsGramErr (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)
    (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : ℝ :=
  ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
    ((Qc (cT D bβ N βt y) *ᵥ gT D bβ N βt y k) l - aE D bβ N μ β k l)) ^ 2

/-- **HS, Gram half**: `Ĥ^c_N →P G_{e,c}` as soon as the normalized regressor perturbation `hsGramErr →P 0`. -/
theorem hcT_tendsto_of_perturb (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hE : TendstoInProb P atTop (fun N ω => hsGramErr D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) :=
  gram_tendstoInProb_of_perturb (fun N => D.K N) (fun N => aE D bβ N μ β)
    (fun N ω k => Qc (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) *ᵥ gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp k)
    _ (normGramE_tendsto R Mo A) hE

end Microergodic.C5b
