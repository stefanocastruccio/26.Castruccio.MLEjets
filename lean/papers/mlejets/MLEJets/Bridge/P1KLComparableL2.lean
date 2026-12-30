import MLEJets.Bridge.KLComparableLink
import MLEJets.Bridge.L2KLLower
import MLEJets.Bridge.P1L2Lik

/-!
# `KLComparable` (`lem:kl-main`(a), `lem:tr-kl`) on the Part 1 `L²` route (no `FinRep`)

The `L²` counterpart of `klComparable_of_gaussian` (`MLEJets.Bridge.KLComparableLink`):
* `kl_both_bounds_of_l2`: for covariance data `C` represented by an `L²` representation `R` (`R.WhitensCov C.Sig V`),
  if the spectrum of `I + ΠR_{u,η₀}Π` lies in `[a,b]`, `a > 0`, both divergences
  `KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))` and `C.klM = KL(P₀ ‖ P_u)` are between constant multiples of
  `tr(Eₙ(u)²)`, `Eₙ(u) = ΠR_{u,η₀}Π` (`CovData.Ef_eq_cj_l2`, `klM_eq_klPart_l2Mat`, then as for `FinRep`);
* `klComparable_P1L2`: `KLComparable M` for a Part 1 model whose representation is `C.toRep` (`F1pt` = the spectrum of
  `I + ΠR_{u,η}Π` for the square-root `L²` representation `C.l2Rep`) and whose atoms are the Gaussian ones:
  `kl₁ = KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))` (the divergence of `ass:ident`), `kl₂ = C.klM`,
  `trE2 = tr(Eₙ(u)²)`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean
  GaussianLean.L2Compression Set

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Type*} [MeasurableSpace X]

/-- **Both divergences against `tr(E²)` in the coordinates of an `L²` representation** (`kl_both_bounds_of_rep` with
`L2Rep` in place of `FinRep`). -/
theorem kl_both_bounds_of_l2 (C : CovData m q N) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i, a ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u C.η₀)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u C.η₀)).eigenvalues i ≤ b) :
    let T := (R.Eη n u C.η₀ * R.Eη n u C.η₀).trace
    0 ≤ T ∧
    T / (2 * (Real.sqrt b + 1) ^ 2) ≤ (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal ∧
    (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal ≤ T / (2 * a) ∧
    T / (2 * (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2)) ≤ C.klM n u C.η₀ ∧
    C.klM n u C.η₀ ≤ T / (2 * (a ^ 2 * b⁻¹)) := by
  intro T
  obtain ⟨hQ, e⟩ := C.Ef_eq_cj_l2 hW hη n u C.η₀
  set S := R.Eη n u C.η₀
  have hS : S.IsHermitian := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u C.η₀)
  have hTE : (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace = T := by rw [e, trace_mul_self_cj hQ]
  have hE : (C.Ef n u C.η₀).IsHermitian := by
    rw [e]
    have : (cj (C.wh n C.η₀ * V n) S)ᵀ = cj (C.wh n C.η₀ * V n) S := by
      have hST : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.eq
      rw [cj_transpose, hST]
    exact this
  have hEe : ∀ i, a ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ b := by
    intro i
    have hcS : (cj (C.wh n C.η₀ * V n) S).IsHermitian := e ▸ hE
    have key := eigen_one_add_cj hQ hS hcS h
    have : ∀ (Y : Matrix (Fin (m n)) (Fin (m n)) ℝ) (hY : Y.IsHermitian), Y = cj (C.wh n C.η₀ * V n) S →
        ∀ j, a ≤ 1 + hY.eigenvalues j ∧ 1 + hY.eigenvalues j ≤ b := by
      rintro Y hY rfl; exact key
    exact this _ hE e i
  have hT0 : 0 ≤ T := by
    show 0 ≤ (S * S).trace
    rw [AsymptoticStats.trace_mul_self_eq_sum_sq hS]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hfw := C.toReal_klDiv_forward_bounds n u hE ha hEe
  rw [hTE] at hfw
  have hkl : C.klM n u C.η₀ = klPart S := C.klM_eq_klPart_l2Mat hW hη n u C.η₀
  refine ⟨hT0, ?_, ?_, ?_, ?_⟩
  · calc T / (2 * (Real.sqrt b + 1) ^ 2) = (1 / 2) * T / (Real.sqrt b + 1) ^ 2 := by
          rw [one_div_mul_eq_div, div_div]
      _ ≤ _ := hfw.1
  · calc _ ≤ (1 / 2) * T / a := hfw.2
      _ = T / (2 * a) := by rw [one_div_mul_eq_div, div_div]
  · rw [hkl]; exact klPart_ge_of_eigen hS ha h
  · rw [hkl]; exact klPart_le_of_eigen hS ha h

end Generic

section P1

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`KLComparable` for a Part 1 model on the `L²` route with the Gaussian atoms**: `M.R = C.toRep …` (so `F1pt` is
the spectrum of `I + ΠR_{u,η}Π` for `C.l2Rep Wh DrE D2rE 0`), `M.E.η₀ = C.η0`, `kl₁` the Gaussian
`KL(P_{u,η₀} ‖ P₀)`, `kl₂ = C.klM`, `trE2 = tr(Eₙ(u)²)`. Constants as in `klComparable_of_gaussian`. -/
theorem klComparable_P1L2 (C : P1CovData q N d) {hx : ∀ n, Function.Injective (C.x n)}
    {hpos : ∀ n u η ω, 0 < C.F n u η ω} {Wh : C.Whitening}
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Δ : ℕ → Fin q → ℝ} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
    {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)
    (hR : M.R = C.toRep Wh DrE D2rE Δ m Cs 𝒰 Hs kl₁ kl₂) (hη : M.E.η₀ = C.η0)
    (hkl₁ : ∀ n u, kl₁ n u = (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η0))
        (multivariateGaussian 0 (C.Sig n 0 C.η0))).toReal)
    (hkl₂ : ∀ n u, kl₂ n u = (C.toCovData hx hpos DrE).klM n u C.η0)
    (htr : ∀ n u, M.trE2 n u = ((C.l2Rep Wh DrE D2rE 0).Eη n u C.η0 * (C.l2Rep Wh DrE D2rE 0).Eη n u C.η0).trace) :
    KLComparable M := by
  intro c₁ C₁ hc₁
  set b := max C₁ c₁
  have hb : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set l₁ := 1 / (2 * (Real.sqrt b + 1) ^ 2)
  set l₂ := 1 / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2))
  set u₁ := 1 / (2 * c₁)
  set u₂ := 1 / (2 * (c₁ ^ 2 * b⁻¹))
  have hl₁ : 0 < l₁ := by positivity
  have hl₂ : 0 < l₂ := by positivity
  have hu₁ : 0 < u₁ := by positivity
  refine ⟨min l₁ l₂, max u₁ u₂, lt_min hl₁ hl₂, lt_of_lt_of_le hu₁ (le_max_left _ _), fun n u hF => ?_⟩
  rw [hR, hη] at hF
  have h' : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := (C.l2Rep Wh DrE D2rE 0).ν n) ((C.l2Rep Wh DrE D2rE 0).φ n)
        ((C.l2Rep Wh DrE D2rE 0).r n u (C.toCovData hx hpos DrE).η₀)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := (C.l2Rep Wh DrE D2rE 0).ν n) ((C.l2Rep Wh DrE D2rE 0).φ n)
        ((C.l2Rep Wh DrE D2rE 0).r n u (C.toCovData hx hpos DrE).η₀)).eigenvalues i ≤ b :=
    fun i => ⟨(hF i).1, (hF i).2.trans (le_max_left _ _)⟩
  obtain ⟨hT0, h1, h2, h3, h4⟩ := kl_both_bounds_of_l2 (C.toCovData hx hpos DrE)
    (C.l2Rep_whitens (Wh := Wh) DrE D2rE 0) rfl n u hc₁ h'
  have eη : (C.toCovData hx hpos DrE).η₀ = C.η0 := rfl
  have eS : (C.toCovData hx hpos DrE).Sig = C.Sig := rfl
  simp only [eη, eS] at hT0 h1 h2 h3 h4
  set T := ((C.l2Rep Wh DrE D2rE 0).Eη n u C.η0 * (C.l2Rep Wh DrE D2rE 0).Eη n u C.η0).trace
  have hk1 : M.R.kl₁ n u = kl₁ n u := by rw [hR]; rfl
  have hk2 : M.R.kl₂ n u = kl₂ n u := by rw [hR]; rfl
  rw [htr, hk1, hk2, hkl₁, hkl₂]
  have e1 : T / (2 * (Real.sqrt b + 1) ^ 2) = l₁ * T := by simp only [l₁]; ring
  have e2 : T / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2)) = l₂ * T := by simp only [l₂]; ring
  have e3 : T / (2 * c₁) = u₁ * T := by simp only [u₁]; ring
  have e4 : T / (2 * (c₁ ^ 2 * b⁻¹)) = u₂ * T := by simp only [u₂]; ring
  rw [e1] at h1; rw [e3] at h2; rw [e2] at h3; rw [e4] at h4
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT0) h1,
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0),
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hT0) h3,
    h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0)⟩

end P1

end MLEJets.Bridge
