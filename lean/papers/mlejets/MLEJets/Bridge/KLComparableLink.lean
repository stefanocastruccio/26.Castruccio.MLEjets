import MLEJets.Bridge.ConcreteLinks
import AsymptoticStats.ContiguityEigen

/-!
# `KLComparable` (`lem:kl-main`(a), `lem:tr-kl`) discharged on the Gaussian experiment

The named hypothesis `KLComparable M` of `MLEJets.Skeleton.Part1` (input L7 of `INPUTS_mlejets.md`) says that both
divergences `kl₁ = KL(P_{u,η₀} ‖ P₀)` and `kl₂ = KL(P₀ ‖ P_{u,η₀})` are between constant multiples of
`tr(E_u²) = ‖Π r_{u,η₀} Π‖²_HS` whenever the spectrum of `I + E_u` lies in `[c₁, C₁]`. Here it is proved for every
Part 1 model whose atoms are the Gaussian ones:

* `F1pt` at `(u, η₀)` is the spectrum of `I + Φᵀdiag(r_{u,η₀})Φ` in `[c₁, C₁]` (the field `f1` of `AllMatches`);
* `kl₁` is Mathlib's `klDiv (N(0,Σₙ(u,η₀))) (N(0,Σₙ(0,η₀)))`, `kl₂` the Gaussian divergence `C.klM` (`= KL(P₀ ‖ P_u)`,
  `CovData.toReal_klDiv_eq_klM`);
* `trE2 n u = tr(Eₙ(u)²)` with `Eₙ(u) = Φᵀdiag(r_{u,η₀})Φ` (`FinRep.E`);
* the representation `F` whitens `Σ` (`PaperHyp0`).

Proof: `Σ₀^{-1/2}Σₙ(u,η₀)Σ₀^{-1/2} - I = Q Eₙ(u) Qᵀ` with `Q` orthogonal (`CovData.Ef_eq_cj`), so the spectrum and
`tr(E²)` are those of `Eₙ(u)` (`eigen_one_add_cj`, `trace_mul_self_cj`); then `klPart_ge_of_eigen`,
`klPart_le_of_eigen` for `kl₂` and the library's `klDiv_multivariateGaussian_comparable` (in an eigenbasis of the
whitened perturbation) for `kl₁`. All class 1.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

/-- **Spectral bounds are invariant under orthogonal conjugation**: if every eigenvalue of `I + S` lies in `[a, b]`
and `Q` is orthogonal, every eigenvalue of `I + QSQᵀ` lies in `[a, b]`. -/
theorem eigen_one_add_cj {k : ℕ} {Q S : Matrix (Fin k) (Fin k) ℝ} (hQ : IsOrth Q) (hS : S.IsHermitian)
    (hcS : (cj Q S).IsHermitian) {a b : ℝ} (h : ∀ i, a ≤ 1 + hS.eigenvalues i ∧ 1 + hS.eigenvalues i ≤ b) (i : Fin k) :
    a ≤ 1 + hcS.eigenvalues i ∧ 1 + hcS.eigenvalues i ≤ b := by
  refine AsymptoticStats.eigenvalues_one_add_mem_of_quad hcS (fun x => ?_) i
  have e : (1 : Matrix (Fin k) (Fin k) ℝ) + cj Q S = cj Q (1 + S) := by rw [cj_add, cj_one hQ]
  rw [e, dotProduct_cj_mulVec, ← dotProduct_transpose_mulVec_self hQ x]
  exact quad_of_eigen hS h (Qᵀ *ᵥ x)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- **Forward divergence in eigenvalue form**: if every eigenvalue of `I + Eₙ(u,η₀)` (whitened perturbation of `C`)
lies in `[a, b]`, `a > 0`, then `KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))` is between `½tr(E²)/(√b+1)²` and `½tr(E²)/a`. -/
theorem CovData.toReal_klDiv_forward_bounds (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ)
    (hE : (C.Ef n u C.η₀).IsHermitian) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i, a ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ b) :
    (1 / 2) * (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace / (Real.sqrt b + 1) ^ 2 ≤
        (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
          (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal ∧
      (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
          (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal ≤
        (1 / 2) * (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace / a := by
  obtain ⟨hEq, hVV⟩ := real_spectral _ hE
  set V : Matrix (Fin (m n)) (Fin (m n)) ℝ := (hE.eigenvectorUnitary : Matrix (Fin (m n)) (Fin (m n)) ℝ)
  set W := C.wh n C.η₀
  set B := Vᵀ * W
  have hcj : ∀ S : Matrix (Fin (m n)) (Fin (m n)) ℝ, B * S * Bᵀ = Vᵀ * (W * S * Wᵀ) * V := fun S => by
    simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hB0 : B * C.Sig n 0 C.η₀ * Bᵀ = 1 := by
    rw [hcj, C.wh_whiten, Matrix.mul_one, hVV]
  have hB1 : B * C.Sig n u C.η₀ * Bᵀ = diagonal (fun i => 1 + hE.eigenvalues i) := by
    have h1 : W * C.Sig n u C.η₀ * Wᵀ = 1 + C.Ef n u C.η₀ := by simp [W, CovData.Ef]
    have h2 : Vᵀ * (V * diagonal (fun i => hE.eigenvalues i) * Vᵀ) * V =
        (Vᵀ * V) * diagonal (fun i => hE.eigenvalues i) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
    rw [hcj, h1]
    conv_lhs => rw [hEq]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV, h2, hVV, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have hBu : IsUnit B := by
    refine (Matrix.isUnit_iff_isUnit_det B).2 ?_
    rw [det_mul]
    refine IsUnit.mul ?_ (C.isUnit_det_wh n C.η₀)
    have h := congrArg det hVV
    rw [det_mul, det_one] at h
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  have hcmp := klDiv_multivariateGaussian_comparable _ _ B (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u C.η₀) hBu
    (fun i => 1 + hE.eigenvalues i) ha h hB0 hB1
  have htr : ∑ i, ((1 + hE.eigenvalues i) - 1) ^ 2 = (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace := by
    rw [AsymptoticStats.trace_mul_self_eq_sum_sq hE]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [htr] at hcmp
  exact ⟨hcmp.1, hcmp.2.1⟩

/-- **Both divergences against `tr(E²)` in the coordinates of a representation** `F` of `C` (`PaperHyp0`): if every
eigenvalue of `I + Φᵀdiag(r_{u,η₀})Φ` lies in `[a, b]`, `0 < a`, then with `T = tr(Eₙ(u)²)`,
`T/(2(√b+1)²) ≤ KL(P_u ‖ P₀) ≤ T/(2a)` and `T/(2b²(√(1/a)+1)²) ≤ KL(P₀ ‖ P_u) ≤ T/(2a²b⁻¹)`. -/
theorem kl_both_bounds_of_rep (C : CovData m q N) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i, a ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u C.η₀)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u C.η₀)).eigenvalues i ≤ b) :
    let T := (F.E n u * F.E n u).trace
    0 ≤ T ∧
    T / (2 * (Real.sqrt b + 1) ^ 2) ≤ (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal ∧
    (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal ≤ T / (2 * a) ∧
    T / (2 * (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2)) ≤ C.klM n u C.η₀ ∧
    C.klM n u C.η₀ ≤ T / (2 * (a ^ 2 * b⁻¹)) := by
  intro T
  obtain ⟨hQ, e⟩ := C.Ef_eq_cj hW hη n u C.η₀
  set S := symMat (F.Φ n) (F.r n u C.η₀)
  have hS := symMat_isHermitian (F.Φ n) (F.r n u C.η₀)
  have hT : T = (S * S).trace := by simp only [T, FinRep.E, hη, S]
  have hTE : (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace = T := by rw [e, trace_mul_self_cj hQ, hT]
  have hE : (C.Ef n u C.η₀).IsHermitian := by
    rw [e]
    have : (cj (C.wh n C.η₀ * V n) S)ᵀ = cj (C.wh n C.η₀ * V n) S := by
      rw [cj_transpose, symMat_transpose]
    exact this
  have hEe : ∀ i, a ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ b := by
    intro i
    have hcS : (cj (C.wh n C.η₀ * V n) S).IsHermitian := e ▸ hE
    have key := eigen_one_add_cj hQ hS hcS h
    -- transport along `e`
    have : ∀ (X : Matrix (Fin (m n)) (Fin (m n)) ℝ) (hX : X.IsHermitian), X = cj (C.wh n C.η₀ * V n) S →
        ∀ j, a ≤ 1 + hX.eigenvalues j ∧ 1 + hX.eigenvalues j ≤ b := by
      rintro X hX rfl; exact key
    exact this _ hE e i
  have hT0 : 0 ≤ T := by
    rw [hT, AsymptoticStats.trace_mul_self_eq_sum_sq hS]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hfw := C.toReal_klDiv_forward_bounds n u hE ha hEe
  rw [hTE] at hfw
  have hkl : C.klM n u C.η₀ = klPart S := by rw [C.klM_eq_klPart_symMat hW hη]
  refine ⟨hT0, ?_, ?_, ?_, ?_⟩
  · calc T / (2 * (Real.sqrt b + 1) ^ 2) = (1 / 2) * T / (Real.sqrt b + 1) ^ 2 := by
          rw [one_div_mul_eq_div, div_div]
      _ ≤ _ := hfw.1
  · calc _ ≤ (1 / 2) * T / a := hfw.2
      _ = T / (2 * a) := by rw [one_div_mul_eq_div, div_div]
  · rw [hkl, hT]; exact klPart_ge_of_eigen hS ha h
  · rw [hkl, hT]; exact klPart_le_of_eigen hS ha h

/-- **`KLComparable` holds for a Part 1 model with the Gaussian atoms** (input L7 discharged): `F1pt` at `(u, η₀)` is the spectral condition for `I + Φᵀdiag(r_{u,η₀})Φ` (as in `AllMatches.f1`),
`kl₁ = KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))`, `kl₂ = C.klM` (`AllMatches.kl₂_eq`), `trE2 = tr(Eₙ(u)²)`, and `F`
represents `C` (`PaperHyp0`). Constants: with `b = max C₁ c₁`, `c' = min{1/(2(√b+1)²), 1/(2b²(√(1/c₁)+1)²)}` and
`C' = max{1/(2c₁), b/(2c₁²)}`. -/
theorem klComparable_of_gaussian {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    (M : Model Ω q N d) (C : CovData m q N) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V)
    (hf1 : ∀ (c C' : ℝ) n u, M.R.F1pt c C' n u M.E.η₀ → ∀ i : Fin (m n),
      c ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u C.η₀)).eigenvalues i ∧
        1 + (symMat_isHermitian (F.Φ n) (F.r n u C.η₀)).eigenvalues i ≤ C')
    (hkl₁ : ∀ n u, M.R.kl₁ n u = (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal)
    (hkl₂ : ∀ n u, M.R.kl₂ n u = C.klM n u C.η₀)
    (htr : ∀ n u, M.trE2 n u = (F.E n u * F.E n u).trace) : KLComparable M := by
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
  have h := hf1 c₁ C₁ n u hF
  have h' : ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u C.η₀)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u C.η₀)).eigenvalues i ≤ b :=
    fun i => ⟨(h i).1, (h i).2.trans (le_max_left _ _)⟩
  obtain ⟨hT0, h1, h2, h3, h4⟩ := kl_both_bounds_of_rep C h0.whitens h0.η₀_eq n u hc₁ h'
  set T := (F.E n u * F.E n u).trace
  rw [htr, hkl₁, hkl₂]
  have e1 : T / (2 * (Real.sqrt b + 1) ^ 2) = l₁ * T := by simp only [l₁]; ring
  have e2 : T / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2)) = l₂ * T := by simp only [l₂]; ring
  have e3 : T / (2 * c₁) = u₁ * T := by simp only [u₁]; ring
  have e4 : T / (2 * (c₁ ^ 2 * b⁻¹)) = u₂ * T := by simp only [u₂]; ring
  rw [e1] at h1; rw [e3] at h2; rw [e2] at h3; rw [e4] at h4
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT0) h1,
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0),
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hT0) h3,
    h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0)⟩

/-! ### `KLComparable` from the links of the Gaussian experiment, and `thm:genmle`(b) without it -/

section Wiring

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : CovData m q N}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d)

/-- **`KLComparable` from the Gaussian links**: `IsCovExper`, `PaperHyp0`, `AllMatches` (which gives the meaning of
`F1pt` and of `kl₂`), and the meaning of the remaining atoms `kl₁ = KL(P_{u,η₀} ‖ P₀)` and `trE2 = tr(Eₙ(u)²)`. -/
theorem klComparable_of_allMatches (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hA : AllMatches M.E M.R C F)
    (hkl₁ : ∀ n u, M.R.kl₁ n u = (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal)
    (htr : ∀ n u, M.trE2 n u = (F.E n u * F.E n u).trace) : KLComparable M :=
  klComparable_of_gaussian M C h0 (fun c C' n u hF i => by
      have := hA.f1 c C' n u M.E.η₀ hF i
      rwa [hX.η₀_eq] at this)
    hkl₁ hA.kl₂_eq htr

/-- **`thm:genmle`(b)** (also `thm:gdmle`, MLE part of `thm:gdperiodic`) for the Gaussian experiment, as
`genmle_b_paper` with the named hypothesis `KLComparable` replaced by the meaning of the atoms `kl₁`, `trE2`. -/
theorem genmle_b_paper_kl [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] (hX : IsCovExper M.E C)
    (h0 : PaperHyp0 C F V) (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F)
    (hkl₁ : ∀ n u, M.R.kl₁ n u = (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal)
    (htr : ∀ n u, M.trE2 n u = (F.E n u * F.E n u).trace)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_paper M hX h0 hM hA hV (klComparable_of_allMatches M hX h0 hA hkl₁ htr) hF hΓ hΔ hpsd hJ hel hsc hinfo
    hid hH' hFH hηs

/-- **`thm:genmle`(b) chain with `Norming` supplied**, without `KLComparable` (as `genmle_b_of_norming_paper`). -/
theorem genmle_b_of_norming_paper_kl [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F)
    (hkl₁ : ∀ n u, M.R.kl₁ n u = (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀))).toReal)
    (htr : ∀ n u, M.trE2 n u = (F.E n u * F.E n u).trace)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_of_norming_paper M hX h0 hM hA hV (klComparable_of_allMatches M hX h0 hA hkl₁ htr) hF hel hsc hnorm
    hid hH' hFH hηs

end Wiring

end MLEJets.Bridge
