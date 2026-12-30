import MLEJets.Bridge.P1TruncVerify
import MLEJets.KLIdent
import GaussianLean.Matrices.WhitenedTrace
import GaussianLean.Traces.GramChristoffel

/-!
# (K) for the Part 1 `L²` representation: `prop:kl-ID`(a),(b) without noise, truncated

`supp/tool_kl.tex`, `prop:kl-ID`(a) (noiseless) and (b) (truncation), and `lem:kl-main`(a) (comparability of the
divergences with `tr(E²)` under a spectral bracket), for the noiseless Part 1 covariance data on an arbitrary design
(`P1CovData`, `Σₙ(u,η) = W(I + Eₙ(u,η))Wᵀ`, `Eₙ = ΠrΠ` in the `L²(f₀dω)` representation):

* `specFun_const`, **`quad_bracket_of_eig`** (general): the spectrum of `I + E` in `[c, C]` (`c > 0`) gives
  `(c/2)|y|² ≤ yᵀ(I+E)y ≤ 2C|y|²`;
* `Sig_eq_whiten`, `quad_Sig`, `trace_inv_whiten_sq`: `Σₙ(u,η) = W(I+E)Wᵀ`, `xᵀΣx = (Wᵀx)ᵀ(I+E)(Wᵀx)`,
  `tr((Σ₀⁻¹Σ_u − I)²) = tr(E²)`;
* **`kl_lower_of_trace`** (`lem:kl-main`(a) + `prop:kl-ID`(a)): from the spectral bracket of `I + Eₙ(u)` on `Uₙ` and
  `tr(Eₙ(u)²) ≥ c|u|² − C` on `Uₙ`, both Gaussian divergences are `≥ c'|u|² − C'` on `Uₙ`;
* `trace_sq_add_ge` (general): `tr((A+B)²) ≥ ½tr(A²) − tr(B²)` for symmetric `A`, `B`;
* `l2Mat_add_fst`, **`trace_sq_trunc`** (`prop:kl-ID`(b), `L²` form): `tr(E(r)²) ≥ ½tr(E(r^≤)²) − ∫(r − r^≤)²dμ_T`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open AsymptoticStats
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section General

variable {k : ℕ}

/-- `f(E)` for a constant `f ≡ a` is `a • I`. -/
theorem specFun_const {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) (a : ℝ) :
    specFun hE (fun _ => a) = a • 1 := by
  have h := specFun_one hE
  simp only [specFun] at h ⊢
  rw [show (diagonal fun _ : Fin k => a) = a • diagonal (fun _ : Fin k => (1:ℝ)) by
    rw [← diagonal_smul]; congr 1; funext i; simp]
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- **Spectrum to quadratic form**: if the eigenvalues of `I + E` lie in `[c, C]`, `c > 0`, then
`(c/2)|y|² ≤ yᵀ(I+E)y ≤ 2C|y|²`. -/
theorem quad_bracket_of_eig {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c C : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) (y : Fin k → ℝ) :
    c / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 + E) *ᵥ y) ∧ y ⬝ᵥ ((1 + E) *ᵥ y) ≤ 2 * C * (y ⬝ᵥ y) := by
  have hone := one_add_eq_specFun hE
  have hlo : (specFun hE (fun t => 1 + t - c / 2)).PosDef :=
    posDef_specFun hE fun i => by linarith [(h i).1]
  have hhi : (specFun hE (fun t => 2 * C - (1 + t))).PosDef :=
    posDef_specFun hE fun i => by linarith [(h i).1, (h i).2]
  have e1 : specFun hE (fun t => 1 + t - c / 2) = (1 + E) - (c / 2) • 1 := by
    rw [hone, ← specFun_const hE (c / 2), specFun_sub]
  have e2 : specFun hE (fun t => 2 * C - (1 + t)) = (2 * C) • 1 - (1 + E) := by
    rw [hone, ← specFun_const hE (2 * C), specFun_sub]
  have q1 := hlo.posSemidef.dotProduct_mulVec_nonneg y
  have q2 := hhi.posSemidef.dotProduct_mulVec_nonneg y
  rw [e1] at q1
  rw [e2] at q2
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at q1 q2
  constructor <;> linarith

/-- `tr((A+B)²) ≥ ½tr(A²) − tr(B²)` for symmetric `A`, `B`. -/
theorem trace_sq_add_ge {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (1 / 2) * (A * A).trace - (B * B).trace ≤ ((A + B) * (A + B)).trace := by
  rw [trace_mul_self_eq_sum_entries_sq hA, trace_mul_self_eq_sum_entries_sq hB,
    trace_mul_self_eq_sum_entries_sq (hA.add hB), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j + 2 * B i j)]

end General

namespace P1CovData

variable {q : ℕ} {N : Type*} {d : ℕ} {C : P1CovData q N d}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Eₙ(u,η) = ΠrΠ` in the coordinates of the whitened basis. -/
noncomputable def Emat (Wh : C.Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n u η p.1)

lemma Emat_isHermitian (Wh : C.Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) : (Emat Wh n u η).IsHermitian :=
  l2Mat_isHermitian _ _

/-- **Whitening**: `Σₙ(u,η) = W(I + Eₙ(u,η))Wᵀ`. -/
theorem Sig_eq_whiten (Wh : C.Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    C.Sig n u η = Wh.W n * (1 + Emat Wh n u η) * (Wh.W n)ᵀ := by
  have h := ((l2Rep_whitens (C := C) (Wh := Wh) 0 0 0) n).2.2 u η
  have hu := Wh.unit n
  have hut : IsUnit (Wh.W n)ᵀ.det := by rw [det_transpose]; exact hu
  rw [← show (C.l2Rep Wh 0 0 0).Eη n u η = Emat Wh n u η from rfl, ← h]
  rw [transpose_nonsing_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
    Matrix.mul_assoc, nonsing_inv_mul _ hut, Matrix.mul_one]

/-- `xᵀΣₙ(u,η)x = (Wᵀx)ᵀ(I+E)(Wᵀx)`. -/
theorem quad_Sig (Wh : C.Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) (x : Fin (C.K n) → ℝ) :
    x ⬝ᵥ (C.Sig n u η *ᵥ x) = ((Wh.W n)ᵀ *ᵥ x) ⬝ᵥ ((1 + Emat Wh n u η) *ᵥ ((Wh.W n)ᵀ *ᵥ x)) := by
  rw [Sig_eq_whiten Wh, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- `Σₙ(0,η₀) = WWᵀ`, so `xᵀΣ₀x = |Wᵀx|²`. -/
theorem quad_Sig0 (Wh : C.Whitening) (n : ℕ) (x : Fin (C.K n) → ℝ) :
    x ⬝ᵥ (C.Sig n 0 C.η0 *ᵥ x) = ((Wh.W n)ᵀ *ᵥ x) ⬝ᵥ ((Wh.W n)ᵀ *ᵥ x) := by
  rw [← Wh.eq n, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- `tr((Σ₀⁻¹Σ_u − I)²) = tr(E²)`. -/
theorem trace_inv_whiten_sq (Wh : C.Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (((C.Sig n 0 C.η0)⁻¹ * C.Sig n u η - 1) * ((C.Sig n 0 C.η0)⁻¹ * C.Sig n u η - 1)).trace =
      (Emat Wh n u η * Emat Wh n u η).trace := by
  set W := Wh.W n
  set A := Emat Wh n u η
  have hu := Wh.unit n
  have hut : IsUnit Wᵀ.det := by rw [det_transpose]; exact hu
  have e : (C.Sig n 0 C.η0)⁻¹ * C.Sig n u η - 1 = Wᵀ⁻¹ * A * Wᵀ := by
    rw [← Wh.eq n, Sig_eq_whiten Wh, Matrix.mul_inv_rev]
    rw [show Wᵀ⁻¹ * W⁻¹ * (W * (1 + A) * Wᵀ) = Wᵀ⁻¹ * (W⁻¹ * W) * (1 + A) * Wᵀ by
      simp only [Matrix.mul_assoc]]
    rw [nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      nonsing_inv_mul _ hut]
    abel
  rw [e]
  rw [show Wᵀ⁻¹ * A * Wᵀ * (Wᵀ⁻¹ * A * Wᵀ) = Wᵀ⁻¹ * (A * (Wᵀ * Wᵀ⁻¹) * A) * Wᵀ by
    simp only [Matrix.mul_assoc]]
  rw [mul_nonsing_inv _ hut, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hut,
    Matrix.one_mul]

/-- **(K) from the trace lower bound** (`lem:kl-main`(a), `prop:kl-ID`(a) without noise): if the spectrum of
`I + Eₙ(u,η₀)` lies in `[c, C']` (`c > 0`) on `Uₙ` (this is (F1)) and `tr(Eₙ(u,η₀)²) ≥ c₁|u|² − C₁` on `Uₙ`, then both
Gaussian divergences `KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))` and `KL(N(0,Σₙ(0,η₀)) ‖ N(0,Σₙ(u,η₀)))` are
`≥ c'|u|² − C'` on `Uₙ` (distinct design points, positive spectral densities). -/
theorem kl_lower_of_trace (Wh : C.Whitening) (hx : ∀ n, Function.Injective (C.x n))
    (hFpos : ∀ n u η ω, 0 < C.F n u η ω) {U : ℕ → Set (Fin q → ℝ)}
    (hspec : ∃ c C' : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ i,
      c ≤ 1 + (Emat_isHermitian Wh n u C.η0).eigenvalues i ∧ 1 + (Emat_isHermitian Wh n u C.η0).eigenvalues i ≤ C')
    (htr : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c₁ * ‖u‖ ^ 2 - C₁ ≤ (Emat Wh n u C.η0 * Emat Wh n u C.η0).trace) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c' * ‖u‖ ^ 2 - C' ≤ (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 (C.Sig n u C.η0))
        (ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η0))).toReal ∧
      c' * ‖u‖ ^ 2 - C' ≤ (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η0))
        (ProbabilityTheory.multivariateGaussian 0 (C.Sig n u C.η0))).toReal := by
  obtain ⟨c, C', hc, hsp⟩ := hspec
  obtain ⟨c₁, C₁, hc₁, htr'⟩ := htr
  set m := (1 / 2) / max ((Real.sqrt (2 * C') + 1) ^ 2) ((2 * C') ^ 2 * (Real.sqrt (c / 2)⁻¹ + 1) ^ 2)
  have hm : 0 < m := by
    have : 0 < (Real.sqrt (2 * C') + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨m * c₁, m * C₁, by positivity, ?_⟩
  filter_upwards [hsp, htr'] with n h1 h2 u hu
  have hpd : ∀ v η, (C.Sig n v η).PosDef := fun v η =>
    GaussianLean.specCov_posDef (hx n) (C.F_int n v η) (hFpos n v η)
  have hbr : ∀ x, c / 2 * (x ⬝ᵥ (C.Sig n 0 C.η0 *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u C.η0 *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u C.η0 *ᵥ x) ≤ 2 * C' * (x ⬝ᵥ (C.Sig n 0 C.η0 *ᵥ x)) := fun x => by
    rw [quad_Sig0 Wh, quad_Sig Wh]
    exact quad_bracket_of_eig (Emat_isHermitian Wh n u C.η0) hc (h1 u hu) _
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ := exists_whiten_diag_bracket (hpd 0 C.η0) (hpd u C.η0) hbr
  have hT : c₁ * ‖u‖ ^ 2 - C₁ ≤ ∑ i, (lam i - 1) ^ 2 := by
    rw [hsum, trace_inv_whiten_sq Wh]; exact h2 u hu
  have := GaussianLean.R1.kl_ID_klDiv (C.Sig n 0 C.η0) (C.Sig n u C.η0) B (hpd 0 C.η0) (hpd u C.η0) hB lam
    (by linarith : 0 < c / 2) hlam hB0 hB1 hT
  simpa [m, mul_assoc] using this

/-- `E(g + h) = E(g) + E(h)` for symbols with `|g|D_n, |h|D_n ∈ L¹`. -/
theorem l2Mat_add_fst (Wh : C.Whitening) (n : ℕ) {g h : E → ℝ} (hgm : Measurable g) (hhm : Measurable h)
    (hgi : Integrable (fun ω => |g ω| * C.gD n ω)) (hhi : Integrable (fun ω => |h ω| * C.gD n ω)) :
    l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1 + h p.1) =
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) +
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => h p.1) := by
  have hφ := (C.l2Rep Wh 0 0 0).ortho n
  have hgi' := integrable_fst_mul_chrW Wh n hgm.abs.aestronglyMeasurable hgi
  have hhi' := integrable_fst_mul_chrW Wh n hhm.abs.aestronglyMeasurable hhi
  ext i l
  simp only [l2Mat, of_apply, Matrix.add_apply, add_mul]
  exact integral_add (integrable_symb_mul_basis hφ (hgm.comp measurable_fst).aestronglyMeasurable hgi' i l)
    (integrable_symb_mul_basis hφ (hhm.comp measurable_fst).aestronglyMeasurable hhi' i l)

/-- **`prop:kl-ID`(b), `L²` form (truncation)**: `tr(E(g+h)²) ≥ ½tr(E(g)²) − ∫h²dμ_T` for symbols with
`|g|D_n, |h|D_n, h²D_n ∈ L¹` (`E(f) = ΠfΠ`). -/
theorem trace_sq_trunc (Wh : C.Whitening) (n : ℕ) {g h : E → ℝ} (hgm : Measurable g) (hhm : Measurable h)
    (hgi : Integrable (fun ω => |g ω| * C.gD n ω)) (hhi : Integrable (fun ω => |h ω| * C.gD n ω))
    (hh2 : Integrable (fun ω => h ω ^ 2 * C.gD n ω)) :
    (1 / 2) * (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) *
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)).trace -
      ∫ ω, h ω ^ 2 * C.gD n ω ≤
    (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1 + h p.1) *
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1 + h p.1)).trace := by
  have hφ := (C.l2Rep Wh 0 0 0).ortho n
  rw [l2Mat_add_fst Wh n hgm hhm hgi hhi]
  have hB : (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => h p.1) *
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => h p.1)).trace ≤
      ∫ ω, h ω ^ 2 * C.gD n ω := by
    have h2' := integrable_fst_mul_chrW Wh n (hhm.pow_const 2).aestronglyMeasurable hh2
    refine (trace_sq_l2Mat_le_of_sq hφ (hhm.comp measurable_fst).aestronglyMeasurable h2').trans (le_of_eq ?_)
    exact integral_fst_mul_chrW Wh n (hhm.pow_const 2).aestronglyMeasurable hh2
  have := trace_sq_add_ge (l2Mat_isHermitian (ν := csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
    (fun p => g p.1)) (l2Mat_isHermitian (ν := csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => h p.1))
  linarith

/-- **Truncation, `L²` form, for the symbol** `r = f_{u,η}/f₀ − 1` (`prop:kl-ID`(b)): for `r^≤ = r` on
`{|ω| ≤ A}` and `= c_p` beyond (any measurable `g` with this property), if `(r − c_p)²D_n` is integrable on
`{|ω| > A}`, then `tr(Eₙ(u,η)²) ≥ ½tr(E(r^≤)²) − ∫_{|ω|>A}(r − c_p)²dμ_T`. -/
theorem trace_ge_trunc (Wh : C.Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) (cp A : ℝ) {g : E → ℝ}
    (hgm : Measurable g) (hgin : ∀ ω : E, ‖ω‖ ≤ A → g ω = C.rE n u η ω) (hgout : ∀ ω : E, A < ‖ω‖ → g ω = cp)
    (hint : IntegrableOn (fun ω => (C.rE n u η ω - cp) ^ 2 * C.gD n ω) (Metric.closedBall (0 : E) A)ᶜ) :
    (1 / 2) * (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) *
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)).trace -
      ∫ ω in (Metric.closedBall (0 : E) A)ᶜ, (C.rE n u η ω - cp) ^ 2 * C.gD n ω ≤
    (Emat Wh n u η * Emat Wh n u η).trace := by
  have hS : MeasurableSet (Metric.closedBall (0 : E) A)ᶜ := measurableSet_closedBall.compl
  have hmem : ∀ ω : E, ω ∈ (Metric.closedBall (0 : E) A)ᶜ ↔ A < ‖ω‖ := fun ω => by simp
  have hrm := C.measurable_rE n u η
  have hhm : Measurable (fun ω => C.rE n u η ω - g ω) := hrm.sub hgm
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => gramDens_nonneg Wh n ω
  have hbase : Integrable (fun ω => (|C.rE n u η ω| + |cp|) * C.gD n ω) := by
    have h1 := (C.integrable_rE_mul_gD n u η).norm
    have h2 := (C.integrable_gD n).const_mul |cp|
    refine (h1.add h2).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hgD0 ω)]; ring
  have hle : ∀ ω, |g ω| ≤ |C.rE n u η ω| + |cp| := fun ω => by
    by_cases h : ‖ω‖ ≤ A
    · rw [hgin ω h]; linarith [abs_nonneg cp]
    · rw [hgout ω (lt_of_not_ge h)]; linarith [abs_nonneg (C.rE n u η ω)]
  have hh : ∀ ω, C.rE n u η ω - g ω =
      (Metric.closedBall (0 : E) A)ᶜ.indicator (fun ω => C.rE n u η ω - cp) ω := fun ω => by
    by_cases h : ‖ω‖ ≤ A
    · rw [hgin ω h, sub_self, indicator_of_notMem (by rw [hmem]; exact not_lt.2 h)]
    · rw [hgout ω (lt_of_not_ge h), indicator_of_mem ((hmem ω).2 (lt_of_not_ge h))]
  have hhle : ∀ ω, |C.rE n u η ω - g ω| ≤ |C.rE n u η ω| + |cp| := fun ω => by
    rw [hh]; by_cases hω : ω ∈ (Metric.closedBall (0 : E) A)ᶜ
    · rw [indicator_of_mem hω]; exact abs_sub _ _
    · rw [indicator_of_notMem hω, abs_zero]; positivity
  have hgi : Integrable (fun ω => |g ω| * C.gD n ω) :=
    hbase.mono' (hgm.abs.mul (C.measurable_gD n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hgD0 ω)]
        exact mul_le_mul_of_nonneg_right (hle ω) (hgD0 ω))
  have hhi : Integrable (fun ω => |C.rE n u η ω - g ω| * C.gD n ω) :=
    hbase.mono' (hhm.abs.mul (C.measurable_gD n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hgD0 ω)]
        exact mul_le_mul_of_nonneg_right (hhle ω) (hgD0 ω))
  have hh2e : (fun ω => (C.rE n u η ω - g ω) ^ 2 * C.gD n ω) =
      (Metric.closedBall (0 : E) A)ᶜ.indicator (fun ω => (C.rE n u η ω - cp) ^ 2 * C.gD n ω) := by
    funext ω; rw [hh]; by_cases hω : ω ∈ (Metric.closedBall (0 : E) A)ᶜ
    · rw [indicator_of_mem hω, indicator_of_mem hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]; ring
  have hh2 : Integrable (fun ω => (C.rE n u η ω - g ω) ^ 2 * C.gD n ω) := by
    rw [hh2e]; exact (integrable_indicator_iff hS).2 hint
  have key := trace_sq_trunc Wh n hgm hhm hgi hhi hh2
  have e1 : (fun p : E × Fin 2 => g p.1 + (C.rE n u η p.1 - g p.1)) = fun p => C.rE n u η p.1 := by
    funext p; ring
  rw [e1] at key
  have e2 : ∫ ω, (C.rE n u η ω - g ω) ^ 2 * C.gD n ω =
      ∫ ω in (Metric.closedBall (0 : E) A)ᶜ, (C.rE n u η ω - cp) ^ 2 * C.gD n ω := by
    rw [hh2e, integral_indicator hS]
  rw [e2] at key
  exact key

end P1CovData

end MLEJets.Bridge
