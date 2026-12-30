import MLEJets.Bridge.ComposeCore
import MLEJets.GaussianD1Core

/-!
# Step 1 of the proof of `thm:lk-main`(d), matrix level: `𝒦ₙ(u,η) ≥ c‖u‖² - C` from (F1), (K), (F3), (F5), (N)

The named hypothesis `LkKLMat` (`MLEJets.GaussianD1Rate`) asks for the quadratic growth of the Kullback–Leibler part
`𝒦ₙ(u,η) = CovData.klM n u η = ½(log det(I+E) - tr(E(I+E)⁻¹))`, `E = Eₙ(u,η)` the perturbation in the whitened
coordinates of the truth, on `Uₙ × H`. The paper (`source/tool_lik.tex`, proof of (d), Step 1) argues:
1. by (F1) and `lem:lk-quad`, `𝒦(u,η) ≥ c'‖E_{u,η}‖²_HS` (and `𝒦(u,η₀) ≤ C'‖E_{u,η₀}‖²_HS`);
2. `‖E_{u,η}‖²_HS ≥ ½‖E_{u,η₀}‖²_HS - ‖E_{u,η} - E_{u,η₀}‖²_HS`, and the last term is `≤ ‖R_{u,η} - R_{u,η₀}‖²_μ ≤ C`
   by (F3) and `lem:lk-bounds`(iv) (first-order (N) on `{u} × [η₀,η]`, (F5), `∫w'² dω < ∞`);
3. by (K) at `η₀`, `‖E_{u,η₀}‖²_HS ≥ (c‖u‖² - C)/C'` on `Uₙ`.
This file formalizes the three steps in the finite whitened representation `FinRep` of `ConditionsA`.

## Main results

* `klPart`, `klPart_eq_sum_phi`, `klPart_ge_of_eigen`, `klPart_le_of_eigen`: `½(log det(I+E) - tr(E(I+E)⁻¹))` is
  `½∑ φ((1+λᵢ)⁻¹)` and lies between constant multiples of `tr(E²)` when the `1+λᵢ` lie in `[a,b]`, `a > 0`
  (`lem:lk-quad`, via `phi_inv_comparable`);
* `klPart_cj`: invariance under orthogonal conjugation;
* `CovData.Ef_eq_cj`, `CovData.klM_eq_klPart_symMat`: `Eₙ(u,η) = Q(Φᵀdiag(r_{u,η})Φ)Qᵀ` with `Q = Σ₀^{-1/2}V`
  orthogonal, so `𝒦ₙ(u,η) = klPart(Φᵀdiag(r_{u,η})Φ)`;
* `FinRep.HN1on` (first-order (N) for `r` in `η`, on `𝒰ₙ × H`, finite form), `FinRep.abs_r_sub_le_of_HN1on`,
  `FinRep.sum_sq_mu_le_of_env`, `FinRep.trace_sq_sub_le`: step 2;
* `FinRep.SpecOn` ((F1), spectral part, finite form on `𝒰ₙ × H`);
* `FinRep.HC2on` (joint `C²`, the paper's (E)), `FinRep.HC2on.hC1on`;
* `FinRep.HC1on`, `FinRep.HNmixOn`, `FinRep.HN2on`: finite forms on `𝒰ₙ × H` of the joint `C¹` of `r` in `(u,η)`
  ((E)), of `|∂_{u_a}∂_η r| ≤ M_a w'` and of the second-order (N) `|∂²_η r| ≤ C w'` (read by `AllMatches.reg`; inputs
  of the Hilbert–Schmidt analysis of `LkSupMatWithin`);
* `klM_lower_of_fin`: **Step 1 in matrix form** (the conclusion of `LkKLMat` from the finite hypotheses).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Matrix Filter Topology Set GaussianLean
open AsymptoticStats (specFun one_add_eq_specFun det_specFun mul_inv_one_add_eq_specFun trace_specFun
  trace_mul_self_eq_sum_sq)

/-! ### The Kullback–Leibler part in eigenvalue form -/

section KLPart

variable {k : ℕ}

/-- `klPart E = ½(log det(I+E) - tr(E(I+E)⁻¹))` (`= KL(N(0,I) ‖ N(0,I+E))`, `lem:lk-quad`). -/
noncomputable def klPart (E : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (1 / 2) * (Real.log (1 + E).det - (E * (1 + E)⁻¹).trace)

/-- `klM` is `klPart` of the whitened perturbation (definitional). -/
lemma CovData.klM_eq_klPart {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    C.klM n u η = klPart (C.Ef n u η) := rfl

/-- **Eigenvalue form**: if `1 + λᵢ > 0`, `klPart E = ½ ∑ φ((1+λᵢ)⁻¹)`, `φ(x) = x - 1 - log x`. -/
theorem klPart_eq_sum_phi {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian)
    (hpos : ∀ i, 0 < 1 + hE.eigenvalues i) :
    klPart E = (1 / 2) * ∑ i, phi ((1 + hE.eigenvalues i)⁻¹) := by
  have hne : ∀ i, 1 + hE.eigenvalues i ≠ 0 := fun i => (hpos i).ne'
  have hdet : (1 + E).det = ∏ i, (1 + hE.eigenvalues i) := by
    rw [one_add_eq_specFun hE, det_specFun]
  have htr : (E * (1 + E)⁻¹).trace = ∑ i, hE.eigenvalues i / (1 + hE.eigenvalues i) := by
    rw [mul_inv_one_add_eq_specFun hE hne, trace_specFun]
  rw [klPart, hdet, htr, Real.log_prod (fun i _ => hne i), ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hpos i
  simp only [phi, Real.log_inv]
  field_simp
  ring

/-- **Lower bound** (`lem:lk-quad`): if `a ≤ 1 + λᵢ ≤ b`, `a > 0`, then
`klPart E ≥ tr(E²) / (2 b² (√(1/a) + 1)²)`. -/
theorem klPart_ge_of_eigen {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i, a ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ b) :
    (E * E).trace / (2 * (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2)) ≤ klPart E := by
  rw [klPart_eq_sum_phi hE fun i => lt_of_lt_of_le ha (h i).1, trace_mul_self_eq_sum_sq hE,
    mul_comm 2, ← div_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := (phi_inv_comparable ha (h i).1 (h i).2).1
  simp only [add_sub_cancel_left] at this
  linarith

/-- **Upper bound** (`lem:lk-quad`): if `a ≤ 1 + λᵢ ≤ b`, `a > 0`, then `klPart E ≤ tr(E²) / (2 a² b⁻¹)`. -/
theorem klPart_le_of_eigen {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i, a ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ b) :
    klPart E ≤ (E * E).trace / (2 * (a ^ 2 * b⁻¹)) := by
  rw [klPart_eq_sum_phi hE fun i => lt_of_lt_of_le ha (h i).1, trace_mul_self_eq_sum_sq hE,
    mul_comm 2, ← div_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := (phi_inv_comparable ha (h i).1 (h i).2).2
  simp only [add_sub_cancel_left] at this
  linarith

/-- `det(QAQᵀ) = det A` for orthogonal `Q`. -/
lemma det_cj {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsOrth Q) (A : Matrix (Fin k) (Fin k) ℝ) :
    (cj Q A).det = A.det := by
  rw [cj, det_mul, det_mul, mul_comm (det Q), mul_assoc, ← det_mul, hQ.2, det_one, mul_one]

/-- **Orthogonal invariance**: `klPart (QSQᵀ) = klPart S`. -/
theorem klPart_cj {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsOrth Q) (S : Matrix (Fin k) (Fin k) ℝ) :
    klPart (cj Q S) = klPart S := by
  have h1 : 1 + cj Q S = cj Q (1 + S) := by rw [cj_add, cj_one hQ]
  rw [klPart, klPart, h1, det_cj hQ, cj_inv hQ, cj_mul hQ, trace_cj hQ]

end KLPart

/-! ### The whitened perturbation in the coordinates of a representation -/

section Rep

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- **`Eₙ(u,η) = Q(Φᵀdiag(r_{u,η})Φ)Qᵀ`** with `Q = Σ₀^{-1/2}Vₙ` orthogonal, when `F` represents `C` in the
coordinates of `Vₙ` (`F.WhitensCov C.Sig V`, `F.η₀ = C.η₀`). -/
theorem CovData.Ef_eq_cj (C : CovData m q N) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    IsOrth (C.wh n C.η₀ * V n) ∧
      C.Ef n u η = cj (C.wh n C.η₀ * V n) (symMat (F.Φ n) (F.r n u η)) := by
  have hV : V n * (V n)ᵀ = C.Sig n 0 C.η₀ := by rw [(hW n).2.1, hη]
  have hQ : IsOrth (C.wh n C.η₀ * V n) := isOrth_whiten (C.wh_whiten n C.η₀) hV
  refine ⟨hQ, ?_⟩
  have e := conj_cancel (B := C.wh n C.η₀) (hW n).1 (C.Sig n u η)
  rw [(hW n).2.2 u η] at e
  rw [CovData.Ef, ← e, show (C.wh n C.η₀ * V n) * (1 + symMat (F.Φ n) (F.r n u η)) * (C.wh n C.η₀ * V n)ᵀ =
    cj (C.wh n C.η₀ * V n) (1 + symMat (F.Φ n) (F.r n u η)) from rfl, cj_add, cj_one hQ]
  abel

/-- **`𝒦ₙ(u,η) = klPart(Φᵀdiag(r_{u,η})Φ)`** under the representation. -/
theorem CovData.klM_eq_klPart_symMat (C : CovData m q N) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ)
    (u : Fin q → ℝ) (η : N) : C.klM n u η = klPart (symMat (F.Φ n) (F.r n u η)) := by
  obtain ⟨hQ, e⟩ := C.Ef_eq_cj hW hη n u η
  rw [CovData.klM_eq_klPart, e, klPart_cj hQ]

end Rep

/-! ### Hilbert–Schmidt comparisons -/

section HS

variable {k : ℕ}

/-- `tr(X²) ≥ ½tr(Y²) - tr((X-Y)²)` for symmetric `X`, `Y` (`‖X+Y‖² ≥ ½‖X‖² - ‖Y‖²`). -/
lemma trace_sq_ge_half_sub {X Y : Matrix (Fin k) (Fin k) ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (Y * Y).trace / 2 - ((X - Y) * (X - Y)).trace ≤ (X * X).trace := by
  have hXY : (X - Y)ᵀ = X - Y := by rw [transpose_sub, hX, hY]
  have h := hs2_add_le X (Y - X)
  rw [add_sub_cancel, ← hs2_neg (Y - X), neg_sub, hs2_of_symm hX, hs2_of_symm hY, hs2_of_symm hXY] at h
  linarith

end HS

namespace FinRep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} (R : FinRep q N m)

set_option linter.unusedSectionVars false

/-- **(F1), spectral part, finite form on `𝒰ₙ × H`**: for all large `n`, the eigenvalues of
`I + Φᵀdiag(r_{u,η})Φ` lie in `[c₁, C₁]` for `u ∈ 𝒰ₙ`, `η ∈ H`. -/
def SpecOn (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (c₁ C₁ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
    c₁ ≤ 1 + (symMat_isHermitian (R.Φ n) (R.r n u η)).eigenvalues i ∧
      1 + (symMat_isHermitian (R.Φ n) (R.r n u η)).eigenvalues i ≤ C₁

/-- **First-order bound of (N) for `r` in `η`, finite form on `𝒰ₙ × H`**: for all large `n`, every `u ∈ 𝒰ₙ` and
frequency `j`, `η ↦ r_{u,η}(j)` has derivatives within `H` at every point of `H`, of norm `≤ C w(ρⱼ)`
(`|∂_η r| ≤ C w'`; derivatives in the affine hull of `H`, here within `H`). -/
def HN1on (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ j, ∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ H,
    HasFDerivWithinAt (fun e => R.r n u e j) (L η) H η ∧ ‖L η‖ ≤ Cn * w (R.ρ n j)

/-- **Joint `C¹` of `r` in `(u,η)` on `𝒰ₙ × H`, finite form** (the first-order part of (E): `r_{u,η}` is `C²` in
`(u,η)`): for all large `n` and every frequency `j`, `(u,η) ↦ r_{u,η}(j)` has at every point of `𝒰ₙ × H` a Fréchet
derivative `Dj` within `𝒰ₙ × H`, and `Dj` is continuous on `𝒰ₙ × H`. -/
def HC1on (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ᶠ n in atTop, ∀ j, ∃ Dj : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ,
    (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => R.r n x.1 x.2 j) (Dj x) (𝒰 n ×ˢ H) x) ∧
    ContinuousOn Dj (𝒰 n ×ˢ H)

/-- **Joint `C²` of `r` in `(u,η)` on `𝒰ₙ × H`, finite form** (the paper's (E): "`r_{u,η}(ω)` is twice continuously
differentiable in `(u,η)`" on `𝒰ₙ × H`, derivatives in `η` within `H`, i.e. in its affine hull): for all large `n` and
every frequency `j`, `(u,η) ↦ r_{u,η}(j)` has a derivative field `Dj` within `𝒰ₙ × H`, `Dj` has a derivative field
`D2j` within `𝒰ₙ × H` (all second derivatives: `∂²_u`, `∂_u∂_η`, `∂²_η`), `D2j` is continuous on `𝒰ₙ × H`, and the
second `u`-derivatives `D2r` of the representation (those of (E)) are continuous on `𝒰ₙ × H`. -/
def HC2on (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ᶠ n in atTop, ∀ j, ∃ (Dj : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ)
      (D2j : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ((Fin q → ℝ) × N) →L[ℝ] ℝ),
    (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => R.r n x.1 x.2 j) (Dj x) (𝒰 n ×ˢ H) x) ∧
    (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt Dj (D2j x) (𝒰 n ×ˢ H) x) ∧ ContinuousOn D2j (𝒰 n ×ˢ H) ∧
    ∀ a, ContinuousOn (fun x : (Fin q → ℝ) × N => R.D2r n a x.1 x.2 j) (𝒰 n ×ˢ H)

/-- `C²` implies `C¹` (a field with a derivative within the set is continuous on it). -/
lemma HC2on.hC1on {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (h : R.HC2on 𝒰 H) : R.HC1on 𝒰 H := by
  filter_upwards [h] with n hn j
  obtain ⟨Dj, D2j, h1, h2, -, -⟩ := hn j
  exact ⟨Dj, h1, fun x hx => (h2 x hx).continuousWithinAt⟩

/-- **Mixed bound of (N), finite form on `𝒰ₙ × H`** (`|∂_{u_a}∂_η r| ≤ M_a w'`), for a given field
`Lη n u η j = ∂_η r_{u,η}(j)`: for all large `n`, `u ∈ 𝒰ₙ`, `η ∈ H` and every frequency `j`, `Lη n u η j` is the
derivative of `η ↦ r_{u,η}(j)` within `H` at `η`, and `v ↦ Lη n v η j` has a derivative `Lm` within `𝒰ₙ` at `u`
whose partials satisfy `‖∂_{u_a} Lη‖ = ‖Lm eₐ‖ ≤ M_a(ρⱼ) w(ρⱼ)`. -/
def HNmixOn (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (Lη : ∀ n, (Fin q → ℝ) → N → Fin (R.K n) → N →L[ℝ] ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
    HasFDerivWithinAt (fun e => R.r n u e j) (Lη n u η j) H η ∧
    ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v η j) Lm (𝒰 n) u ∧
      ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a j * w (R.ρ n j)

/-- **Second-order bound of (N), finite form on `𝒰ₙ × H`** (`|∂²_η r| ≤ C w'`), for the field `Lη` of `∂_η r`:
for all large `n`, `u ∈ 𝒰ₙ`, `η ∈ H` and every frequency `j`, `e ↦ Lη n u e j` has a derivative `L2` within `H` at
`η` with `‖L2‖ ≤ C w(ρⱼ)` (`C` uniform). -/
def HN2on (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (Lη : ∀ n, (Fin q → ℝ) → N → Fin (R.K n) → N →L[ℝ] ℝ) : Prop :=
  ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, ∃ L2 : N →L[ℝ] N →L[ℝ] ℝ,
    HasFDerivWithinAt (fun e => Lη n u e j) L2 H η ∧ ‖L2‖ ≤ Cn * w (R.ρ n j)

/-- **Integrating (N) in `η`** (`lem:lk-bounds`(iv), first claim, for general `u`): with `H` convex, `η₀ ∈ H` and
`‖η - η₀‖ ≤ D` on `H`, `|r_{u,η} - r_{u,η₀}| ≤ |C|D w'`. -/
theorem abs_r_sub_le_of_HN1on {w : ℝ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hH : Convex ℝ H) (h0 : R.η₀ ∈ H) {D : ℝ} (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) (hN : R.HN1on w 𝒰 H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      |R.r n u η j - R.r n u R.η₀ j| ≤ K * w (R.ρ n j) := by
  obtain ⟨Cn, hev⟩ := hN
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ h0)
  refine ⟨|Cn| * D, by positivity, ?_⟩
  filter_upwards [hev] with n hn u hu η hη j
  obtain ⟨L, hL⟩ := hn u hu j
  have := GaussianLean.R1.mvt_nuis (fun e => R.r n u e j) L H hH (fun e he => (hL e he).1)
    (|Cn| * w (R.ρ n j)) (fun e he => (hL e he).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 _)))
    h0 hη
  calc |R.r n u η j - R.r n u R.η₀ j| ≤ |Cn| * w (R.ρ n j) * ‖η - R.η₀‖ := this
    _ ≤ |Cn| * w (R.ρ n j) * D := mul_le_mul_of_nonneg_left (hD η hη) (by have := hw0 (R.ρ n j); positivity)
    _ = |Cn| * D * w (R.ρ n j) := by ring

/-- **`‖g‖²_μ ≤ C` for symbols with `|g| ≤ K w'`** ((F5) at `A = 1`, `w' ≤ 1`, and the tail integral of `w'²`;
`lem:lk-bounds`(iv)): the constant `C₀K² + C₀K²τ(1)` does not depend on `g`. -/
theorem sum_sq_mu_le_of_env {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ}
    (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) (K : ℝ) :
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ g : Fin (R.K n) → ℝ, (∀ j, |g j| ≤ K * w (R.ρ n j)) →
      ∑ j, g j ^ 2 * R.μ n j ≤ Cd := by
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ * K ^ 2 + C₀ * (K ^ 2 * τ 1), ?_⟩
  filter_upwards [h5.2, hτ] with n h5n hτn g hg
  have hr2 : ∀ j, g j ^ 2 ≤ K ^ 2 * w (R.ρ n j) ^ 2 := fun j => by
    have h := hg j; rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hw1 : ∀ j, w (R.ρ n j) ^ 2 ≤ 1 := fun j => by
    have := hw.1 (R.ρ n j); nlinarith
  rw [sum_split (R.ρ n) 1]
  refine add_le_add ?_ ?_
  · have := (h5n.2 1 le_rfl).1 (fun j => g j ^ 2) (K ^ 2) (sq_nonneg _) fun j _ => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hr2 j, hw1 j, sq_nonneg K]
    have e : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ 1), |g j ^ 2| * R.μ n j =
        ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ 1), g j ^ 2 * R.μ n j :=
      Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (sq_nonneg (g j))]
    rw [e, one_pow, mul_one] at this; exact this
  · refine ((h5n.2 1 le_rfl).2 _).trans (mul_le_mul_of_nonneg_left ?_ h5.1)
    calc ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), g j ^ 2 * lam n j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), K ^ 2 * (w (R.ρ n j) ^ 2 * lam n j) :=
          Finset.sum_le_sum fun j _ => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hr2 j) (h5n.1 j)
      _ = K ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), w (R.ρ n j) ^ 2 * lam n j := by
          rw [Finset.mul_sum]
      _ ≤ K ^ 2 * τ 1 := mul_le_mul_of_nonneg_left (hτn 1 le_rfl) (sq_nonneg _)

/-- **Step 2**: `‖E_{u,η} - E_{u,η₀}‖²_HS ≤ C` on `𝒰ₙ × H` ((F3), (F5), (N), `H` convex and bounded). -/
theorem trace_sq_sub_le {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ}
    {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hH : Convex ℝ H) (h0 : R.η₀ ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) (h3 : R.HF3) (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam)
    (hN : R.HN1on w 𝒰 H) :
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ((symMat (R.Φ n) (R.r n u η) - symMat (R.Φ n) (R.r n u R.η₀)) *
        (symMat (R.Φ n) (R.r n u η) - symMat (R.Φ n) (R.r n u R.η₀))).trace ≤ Cd := by
  obtain ⟨K, -, hK⟩ := R.abs_r_sub_le_of_HN1on (fun x => (hw.1 x).1) hH h0 hD hN
  obtain ⟨Cd, hCd⟩ := R.sum_sq_mu_le_of_env h5 hw K
  refine ⟨Cd, ?_⟩
  filter_upwards [h3, hK, hCd] with n h3n hKn hCdn u hu η hη
  rw [← symMat_sub]
  exact (trace_symMat_sq_le _ (R.Φ_iso n) _).trans (((h3n _).1).trans (hCdn _ fun j => hKn u hu η hη j))

end FinRep

/-! ### Step 1, matrix form -/

/-- **Step 1 of the proof of (d) in matrix form**: if `F` represents `C` (`F.WhitensCov C.Sig V`, `F.η₀ = C.η₀`),
eventually `Uₙ ⊆ 𝒰ₙ`, (F1) holds on `𝒰ₙ × H` (`F.SpecOn`, `c₁ > 0`), (K) holds at `η₀` on `Uₙ` for
`𝒦ₙ(u,η₀) = KL(P₀ ‖ P_{u,η₀})`, and (F3), (F5), the nuisance envelope and (N) (first order, for `r`) hold, with `H`
convex, bounded and containing `η₀`, then `𝒦ₙ(u,η) ≥ c‖u‖² - C₀` on `Uₙ × H` for some `c > 0`: the conclusion of
`LkKLMat`. -/
theorem klM_lower_of_fin {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) (hη0 : F.η₀ = C.η₀) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n) (hH : Convex ℝ H) (h0 : F.η₀ ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : F.SpecOn 𝒰 H c₁ C₁)
    (hK : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - CK ≤ C.klM n u C.η₀)
    {lam : ∀ n, Fin (F.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h3 : F.HF3) (h5 : F.HF5 lam C₀ d)
    (hw : F.HW w lam) (hN : F.HN1on w 𝒰 H) :
    ∃ c C₀' : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀' ≤ C.klM n u η := by
  obtain ⟨c, CK, hc, hKev⟩ := hK
  obtain ⟨Cd, hCd⟩ := F.trace_sq_sub_le hH h0 hD h3 h5 hw hN
  set b := max C₁ c₁ with hb
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set kl := 1 / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2)) with hkl
  set ku := 2 * (c₁ ^ 2 * b⁻¹) with hku
  have hkl0 : 0 < kl := by positivity
  have hku0 : 0 < ku := by positivity
  refine ⟨kl * c * ku / 2, kl * CK * ku / 2 + kl * Cd, by positivity, ?_⟩
  filter_upwards [hU, hF1, hKev, hCd] with n hUn hF1n hKn hCdn u hu η hη
  have hu' := hUn hu
  have hsp : ∀ η' ∈ H, ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η')).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u η')).eigenvalues i ≤ b := fun η' hη' i =>
    ⟨(hF1n u hu' η' hη' i).1, (hF1n u hu' η' hη' i).2.trans (le_max_left _ _)⟩
  have hlow := klPart_ge_of_eigen (symMat_isHermitian (F.Φ n) (F.r n u η)) hc₁ (hsp η hη)
  have hup := klPart_le_of_eigen (symMat_isHermitian (F.Φ n) (F.r n u F.η₀)) hc₁ (hsp F.η₀ h0)
  rw [← C.klM_eq_klPart_symMat hW hη0] at hlow hup
  have hdiff := trace_sq_ge_half_sub (symMat_transpose (F.Φ n) (F.r n u η))
    (symMat_transpose (F.Φ n) (F.r n u F.η₀))
  have hCdu := hCdn u hu' η hη
  have hKu := hKn u hu
  rw [← hη0] at hKu
  set S := symMat (F.Φ n) (F.r n u η)
  set S₀ := symMat (F.Φ n) (F.r n u F.η₀)
  -- `tr(S₀²) ≥ ku · 𝒦(u,η₀) ≥ ku (c‖u‖² - CK)`
  have hS₀ : c * ‖u‖ ^ 2 - CK ≤ (S₀ * S₀).trace / ku := hKu.trans hup
  rw [le_div_iff₀ hku0] at hS₀
  have hlow' : kl * (S * S).trace ≤ C.klM n u η := by
    rw [hkl, one_div, inv_mul_eq_div]; exact hlow
  have h1 : kl * ((S₀ * S₀).trace / 2 - Cd) ≤ kl * (S * S).trace :=
    mul_le_mul_of_nonneg_left (by linarith) hkl0.le
  have h2 : kl * ((c * ‖u‖ ^ 2 - CK) * ku / 2 - Cd) ≤ kl * ((S₀ * S₀).trace / 2 - Cd) :=
    mul_le_mul_of_nonneg_left (by linarith) hkl0.le
  have e : kl * c * ku / 2 * ‖u‖ ^ 2 - (kl * CK * ku / 2 + kl * Cd) =
      kl * ((c * ‖u‖ ^ 2 - CK) * ku / 2 - Cd) := by ring
  rw [e]
  linarith

end MLEJets.Bridge
