import MLEJets.Bridge.L2ResPoint
import MLEJets.Bridge.ConditionsInputsD1KL
import MLEJets.GaussianD1P23

/-!
# Step 1 of the proof of (d) (`𝒦ₙ(u,η) ≥ c‖u‖² - C₀`), `L²(C_h)` form

Mirror of `klM_lower_of_fin` and `p3LkKLMat_of_fin` (`MLEJets.Bridge.ConditionsInputsKL`,
`MLEJets.Bridge.ConditionsInputsD1KL`) for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`), with no finite
representation:

* `CovData.Ef_eq_cj_l2`, `CovData.klM_eq_klPart_l2Mat`: `𝒦ₙ(u,η) = klPart(ΠR_{u,η}Π)` under `R.WhitensCov C.Sig V`;
* `L2Rep.trace_sq_sub_le`: `‖E_{u,η} - E_{u,η₀}‖²_HS ≤ C` on `𝒰ₙ × H` ((F5), `HW`, (N), `H` convex bounded);
* `klM_lower_of_l2`: the conclusion of `LkKLMat` from (F1) (`L2Rep.SpecOn`), (K) at `η₀`, (F5), `HW`, (N);
* `P3AllMatchesL2`: the reading of the Part 3 skeleton's (F1), (K), (F5)/(N) atoms in `L²` form (the counterpart of
  the `specLo_le`, `le_specHi`, `kl₂`, `nuis` fields of `P3AllMatches`);
* `p3LkKLMat_of_l2`: **`P3LkKLMat M nobs C`** from `R.WhitensCov C.Sig V` and `P3AllMatchesL2` ((F3) holds for every
  `L²` representation, so no Bessel input is needed).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.L2Compression GaussianLean.Skeleton GaussianLean Set
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ### The Kullback–Leibler part in the coordinates of an `L²` representation -/

section Rep

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Type*} [MeasurableSpace X]

/-- **`Eₙ(u,η) = Q(ΠR_{u,η}Π)Qᵀ`** with `Q = Σ₀^{-1/2}Vₙ` orthogonal, when `R` represents `C` in the coordinates of
`Vₙ` (`R.WhitensCov C.Sig V`, `R.η₀ = C.η₀`). -/
theorem CovData.Ef_eq_cj_l2 (C : CovData m q N) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    IsOrth (C.wh n C.η₀ * V n) ∧ C.Ef n u η = cj (C.wh n C.η₀ * V n) (R.Eη n u η) := by
  have hV : V n * (V n)ᵀ = C.Sig n 0 C.η₀ := by rw [(hW n).2.1, hη]
  have hQ : IsOrth (C.wh n C.η₀ * V n) := isOrth_whiten (C.wh_whiten n C.η₀) hV
  refine ⟨hQ, ?_⟩
  have e := conj_cancel (B := C.wh n C.η₀) (hW n).1 (C.Sig n u η)
  rw [(hW n).2.2 u η] at e
  rw [CovData.Ef, ← e, show (C.wh n C.η₀ * V n) * (1 + R.Eη n u η) * (C.wh n C.η₀ * V n)ᵀ =
    cj (C.wh n C.η₀ * V n) (1 + R.Eη n u η) from rfl, cj_add, cj_one hQ]
  abel

/-- **`𝒦ₙ(u,η) = klPart(ΠR_{u,η}Π)`** under the `L²` representation. -/
theorem CovData.klM_eq_klPart_l2Mat (C : CovData m q N) {R : L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (n : ℕ)
    (u : Fin q → ℝ) (η : N) : C.klM n u η = klPart (R.Eη n u η) := by
  obtain ⟨hQ, e⟩ := C.Ef_eq_cj_l2 hW hη n u η
  rw [CovData.klM_eq_klPart, e, klPart_cj hQ]

end Rep

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- Bounded measurable symbols on `𝒰ₙ × H` (all large `n`): the regularity side condition of the `L²` form of
Step 1 (vacuous for `FinRep`). -/
def BddOn (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∃ B, BddSymb (R.ν n) (R.r n u η) B

/-- **Step 2**, `L²` form: `‖E_{u,η} - E_{u,η₀}‖²_HS ≤ C` on `𝒰ₙ × H` ((F5), `HW`, (N), `H` convex and bounded). -/
theorem trace_sq_sub_le {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hH : Convex ℝ H)
    (h0 : R.η₀ ∈ H) {D : ℝ} (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnv w) (hb : R.BddOn 𝒰 H) (hN : R.HN1on w 𝒰 H) :
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ((R.Eη n u η - R.Eη n u R.η₀) * (R.Eη n u η - R.Eη n u R.η₀)).trace ≤ Cd := by
  obtain ⟨K, hK0, hK⟩ := R.abs_r_sub_le_of_HN1on (fun x => (hw.1 x).1) hH h0 hD hN
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le h5 hw hreg
  refine ⟨K ^ 2 * Cw, ?_⟩
  filter_upwards [hK, hCw, hb] with n hKn hCwn hbn u hu η hη
  obtain ⟨B, hB⟩ := hbn u hu η hη
  obtain ⟨B₀, hB₀⟩ := hbn u hu R.η₀ h0
  have hdiff : BddSymb (R.ν n) (fun x => R.r n u η x - R.r n u R.η₀ x) K :=
    ⟨hB.meas.sub hB₀.meas, ae_of_all _ fun x => (hKn u hu η hη x).trans
      (mul_le_of_le_one_right hK0 (hw.1 _).2)⟩
  have e : R.Eη n u η - R.Eη n u R.η₀ = l2Mat (R.ν n) (R.φ n) (fun x => R.r n u η x - R.r n u R.η₀ x) :=
    (l2Mat_sub (R.ortho n) hB hB₀).symm
  rw [e]
  refine (trace_sq_l2Mat_le (R.ortho n) hdiff).trans ?_
  have iw := integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq hw hreg n)
  calc ∫ x, (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, K ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))
          (iw.const_mul _) (ae_of_all _ fun x => ?_)
        have h := hKn u hu η hη x
        have h2 : (R.r n u η x - R.r n u R.η₀ x) ^ 2 ≤ K ^ 2 * w (R.ρ n x) ^ 2 := by
          rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have := mul_le_mul_of_nonneg_right h2 (chrW_nonneg (R.φ n) x)
        dsimp only; linarith
    _ = K ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n := integral_const_mul _ _
    _ ≤ K ^ 2 * Cw := mul_le_mul_of_nonneg_left hCwn (sq_nonneg _)

end L2Rep

/-! ### Step 1, `L²` form -/

/-- **Step 1 of the proof of (d), `L²` form** (as `klM_lower_of_fin`): if `R` represents `C`
(`R.WhitensCov C.Sig V`, `R.η₀ = C.η₀`), eventually `Uₙ ⊆ 𝒰ₙ`, (F1) holds on `𝒰ₙ × H` (`R.SpecOn`, `c₁ > 0`), (K)
holds at `η₀` on `Uₙ`, and (F5), the nuisance envelope and (N) (first order) hold, with `H` convex, bounded and
containing `η₀` (and the regularity side conditions `RegEnv`, `BddOn`), then `𝒦ₙ(u,η) ≥ c‖u‖² - C₀` on `Uₙ × H`. -/
theorem klM_lower_of_l2 {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
    [MeasurableSpace X] {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη0 : R.η₀ = C.η₀) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n) (hH : Convex ℝ H) (h0 : R.η₀ ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : R.SpecOn 𝒰 H c₁ C₁)
    (hK : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - CK ≤ C.klM n u C.η₀)
    {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w) (hreg : R.RegEnv w) (hb : R.BddOn 𝒰 H)
    (hN : R.HN1on w 𝒰 H) :
    ∃ c C₀' : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀' ≤ C.klM n u η := by
  obtain ⟨c, CK, hc, hKev⟩ := hK
  obtain ⟨Cd, hCd⟩ := R.trace_sq_sub_le hH h0 hD h5 hw hreg hb hN
  set b := max C₁ c₁ with hb'
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set kl := 1 / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2)) with hkl
  set ku := 2 * (c₁ ^ 2 * b⁻¹) with hku
  have hkl0 : 0 < kl := by positivity
  have hku0 : 0 < ku := by positivity
  refine ⟨kl * c * ku / 2, kl * CK * ku / 2 + kl * Cd, by positivity, ?_⟩
  filter_upwards [hU, hF1, hKev, hCd] with n hUn hF1n hKn hCdn u hu η hη
  have hu' := hUn hu
  have hsp : ∀ η' ∈ H, ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η')).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η')).eigenvalues i ≤ b := fun η' hη' i =>
    ⟨(hF1n u hu' η' hη' i).1, (hF1n u hu' η' hη' i).2.trans (le_max_left _ _)⟩
  have hlow := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)) hc₁ (hsp η hη)
  have hup := klPart_le_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)) hc₁ (hsp R.η₀ h0)
  have e1 : C.klM n u η = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u η)) := C.klM_eq_klPart_l2Mat hW hη0 n u η
  have e2 : C.klM n u R.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) :=
    C.klM_eq_klPart_l2Mat hW hη0 n u R.η₀
  rw [← e1] at hlow
  rw [← e2] at hup
  have hdiff := trace_sq_ge_half_sub (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n u η))
    (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n u R.η₀))
  have hCdu := hCdn u hu' η hη
  have hKu := hKn u hu
  rw [← hη0] at hKu
  set S := l2Mat (R.ν n) (R.φ n) (R.r n u η)
  set S₀ := l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)
  have hCdu' : ((S - S₀) * (S - S₀)).trace ≤ Cd := hCdu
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

/-! ### Part 3 -/

section P3

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **The Part 3 skeleton's (F1), (K) and (F5)/(N) atoms in `L²` form** (the counterpart of the fields `specLo_le`,
`le_specHi`, `kl₂`, `nuis` of `P3AllMatches`, for an `L²` representation `R` instead of a finite one): the spectral
bounds of the model bracket the spectrum of `I + ΠR_{u,η}Π`; `𝒦ₙ(u,η₀)` is the Kullback–Leibler divergence of the
model; under (F5) and (N) of the skeleton, `R` satisfies (F5), `HW`, the regularity side conditions and (N) on
`𝒰ₙ × H`. -/
structure P3AllMatchesL2 (M : P3Model q r) (C : CovData M.N q (P3Vec r)) (R : L2Rep q (P3Vec r) M.N X) : Prop where
  specLo_le : ∀ n (u : Fin q → ℝ) η i,
    M.specLo n (WithLp.toLp 2 u) η ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i
  le_specHi : ∀ n (u : Fin q → ℝ) η i,
    1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ≤ M.specHi n (WithLp.toLp 2 u) η
  kl₂ : ∀ n (u : Fin q → ℝ), InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0) ≠ ⊤ ∧
    (InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0)).toReal = C.klM n u C.η₀
  nuis : ∀ (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)), M.HypF5 → M.HypN calU H →
    ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      R.HF5 C₀ d' ∧ R.HW w ∧ R.RegEnv w ∧ R.BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        R.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H

variable {M : P3Model q r} {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **The spectral fields of `P3AllMatchesL2` are automatic** when the model's spectral atoms are read on `R`
(`P3Atoms.withL2Spec`: `specLo`/`specHi` the extreme eigenvalues of `I + ΠR_{u,η}Π`). -/
theorem P3AllMatchesL2.of_l2Spec
    (hlo : ∀ n u η, M.specLo n u η = ⨅ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η)).eigenvalues i))
    (hhi : ∀ n u η, M.specHi n u η = ⨆ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η)).eigenvalues i))
    (hkl : ∀ n (u : Fin q → ℝ), InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0) ≠ ⊤ ∧
      (InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0)).toReal = C.klM n u C.η₀)
    (hnuis : ∀ (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)), M.HypF5 → M.HypN calU H →
      ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
        R.HF5 C₀ d' ∧ R.HW w ∧ R.RegEnv w ∧ R.BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
          R.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H) :
    P3AllMatchesL2 M C R where
  specLo_le n u η i := by
    rw [hlo]
    exact ciInf_le (Set.finite_range fun j =>
      (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues j)).bddBelow i
  le_specHi n u η i := by
    rw [hhi]
    exact le_ciSup (Set.finite_range fun j =>
      (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues j)).bddAbove i
  kl₂ := hkl
  nuis := hnuis

/-- **`P3LkKLMat` from the paper's hypotheses, `L²` form** (Step 1 of the proof of (d), Part 3; as
`p3LkKLMat_of_fin`, with the `L²(C_h)` representation in place of a finite one). -/
theorem p3LkKLMat_of_l2 (nobs : ℕ → ℝ) (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hηM : C.η₀ = M.η0)
    (hA : P3AllMatchesL2 M C R) : P3LkKLMat M nobs C := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, -, h5, -, hN, ⟨cK, CK, hcK, hK⟩, -⟩ := hAll
  have hηF : R.η₀ = M.η0 := hη.trans hηM
  have h0H : R.η₀ ∈ H := hηF ▸ hP.η0_mem
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Db + ‖R.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  obtain ⟨w, C₀, d', h5', hW', hreg, hb, hN'⟩ := hA.nuis calU H h5 hN
  have hF1' : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      c * ‖u‖ ^ 2 - CK ≤ C.klM n u C.η₀ := by
    refine ⟨cK, CK, hcK, hK.mono fun n hn u hu => ?_⟩
    have h1 := le_toReal_of_ofReal_le (hA.kl₂ n u).1 (hn _ hu).2
    rw [(hA.kl₂ n u).2] at h1
    have h2 := norm_le_norm_toLp u
    have : cK * ‖u‖ ^ 2 ≤ cK * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hcK.le
    linarith
  obtain ⟨c, C₀', hc, hev⟩ := klM_lower_of_l2 hW hη hU hP.H_convex h0H hD hc₁ hF1' hK' h5' hW' hreg hb hN'
  obtain ⟨K, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  refine ⟨c / K ^ 2, C₀', by positivity, hev.mono fun n hn v hv η hη => ?_⟩
  exact kl_lower_euclid (f := fun u => C.klM n u η) hc hK0 hKu (fun u hu => hn u hu η hη) v hv

end P3

end MLEJets.Bridge
