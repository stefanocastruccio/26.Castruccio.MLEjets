import MLEJets.GaussianD1Rate
import MLEJets.Bridge.ConditionsInputsKL

/-!
# Named analysis inputs of the composition derived from the paper's hypotheses: `LkKLMat`, `LkD2`

The `_paper` theorems (`likThm_of_paperHyps`, `MLEJets.Bridge.ComposePart1`) take matrix-level / analysis inputs as
named hypotheses. Two of them are derived here:

* `lkKLMat_of_paperHyps`: **`LkKLMat X R C`** (Step 1 of the proof of (d), `𝒦ₙ(u,η) ≥ c‖u‖² - C` on `Uₙ × H`) from
  `PaperHyp0 C F V`, `RepMatches X R C F` (for (F3)) and the link `AllMatches X R C F`, which reads the skeleton's
  (F1) on `𝒰ₙ × H`, (K) (direction `KL(P₀ ‖ P_{u,η₀})`) and (F5) + first-order (N) on `𝒰ₙ × H` as their finite
  matrix forms (`FinRep.SpecOn`, `CovData.klM`, `FinRep.HF5`/`HW`/`HN1on`); the analysis is
  `klM_lower_of_fin` (`MLEJets.Bridge.ConditionsInputsKL`).
* `lkD2_of_cov`: **`LkD2 X R`** ((d2), quadratic tail of `Lₙ` on `Uₙ × H`) from `LkKLMat X R C` and `LkTailMat X R C p`
  (`p ≥ 1`), with the chaos moment bound proved (`chaosMoment_of`): `Lₙ = 𝒱 - 𝒦`, `𝒦 ≥ c‖u‖² - C`, and
  `|𝒱| < (c/2)‖u‖²` on the far region off an event of small probability (`far_chaos_le`, applied with `H₁ := H`,
  which `AllHyp` allows since `H` is compact and contains `η₀`).
* `lkD2_of_paperHyps`: both combined.

Auxiliary: `AllHyp.self` (`AllHyp … H H₁ → AllHyp … H H`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- `AllHyp` with `H₁` replaced by `H` (`H` is compact, hence closed, and contains `η₀`). -/
lemma AllHyp.self {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Exper Ω q N} {R : Rep q N d}
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h : AllHyp E R U 𝒰 H H₁) : AllHyp E R U 𝒰 H H := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -, -⟩, rest⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, subset_rfl, a5.isClosed, ⟨_, a7⟩⟩, rest⟩

/-- **The skeleton's global hypotheses of `AllHyp` mean their finite matrix forms** (complement of `RepMatches`, which
reads the hypotheses of (c)). Each field reads one skeleton atom:
* `f1`: (F1) at a point `(n,u,η)` (spectrum of `I + E_{u,η}` in `[c, C]`) is the eigenvalue bound for
  `I + Φᵀdiag(r_{u,η})Φ` (pointwise; generalizes `RepMatches.f1` from `u = 0`);
* `kl₂_eq`: the skeleton's `kl₂ n u = KL(P₀ ‖ P_{u,η₀})` is the Gaussian divergence `𝒦ₙ(u,η₀) = CovData.klM`
  (pointwise);
* `nuis`: (F5) and the first-order bounds of (N) on `𝒰ₙ × H` give their finite forms `F.HF5`, `F.HW`, `F.HN1on`
  (aggregated, as `RepMatches.nuis`; the integrability `2γ' > d` of `w'` is `F.HW`);
* `reg`: (F5), (E), and the first- and second-order bounds of (N) on `𝒰ₙ × H` (not only at `u = 0` / `η₀`) give,
  with one envelope `w` and one field `Lη = ∂_η r`, the finite forms `F.HF5`, `F.HW`, `F.HN1on`, (E) at every point
  of `𝒰ₙ × H` (`F.HE`), the joint `C²` of `r` in `(u,η)` on `𝒰ₙ × H` (`F.HC2on`: "`r` is `C²` in `(u,η)`"
  of (E), with continuous second derivatives, `D2r` included), `|∂_{u_a}∂_η r| ≤ M_a w'` (`F.HNmixOn`) and `|∂²_η r| ≤ C w'` (`F.HN2on`). These are the inputs of the
  Hilbert–Schmidt analysis behind the named hypothesis `LkSupMatWithin` (`MLEJets.GaussianMorreyWithin`). -/
structure AllMatches (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d)
    (C : CovData m q N) (F : FinRep q N m) : Prop where
  f1 : ∀ (c C' : ℝ) n u η, R.F1pt c C' n u η → ∀ i : Fin (m n),
    c ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ C'
  kl₂_eq : ∀ n u, R.kl₂ n u = C.klM n u C.η₀
  nuis : ∀ (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N), HF5 R → HN1 R 𝒰 H →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w 𝒰 H
  reg : ∀ (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N), HF5 R → HE R 𝒰 H → HN1 R 𝒰 H → HN2 R 𝒰 H →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ)
      (Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ),
      F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w 𝒰 H ∧ F.HE 𝒰 H ∧ F.HC2on 𝒰 H ∧ F.HNmixOn w 𝒰 H Lη ∧
        F.HN2on w 𝒰 H Lη

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`LkKLMat` from the paper's hypotheses** (Step 1 of the proof of (d)): (F1) and (K) through `AllMatches`, (F3)
through `RepMatches`, (F5) and (N) through `AllMatches.nuis`, the sets from (P) (`Uₙ ⊆ Uₙ⁺ ⊆ 𝒰ₙ`, `H` compact convex
with `η₀ ∈ H`); the analysis is `klM_lower_of_fin`. -/
theorem lkKLMat_of_paperHyps (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) {R : Rep q N d}
    (hM : RepMatches X R C F) (hA : AllMatches X R C F) : LkKLMat X R C := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, -, h5, -, hN1, -, ⟨cK, CK, hcK, hK⟩, -⟩ := hAll
  have hηF : F.η₀ = X.η₀ := h0.η₀_eq.trans hX.η₀_eq.symm
  have h0H : F.η₀ ∈ H := hηF ▸ hP.2.2.2.2.2.2.1
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.2.2.2.2.1.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n :=
    hP.2.2.2.1.mono fun n hn => (subset_cubeHull (U n)).trans hn
  obtain ⟨lam, w, C₀, d', h5', hW', hN'⟩ := hA.nuis 𝒰 H h5 hN1
  refine klM_lower_of_fin h0.whitens h0.η₀_eq hU hP.2.2.2.2.2.1 h0H hD hc₁
    (hF1.mono fun n hn u hu η hη => hA.f1 c₁ C₁ n u η (hn u hu η hη))
    ⟨cK, CK, hcK, hK.mono fun n hn u hu => (hA.kl₂_eq n u) ▸ (hn u hu).2⟩
    (h3.mono fun n hn => hM.bessel n hn) h5' hW' hN'

/-- **`LkD2` from `LkKLMat` and `LkTailMat`** ((d2), quadratic tail on `Uₙ × H`, Step 2 of the proof of (d)): with
`𝒦ₙ ≥ c‖u‖² - C₀` and the far-region chaos bound (`far_chaos_le` at level `c/2`, `H₁ := H`), off an event of
probability `≤ ε`, `Lₙ(u,η) = 𝒱 - 𝒦 ≤ (c/2)‖u‖² - c‖u‖² + C₀ ≤ -(c/4)‖u‖²` once `‖u‖² ≥ 4C₀/c`. -/
theorem lkD2_of_cov (hX : IsCovExper X C) {R : Rep q N d} (hkl : LkKLMat X R C) {p : ℝ} (hp : 1 ≤ p)
    (htail : LkTailMat X R C p) : LkD2 X R := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨c, C₀, hc, hkl'⟩ := hkl U 𝒰 H H₁ hAll
  obtain ⟨r, φ, ctr, Np, hcond⟩ := htail U 𝒰 H H (AllHyp.self hAll)
  refine ⟨c / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := far_chaos_le hcond (chaosMoment_of hp) hp (half_pos hc) hε
  refine ⟨max (T + 1) (Real.sqrt (4 * C₀ / c)), ?_⟩
  filter_upwards [hT, hkl'] with n hn hkn
  have hPb : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hPb]
  refine le_trans (measure_mono fun y hy => ?_) hn
  simp only [mem_ofPred_eq, not_forall, not_le] at hy ⊢
  obtain ⟨u, hu, hTu, η, hη, hL⟩ := hy
  refine ⟨u, hu, by linarith [le_max_left (T + 1) (Real.sqrt (4 * C₀ / c))], η, hη, ?_⟩
  have hsq : 4 * C₀ / c ≤ ‖u‖ ^ 2 := by
    by_cases hx : 0 ≤ 4 * C₀ / c
    · calc 4 * C₀ / c = Real.sqrt (4 * C₀ / c) ^ 2 := (Real.sq_sqrt hx).symm
        _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hTu) 2
    · linarith [sq_nonneg ‖u‖]
  have hC₀ : 4 * C₀ ≤ c * ‖u‖ ^ 2 := by
    rw [div_le_iff₀ hc] at hsq; linarith
  have hdec := C.logLik_eq_chaos_sub_kl n u η y
  rw [hX.L_eq] at hL
  have hk := hkn u hu η hη
  refine le_trans ?_ (le_abs_self _)
  nlinarith

/-- **`LkD2` from the paper's hypotheses and `LkTailMat`**: `lkD2_of_cov` with `lkKLMat_of_paperHyps`. -/
theorem lkD2_of_paperHyps (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) {R : Rep q N d}
    (hM : RepMatches X R C F) (hA : AllMatches X R C F) {p : ℝ} (hp : 1 ≤ p) (htail : LkTailMat X R C p) :
    LkD2 X R :=
  lkD2_of_cov hX (lkKLMat_of_paperHyps hX h0 hM hA) hp htail

end MLEJets.Bridge
