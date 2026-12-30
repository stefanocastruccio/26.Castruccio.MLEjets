import MLEJets.Bridge.L2TailHS
import MLEJets.Bridge.L2KLLower
import MLEJets.DeriveP23Sup

/-!
# (d3) and Step 2 of (d) for Part 3 from the skeleton's hypotheses, `L²(C_h)` form

The `L²` counterparts of `P3RepMatches`/`P3AllMatches.reg` and of the wrappers `p3LkSupMatWithin_of_paperHyps`,
`p3LkTailHS_of_paperHyps` (`MLEJets.DeriveP23Sup`, `MLEJets.DeriveP23Tail`), with the paper's representation
`V ⊂ L²(νₙ)` (`L2Rep`) in place of a `FinRep`.

* `P3RepMatchesL2`: `R` whitens the covariance data at `η₀`, `C.IsDeriv`, the skeleton's (F2) atom dominates
  `‖Π∂_{u_a}R_{u,η}Π‖`, and the skeleton's (F4) gives `R.HF4`;
* `P3RegMatchesL2`: under the skeleton's (F5), (E), (N) on `𝒰ₙ × H`, `R` satisfies (F5), `HW`, (N) (first order and
  mixed), (E), joint `C¹` on `𝒰ₙ × H` and the regularity side conditions `RegEnv`, `BddOn`, `RegDer`;
* `P3RepMatchesL2.hf2`: (F2) of `R` at `η₀` from the skeleton's (F2) on `H ∋ η₀`;
* `p3LkSupMatWithin_of_l2`, `p3LkTailHS_of_l2`: **`P3LkSupMatWithin`**, **`P3LkTailHS`** (analysis `lkSupMatWithin_l2`,
  `lkTailHS_l2`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.L2Compression GaussianLean.Skeleton GaussianLean
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section P3

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **The local `L²` link of a Part 3 model** (the counterpart of `P3PaperHyp0` + `P3RepMatches` for an `L²`
representation): `R` whitens `C` at `η₀ = M.η0` (`R.WhitensCov C.Sig V`), `C` has the derivative fields of the model,
the (F2) atom `σ_a(u,η)` of the skeleton dominates `‖Π∂_{u_a}R_{u,η}Π‖`, and the skeleton's (F4) gives (F4) for `R`. -/
structure P3RepMatchesL2 (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r))
    (R : L2Rep q (P3Vec r) M.N X) (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  whitens : R.WhitensCov C.Sig V
  η₀_eq : R.η₀ = C.η₀
  η₀_M : C.η₀ = M.η0
  deriv : C.IsDeriv
  sigD_le : ∀ n (u : Fin q → ℝ) η a, ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u η)‖ ≤ M.sigD n (WithLp.toLp 2 u) η a
  hf4 : M.HypF4 nobs → R.HF4

/-- **The skeleton's (F5), (E), (N) and joint `C¹` in `L²` form** (the counterpart of `P3AllMatches.reg`): under the
skeleton's (F5), (E) and (N) on `𝒰ₙ × H`, `R` satisfies (F5), `HW`, (N) first order and mixed, (E) and joint `C¹` on
`𝒰ₙ × H`, with the measurability/envelope side conditions `RegEnv`, `BddOn`, `RegDer`. -/
structure P3RegMatchesL2 (M : P3Model q r) (R : L2Rep q (P3Vec r) M.N X) : Prop where
  reg : ∀ (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)), M.HypF5 → M.HypE calU H → M.HypN calU H →
    ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ) (Lη : ℕ → (Fin q → ℝ) → P3Vec r → X → P3Vec r →L[ℝ] ℝ),
      R.HF5 C₀ d' ∧ R.HW w ∧ R.RegEnv w ∧ R.BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        R.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        R.HE (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        R.HC1on (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        R.HNmixOn w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη ∧
        R.RegDer (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη

variable {M : P3Model q r} {nobs : ℕ → ℝ} {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **(F2) of `R` at `η₀`** from the skeleton's (F2) on a set `H ∋ η₀`. -/
theorem P3RepMatchesL2.hf2 (hM : P3RepMatchesL2 M nobs C R V) {H : Set (P3Vec r)} (hH : M.η0 ∈ H)
    (h2 : M.HypF2 H) : R.HF2 {R.η₀} := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_toLp_le q
  intro T ε hε
  have h : ∀ᶠ n in atTop, ∀ a, ∀ u : P3Vec q, ‖u‖ ≤ K * T → ∀ η ∈ H, M.sigD n u η a ≤ ε :=
    eventually_all.2 fun a => h2 (K * T) a ε hε
  refine h.mono fun n hn u hu η hη a => ?_
  rw [mem_singleton_iff.1 hη, hM.η₀_eq, hM.η₀_M]
  exact (hM.sigD_le n u M.η0 a).trans
    (hn a _ ((hK u).trans (mul_le_mul_of_nonneg_left hu hK0)) M.η0 hH)

/-- **`P3LkSupMatWithin` from the paper's hypotheses, `L²` form** (as `p3LkSupMatWithin_of_paperHyps`): (P) gives the
sets in the coordinates `Fin q → ℝ`, (F1) through `P3AllMatchesL2.specLo_le`/`le_specHi`, (F2) at `η₀` and (F4)
through `P3RepMatchesL2`, and (F5), (E), (N), joint `C¹` through `P3RegMatchesL2`; the analysis is
`lkSupMatWithin_l2`. -/
theorem p3LkSupMatWithin_of_l2 (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) : P3LkSupMatWithin M nobs C := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, h2, -, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hη₀ : C.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  exact lkSupMatWithin_l2 hM.whitens hM.η₀_eq hM.deriv (hM.hf2 hP.η0_mem h2)
    (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball) hP.H_convex
    hP.H_compact hη₀ hP.H1_sub hc₁ hspec (hM.hf4 h4) h5' hw hreg hbdd hN1 hE' hC1 hmix hder

/-- **`P3LkTailHS` from the paper's hypotheses, `L²` form** (as `p3LkTailHS_of_paperHyps`; the analysis is
`lkTailHS_l2`). -/
theorem p3LkTailHS_of_l2 (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) : P3LkTailHS M nobs C := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, -, -⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hη₀ : C.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  exact lkTailHS_l2 hM.whitens hM.η₀_eq (fun n => convex_toLp_preimage (hP.calU_convex n))
    (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hη₀ hP.H1_sub hc₁ hspec (hM.hf4 h4) h5' hw hreg hbdd hN1 hE' hC1

/-- **(d3), (d1) Step 1 and Step 2 of (d) together from the `L²` links** (`P3LkSupMatWithin`, `P3LkKLMat`,
`P3LkTailHS`). -/
theorem p3Lk_d_of_l2 (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R) (hR : P3RegMatchesL2 M R) :
    P3LkSupMatWithin M nobs C ∧ P3LkKLMat M nobs C ∧ P3LkTailHS M nobs C :=
  ⟨p3LkSupMatWithin_of_l2 hM hA hR, p3LkKLMat_of_l2 nobs hM.whitens hM.η₀_eq hM.η₀_M hA,
    p3LkTailHS_of_l2 hM hA hR⟩

end P3

end MLEJets.Bridge
