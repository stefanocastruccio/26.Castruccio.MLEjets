import MLEJets.Bridge.P2L2LocalAtoms

/-!
# Part 2: the non-local atoms (`specLo`/`specHi`, `nuis1`, `baseB`) read on an `L²` representation

The Part 2 analogue of `P3Atoms.withL2Spec` (`P3L2LocalFull`) and of the `baseB` clause of `P3Atoms.withL2Local`
(`P3L2LocalAtoms`), for the atoms that `thm:lk-main`(c) (`P2Model.HypC`) needs at a nuisance value `η`:

* `P2Atoms.withL2Spec A R`: `specLo`/`specHi` the extreme eigenvalues of `I + ΠR_{u,η}Π`, `sigR = ‖ΠR_{u,η}Π‖`;
* `P2Atoms.withL2Nuis A R w Cn`: `nuis1 n u η` is the first-order bound of (N) at `(u,η)`, pointwise in `x` (the
  pointwise form of `L2Rep.HN1seg`: `η`-derivatives of `r_{u,·}` and `∂ₐr_{u,·}` within the segment `[η₀,η]`, bounded
  by `Cn·w(ρ)` and `Mₐ·w(ρ)`), `nuis2 n u η` the second-order bound `|∂²_η r| ≤ Cn·w(ρ)` (paper: (N) with
  `w' = w(ρ)`);
* `P2Atoms.withL2Base A Sig`: `baseB η` is (B) at `(ϑ₀,η)`: a whitening `V'V'ᵀ = Σₙ(0,η)`,
  `V'⁻¹Σₙ(u,η)V'⁻ᵀ = I + E'ₙ(u)` by an `L²` representation `R'` with `R'.LocalM` and `R'.RegL4` (unbounded
  envelopes, `L2LogEnvelope`);
* **`P2Atoms.l2Spec_base`**: the spectral clause of `HypC` at `(0,η₀)` (`r_{0,η₀} = 0`, `c₁ = C₁ = 1`) once `Nₙ ≥ 1`;
* **`P2Atoms.l2Nuis_base`**: the (N) clause of `HypC` at `η₀` (the segment `[η₀,η₀]` is a point) under `LocalM`;
* **`P2Atoms.l2Nuis_at_base`**, **`P2Atoms.l2Nuis2_at_base`**: the `nuis1` (envelopes nonnegative) and `nuis2` atoms at
  every `(n,u,η₀)`;
* **`P2Atoms.l2Base_of`**: (B) at `η₀` from a whitening, `LocalM` and `RegL4` of `R`;
* **`P2Atoms.hH_base`**: the three together, i.e. the non-local input `hH` of `HypC` on `H = {η₀}`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **The spectral atoms read on an `L²` representation** `R` (as `P3Atoms.withL2Spec`). -/
noncomputable def P2Atoms.withL2Spec {N : ℕ → ℕ} (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) : P2Atoms q r N :=
  { A with
    specLo := fun n u η => ⨅ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η)).eigenvalues i)
    specHi := fun n u η => ⨆ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η)).eigenvalues i)
    sigR := fun n u η => ‖R.Eη n u.ofLp η‖ }

/-- **The first-order nuisance atom read on an `L²` representation** `R`, with nuisance envelope `w` and constant
`Cn`: at `(n,u,η)`, for every `x`, `r_{u,·}(x)` and `∂ₐr_{u,·}(x)` have derivatives within `[η₀,η]` at `η` bounded by
`Cn·w(ρₙ(x))` and `Mₐ(x)·w(ρₙ(x))` (pointwise form of `L2Rep.HN1seg`); `nuis2 n u η`: the second `η`-derivative of
`r_{u,·}(x)` within `[η₀,η]` at `η` is bounded by `Cn·w(ρₙ(x))` (the bound `|∂²_η r| ≤ Cw'` of (N)). -/
noncomputable def P2Atoms.withL2Nuis {N : ℕ → ℕ} (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) (w : ℝ → ℝ)
    (Cn : ℝ) : P2Atoms q r N :=
  { A with
    nuis1 := fun n u η => ∀ x,
      (∃ L : P2Vec r →L[ℝ] ℝ, HasFDerivWithinAt (fun e => R.r n u.ofLp e x) L (segment ℝ R.η₀ η) η ∧
        ‖L‖ ≤ Cn * w (R.ρ n x)) ∧
      ∀ a, ∃ L : P2Vec r →L[ℝ] ℝ, HasFDerivWithinAt (fun e => R.dr n a u.ofLp e x) L (segment ℝ R.η₀ η) η ∧
        ‖L‖ ≤ R.M n a x * w (R.ρ n x)
    nuis2 := fun n u η => ∀ x, ∃ (L1 : P2Vec r → P2Vec r →L[ℝ] ℝ) (L2 : P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ),
      (∀ η' ∈ segment ℝ R.η₀ η, HasFDerivWithinAt (fun e => R.r n u.ofLp e x) (L1 η') (segment ℝ R.η₀ η) η') ∧
      HasFDerivWithinAt L1 L2 (segment ℝ R.η₀ η) η ∧ ‖L2‖ ≤ Cn * w (R.ρ n x) }

/-- **Hypothesis (B) at `(ϑ₀,η)` read on `L²` representations**: some `R'` whitens `Σₙ(·,η)` (`V'V'ᵀ = Σₙ(0,η)`,
`V'⁻¹Σₙ(u,η)V'⁻ᵀ = I + E'ₙ(u)`) and satisfies the local hypotheses `LocalM` and `RegL4` (as the `baseB` clause of
`P3Atoms.withL2Local`, unbounded envelopes). -/
noncomputable def P2Atoms.withL2Base {N : ℕ → ℕ} (A : P2Atoms q r N)
    (Sig : ∀ n, (Fin q → ℝ) → P2Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) : P2Atoms q r N :=
  { A with
    baseB := fun η => ∃ (R' : L2Rep q (P2Vec r) N X) (V' : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ),
      (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = Sig n 0 η ∧
        ∀ u, (V' n)⁻¹ * Sig n u η * ((V' n)⁻¹)ᵀ = 1 + R'.E n u) ∧ R'.LocalM ∧ R'.RegL4 }

namespace P2Atoms

variable {N : ℕ → ℕ}

/-- `I + ΠR_{0,η₀}Π = I`: every eigenvalue of `ΠR_{0,η₀}Π` is `0`. -/
lemma l2_eig_base (R : L2Rep q (P2Vec r) N X) (n : ℕ) (i : Fin (N n)) :
    1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 R.η₀)).eigenvalues i = 1 := by
  have hb : BddSymb (R.ν n) (R.r n 0 R.η₀) 0 :=
    ⟨by rw [show R.r n 0 R.η₀ = fun _ => 0 from funext (R.r_zero n)]; exact aestronglyMeasurable_const,
      ae_of_all _ fun x => by rw [R.r_zero n x, abs_zero]⟩
  have h := R.eigen_of_range hb (c := 1) (C := 1) (ae_of_all _ fun x => by rw [R.r_zero n x]; norm_num) i
  exact le_antisymm h.2 h.1

/-- **The spectral clause of `HypC` at `(0,η₀)`** for the atoms read on `R`: `specLo = specHi = 1` once `Nₙ ≥ 1`. -/
theorem l2Spec_base (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) (hN : ∀ᶠ n in atTop, 0 < N n) :
    ∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ (A.withL2Spec R).specLo n 0 R.η₀ ∧
      (A.withL2Spec R).specHi n 0 R.η₀ ≤ C1 := by
  refine ⟨1, 1, one_pos, hN.mono fun n hn => ?_⟩
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hn⟩⟩
  have h0 : (WithLp.ofLp (0 : P2Vec q) : Fin q → ℝ) = 0 := rfl
  show 1 ≤ ⨅ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n (WithLp.ofLp (0 : P2Vec q)) R.η₀)).eigenvalues i)
    ∧ (⨆ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n)
      (R.r n (WithLp.ofLp (0 : P2Vec q)) R.η₀)).eigenvalues i)) ≤ 1
  rw [h0]
  exact ⟨le_ciInf fun i => (l2_eig_base R n i).ge, ciSup_le fun i => (l2_eig_base R n i).le⟩

/-- **The (N) clause of `HypC` at `η₀`** for the atoms read on `R`: the segment `[η₀,η₀]` is a point, so the
derivatives within it are `0`; the bounds need `Cn·w ≥ 0` and `Mₐ ≥ 0` (which `LocalM` gives, through (E)). -/
theorem l2Nuis_base (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t)
    (hCn : 0 ≤ Cn) (hL : R.LocalM) :
    ∀ᶠ n in atTop, ∀ η' ∈ segment ℝ R.η₀ R.η₀, (A.withL2Nuis R w Cn).nuis1 n 0 η' := by
  obtain ⟨-, -, hE⟩ := hL
  filter_upwards [hE 0] with n hn η' hη' x
  rw [segment_same, Set.mem_singleton_iff] at hη'
  subst hη'
  have hM : ∀ a, 0 ≤ R.M n a x := fun a =>
    (abs_nonneg _).trans ((hn 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl x).2.2.1 a)
  rw [segment_same]
  exact ⟨⟨0, hasFDerivWithinAt_singleton _ _, by rw [norm_zero]; exact mul_nonneg hCn (hw _)⟩,
    fun a => ⟨0, hasFDerivWithinAt_singleton _ _, by rw [norm_zero]; exact mul_nonneg (hM a) (hw _)⟩⟩

/-- **The (N) atom at `η₀`, every `u`**: with nonnegative envelopes `Mₐ`, the first-order atom holds at every `(n,u,η₀)`
(the segment `[η₀,η₀]` is a point). This gives the `nuis1` half of (N) on any `𝒰ₙ × {η₀}`. -/
theorem l2Nuis_at_base (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t)
    (hCn : 0 ≤ Cn) (hM : ∀ n a x, 0 ≤ R.M n a x) (n : ℕ) (u : P2Vec q) :
    (A.withL2Nuis R w Cn).nuis1 n u R.η₀ := by
  intro x
  rw [segment_same]
  exact ⟨⟨0, hasFDerivWithinAt_singleton _ _, by rw [norm_zero]; exact mul_nonneg hCn (hw _)⟩,
    fun a => ⟨0, hasFDerivWithinAt_singleton _ _, by rw [norm_zero]; exact mul_nonneg (hM n a x) (hw _)⟩⟩

/-- **The second-order (N) atom at `η₀`, every `u`** (the segment `[η₀,η₀]` is a point). -/
theorem l2Nuis2_at_base (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t)
    (hCn : 0 ≤ Cn) (n : ℕ) (u : P2Vec q) :
    (A.withL2Nuis R w Cn).nuis2 n u R.η₀ := by
  intro x
  rw [segment_same]
  refine ⟨fun _ => 0, (0 : P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ), fun η' hη' => ?_, hasFDerivWithinAt_singleton _ _, ?_⟩
  · rw [Set.mem_singleton_iff.1 hη']; exact hasFDerivWithinAt_singleton _ _
  · exact (le_of_eq ContinuousLinearMap.opNorm_zero).trans (mul_nonneg hCn (hw (R.ρ n x)))

/-- **(B) at `η₀`** for the atoms read by `withL2Base`, from a whitening of `Σₙ(·,η₀)` by `R` (`R.η₀ = η₀`),
`R.LocalM` and `R.RegL4`. -/
theorem l2Base_of (A : P2Atoms q r N) (Sig : ∀ n, (Fin q → ℝ) → P2Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (R : L2Rep q (P2Vec r) N X) {W : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ} (hW : R.WhitensCov Sig W)
    (hL : R.LocalM) (hR : R.RegL4) : (A.withL2Base (X := X) Sig).baseB R.η₀ :=
  ⟨R, W, fun n => ⟨(hW n).1, (hW n).2.1, fun u => (hW n).2.2 u R.η₀⟩, hL, hR⟩

/-- **The non-local inputs of `HypC` on `H = {η₀}`** (`hH` of `hypNlBetaLocal_of_l2`-type statements) for the atoms
`((A.withL2Spec R).withL2Nuis R w Cn).withL2Base Sig`, from a whitening, `LocalM`, `RegL4` of `R` and `Nₙ ≥ 1`. -/
theorem hH_base (A : P2Atoms q r N) (Sig : ∀ n, (Fin q → ℝ) → P2Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (R : L2Rep q (P2Vec r) N X) {W : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ} (hW : R.WhitensCov Sig W)
    (hL : R.LocalM) (hR : R.RegL4) (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (hN : ∀ᶠ n in atTop, 0 < N n) :
    ∀ η ∈ ({R.η₀} : Set (P2Vec r)),
      (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop,
        c1 ≤ (((A.withL2Spec R).withL2Nuis R w Cn).withL2Base (X := X) Sig).specLo n 0 η ∧
        (((A.withL2Spec R).withL2Nuis R w Cn).withL2Base (X := X) Sig).specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ R.η₀ η,
        (((A.withL2Spec R).withL2Nuis R w Cn).withL2Base (X := X) Sig).nuis1 n 0 η') ∧
      (((A.withL2Spec R).withL2Nuis R w Cn).withL2Base (X := X) Sig).baseB η := by
  intro η hη
  rw [Set.mem_singleton_iff] at hη
  subst hη
  exact ⟨l2Spec_base A R hN, l2Nuis_base (A.withL2Spec R) R w Cn hw hCn hL,
    l2Base_of ((A.withL2Spec R).withL2Nuis R w Cn) Sig R hW hL hR⟩

end P2Atoms

end MLEJets.Bridge
