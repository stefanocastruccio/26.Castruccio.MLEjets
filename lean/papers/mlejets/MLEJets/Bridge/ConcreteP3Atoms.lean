import MLEJets.Bridge.ConcreteP3Grid
import MLEJets.Bridge.ComposePart3Uniform
import MLEJets.Bridge.ComposePart3Near
import MLEJets.Bridge.ConcreteLinks
import MLEJets.Bridge.ConditionsInputsD1KL
import MLEJets.DeriveP3Reml

/-!
# The Part 3 atoms built from a finite representation: `P3RepMatches`, `P3AllMatches`, `P3RemlPath` discharged

The Part 3 analogue of `FinRep.toRep` / `FinHyps` (`MLEJets.Bridge.ConcreteLinks`). `MLEJets.Bridge.ConcreteP3` builds
the concrete Gaussian grid model `D.toModel A` from covariance data `D : P3CovData q r` and carries the opaque atoms
`A : P3Atoms q r D.N` as given. Here the atoms are **built** from a finite representation `F` of `Σₙ` (whitening
`V`), a reference weight `λ`, a nuisance envelope `w` and the sets `𝒰₀ₙ × H₀` of the statement
(`P3CovData.finAtoms`):

* pointwise atoms *are* the finite forms: `specLo`/`specHi` the extreme eigenvalues of `I + Φᵀdiag(r_{u,η})Φ`
  (`⨅`/`⨆`), `sigR`, `sigD` the restricted norms, `bessel` the Bessel bound (F3), `envL2`/`envL4` the sums
  `∑M_a²μ`, `∑M_a⁴μ`, `envSup` the maximum of `M_a⁺` over `{ρ ≤ A}`, `envE` (E) at the point;
* `lowFreq n C₀` is the finite (F5) `F.HF5 λ C₀ d` (aggregated, `n`-independent);
* **`nuis1 n u η` is `F.HN1seg w η`**, the finite first-order (N) along `{0} × [η₀,η]` (aggregated over `n`,
  `n`- and `u`-independent): this is exactly what `P3RepMatches.nuis` reads (resolving the conflict noted in
  `INPUTS_mlejets.md`, L5); `nuis2 n u η` is membership in `𝒰₀ₙ × H₀` (as `N1pt` in `FinRep.toRep`), so that (N) on
  `calU × H` places `calU × H` in `𝒰₀ × H₀`, where the finite (N) bundled in `P3FinHyps` holds;
* `baseB η` is (B) at `η` in finite form (the statement read by `P3RepMatches.bpt`);
* `Lreml` is the Gaussian log-likelihood ratio of the contrasts `Aₙᵀyₙ` (`contrCov`), so `P3RemlPath` is `rfl`.

`P3FinHyps` bundles the paper's hypotheses in finite form on `𝒰₀ × H₀` (as `FinHyps`). Proved:
`repMatches_finAtoms` (**`P3RepMatches`**), `allMatches_finAtoms` (**`P3AllMatches`**, `kl₂` by
`CovData.toReal_klDiv_eq_klM` for the covariance data `D.toCovData`), `remlPath_finAtoms` (**`P3RemlPath`**), and the
atom-reading grid links: `gridLocalLink_finAtoms` (**`P3GridLocalLink`**, from the structural part `P3GridRep`),
`gridGlobalLink_finAtoms` (**`P3GridGlobalLink`**, all fields; the link's `nuis` field is stated for sets inside
`𝒰₀ × H₀`), `gridUnifLink_toGrid` (**`P3GridUnifLink`**), `gridNearLink_of` (**`P3GridNearLink`**), `normJ_toGrid`
(**`normJ`** for `Δ = diag(J_h)^{-1/2}`), and `FinRep.ofFold` (the folded representation) with
`symbFoldLink_ofFold` (**`P3PcSymbFoldLink`**) and `gridRep_ofFold` (**`P3GridRep`**). All class 1.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density GaussianLean.Christoffel GaussianLean.TaperGrid
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r : ℕ}

/-! ### Monotonicity of (E) in the sets -/

lemma FinRep.HE.mono {m : ℕ → ℕ} {N : Type*} {F : FinRep q N m} {𝒰' 𝒰 : ℕ → Set (Fin q → ℝ)} {H' H : Set N}
    (h : F.HE 𝒰 H) (hs : FinRep.SetsSub 𝒰' H' 𝒰 H) : F.HE 𝒰' H' := by
  filter_upwards [h, hs] with n hn hsn u hu η hη
  exact hn u (hsn u hu η hη).1 η (hsn u hu η hη).2

namespace P3CovData

variable (D : P3CovData q r)

/-! ### The covariance data in local coordinates `Fin q → ℝ` -/

/-- The covariance data `CovData` of the Part 3 model in the coordinates `u ∈ Fin q → ℝ`: `Σₙ(u,η)`, the
`u_a`-derivatives `Δₙₐ Σ'ₐ(η)`, `η₀`. -/
noncomputable def toCovData : CovData D.N q (P3Vec r) where
  Sig n u η := D.Sig n (WithLp.toLp 2 u) η
  dSig n η a := D.Δ n a • D.dSig n η a
  η₀ := D.η0
  Sig_pd n _ η := D.Sig_pd n _ η
  dSig_symm n η a := D.symm_smul_dSig n η a

lemma toLp_smul_single (t : ℝ) (a : Fin q) :
    WithLp.toLp 2 (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) = t • EuclideanSpace.single a (1 : ℝ) := by
  ext i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

lemma toCovData_isDeriv : D.toCovData.IsDeriv := fun n η a => by
  show HasDerivAt (fun t : ℝ => D.Sig n (WithLp.toLp 2 (t • (Pi.single a (1 : ℝ) : Fin q → ℝ))) η)
    (D.Δ n a • D.dSig n η a) 0
  simp_rw [toLp_smul_single]
  exact D.hasDeriv n η a

lemma toLp_zero' : (WithLp.toLp 2 (0 : Fin q → ℝ) : P3Vec q) = 0 := rfl

/-- **(K) reading**: the divergence `KL(P_{0,η₀} ‖ P_{u,η₀})` of the laws of the data vector is finite and its real
value is the Gaussian divergence `𝒦ₙ(u,η₀) = klM` of the covariance data (`CovData.toReal_klDiv_eq_klM`). -/
lemma kl_law (n : ℕ) (u : Fin q → ℝ) :
    InformationTheory.klDiv (D.law n 0 D.η0) (D.law n (WithLp.toLp 2 u) D.η0) ≠ ⊤ ∧
      (InformationTheory.klDiv (D.law n 0 D.η0) (D.law n (WithLp.toLp 2 u) D.η0)).toReal =
        D.toCovData.klM n u D.toCovData.η₀ := by
  simp only [law, klDiv_map_ofLp]
  refine ⟨AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ (D.Sig_pd n _ _) (D.Sig_pd n _ _), ?_⟩
  exact D.toCovData.toReal_klDiv_eq_klM n u

/-! ### The atoms built from a finite representation -/

/-- **The Part 3 atoms read as finite forms** of the representation `F` (reference weight `lam`, dimension `dl` of
(F5), nuisance envelope `w`, sets `𝒰₀ × H₀`), with the REML criterion the contrast log-likelihood ratio for `Ac`. -/
noncomputable def finAtoms (F : FinRep q (P3Vec r) D.N) (w : ℝ → ℝ) (lam : ∀ n, Fin (F.K n) → ℝ) (dl : ℕ)
    (𝒰₀ : ℕ → Set (Fin q → ℝ)) (H₀ : Set (P3Vec r)) {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) : P3Atoms q r D.N where
  Lreml n u η y := (contrCov D.toCovData Ac hAc).logLik n u.ofLp η
    (AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 y))
  specLo n u η := ⨅ i, (1 + (symMat_isHermitian (F.Φ n) (F.r n u.ofLp η)).eigenvalues i)
  specHi n u η := ⨆ i, (1 + (symMat_isHermitian (F.Φ n) (F.r n u.ofLp η)).eigenvalues i)
  sigR n u η := sig (F.Φ n) (F.r n u.ofLp η)
  sigD n u η a := sig (F.Φ n) (F.dr n a u.ofLp η)
  bessel n := ∀ g : Fin (F.K n) → ℝ,
    ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
    (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j
  envL2 n a := ∑ j, F.M n a j ^ 2 * F.μ n j
  envL4 n a := ∑ j, F.M n a j ^ 4 * F.μ n j
  envSup n a A := ⨆ j : {j : Fin (F.K n) // F.ρ n j ≤ A}, max (F.M n a j) 0
  lowFreq _ C₀ := F.HF5 lam C₀ dl
  envE n u η := F.Ept n u.ofLp η
  nuis1 _ _ η := F.HN1seg w η
  nuis2 n u η := u.ofLp ∈ 𝒰₀ n ∧ η ∈ H₀
  baseB η := (∀ᶠ n in atTop, F.Ept n 0 η) ∧
    ∃ (F' : FinRep q (P3Vec r) D.N) (V' : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ),
      (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = D.Sig n 0 η) ∧
      (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * D.Sig n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ =
        1 + symMat (F'.Φ n) (F'.r n u F'.η₀)) ∧ F'.LocalM ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)

/-- **The paper's hypotheses in finite form** for the Part 3 model on `𝒰₀ × H₀` (the analogue of `FinHyps`):
nonempty data vectors, `F` based at `η₀` and whitening `Σₙ` by `V` at every `η`, no noise coordinate, `M ≥ 0`, the
nuisance envelope `w` (`HW` for the weight `lam`), the first-order (N) along every segment `[η₀,η]`, `η ∈ H₀`
(`HN1seg`), (N) on `𝒰₀ × H₀` (`HN1on`, `HNmixOn`, `HN2on`), (E) on `𝒰₀ × H₀` and `r` jointly `C²` there. -/
structure P3FinHyps (F : FinRep q (P3Vec r) D.N) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) (w : ℝ → ℝ)
    (lam : ∀ n, Fin (F.K n) → ℝ) (𝒰₀ : ℕ → Set (Fin q → ℝ)) (H₀ : Set (P3Vec r)) : Prop where
  N_pos : ∀ n, 0 < D.N n
  η₀_eq : F.η₀ = D.η0
  noise : D.noise = none
  whitens : F.WhitensCov D.toCovData.Sig V
  M_nonneg : ∀ n a j, 0 ≤ F.M n a j
  hW : F.HW w lam
  seg : ∀ η ∈ H₀, F.HN1seg w η
  nuis : ∃ Lη : ∀ n, (Fin q → ℝ) → P3Vec r → Fin (F.K n) → P3Vec r →L[ℝ] ℝ,
    F.HN1on w 𝒰₀ H₀ ∧ F.HNmixOn w 𝒰₀ H₀ Lη ∧ F.HN2on w 𝒰₀ H₀ Lη
  hE : F.HE 𝒰₀ H₀
  c2 : F.HC2on 𝒰₀ H₀

variable {D} {F : FinRep q (P3Vec r) D.N} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {w : ℝ → ℝ}
  {lam : ∀ n, Fin (F.K n) → ℝ} {dl : ℕ} {𝒰₀ : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)} {k : ℕ → ℕ}
  {Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ} {hAc : ∀ n, Function.Injective (Ac n).mulVec}

/-! ### Elementary readings of the spectral and envelope atoms -/

lemma specLo_le_eig (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (i : Fin (D.N n)) :
    (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc).specLo n (WithLp.toLp 2 u) η ≤
      1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i :=
  ciInf_le (f := fun i => 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i)
    (Set.finite_range _).bddBelow i

lemma eig_le_specHi (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (i : Fin (D.N n)) :
    1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤
      (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc).specHi n (WithLp.toLp 2 u) η :=
  le_ciSup (f := fun i => 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i)
    (Set.finite_range _).bddAbove i

lemma spec_le_of (hN : ∀ n, 0 < D.N n) (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (c C : ℝ)
    (h : ∀ i, c ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ C) :
    c ≤ (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc).specLo n (WithLp.toLp 2 u) η ∧
      (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc).specHi n (WithLp.toLp 2 u) η ≤ C := by
  have : Nonempty (Fin (D.N n)) := ⟨⟨0, hN n⟩⟩
  exact ⟨le_ciInf fun i => (h i).1, ciSup_le fun i => (h i).2⟩

lemma le_envSup (n : ℕ) (a : Fin q) (A : ℝ) (j : Fin (F.K n)) (hj : F.ρ n j ≤ A) :
    F.M n a j ≤ (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc).envSup n a A :=
  (le_max_left _ _).trans (le_ciSup (f := fun j : {j : Fin (F.K n) // F.ρ n j ≤ A} => max (F.M n a j) 0)
    (Set.finite_range _).bddAbove ⟨j, hj⟩)

lemma abs_envSup_le (n : ℕ) (a : Fin q) (A ε : ℝ) (hε : 0 ≤ ε) (h : ∀ j, F.ρ n j ≤ A → F.M n a j ≤ ε) :
    |(D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc).envSup n a A| ≤ ε := by
  show |⨆ j : {j : Fin (F.K n) // F.ρ n j ≤ A}, max (F.M n a j) 0| ≤ ε
  rcases isEmpty_or_nonempty {j : Fin (F.K n) // F.ρ n j ≤ A} with hE | hE
  · rw [Real.iSup_of_isEmpty, abs_zero]; exact hε
  · obtain ⟨j₀⟩ := hE
    have : Nonempty {j : Fin (F.K n) // F.ρ n j ≤ A} := ⟨j₀⟩
    have h0 : 0 ≤ ⨆ j : {j : Fin (F.K n) // F.ρ n j ≤ A}, max (F.M n a j) 0 :=
      (le_max_right _ _).trans (le_ciSup (f := fun j : {j : Fin (F.K n) // F.ρ n j ≤ A} => max (F.M n a j) 0)
        (Set.finite_range _).bddAbove j₀)
    rw [abs_of_nonneg h0]
    exact ciSup_le fun j => max_le (h j j.2) hε

/-! ### `P3RemlPath`, `P3RepMatches`, `P3AllMatches` -/

/-- **`P3RemlPath` holds for the built atoms** (the REML criterion is the contrast log-likelihood ratio by
definition). -/
theorem remlPath_finAtoms :
    P3RemlPath (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)) D.toCovData Ac hAc :=
  fun _ _ _ _ => rfl

/-- **`P3RepMatches` holds for the built atoms**, under the paper's hypotheses in finite form, with
`SigN = Σₙ`, `dSigN η a = Δₙₐ Σ'ₐ(η)` (those of `isCovModel_toModel`). -/
theorem repMatches_finAtoms (h : D.P3FinHyps F V w lam 𝒰₀ H₀) (nobs : ℕ → ℝ) :
    P3RepMatches (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)) nobs D.Sig
      (fun n η a => D.Δ n a • D.dSig n η a) F V where
  sigD_eq _ _ _ _ := rfl
  bessel _ hn := hn
  hf4 h4 := by
    obtain ⟨c, C, -, -, henv, -⟩ := h4
    have hjet : ∀ a, (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)).jet a := fun a => by
      show D.noise ≠ some a
      rw [h.noise]; simp
    refine ⟨h.M_nonneg, ⟨C, Filter.eventually_all.2 fun a => (henv a (hjet a)).1⟩,
      fun a => (henv a (hjet a)).2.1, fun a A ε hε => ?_⟩
    filter_upwards [(tendsto_order.1 ((henv a (hjet a)).2.2 A)).2 ε hε] with n hn j hj
    exact (le_envSup (w := w) (lam := lam) (dl := dl) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) n a A j hj).trans hn.le
  envE _ _ _ hE := hE
  specLo_le n η i := specLo_le_eig (w := w) (lam := lam) (dl := dl) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) n 0 η i
  le_specHi n η i := eig_le_specHi (w := w) (lam := lam) (dl := dl) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) n 0 η i
  nuis η h5 hN := by
    obtain ⟨C₀, hev⟩ := h5
    obtain ⟨n₀, h5'⟩ := hev.exists
    obtain ⟨n₁, hseg⟩ := hN.exists
    exact ⟨lam, w, C₀, dl, h5', h.hW, hseg η (right_mem_segment ℝ _ _)⟩
  bpt _ hB := hB
  repN η n u := (h.whitens n).2.2 u η
  derivN η n a := D.toCovData_isDeriv n η a

/-- (N) of the built atoms on `calU × H` places `calU × H` in `𝒰₀ × H₀`. -/
lemma setsSub_of_hypN {calU : ℕ → Set (P3Vec q)} {H : Set (P3Vec r)}
    (hN : (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)).HypN calU H) : FinRep.SetsSub (preU calU) H 𝒰₀ H₀ :=
  hN.mono fun _ hn _ hu η hη => (hn _ hu η hη).2

/-- **`P3AllMatches` holds for the built atoms**, under the paper's hypotheses in finite form, for the covariance
data `D.toCovData` (`kl₂` by `CovData.toReal_klDiv_eq_klM`). -/
theorem allMatches_finAtoms (h : D.P3FinHyps F V w lam 𝒰₀ H₀) :
    P3AllMatches (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)) D.toCovData F where
  specLo_le n u η i := specLo_le_eig (w := w) (lam := lam) (dl := dl) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) n u η i
  le_specHi n u η i := eig_le_specHi (w := w) (lam := lam) (dl := dl) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) n u η i
  kl₂ n u := D.kl_law n u
  nuis calU H h5 hN := by
    obtain ⟨C₀, hev⟩ := h5
    obtain ⟨n₀, h5'⟩ := hev.exists
    obtain ⟨Lη, hN1, -⟩ := h.nuis
    exact ⟨lam, w, C₀, dl, h5', h.hW, hN1.mono (setsSub_of_hypN hN)⟩
  reg calU H h5 _ hN := by
    obtain ⟨C₀, hev⟩ := h5
    obtain ⟨n₀, h5'⟩ := hev.exists
    obtain ⟨Lη, hN1, hmix, hN2⟩ := h.nuis
    have hs := setsSub_of_hypN hN
    exact ⟨lam, w, C₀, dl, Lη, h5', h.hW, hN1.mono hs, h.hE.mono hs, h.c2.mono hs, hmix.mono hs, hN2.mono hs⟩

/-- **`hcond` for the concrete model with the built atoms**: the skeleton's hypotheses of `thm:lk-main`(c) at `η`
give `P3PaperHypNuis` at `η` (`hcond_of_p3RepMatches` with `P3RepMatches` proved). -/
theorem hcond_finAtoms (h : D.P3FinHyps F V w lam 𝒰₀ H₀) (nobs : ℕ → ℝ) :
    ∀ η, (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)).HypC nobs η →
      P3PaperHypNuis (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)) D.Sig
        (fun n η a => D.Δ n a • D.dSig n η a) F V η :=
  hcond_of_p3RepMatches (repMatches_finAtoms h nobs) h.η₀_eq (fun n η => D.Sig_pd n 0 η)

/-! ### The atom-reading grid links -/

section GridLinks

variable {d : ℕ}

/-- **`P3GridLocalLink` holds for the built atoms** (any grid `G` of the model), given its structural part
`P3GridRep` (Bessel identity, Christoffel bound, finite `dω`, envelopes `M_a = C₁Δ_{aa}m_{γ_a}`), `F` based at
`η₀` and whitening `Σₙ` by `V`, no noise coordinate, and the (F5) weight and dimension of the atoms equal to the
link's `λ` and `d`. -/
theorem gridLocalLink_finAtoms (hη : F.η₀ = D.η0) (hnoise : D.noise = none) (hwh : F.WhitensCov D.toCovData.Sig V)
    {hg : ℕ → ℝ} {γ : Fin q → ℝ} {Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)} {Cs : ℝ}
    (RL : P3GridRep F hg γ Fh Tg node lam Cs D.Δ) (G : P3Grid (D.toModel (D.finAtoms F w lam d 𝒰₀ H₀ Ac hAc))) :
    P3GridLocalLink G F hg γ Fh Tg node lam Cs where
  η₀_eq := hη
  noise := hnoise
  one_le_Cs := RL.one_le_Cs
  mu_specW := RL.mu_specW
  mu_le := RL.mu_le
  lam_nonneg := RL.lam_nonneg
  lam_ball := RL.lam_ball
  lam_int := RL.lam_int
  M_eq := RL.M_eq
  sigD_eq n u a := by
    show sig (F.Φ n) (F.dr n a u D.η0) = sig (F.Φ n) (F.dr n a u F.η₀)
    rw [hη]
  bessel _ hn := hn
  envL2_eq _ _ := rfl
  envL4_eq _ _ := rfl
  envSup_le n a A ε hε hM := abs_envSup_le (w := w) (lam := lam) (dl := d) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac)
    (hAc := hAc) n a A ε hε hM
  envE n u hE := by
    show F.Ept n u D.η0
    rw [← hη]; exact hE
  lowFreq C₀ h5 := ⟨C₀, Eventually.of_forall fun _ => h5⟩
  baseB hL hc := by
    refine ⟨?_, F, V, fun n => ?_, fun n u => ?_, hL, ?_⟩
    · filter_upwards [hL.2.2.2 0] with n hn
      have := hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl
      rwa [hη] at this
    · have h1 := hwh n
      refine ⟨h1.1, ?_⟩
      have e := h1.2.1
      show V n * (V n)ᵀ = D.Sig n 0 D.η0
      rw [e, ← hη]; rfl
    · show (V n)⁻¹ * D.Sig n (WithLp.toLp 2 u) D.η0 * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀)
      rw [← hη]; exact (hwh n).2.2 u F.η₀
    · exact hc

/-- **`P3GridGlobalLink` for the built atoms** (all fields): `w_nonneg`, `spec_le`, `sigR_eq`, `sigD_eq`, `envE` hold
by construction; `nuis` for the sets `calU × H` inside the statement's sets `𝒰₀ × H₀` (the premise of the field,
round-25 merge), with `HN1seg` along the segments of `H₀`. -/
theorem gridGlobalLink_finAtoms (hN : ∀ n, 0 < D.N n) (hw : ∀ x, 0 ≤ w x) (hseg : ∀ η ∈ H₀, F.HN1seg w η) :
    P3GridGlobalLink (D.toModel (D.finAtoms F w lam dl 𝒰₀ H₀ Ac hAc)) F w 𝒰₀ H₀ where
  w_nonneg := hw
  spec_le n u η c C h := spec_le_of (w := w) (lam := lam) (dl := dl) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) hN n u η c C h
  sigR_eq _ _ _ := rfl
  sigD_eq _ _ _ _ := rfl
  envE _ _ _ hE := hE
  nuis calU H Lη hsub _ _ _ := by
    filter_upwards [hsub] with n hn u hu η hη
    have := hn u.ofLp hu η hη
    exact ⟨hseg η this.2, this⟩

/-- **`P3GridUnifLink` holds for the concrete grid** at every nuisance value `η*`, with `fu n v η = f_{ϑ₀+Δₙv,η}`,
`du n v η a = ∂_af_{ϑ₀+Δₙv,η}`, given `s_{θ_u,a} ∈ L²(C_h)`. -/
theorem gridUnifLink_toGrid {M : P3Model q r} (G : P3GridData M d) (ηs : P3Vec r)
    (hL2 : ∀ n u a, MemLp (p3SymU G.h (fun n v η => G.dens n (WithLp.toLp 2 v) η)
      (fun n v η a => G.ddens n (WithLp.toLp 2 v) η a) ηs n u a) 2
        (volume.restrict (gridCube (d := d) (G.h n) 0))) :
    P3GridUnifLink G.toGrid ηs G.h (fun n v η => G.dens n (WithLp.toLp 2 v) η)
      (fun n v η a => G.ddens n (WithLp.toLp 2 v) η a) G.cD where
  cD_nonneg := G.cD_pos.le
  memL2 := hL2
  Jw_eq _ _ _ _ := rfl

/-- **`P3GridNearLink` for the concrete model and grid**: `Δ ≥ 0` holds (`Δ > 0` in `P3CovData`); the scales of
`sec:unknown` (`L > 0`, `Δ_{ββ}L → 0`) and the reading of the atom `AssKiii` (Assumption K(iii) gives Assumption D on
the near regions) are the remaining fields. -/
theorem gridNearLink_toGrid (A : P3Atoms q r D.N) (G : P3GridData (D.toModel A) d) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U : ℕ → Set (P3Vec q)) (hL : ∀ᶠ n in atTop, 0 < Lh n)
    (hscale : Tendsto (fun n => |D.Δ n iβ| * Lh n) atTop (𝓝 0))
    (hK : G.AssKiii → ∀ C0 : ℝ, 1 ≤ C0 →
      G.toGrid.AssD (fun n => {u | u ∈ U n ∧ |D.Δ n iβ * u iβ| ≤ C0 / Lh n})) :
    P3GridNearLink G.toGrid iβ Lh U :=
  ⟨fun n a => (D.Δ_pos n a).le, hL, hscale, hK⟩

lemma rpow_neg_half_pos {x : ℝ} (h : 0 < x ^ (-(1 : ℝ) / 2)) : 0 < x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [Real.rpow_def_of_neg hx] at h
    have : Real.cos (-(1 : ℝ) / 2 * Real.pi) = 0 := by
      rw [show -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [this, mul_zero] at h
    exact absurd h (lt_irrefl 0)
  · rw [hx, Real.zero_rpow (by norm_num)] at h
    exact absurd h (lt_irrefl 0)
  · exact hx

/-- **`normJ` for the concrete model and grid**: if the norming of the model is `Δ_{h,aa} = J_{h,aa}^{-1/2}` with
`J_{h,aa} = (c_D/2)∫_{C_h}s_a²` the Whittle value at the truth, then `normJ` holds (positivity of `J_{h,aa}` follows
from `Δ > 0`). -/
theorem normJ_toGrid (A : P3Atoms q r D.N) (G : P3GridData (D.toModel A) d)
    (hΔ : ∀ n a, D.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2)) :
    G.toGrid.normJ := fun n a => by
  rw [G.Jw_zero n a a]
  have e : (D.toModel A).Δ n a = D.Δ n a := rfl
  refine ⟨rpow_neg_half_pos ?_, by rw [e, hΔ]⟩
  rw [← hΔ]; exact D.Δ_pos n a

/-- **`lem:pc-env` on the concrete model and grid**: with the norming `Δ_{h,aa} = J_{h,aa}^{-1/2}`
(`J_{h,aa} = (c_D/2)∫_{C_h}s_a²`), Assumptions A–B at `η₀` (grid regime `hₙ → 0`, `2γ_a ≤ d` as in Assumption B, and (B1)–(B2)) and the
first part of Assumption C (`∫_{C_h}m_{γ_a}² ≤ CJ_{h,aa}`) give the envelope system (e1)–(e4) for
`(m_{γ_a}, Δ_{h,aa})` (`hypPcEnv_of_link` with `P3GridEnvLink` and `normJ` proved). -/
theorem P3_lem_pc_env_concrete (A : P3Atoms q r D.N) (G : P3GridData (D.toModel A) d)
    (hΔ : ∀ n a, D.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hA : G.toGrid.AssAB D.η0) (hC1 : G.toGrid.AssC1) :
    ∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a)) (fun n => D.Δ n a) G.A :=
  hypPcEnv_of_link G.envLink_toGrid (normJ_toGrid A G hΔ) hA hC1

/-- **`thm:info` on the concrete model and grid with the norming `Δ_{h,aa} = J_{h,aa}^{-1/2}`** (`normJ` proved,
`normJ_toGrid`): `Δ(I - J)Δ → 0`; remaining: the named input `P3PcInfoInput` (D7) and `s_a ∈ L²(C_h)`. -/
theorem P3_thm_info_concrete_norm (A : P3Atoms q r D.N) (G : P3GridData (D.toModel A) d)
    (hΔ : ∀ n a, D.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0)))
    (hin : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a)) (fun n => (D.toModel A).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (D.toModel A).η0) G.γ G.s →
      P3PcInfoInput G.h G.f G.g G.γ (D.toModel A).Δ (N := (D.toModel A).N) (fun n u => D.Sig n u D.η0)
        (fun n a => D.dSig n D.η0 a) G.cD)
    (hA : G.toGrid.AssAB (D.toModel A).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((D.toModel A).Δ n)
      ((D.toModel A).Info n 0 (D.toModel A).η0 - G.toGrid.Jw n 0 (D.toModel A).η0)) atTop (𝓝 0) :=
  P3_thm_info_concrete D A G hL2 hin (normJ_toGrid A G hΔ) hA hC1

end GridLinks

end P3CovData

/-! ### The folded representation: `P3PcSymbFoldLink`, `P3GridRep` -/

namespace FinRep

variable {N : Type*} {m : ℕ → ℕ} {d : ℕ}

/-- **The folded finite representation** of `sec:pc-verify` at the nodes `ω_j` of `C_h`: given an isometry `Φ`,
`r_{u,η}(ω_j) = f_{u,η,h}(ω_j)/f_{0,h}(ω_j) - 1`, `∂_{u_a}r = Δ_{aa}(∂_af_{u,η})_h/f_{0,h}`,
`∂_{u_b}∂_{u_a}r = Δ_{aa}Δ_{bb}(∂_a∂_bf_{u,η})_h/f_{0,h}`, `μ = specW Φ` (the Bessel weight `μ⁰`), envelopes
`M_a = C₁Δ_{aa}m_{γ_a}(ω_j)` and radii `ρ`. -/
noncomputable def ofFold (K : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ) (Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1)
    (η₀ : N) (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (fu : ℕ → (Fin q → ℝ) → N → (Fin d → ℝ) → ℝ) (du : ℕ → (Fin q → ℝ) → N → Fin q → (Fin d → ℝ) → ℝ)
    (d2u : ℕ → (Fin q → ℝ) → N → Fin q → Fin q → (Fin d → ℝ) → ℝ) (f0 : ℕ → (Fin d → ℝ) → ℝ)
    (hf0 : ∀ n, fu n 0 η₀ = f0 n) (hpos : ∀ n j, foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) ≠ 0)
    (γ : Fin q → ℝ) (Cs : ℝ) (ρ : ∀ n, Fin (K n) → ℝ) : FinRep q N m where
  K := K
  Φ := Φ
  Φ_iso := Φ_iso
  η₀ := η₀
  r n u η j := foldSum (h n) (fu n u η) (WithLp.ofLp (node n j)) / foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) - 1
  r_zero n j := by rw [hf0, div_self (hpos n j), sub_self]
  Dr n u η j := ∑ a, (Δ n a * (foldSum (h n) (du n u η a) (WithLp.ofLp (node n j)) /
    foldSum (h n) (f0 n) (WithLp.ofLp (node n j)))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a
  D2r n a u η j := ∑ b, (Δ n a * Δ n b * (foldSum (h n) (d2u n u η a b) (WithLp.ofLp (node n j)) /
    foldSum (h n) (f0 n) (WithLp.ofLp (node n j)))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b
  μ n := specW (Φ n)
  M n a j := Cs * (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)))
  ρ := ρ

variable {K : ℕ → ℕ} {Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ} {Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1} {η₀ : N}
  {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
  {fu : ℕ → (Fin q → ℝ) → N → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → N → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → N → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}
  {hf0 : ∀ n, fu n 0 η₀ = f0 n} {hpos : ∀ n j, foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) ≠ 0}
  {γ : Fin q → ℝ} {Cs : ℝ} {ρ : ∀ n, Fin (K n) → ℝ}

lemma sum_smul_proj_single (c : Fin q → ℝ) (a : Fin q) :
    (∑ b, c b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) (Pi.single a 1) = c a := by
  rw [sum_apply]
  simp [Pi.single_apply]

/-- **`P3PcSymbFoldLink` holds for the folded representation.** -/
theorem symbFoldLink_ofFold :
    P3PcSymbFoldLink (ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ Cs ρ) Δ h node fu du d2u f0 where
  r_eq _ _ _ _ := rfl
  dr_eq _ _ _ _ a := sum_smul_proj_single _ a
  d2r_eq _ _ _ _ _ b := sum_smul_proj_single _ b

end FinRep

namespace FinRep

variable {m : ℕ → ℕ} {d : ℕ}
variable {K : ℕ → ℕ} {Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ} {Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1} {η₀ : P3Vec r}
  {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
  {fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}
  {hf0 : ∀ n, fu n 0 η₀ = f0 n} {hpos : ∀ n j, foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) ≠ 0}
  {γ : Fin q → ℝ} {Cs : ℝ} {ρ : ∀ n, Fin (K n) → ℝ}

/-- **`P3GridRep` for the folded representation**: `μ = specW Φ` and `M_a = C₁Δ_{aa}m_{γ_a}` hold by construction;
the Christoffel bound `μ_j ≤ Π(ω_j,ω_j)λ_j` and the finite forms of `dω` (`lam_ball`, `lam_int`) are the remaining
fields. -/
theorem gridRep_ofFold {Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    {lam : ∀ n, Fin (K n) → ℝ} (hCs : 1 ≤ Cs)
    (hmu : ∀ n j (κ : ℝ), (∀ a : EuclideanSpace ℝ (Fin d) → ℂ, gridNorm Fh (h n) (trigPoly (Tg n) a) ≤ 1 →
      Fh (h n) (node n j) * ‖trigPoly (Tg n) a (node n j)‖ ^ 2 ≤ κ) → specW (Φ n) j ≤ κ * lam n j)
    (hlam : ∀ n j, 0 ≤ lam n j)
    (hball : ∃ Cv : ℝ, ∀ n, ∀ A : ℝ, 1 ≤ A →
      ∑ j ∈ Finset.univ.filter (fun j => ρ n j ≤ A), lam n j ≤ Cv * A ^ d)
    (hint : ∃ Cl : ℝ, ∀ n a, ∑ j, mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ^ 2 * lam n j ≤
      Cl * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2) :
    P3GridRep (ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ Cs ρ) h γ Fh Tg node lam Cs Δ :=
  ⟨hCs, fun _ => rfl, hmu, hlam, hball, hint, fun _ _ _ => rfl⟩

end FinRep

end MLEJets.Bridge
