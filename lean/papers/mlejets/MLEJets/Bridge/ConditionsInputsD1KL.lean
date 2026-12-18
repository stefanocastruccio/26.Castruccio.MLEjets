import MLEJets.Bridge.ComposeP3
import MLEJets.Bridge.ConditionsInputsKL
import MLEJets.AffineParam

/-!
# Step 1 of the proof of (d) for Parts 2 and 3 from the paper's hypotheses: `P2LkKLMat`, `P3LkKLMat`

The Part 2/3 analogues of `lkKLMat_of_paperHyps` (`MLEJets.Bridge.ConditionsInputs`): the Kullback–Leibler lower
bound `𝒦ₙ(u,η) ≥ c‖u‖² - C₀` on `Uₙ × H` (the conclusion of `P2LkKLMat` / `P3LkKLMat`, `MLEJets.GaussianD1P23`) from
the skeleton's `AllHyp` read through a link between the opaque atoms of the model and a finite representation `F`.
The analysis is `klM_lower_of_fin` (`MLEJets.Bridge.ConditionsInputsKL`).

## Main results

* `P2AllMatches`, `P3AllMatches`: the link (complement of `P2RepMatches`/`P3RepMatches`, which only reads the
  hypotheses of (c)): (F1) at `(u,η)` (the atoms `specLo`, `specHi` bound the spectrum of `I + Φᵀdiag(r_{u,η})Φ`),
  (K) (`KL(P₀ ‖ P_{u,η₀})` of the skeleton is the Gaussian divergence `CovData.klM`), and (F5) + (N) on `𝒰ₙ × H`
  give `F.HF5`, `F.HW`, `F.HN1on`; and (field `reg`) (F5), (E), (N) on `𝒰ₙ × H` give in addition (E) at every point
  (`F.HE`), the joint `C²` of `r` in `(u,η)` (`F.HC2on`), `|∂_{u_a}∂_η r| ≤ M_a w'` and `|∂²_η r| ≤ C w'`
  (`F.HNmixOn`, `F.HN2on`).
* `p2LkKLMat_of_fin`, `p3LkKLMat_of_fin`: the conclusion of `P2LkKLMat`/`P3LkKLMat` (unfolded) for any covariance data
  `C` whitened by `F` (`F.WhitensCov C.Sig V`), from (F3) (`bessel` link) and the `AllMatches` link.
* `whitensCov_of_p2RepMatches`, `whitensCov_of_p3RepMatches`: `F.WhitensCov C.Sig V` from `P2RepMatches.repN` when
  `C.Sig n u η = SigN n u η` (as for `P2IsCovModel.cov`; the `_paperHyps` corollaries `p2LkKLMat_of_paperHyps`,
  `p3LkKLMat_of_paperHyps` are in `MLEJets.GaussianD1P23`, where `P2LkKLMat` lives).
* `P2IsCovModel.cov`, `P3IsCovModel.cov` (the covariance data of the model) and the (d3) conditions in convex-set form
  `P2LkSupMatWithin`, `P3LkSupMatWithin` (moved here from `MLEJets.GaussianD1P23` so that their derivation,
  `MLEJets.DeriveP23Sup`, need not import that module).

Auxiliary: `norm_le_norm_toLp` (sup norm `≤` Euclidean norm), `subset_p2CubeHull`, `subset_p3CubeHull`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton GaussianLean Set
open scoped ENNReal

/-- The sup norm of `u : Fin q → ℝ` is at most its Euclidean norm. -/
lemma norm_le_norm_toLp {q : ℕ} (u : Fin q → ℝ) : ‖u‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q)) i

/-- `‖toLp u‖² ≤ K²‖u‖²` with a constant `K > 0` (equivalence of norms on `ℝ^q`). -/
lemma exists_sq_norm_toLp_le (q : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ u : Fin q → ℝ,
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_toLp_le q
  refine ⟨K + 1, by linarith, fun u => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hK u).trans (by nlinarith [norm_nonneg u])) 2

/-- From `ofReal x ≤ κ` with `κ ≠ ⊤`, `x ≤ κ.toReal`. -/
lemma le_toReal_of_ofReal_le {x : ℝ} {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (h : ENNReal.ofReal x ≤ κ) : x ≤ κ.toReal :=
  (le_max_left x 0).trans (by rw [← ENNReal.toReal_ofReal']; exact ENNReal.toReal_mono hκ h)

/-- **The KL lower bound in Euclidean coordinates** from the one in sup-norm coordinates: if
`c‖u‖² - C₀ ≤ f u` (sup norm) on `{u | toLp u ∈ U}`, then `(c/K²)‖v‖² - C₀ ≤ f v.ofLp` on `U` (Euclidean norm). -/
lemma kl_lower_euclid {q : ℕ} {U : Set (EuclideanSpace ℝ (Fin q))} {f : (Fin q → ℝ) → ℝ} {c C₀ K : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hKu : ∀ u : Fin q → ℝ,
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2)
    (h : ∀ u : Fin q → ℝ, WithLp.toLp 2 u ∈ U → c * ‖u‖ ^ 2 - C₀ ≤ f u) :
    ∀ v ∈ U, c / K ^ 2 * ‖v‖ ^ 2 - C₀ ≤ f v.ofLp := by
  intro v hv
  have h1 := h v.ofLp (by simpa using hv)
  have h2 := hKu v.ofLp
  simp only [WithLp.toLp_ofLp] at h2
  have hK2 : 0 < K ^ 2 := by positivity
  have : c / K ^ 2 * ‖v‖ ^ 2 ≤ c * ‖v.ofLp‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK2]; nlinarith
  linarith

section P2

variable {q r : ℕ}

/-- Every set lies in its Part 2 cube hull: `U ⊆ U⁺`. -/
lemma subset_p2CubeHull (U : Set (P2Vec q)) : U ⊆ P2cubeHull U := fun y hy =>
  ⟨fun i => ⌊y i⌋, ⟨y, hy, fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩,
    fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

/-- **The skeleton's global hypotheses of Part 2 mean their finite matrix forms** (link for Step 1 of (d); complement
of `P2RepMatches`, which reads the hypotheses of (c) at `u = 0`). Each field reads one skeleton atom:
* `specLo_le`, `le_specHi`: the atoms `specLo`, `specHi` of (F1) at `(u,η)` bound the spectrum of
  `I + Φᵀdiag(r_{u,η})Φ` (pointwise; generalizes `P2RepMatches.specLo_le`, `le_specHi` from `u = 0`);
* `kl₂`: the skeleton's `KL(P₀ ‖ P_{u,η₀})` (Mathlib's `klDiv` of the laws of the observations) is finite and equals the
  Gaussian divergence `𝒦ₙ(u,η₀) = C.klM n u η₀` of the covariance data `C` (pointwise);
* `nuis`: (F5) and (N) on `𝒰ₙ × H` give `F.HF5`, `F.HW` and the first-order bound `F.HN1on` (aggregated, as
  `AllMatches.nuis`);
* `reg`: (F5), (E) and (N) (first and second order) on `𝒰ₙ × H` give, with one envelope `w` and one field
  `Lη = ∂_η r`, `F.HF5`, `F.HW`, `F.HN1on`, (E) at every point of `𝒰ₙ × H` (`F.HE`), the joint `C¹` of `r` in
  `(u,η)` (`F.HC2on`, joint `C²`), `|∂_{u_a}∂_η r| ≤ M_a w'` (`F.HNmixOn`) and `|∂²_η r| ≤ C w'` (`F.HN2on`) (as
  `AllMatches.reg`; inputs of the analysis behind `P2LkSupMatWithin`). -/
structure P2AllMatches (M : P2Model q r) (C : CovData M.N q (P2Vec r)) (F : FinRep q (P2Vec r) M.N) : Prop where
  specLo_le : ∀ n (u : Fin q → ℝ) η i,
    M.specLo n (WithLp.toLp 2 u) η ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i
  le_specHi : ∀ n (u : Fin q → ℝ) η i,
    1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ M.specHi n (WithLp.toLp 2 u) η
  kl₂ : ∀ n (u : Fin q → ℝ), InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0) ≠ ⊤ ∧
    (InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0)).toReal = C.klM n u C.η₀
  nuis : ∀ (calU : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)), M.HypF5 → M.HypN calU H →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H
  reg : ∀ (calU : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)), M.HypF5 → M.HypE calU H → M.HypN calU H →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ)
      (Lη : ∀ n, (Fin q → ℝ) → P2Vec r → Fin (F.K n) → P2Vec r →L[ℝ] ℝ),
      F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        F.HE (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧ F.HC2on (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        F.HNmixOn w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη ∧
        F.HN2on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη

variable {M : P2Model q r} {C : CovData M.N q (P2Vec r)} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P2LkKLMat` (unfolded) from the paper's hypotheses** (Step 1 of the proof of (d), Part 2): for covariance data
`C` whitened by `F` (`F.WhitensCov C.Sig V`, `F.η₀ = C.η₀ = η₀`), (F3) through the `bessel` link and (F1), (K),
(F5), (N) through `P2AllMatches`; the analysis is `klM_lower_of_fin`, the change between the Euclidean norm of
`P2Vec q` and the sup norm of `Fin q → ℝ` is `kl_lower_euclid`. -/
theorem p2LkKLMat_of_fin (nobs : ℕ → ℝ) (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (hηM : C.η₀ = M.η0)
    (hbessel : ∀ n, M.bessel n → ∀ g : Fin (F.K n) → ℝ,
      ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
      (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j)
    (hA : P2AllMatches M C F) :
    ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, -, h5, -, hN, ⟨cK, CK, hcK, hK⟩, -⟩ := hAll
  have hηF : F.η₀ = M.η0 := hη.trans hηM
  have h0H : F.η₀ ∈ H := hηF ▸ hP.η0_mem
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p2CubeHull (U n) hu)
  obtain ⟨lam, w, C₀, d', h5', hW', hN'⟩ := hA.nuis calU H h5 hN
  have hF1' : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      c * ‖u‖ ^ 2 - CK ≤ C.klM n u C.η₀ := by
    refine ⟨cK, CK, hcK, hK.mono fun n hn u hu => ?_⟩
    have h1 := le_toReal_of_ofReal_le (hA.kl₂ n u).1 (hn _ hu).2
    rw [(hA.kl₂ n u).2] at h1
    have h2 := norm_le_norm_toLp u
    have : cK * ‖u‖ ^ 2 ≤ cK * ‖(WithLp.toLp 2 u : P2Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hcK.le
    linarith
  obtain ⟨c, C₀', hc, hev⟩ := klM_lower_of_fin hW hη hU hP.H_convex h0H hD hc₁ hF1' hK'
    (h3.mono fun n hn => hbessel n hn) h5' hW' hN'
  obtain ⟨K, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  refine ⟨c / K ^ 2, C₀', by positivity, hev.mono fun n hn v hv η hη => ?_⟩
  exact kl_lower_euclid (f := fun u => C.klM n u η) hc hK0 hKu (fun u hu => hn u hu η hη) v hv

/-- **`F` whitens covariance data `C` with `Σₙ(u,η) = SigN n u η`** (e.g. `P2IsCovModel.cov`) of a Part 2 model (`P2RepMatches.repN` at every `η`, and at
`(0,η₀)`, where `r_{0,η₀} = 0`, it gives `VₙVₙᵀ = Σₙ(0,η₀)`). -/
theorem whitensCov_of_p2RepMatches {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}
    (h0 : P2PaperHyp0 M Sig dSig F V) (hM : P2RepMatches M nobs SigN dSigN F V)
    (hS : ∀ n (u : Fin q → ℝ) η, C.Sig n u η = SigN n (WithLp.toLp 2 u) η) : F.WhitensCov C.Sig V := by
  intro n
  have hV := (h0.whitens n).1
  refine ⟨hV, ?_, fun u η => by rw [hS]; exact hM.repN η n u⟩
  have h := hM.repN F.η₀ n 0
  rw [show F.r n 0 F.η₀ = 0 from funext (F.r_zero n), symMat_zero, add_zero] at h
  -- `V⁻¹ S V⁻ᵀ = 1` gives `S = V Vᵀ`
  have e : SigN n (WithLp.toLp 2 0) F.η₀ = V n * (V n)ᵀ := by
    have h2 : V n * ((V n)⁻¹ * SigN n (WithLp.toLp 2 0) F.η₀ * ((V n)⁻¹)ᵀ) * (V n)ᵀ = V n * (V n)ᵀ := by
      rw [h, Matrix.mul_one]
    rw [← h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_assoc,
      transpose_nonsing_inv, nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.mul_one]
  rw [hS]; simpa using e.symm


section P2Moved

variable {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **The covariance data of a `P2IsCovModel`**: `Σₙ(u,η) = SigN n u η` (in the coordinates `u.ofLp`),
`Σ'ₐ(η) = dSigN n η a`, `η₀ = M.η0`. -/
noncomputable def P2IsCovModel.cov (hc : P2IsCovModel M Sig dSig SigN dSigN) : CovData M.N q (P2Vec r) where
  Sig n u η := SigN n (WithLp.toLp 2 u) η
  dSig := dSigN
  η₀ := M.η0
  Sig_pd n _ η := hc.SigN_pd n _ η
  dSig_symm := hc.dSigN_symm

/-- `Σₙ(0,η)` of `P2IsCovModel.cov` is `SigN n 0 η`. -/
lemma P2IsCovModel.cov_Sig_zero (hc : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (η : P2Vec r) :
    hc.cov.Sig n 0 η = SigN n 0 η := by
  simp [P2IsCovModel.cov]

end P2Moved

/-- **(d3) matrix condition for Part P2, Morrey form, nuisance in the affine hull of `H`** (the analogue of
`LkSupMatWithin`; replaces `P2LkSupMatD1` in the `_paper` theorems): under `AllHyp`, an affine parametrization
`ψ(p) = Lp + η₀`, `p ∈ ℝ^{r'}`, a convex compact `Hc ⊆ ℝ^{r'}` with nonempty interior, `H₁' ⊆ ℝ^{r'}` with
`H₁ ⊆ ψ(H₁')`, an exponent `s > max 1 (q + r')` and derivatives satisfying `LkSupMatCondWithin` for the reparametrized
covariance data `C.comp ψ 0` (Lebesgue measure, standard basis). No interior condition on `H` in `ℝ^r`. -/
def P2LkSupMatWithin (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (r' : ℕ) (L : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r'))) (s : ℝ)
      (M' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r') → Fin (M.N n) → Fin (M.N n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ)
      (c' : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r') → ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ),
      H1 ⊆ (fun p => L p + C.η₀) '' H₁' ∧
      LkSupMatCondWithin (C.comp (fun p => L p + C.η₀) 0) H₁' volume (stdBasis q r') Hc s M' c'

end P2

section P3

variable {q r : ℕ}

/-- Every set lies in its Part 3 cube hull: `U ⊆ U⁺`. -/
lemma subset_p3CubeHull (U : Set (P3Vec q)) : U ⊆ P3cubeHull U := fun y hy =>
  ⟨fun i => ⌊y i⌋, ⟨y, hy, fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩,
    fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

/-- **The skeleton's global hypotheses of Part 3 mean their finite matrix forms**: as `P2AllMatches` (fields
`specLo_le`, `le_specHi` for (F1) at `(u,η)`, `kl₂` for (K), `nuis` for (F5) + (N) on `𝒰ₙ × H`, `reg` for (F5), (E), (N) on `𝒰ₙ × H` in their full finite
forms). -/
structure P3AllMatches (M : P3Model q r) (C : CovData M.N q (P3Vec r)) (F : FinRep q (P3Vec r) M.N) : Prop where
  specLo_le : ∀ n (u : Fin q → ℝ) η i,
    M.specLo n (WithLp.toLp 2 u) η ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i
  le_specHi : ∀ n (u : Fin q → ℝ) η i,
    1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ M.specHi n (WithLp.toLp 2 u) η
  kl₂ : ∀ n (u : Fin q → ℝ), InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0) ≠ ⊤ ∧
    (InformationTheory.klDiv (M.Pn n 0 M.η0) (M.Pn n (WithLp.toLp 2 u) M.η0)).toReal = C.klM n u C.η₀
  nuis : ∀ (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)), M.HypF5 → M.HypN calU H →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
      F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H
  reg : ∀ (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)), M.HypF5 → M.HypE calU H → M.HypN calU H →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ)
      (Lη : ∀ n, (Fin q → ℝ) → P3Vec r → Fin (F.K n) → P3Vec r →L[ℝ] ℝ),
      F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        F.HE (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧ F.HC2on (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H ∧
        F.HNmixOn w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη ∧
        F.HN2on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη

variable {M : P3Model q r} {C : CovData M.N q (P3Vec r)} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P3LkKLMat` (unfolded) from the paper's hypotheses** (Step 1 of the proof of (d), Part 3; as
`p2LkKLMat_of_fin`). -/
theorem p3LkKLMat_of_fin (nobs : ℕ → ℝ) (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (hηM : C.η₀ = M.η0)
    (hbessel : ∀ n, M.bessel n → ∀ g : Fin (F.K n) → ℝ,
      ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
      (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j)
    (hA : P3AllMatches M C F) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, -, h5, -, hN, ⟨cK, CK, hcK, hK⟩, -⟩ := hAll
  have hηF : F.η₀ = M.η0 := hη.trans hηM
  have h0H : F.η₀ ∈ H := hηF ▸ hP.η0_mem
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  obtain ⟨lam, w, C₀, d', h5', hW', hN'⟩ := hA.nuis calU H h5 hN
  have hF1' : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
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
  obtain ⟨c, C₀', hc, hev⟩ := klM_lower_of_fin hW hη hU hP.H_convex h0H hD hc₁ hF1' hK'
    (h3.mono fun n hn => hbessel n hn) h5' hW' hN'
  obtain ⟨K, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  refine ⟨c / K ^ 2, C₀', by positivity, hev.mono fun n hn v hv η hη => ?_⟩
  exact kl_lower_euclid (f := fun u => C.klM n u η) hc hK0 hKu (fun u hu => hn u hu η hη) v hv

/-- **`F` whitens covariance data `C` with `Σₙ(u,η) = SigN n u η`** of a Part 3 model (as `whitensCov_of_p2RepMatches`). -/
theorem whitensCov_of_p3RepMatches {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}
    (h0 : P3PaperHyp0 M Sig dSig F V) (hM : P3RepMatches M nobs SigN dSigN F V)
    (hS : ∀ n (u : Fin q → ℝ) η, C.Sig n u η = SigN n (WithLp.toLp 2 u) η) : F.WhitensCov C.Sig V := by
  intro n
  have hV := (h0.whitens n).1
  refine ⟨hV, ?_, fun u η => by rw [hS]; exact hM.repN η n u⟩
  have h := hM.repN F.η₀ n 0
  rw [show F.r n 0 F.η₀ = 0 from funext (F.r_zero n), symMat_zero, add_zero] at h
  have e : SigN n (WithLp.toLp 2 0) F.η₀ = V n * (V n)ᵀ := by
    have h2 : V n * ((V n)⁻¹ * SigN n (WithLp.toLp 2 0) F.η₀ * ((V n)⁻¹)ᵀ) * (V n)ᵀ = V n * (V n)ᵀ := by
      rw [h, Matrix.mul_one]
    rw [← h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_assoc,
      transpose_nonsing_inv, nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.mul_one]
  rw [hS]; simpa using e.symm


section P3Moved

variable {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **The covariance data of a `P3IsCovModel`**: `Σₙ(u,η) = SigN n u η` (in the coordinates `u.ofLp`),
`Σ'ₐ(η) = dSigN n η a`, `η₀ = M.η0`. -/
noncomputable def P3IsCovModel.cov (hc : P3IsCovModel M Sig dSig SigN dSigN) : CovData M.N q (P3Vec r) where
  Sig n u η := SigN n (WithLp.toLp 2 u) η
  dSig := dSigN
  η₀ := M.η0
  Sig_pd n _ η := hc.SigN_pd n _ η
  dSig_symm := hc.dSigN_symm

/-- `Σₙ(0,η)` of `P3IsCovModel.cov` is `SigN n 0 η`. -/
lemma P3IsCovModel.cov_Sig_zero (hc : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (η : P3Vec r) :
    hc.cov.Sig n 0 η = SigN n 0 η := by
  simp [P3IsCovModel.cov]

end P3Moved

/-- **(d3) matrix condition for Part P3, Morrey form, nuisance in the affine hull of `H`** (the analogue of
`LkSupMatWithin`; replaces `P3LkSupMatD1` in the `_paper` theorems): under `AllHyp`, an affine parametrization
`ψ(p) = Lp + η₀`, `p ∈ ℝ^{r'}`, a convex compact `Hc ⊆ ℝ^{r'}` with nonempty interior, `H₁' ⊆ ℝ^{r'}` with
`H₁ ⊆ ψ(H₁')`, an exponent `s > max 1 (q + r')` and derivatives satisfying `LkSupMatCondWithin` for the reparametrized
covariance data `C.comp ψ 0` (Lebesgue measure, standard basis). No interior condition on `H` in `ℝ^r`. -/
def P3LkSupMatWithin (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (r' : ℕ) (L : EuclideanSpace ℝ (Fin r') →L[ℝ] P3Vec r) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r'))) (s : ℝ)
      (M' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r') → Fin (M.N n) → Fin (M.N n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ)
      (c' : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r') → ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ),
      H1 ⊆ (fun p => L p + C.η₀) '' H₁' ∧
      LkSupMatCondWithin (C.comp (fun p => L p + C.η₀) 0) H₁' volume (stdBasis q r') Hc s M' c'

end P3

end MLEJets.Bridge
