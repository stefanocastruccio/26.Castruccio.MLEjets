import MLEJets.DeriveSupCore
import MLEJets.Bridge.ConditionsInputs

/-!
# `LkSupMatWithin` from the paper's hypotheses and the uniform residual estimate, in the affine hull of `H`

The paper's (P): `H` has nonempty interior in its affine hull (possibly a point) and derivatives in `η` are taken
there. The nuisance is reparametrized (`MLEJets.AffineParam`) by `ψ(p) = L p + η₀`, `p ∈ ℝ^r` (`r = r_H`, `L` a linear
isomorphism onto the direction of the affine hull), with `H' = ψ⁻¹(H)` convex compact with nonempty interior.

The regularity part of `LkSupMatCondWithin` for the reparametrized covariance data `C.comp ψ 0` (the `reg` field:
`C¹` of the residual on `K_T = [-T,T]^q × H'` with derivatives within `K_T`) is derived from the finite representation:
a whitening `F.WhitensCov C.Sig V` writes `Σₙ(u,η) = Vₙ(I + Φᵀdiag(r_{u,η})Φ)Vₙᵀ`, an affine function of the symbols
`r_{u,η}(j)`, so the joint `C¹` of `r` in `(u,η)` on `𝒰ₙ × H` (`FinRep.HC1on`, from the joint `C²` read from (E) by
`AllMatches.reg`), transferred to the parameter by the chain rule (`hC1on_finComp`, for the reparametrized
representation `finComp`), gives `C¹` of `w ↦ Σₙ(u,ψ p)`, `w ↦ Σₙ(0,ψ p)` within `K_T` (`SigC1Within`), and then
`reg` by `HSAnalysis.Res.matC1On_resMat`.

The moments come from the uniform residual estimate `LkResUnif` (`ResUnifSmall` on `K_T(H')`), which is derived from
the paper's hypotheses in `MLEJets.DeriveResUnif` (`lkResUnif_of_paperHyps`). No interior condition on `H` in `N`.

## Main results

* `sig_apply_of_whitens`: `Σₙ(u,η)ₐᵦ = (VVᵀ)ₐᵦ + ∑ⱼ r_{u,η}(j) Pₐⱼ Pᵦⱼ`, `P = VΦᵀ`.
* `sigC1Within_of_fin`: `WhitensCov`, balls in `𝒰ₙ`, `H` with `F.HC1on 𝒰 H` ⇒ `SigC1Within C H S' S0'`.
* `finComp`, `finComp_whitens`, `hC1on_finComp`: the representation in the affine parameter.
* `LkResUnif`: the uniform residual estimate in the affine parameter (for every affine parametrization of `H`).
* `lkSupMatWithin_of_resUnif`: `IsCovExper`, `PaperHyp0`, `AllMatches`, `LkResUnif` ⇒ `LkSupMatWithin X R C`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveSup

open MeasureTheory Filter Topology Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis AsymptoticStats

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Entries of a represented covariance**: `Σₙ(u,η)ₐᵦ = (VVᵀ)ₐᵦ + ∑ⱼ (Pₐⱼ Pᵦⱼ) r_{u,η}(j)`, `P = VΦᵀ`. -/
lemma sig_apply_of_whitens {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : F.WhitensCov Sig V) (n : ℕ)
    (u : Fin q → ℝ) (η : N) (a b : Fin (m n)) :
    Sig n u η a b = (V n * (V n)ᵀ) a b +
      ∑ j, ((V n * (F.Φ n)ᵀ) a j * (V n * (F.Φ n)ᵀ) b j) * F.r n u η j := by
  have hS : Sig n u η = V n * (1 + symMat (F.Φ n) (F.r n u η)) * (V n)ᵀ := by
    rw [← (hW n).2.2 u η]
    simpa using (conj_cancel (B := 1) (hW n).1 (Sig n u η)).symm
  have e : V n * symMat (F.Φ n) (F.r n u η) * (V n)ᵀ =
      (V n * (F.Φ n)ᵀ) * diagonal (F.r n u η) * (V n * (F.Φ n)ᵀ)ᵀ := by
    simp only [symMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply, e]
  congr 1
  generalize V n * (F.Φ n)ᵀ = A
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The derivative family `∑ⱼ (Pₐⱼ Pᵦⱼ) Dⱼ` of `w ↦ ∑ⱼ (Pₐⱼ Pᵦⱼ) rⱼ(w)`. -/
noncomputable def sDer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k K : ℕ} (P : Matrix (Fin k) (Fin K) ℝ)
    (D : Fin K → E →L[ℝ] ℝ) : Fin k → Fin k → E →L[ℝ] ℝ :=
  fun a b => ∑ j, (P a j * P b j) • D j

lemma sDer_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k K : ℕ} (P : Matrix (Fin k) (Fin K) ℝ)
    (D : Fin K → E →L[ℝ] ℝ) (a b : Fin k) : sDer P D a b = sDer P D b a := by
  simp only [sDer, mul_comm]

/-- A chosen derivative field of the symbol `rⱼ` on `𝒰ₙ × H` (from `F.HC1on`; `0` where none exists). -/
noncomputable def derJ (F : FinRep q N m) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (j : Fin (F.K n)) :
    (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ := by
  classical
  exact if h : ∃ Dj : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ,
      (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (Dj x) (𝒰 n ×ˢ H) x) ∧
        ContinuousOn Dj (𝒰 n ×ˢ H) then h.choose else 0

lemma derJ_spec {F : FinRep q N m} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {n : ℕ} {j : Fin (F.K n)}
    (h : ∃ Dj : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ,
      (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (Dj x) (𝒰 n ×ˢ H) x) ∧
        ContinuousOn Dj (𝒰 n ×ˢ H)) :
    (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (derJ F 𝒰 H n j x)
      (𝒰 n ×ˢ H) x) ∧ ContinuousOn (derJ F 𝒰 H n j) (𝒰 n ×ˢ H) := by
  classical
  have e : derJ F 𝒰 H n j = h.choose := by simp only [derJ, h, dite_true]
  rw [e]; exact h.choose_spec

/-- The embedding `w ↦ (0, w.2)`. -/
noncomputable def zeroFst : ((Fin q → ℝ) × N) →L[ℝ] ((Fin q → ℝ) × N) :=
  (0 : ((Fin q → ℝ) × N) →L[ℝ] (Fin q → ℝ)).prod (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)

@[simp] lemma zeroFst_apply (w : (Fin q → ℝ) × N) : zeroFst w = (0, w.2) := rfl

/-- The derivative fields of `w ↦ Σₙ(u,η)` from the chosen symbol derivatives. -/
noncomputable def sigDer (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (w : (Fin q → ℝ) × N) :
    Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  sDer (V n * (F.Φ n)ᵀ) fun j => derJ F 𝒰 H n j w

/-- The derivative fields of `w ↦ Σₙ(0,η)`. -/
noncomputable def sig0Der (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (w : (Fin q → ℝ) × N) :
    Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  sDer (V n * (F.Φ n)ᵀ) fun j => (derJ F 𝒰 H n j (zeroFst w)).comp zeroFst

/-- `K_T ⊆ 𝒰ₙ × H` once the ball of radius `|T|` lies in `𝒰ₙ`. -/
lemma kT_subset {T : ℝ} {U : Set (Fin q → ℝ)} {H : Set N} (hU : Metric.closedBall 0 |T| ⊆ U) :
    kT T H ⊆ U ×ˢ H := by
  rintro ⟨u, η⟩ ⟨hu, hη⟩
  refine ⟨hU ?_, hη⟩
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg T)).2 fun i => ?_
  have := hu i (Set.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2, le_abs_self T, neg_abs_le T]

/-- `(0, η) ∈ 𝒰ₙ × H` for `w ∈ K_T`. -/
lemma mapsTo_zeroFst {T : ℝ} {U : Set (Fin q → ℝ)} {H : Set N} (h0 : (0 : Fin q → ℝ) ∈ U) :
    MapsTo (zeroFst (q := q) (N := N)) (kT T H) (U ×ˢ H) := fun _ hw => ⟨h0, hw.2⟩

/-- **`C¹` of the covariances within `K_T` from the finite representation**: a whitening
(`F.WhitensCov C.Sig V`), balls in `𝒰ₙ` and the joint `C¹` of the symbols on `𝒰ₙ × H` (`F.HC1on 𝒰 H`) give
`SigC1Within C H (sigDer …) (sig0Der …)`. -/
theorem sigC1Within_of_fin {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) (hC1 : F.HC1on 𝒰 H) :
    SigC1Within C H (sigDer F V 𝒰 H) (sig0Der F V 𝒰 H) := by
  intro T
  filter_upwards [hball |T|, hC1] with n hU hn
  have hK := kT_subset (q := q) (H := H) hU
  have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n := hU (Metric.mem_closedBall_self (abs_nonneg T))
  have hs := fun j => derJ_spec (hn j)
  set P := V n * (F.Φ n)ᵀ
  have hfun : ∀ a b, (fun w : (Fin q → ℝ) × N => C.Sig n w.1 w.2 a b) =
      fun w => (V n * (V n)ᵀ) a b + ∑ j, (P a j * P b j) * F.r n w.1 w.2 j :=
    fun a b => funext fun w => sig_apply_of_whitens hW n w.1 w.2 a b
  have hfun0 : ∀ a b, (fun w : (Fin q → ℝ) × N => C.Sig n 0 w.2 a b) =
      fun w => (V n * (V n)ᵀ) a b + ∑ j, (P a j * P b j) * F.r n (zeroFst w).1 (zeroFst w).2 j :=
    fun a b => funext fun w => sig_apply_of_whitens hW n 0 w.2 a b
  -- derivatives of the symbols within `K_T`
  have hr : ∀ j, ∀ w ∈ kT T H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j)
      (derJ F 𝒰 H n j w) (kT T H) w := fun j w hw => ((hs j).1 w (hK hw)).mono hK
  have hr0 : ∀ j, ∀ w ∈ kT T H, HasFDerivWithinAt
      (fun x : (Fin q → ℝ) × N => F.r n (zeroFst x).1 (zeroFst x).2 j)
      ((derJ F 𝒰 H n j (zeroFst w)).comp zeroFst) (kT T H) w := fun j w hw =>
    ((hs j).1 (zeroFst w) (mapsTo_zeroFst h0 hw)).comp w (zeroFst (q := q) (N := N)).hasFDerivWithinAt (mapsTo_zeroFst h0)
  refine ⟨fun w hw a b => ?_, fun w hw a b => ?_, fun a b => ?_, fun a b => ?_,
    fun _ _ a b => sDer_symm _ _ a b, fun _ _ a b => sDer_symm _ _ a b⟩
  · rw [hfun a b]
    refine (HasFDerivWithinAt.fun_sum fun j _ => (hr j w hw).const_mul (P a j * P b j)).const_add _ |>.congr_fderiv ?_
    simp [sigDer, sDer, P]
  · rw [hfun0 a b]
    refine (HasFDerivWithinAt.fun_sum fun j _ => (hr0 j w hw).const_mul (P a j * P b j)).const_add _ |>.congr_fderiv ?_
    simp [sig0Der, sDer, P]
  · simp only [sigDer, sDer]
    exact continuousOn_finsetSum _ fun j _ =>
      ((hs j).2.mono hK).const_smul ((V n * (F.Φ n)ᵀ) a j * (V n * (F.Φ n)ᵀ) b j)
  · simp only [sig0Der, sDer]
    have hc : ∀ j, ContinuousOn (fun w => (derJ F 𝒰 H n j (zeroFst w)).comp (zeroFst (q := q) (N := N)))
        (kT T H) := fun j =>
      ((hs j).2.comp (zeroFst (q := q) (N := N)).continuous.continuousOn (mapsTo_zeroFst h0)).clm_comp
        continuousOn_const
    exact continuousOn_finsetSum _ fun j _ =>
      (hc j).const_smul ((V n * (F.Φ n)ᵀ) a j * (V n * (F.Φ n)ᵀ) b j)

/-! ### The finite representation in the affine parameter -/

section Comp

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The finite representation in a new nuisance parameter**: `r'(u,p) = r(u, ψ p)` (and likewise `Dr`, `D2r`),
base point `p₀` with `ψ p₀ = η₀`; frequencies, isometry, weights and envelopes unchanged. -/
def finComp (F : FinRep q N m) (ψ : P → N) (p₀ : P) (hψ : ψ p₀ = F.η₀) : FinRep q P m where
  K := F.K
  Φ := F.Φ
  Φ_iso := F.Φ_iso
  η₀ := p₀
  r n u p := F.r n u (ψ p)
  r_zero n j := by simp only [hψ, F.r_zero]
  Dr n u p := F.Dr n u (ψ p)
  D2r n a u p := F.D2r n a u (ψ p)
  μ := F.μ
  M := F.M
  ρ := F.ρ

/-- The whitening transfers to the reparametrized data. -/
lemma finComp_whitens {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = F.η₀) :
    (finComp F ψ p₀ hψ).WhitensCov (C.comp ψ p₀).Sig V := fun n =>
  ⟨(hW n).1, by simpa [CovData.comp, finComp, hψ] using (hW n).2.1, fun u p => (hW n).2.2 u (ψ p)⟩

/-- The map `(u, p) ↦ (u, L p + c)` and its derivative. -/
lemma hasFDerivAt_affProd (L : P →L[ℝ] N) (c : N) (x : (Fin q → ℝ) × P) :
    HasFDerivAt (fun x : (Fin q → ℝ) × P => (x.1, L x.2 + c))
      ((ContinuousLinearMap.fst ℝ (Fin q → ℝ) P).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))) x :=
  (hasFDerivAt_fst).prodMk ((L.hasFDerivAt.comp x hasFDerivAt_snd).add_const c)

/-- **`C¹` of the symbols transfers to the affine parameter** (chain rule, `ψ(H') ⊆ H`). -/
lemma hC1on_finComp {F : FinRep q N m} (L : P →L[ℝ] N) (c : N) {p₀ : P} (hψ : L p₀ + c = F.η₀)
    {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {H' : Set P} (hmaps : ∀ p ∈ H', L p + c ∈ H)
    (h : F.HC1on 𝒰 H) : (finComp F (fun p => L p + c) p₀ hψ).HC1on 𝒰 H' := by
  filter_upwards [h] with n hn j
  obtain ⟨Dj, h1, h2⟩ := hn j
  set G := (ContinuousLinearMap.fst ℝ (Fin q → ℝ) P).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))
  have hm : MapsTo (fun x : (Fin q → ℝ) × P => (x.1, L x.2 + c)) (𝒰 n ×ˢ H') (𝒰 n ×ˢ H) :=
    fun x hx => ⟨hx.1, hmaps _ hx.2⟩
  refine ⟨fun x => (Dj (x.1, L x.2 + c)).comp G, fun x hx => ?_, ?_⟩
  · exact (h1 _ (hm hx)).comp x (hasFDerivAt_affProd L c x).hasFDerivWithinAt hm
  · exact (h2.comp (continuous_fst.prodMk ((L.continuous.comp continuous_snd).add continuous_const)).continuousOn
      hm).clm_comp continuousOn_const

end Comp

/-! ### The named residual estimate and `LkSupMatWithin` -/

/-- The parameter set `H' = {p | L p + η₀ ∈ H} ⊆ ℝ^r` of an affine parametrization. -/
def parSet {r : ℕ} (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (η₀ : N) (H : Set N) : Set (EuclideanSpace ℝ (Fin r)) :=
  {p | L p + η₀ ∈ H}

/-- **The named uniform residual estimate** (`tool_lik.tex`, proof of (d), Steps 2–3, in Hilbert–Schmidt form), in
the affine hull of `H`: for every admissible `(U, 𝒰, H, H₁)` (`AllHyp`) and every affine parametrization
`ψ(p) = L p + η₀` of `H` by `ℝ^r` (`AffParam`, `H' = ψ⁻¹(H)` with nonempty interior in `ℝ^r`; `r = 0` allowed), for
every pair of `C¹` derivative fields `S'`, `S0'` of `w ↦ Σₙ(u,ψ p)`, `w ↦ Σₙ(0,ψ p)` within `K_T = [-T,T]^q × H'`
(`SigC1Within` of `C.comp ψ 0`; unique on the convex `K_T` with nonempty interior), the residual and its derivatives
along the standard basis are uniformly small on every `K_T` (`ResUnifSmall`). Deterministic and matrix-level;
**no interior condition on `H` in `N`**. -/
def LkResUnif (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) {d : ℕ} (R : Rep q N d)
    (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∀ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N), AffParam H C.η₀ L →
      ∀ S' S0' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
          ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ,
        SigC1Within (C.comp (fun p => L p + C.η₀) 0) (parSet L C.η₀ H) S' S0' →
          ResUnifSmall (C.comp (fun p => L p + C.η₀) 0) (stdBasis q r) (parSet L C.η₀ H)
            (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0') (resC' (C.comp (fun p => L p + C.η₀) 0) S' S0')

/-- **`LkSupMatWithin` from the paper's hypotheses and `LkResUnif`**: the affine parametrization of `H` exists
(`exists_affParam`, (P)), `Hc = H'`, `H₁' = ψ⁻¹(H₁)`; the regularity from the whitening of `PaperHyp0` and the joint
`C²` (hence `C¹`) of the symbols read by `AllMatches.reg`, transferred to the parameter (`hC1on_finComp`,
`sigC1Within_of_fin`), the moments from `LkResUnif` (`lkSupMatCondWithin_of_unif` on `ℝ^r`). -/
theorem lkSupMatWithin_of_resUnif [FiniteDimensional ℝ N] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {d : ℕ} {R : Rep q N d}
    (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hA : AllMatches X R C F) (hres : LkResUnif X R C) : LkSupMatWithin X R C := by
  intro U 𝒰 H H₁ hAll
  have hU := hres U 𝒰 H H₁ hAll
  obtain ⟨hP, -, -, -, -, h5, hE, hN1, hN2, -, -⟩ := hAll
  obtain ⟨-, hball, -, -, hcpt, hconv, hη₀, -, hsub, -, -⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, -, hC2, -, -⟩ := hA.reg 𝒰 H h5 hE hN1 hN2
  have hC0 : C.η₀ ∈ H := hX.η₀_eq ▸ hη₀
  obtain ⟨r, L, hL⟩ := exists_affParam hconv hcpt hC0
  have hψ : L 0 + C.η₀ = F.η₀ := by simp [h0.η₀_eq]
  have hC1 := hC1on_finComp L C.η₀ hψ (H' := parSet L C.η₀ H) (fun p hp => hp) hC2.hC1on
  have hW := finComp_whitens h0.whitens (fun p => L p + C.η₀) hψ
  have hS := sigC1Within_of_fin hW hball hC1
  have hU' := hU r L hL _ _ hS
  refine ⟨r, L, (fun p => L p + C.η₀) ⁻¹' H₁, parSet L C.η₀ H, _, _, _, ?_,
    lkSupMatCondWithin_of_unif volume (stdBasis q r) (fun p hp => hsub hp) hL.convex hL.compact
      hL.interior_nonempty hS hU'⟩
  intro η hη1
  obtain ⟨p, hp⟩ := hL.onto η (hsub hη1)
  exact ⟨p, by simpa [hp] using hη1, hp⟩

end MLEJets.DeriveSup
