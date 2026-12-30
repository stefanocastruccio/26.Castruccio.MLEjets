import MLEJets.Bridge.P2CNuisSigC1_52j

/-!
# The chaos matrix is `C¹` once `Σₙ` is (generic, any covariance data, any parametrization)

`supp/tool_lik.tex` l.300–316 (Step 2 of `thm:lk-main`(d)): the chaos matrix `Nₙ(u,p) = I − S(u,p)⁻¹`,
`S = Σ₀^{-1/2}Σₙ(u,ψ p)Σ₀^{-1/2}`, of the reparametrized data `C.comp ψ p₀` (`ψ p₀ = η₀`) is `C¹` on any set `K` on
which `(u,p) ↦ Σₙ(u,ψ p)` has a continuous symmetric entrywise derivative `D`, with derivative field
`−invDer(S, Σ₀^{-1/2} D Σ₀^{-1/2})` (`dirMat = S⁻¹(Σ₀^{-1/2}∂ᵥΣΣ₀^{-1/2})S⁻¹`). The covariance-form generalization of
`affNp'_matC1On_of_Sig` to an arbitrary nuisance parameter.

* `R52j.whLin_52j`, `R52j.comp_St_eq_52j`, **`R52j.chaosMat_matC1On_of_Sig_52j`**, `R52j.dirMat_chaosDer_52j`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R52j

open MeasureTheory Filter Topology Set Matrix
open AsymptoticStats (dirMat MatC1On MatDerivWithin)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The whitening `X ↦ Σ₀^{-1/2} X Σ₀^{-1/2}` as a linear map of matrices. -/
def whLin_52j (C : CovData m q N) (n : ℕ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ →ₗ[ℝ] Matrix (Fin (m n)) (Fin (m n)) ℝ where
  toFun X := C.wh n C.η₀ * X * (C.wh n C.η₀)ᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma comp_St_eq_52j (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ)
    (p : P) : (C.comp ψ p₀).St n u p = whLin_52j C n (C.Sig n u (ψ p)) := by
  have h := C.comp_wh_base ψ hψ n
  show (C.comp ψ p₀).wh n (C.comp ψ p₀).η₀ * (C.comp ψ p₀).Sig n u p * ((C.comp ψ p₀).wh n (C.comp ψ p₀).η₀)ᵀ = _
  rw [h]; rfl

/-- The derivative field of the chaos matrix. -/
def chaosDer_52j (C : CovData m q N) (ψ : P → N) (p₀ : P) (n : ℕ)
    (D : (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ) (z : (Fin q → ℝ) × P) :
    Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
  -AsymptoticStats.invDer ((C.comp ψ p₀).St n z.1 z.2) (AsymptoticStats.matLin (whLin_52j C n) (D z))

/-- `dirMat` of the chaos derivative: `S⁻¹(Σ₀^{-1/2}(dirMat D v)Σ₀^{-1/2})S⁻¹`. -/
lemma dirMat_chaosDer_52j (C : CovData m q N) (ψ : P → N) (p₀ : P) (n : ℕ)
    (D : (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ) (z v : (Fin q → ℝ) × P) :
    dirMat (chaosDer_52j C ψ p₀ n D z) v = ((C.comp ψ p₀).St n z.1 z.2)⁻¹ *
      (C.wh n C.η₀ * dirMat (D z) v * (C.wh n C.η₀)ᵀ) * ((C.comp ψ p₀).St n z.1 z.2)⁻¹ := by
  have hneg : ∀ (X : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ) (v : (Fin q → ℝ) × P),
      dirMat (-X) v = -dirMat X v := fun X v => by
    ext a b; simp [AsymptoticStats.dirMat_apply]
  simp only [chaosDer_52j]
  rw [hneg, AsymptoticStats.dirMat_invDer, neg_neg, AsymptoticStats.dirMat_matLin]
  rfl

/-- **The chaos matrix of `C.comp ψ p₀` is `C¹` on `K`** when `(u,p) ↦ Σₙ(u,ψ p)` has a continuous, symmetric
entrywise derivative `D` within `K`. -/
theorem chaosMat_matC1On_of_Sig_52j (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀) (n : ℕ)
    {Kc : Set ((Fin q → ℝ) × P)} (D : (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ)
    (hD : ∀ z ∈ Kc, MatDerivWithin (fun z => C.Sig n z.1 (ψ z.2)) (D z) Kc z)
    (hDc : ∀ i l, ContinuousOn (fun z => D z i l) Kc)
    (hDs : ∀ z ∈ Kc, ∀ i l, D z i l = D z l i) :
    MatC1On Kc (fun z => (C.comp ψ p₀).chaosMat n z.1 z.2) (chaosDer_52j C ψ p₀ n D) (fun _ => 0) (fun _ => 0) := by
  classical
  set C' := C.comp ψ p₀ with hC'
  set Lin := whLin_52j C n
  have hSt : ∀ z : (Fin q → ℝ) × P, C'.St n z.1 z.2 = Lin (C.Sig n z.1 (ψ z.2)) := fun z =>
    comp_St_eq_52j C ψ hψ n z.1 z.2
  have hS : ∀ z ∈ Kc, MatDerivWithin (fun z : (Fin q → ℝ) × P => C'.St n z.1 z.2)
      (AsymptoticStats.matLin Lin (D z)) Kc z := fun z hz => by
    have h := (hD z hz).matLin Lin
    rw [show (fun z : (Fin q → ℝ) × P => C'.St n z.1 z.2) = fun z => Lin (C.Sig n z.1 (ψ z.2)) from funext hSt]
    exact h
  have hu : ∀ z ∈ Kc, IsUnit (C'.St n z.1 z.2).det := fun z _ => C'.isUnit_det_St n z.1 z.2
  have hSc : ∀ i l, ContinuousOn (fun z => AsymptoticStats.matLin Lin (D z) i l) Kc := fun i l =>
    AsymptoticStats.continuousOn_matLinW (L := fun _ => Lin) (fun _ _ _ _ => continuousOn_const)
      (fun c d => hDc c d) i l
  have hSinv_symm : ∀ z : (Fin q → ℝ) × P, ((C'.St n z.1 z.2)⁻¹)ᵀ = (C'.St n z.1 z.2)⁻¹ := fun z => by
    rw [Matrix.transpose_nonsing_inv, C'.St_symm]
  refine
    { deriv_mat := fun i l z hz => ?_
      deriv_const := fun z _ => hasFDerivWithinAt_const _ _ _
      cont_mat := fun i l => ?_
      cont_const := continuousOn_const
      symm := fun z _ => ?_
      symm' := fun z hz i l => ?_ }
  · have h := ((hS z hz).inv (hu z hz)) i l
    have e : (fun z : (Fin q → ℝ) × P => C'.chaosMat n z.1 z.2 i l) =
        fun z => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l - (C'.St n z.1 z.2)⁻¹ i l :=
      funext fun z => by rw [chaosMat_eq_one_sub_inv]; rfl
    rw [e]
    exact (h.const_sub _).congr_fderiv (by simp [chaosDer_52j]; rfl)
  · have := AsymptoticStats.continuousOn_invDer hS hu hSc i l
    simpa [chaosDer_52j] using this.neg
  · rw [chaosMat_eq_one_sub_inv, Matrix.transpose_sub, Matrix.transpose_one, hSinv_symm]
  · refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => M i l)
      (dirMat_chaosDer_52j C ψ p₀ n D z v)
    have h2 := congrArg (fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => M l i)
      (dirMat_chaosDer_52j C ψ p₀ n D z v)
    simp only [AsymptoticStats.dirMat_apply] at h1 h2
    rw [h1, h2]
    have hDv : (dirMat (D z) v)ᵀ = dirMat (D z) v := by
      ext a b; simp [AsymptoticStats.dirMat_apply, hDs z hz b a]
    set X := ((C.comp ψ p₀).St n z.1 z.2)⁻¹ * (C.wh n C.η₀ * dirMat (D z) v * (C.wh n C.η₀)ᵀ) *
      ((C.comp ψ p₀).St n z.1 z.2)⁻¹ with hX
    have hSi : (((C.comp ψ p₀).St n z.1 z.2)⁻¹)ᵀ = ((C.comp ψ p₀).St n z.1 z.2)⁻¹ := hSinv_symm z
    have hXs : Xᵀ = X := by
      rw [hX]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDv, hSi, Matrix.mul_assoc]
    have := congrArg (fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => M l i) hXs
    simpa [Matrix.transpose_apply] using this

end MLEJets.Bridge.R52j

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open scoped InnerProductSpace

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- `affSigDer_52j` is symmetric in the entry. -/
lemma affSigDer_symm_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (Da : P2Vec r → P2Vec r →L[ℝ] ℝ) (n : ℕ) (i l : Fin (K n)) (z : (Fin (2 + 1) → ℝ) × P2Vec r) :
    affSigDer_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n i l z =
      affSigDer_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n l i z := by
  have hc : (fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ) =
      (fun ω => Real.cos ⟪ω, xd n l - xd n i⟫_ℝ) :=
    funext fun ω => by rw [← neg_sub, inner_neg_right, Real.cos_neg]
  have h1 : (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l = (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) l i := by
    simp only [Matrix.one_apply, eq_comm]
  simp only [affSigDer_52j, hc, h1]

/-- The derivative field of `(u,p) ↦ Σₙ(u, Lp + η₀)` (chain rule through `(u,p) ↦ (u, Lp + η₀)`). -/
def affSigDerP_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (Da : P2Vec r → P2Vec r →L[ℝ] ℝ) {rH : ℕ} (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r) (n : ℕ)
    (z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)) (i l : Fin (K n)) :
    ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)) →L[ℝ] ℝ :=
  (affSigDer_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n i l (z.1, Lp z.2 + η0)).comp
    ((ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin rH))).prod
      (Lp.comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin rH)))))

set_option maxHeartbeats 4000000 in
/-- **The chaos matrix of the (c) model is `C¹` in `(u,p)`, `η = Lp + η₀`**, on every set `Kc` on which
`Δ₁u₁ > −h` and `Lp + η₀ ∈ O` (`a` `C¹` on the open `O`): the `hC1` input of `TailHSBody` over a nuisance set, with
derivative field `chaosDer_52j (affSigDerP_52j)` (the generalization of `affNp'_matC1On_of_Sig` to a nontrivial
nuisance). -/
theorem affChaos_matC1On_52j (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) {O : Set (P2Vec r)}
    (hO : IsOpen O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ} (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η)
    (hDac : ContinuousOn Da O) {rH : ℕ} (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r)
    {Kc : Set ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH))}
    (hKc : ∀ z ∈ Kc, -Wq.h < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1 ∧
      Lp z.2 + η0 ∈ O) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    MatC1On Kc (fun z => (C.comp (fun p => Lp p + C.η₀) 0).chaosMat n z.1 z.2)
      (chaosDer_52j C (fun p => Lp p + C.η₀) 0 n
        (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n)) (fun _ => 0) (fun _ => 0) := by
  intro C
  have hψ : (fun p => Lp p + C.η₀) 0 = C.η₀ := by simp
  have hC1 := fun i l => affSig_C1_52j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n i l hO hDa hDac
  set Φ : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) → (Fin (2 + 1) → ℝ) × P2Vec r :=
    fun z => (z.1, Lp z.2 + η0) with hΦ
  set Φ' := (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin rH))).prod
      (Lp.comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin rH)))) with hΦ'
  have hΦd : ∀ z, HasFDerivAt Φ Φ' z := fun z =>
    (hasFDerivAt_fst).prodMk ((Lp.hasFDerivAt.comp z hasFDerivAt_snd).add_const η0)
  have hΦc : Continuous Φ := by
    simp only [hΦ]; fun_prop
  have hmaps : ∀ z ∈ Kc, Φ z ∈ {z : (Fin (2 + 1) → ℝ) × P2Vec r |
      -Wq.h < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1 ∧ z.2 ∈ O} :=
    fun z hz => hKc z hz
  refine chaosMat_matC1On_of_Sig_52j C (fun p => Lp p + C.η₀) hψ n _ (fun z hz i l => ?_) (fun i l => ?_)
    (fun z hz i l => ?_)
  · have h := ((hC1 i l).1 (Φ z) (hmaps z hz)).comp z (hΦd z)
    exact h.hasFDerivWithinAt
  · have h1 := ((hC1 i l).2.comp hΦc.continuousOn (fun z hz => hmaps z hz))
    exact h1.clm_comp continuousOn_const
  · simp only [affSigDerP_52j]
    exact congrArg (fun T => ContinuousLinearMap.comp T _)
      (affSigDer_symm_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n i l _)

end MLEJets.NlBetaW
