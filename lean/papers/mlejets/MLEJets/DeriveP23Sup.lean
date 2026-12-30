import MLEJets.DeriveResUnif
import MLEJets.Bridge.ConditionsInputsD1KL

/-!
# `P2LkSupMatWithin`, `P3LkSupMatWithin` from the paper's hypotheses

The Part 2/3 analogues of `lkResUnif_of_paperHyps` (`MLEJets.DeriveResUnif`) and `lkSupMatWithin_of_resUnif`
(`MLEJets.DeriveSupReg`): the (d3) matrix condition in convex-set form, `P2LkSupMatWithin M nobs hc.cov` /
`P3LkSupMatWithin M nobs hc.cov` (`MLEJets.Bridge.ConditionsInputsD1KL`), is derived from the paper's hypotheses in
finite form (`P*PaperHyp0`, `P*RepMatches`, `P*AllMatches`). The matrix analysis is that of Part 1, reused verbatim
through its finite-form lemmas (`der_small`, `res_of_der`, `sigC1Within_of_fin`, `lkSupMatCondWithin_of_unif`,
`exists_affParam`); only the reading of the skeleton's hypotheses changes (Euclidean `P*Vec q` versus the coordinates
`Fin q → ℝ` of the covariance data).

## Main results

* `lkSupMatWithin_fin`: the conclusion of `LkSupMatWithin` (for one admissible `(𝒰, H, H₁)`) from the finite
  hypotheses: `PaperHyp0 C F V`, (P) for `𝒰`, `H`, `H₁`, (F1) on `𝒰ₙ × H` (`F.SpecOn`), (F3), (F4), and the outputs of
  `AllMatches.reg` ((F5), `HW`, (N), (E), joint `C²`, mixed (N)).
* `paperHyp0_of_p2`, `paperHyp0_of_p3`: `PaperHyp0 hc.cov F V` from `P*PaperHyp0` and `P*RepMatches` (whitening
  `whitensCov_of_p*RepMatches`, derivative property `P*RepMatches.derivN`).
* `p2LkSupMatWithin_of_paperHyps`, `p3LkSupMatWithin_of_paperHyps`: **`P*LkSupMatWithin M nobs hc.cov`** from
  `P*IsCovModel`, `P*PaperHyp0`, `P*RepMatches`, `P*AllMatches`.
* `convex_toLp_preimage`, `ball_toLp_preimage`: transfer of (P) to the coordinates `Fin q → ℝ`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.Skeleton.LK MLEJets.DeriveSup MLEJets.DeriveRes
open MLEJets.HSAnalysis AsymptoticStats
open AsymptoticStats (dirMat MatC1On)

set_option linter.unusedSectionVars false

/-! ### The finite-form assembly (Part 1 analysis) -/

section Fin

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- **The (d3) matrix condition in convex-set form from the finite hypotheses** (the body of `LkSupMatWithin` for
one admissible `(𝒰, H, H₁)`): the affine parametrization `ψ(p) = Lp + η₀` of `H` (`exists_affParam`), `H₁' = ψ⁻¹(H₁)`,
`Hc = ψ⁻¹(H)`, and the derivatives `resM'`, `resC'` of the residual of the reparametrized data, uniformly small by
`der_small` and `res_of_der` (the proof of `lkResUnif_of_paperHyps`, `lkSupMatWithin_of_resUnif`). -/
theorem lkSupMatWithin_fin {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hconv : Convex ℝ H)
    (hcpt : IsCompact H) (hη₀ : C.η₀ ∈ H) (hsub : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : F.SpecOn 𝒰 H c₁ C₁)
    (h3 : F.HF3) (h4 : F.HF4) {lam : ∀ n, Fin (F.K n) → ℝ} {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ}
    (h5 : F.HF5 lam C₀ d') (hw : F.HW w lam) (hN1 : F.HN1on w 𝒰 H) (hE : F.HE 𝒰 H) (hC2 : F.HC2on 𝒰 H)
    {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ} (hmix : F.HNmixOn w 𝒰 H Lη) :
    ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r))) (s : ℝ)
      (M' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ)
      (c' : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ),
      H₁ ⊆ (fun p => L p + C.η₀) '' H₁' ∧
      LkSupMatCondWithin (C.comp (fun p => L p + C.η₀) 0) H₁' volume (stdBasis q r) Hc s M' c' := by
  obtain ⟨r, L, hL⟩ := exists_affParam hconv hcpt hη₀
  have hψ : L 0 + C.η₀ = F.η₀ := by simp [h0.η₀_eq]
  have hC1 := hC1on_finComp L C.η₀ hψ (H' := parSet L C.η₀ H) (fun p hp => hp) hC2.hC1on
  have hW := finComp_whitens h0.whitens (fun p => L p + C.η₀) hψ
  have hS := sigC1Within_of_fin hW hball hC1
  have hder := der_small h0 h𝒰c hball hconv hcpt hη₀ hc₁ hspec h3 h4 h5 hw hN1 hE hmix hL hS
  have hreg : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On (kT T (parSet L C.η₀ H))
      (fun w => (C.comp (fun p => L p + C.η₀) 0).resMat n w.1 w.2)
      (resM' (C.comp (fun p => L p + C.η₀) 0) _ _ n)
      (fun w => (C.comp (fun p => L p + C.η₀) 0).resConst n w.1 w.2)
      (resC' (C.comp (fun p => L p + C.η₀) 0) _ _ n) := fun T =>
    (hS T).mono fun n hn => Res.matC1On_resMat hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  have hU' : ResUnifSmall (C.comp (fun p => L p + C.η₀) 0) (stdBasis q r) (parSet L C.η₀ H) _ _ :=
    ⟨res_of_der _ (stdBasis q r) hL.convex hreg hder, hder⟩
  refine ⟨r, L, (fun p => L p + C.η₀) ⁻¹' H₁, parSet L C.η₀ H, _, _, _, ?_,
    lkSupMatCondWithin_of_unif volume (stdBasis q r) (fun p hp => hsub hp) hL.convex hL.compact
      hL.interior_nonempty hS hU'⟩
  intro η hη1
  obtain ⟨p, hp⟩ := hL.onto η (hsub hη1)
  exact ⟨p, by simpa [hp] using hη1, hp⟩

end Fin

/-! ### Transfer of (P) to the coordinates `Fin q → ℝ` -/

section Coord

variable {q : ℕ}

/-- The preimage of a convex set of `ℝ^q` (Euclidean) under `toLp` is convex. -/
lemma convex_toLp_preimage {S : Set (EuclideanSpace ℝ (Fin q))} (h : Convex ℝ S) :
    Convex ℝ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ S} := by
  intro x hx y hy a b ha hb hab
  have := h hx hy ha hb hab
  simpa [WithLp.toLp_add, WithLp.toLp_smul] using this

/-- Euclidean balls in `S` give sup-norm balls in the preimage under `toLp`. -/
lemma ball_toLp_preimage {S : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    (h : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) T ⊆ S n) :
    ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ {u | WithLp.toLp 2 u ∈ S n} := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_toLp_le q
  intro T
  filter_upwards [h (K * T)] with n hn u hu
  refine hn ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  exact (hK u).trans (mul_le_mul_of_nonneg_left hu hK0)

end Coord

/-! ### Part 2 -/

section P2

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **`PaperHyp0` for the covariance data of a Part 2 model**: `F.η₀ = η₀`, the whitening
(`whitensCov_of_p2RepMatches`), the derivative property (`P2RepMatches.derivN`) and `F.LocalM`. -/
theorem paperHyp0_of_p2 (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V) : PaperHyp0 hc.cov F V where
  η₀_eq := h0.η₀_eq
  whitens := whitensCov_of_p2RepMatches h0 hM fun _ _ _ => rfl
  deriv n η a := hM.derivN η n a
  loc := h0.loc

/-- **`P2LkSupMatWithin` from the paper's hypotheses** (the input `hsup` of `P2_thm_part2_b_paper`): under `AllHyp`,
(P) gives the sets (`𝒰ₙ` read in the coordinates `Fin q → ℝ`), (F1) the spectral bounds through
`P2AllMatches.specLo_le`/`le_specHi`, (F3), (F4) through `P2RepMatches`, and (F5), (E), (N) the finite forms through
`P2AllMatches.reg`; the analysis is `lkSupMatWithin_fin`. -/
theorem p2LkSupMatWithin_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V) (hA : P2AllMatches M hc.cov F) : P2LkSupMatWithin M nobs hc.cov := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1, hE', hC2, hmix, -⟩ := hA.reg calU H h5 hE hN
  have hspec : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  exact lkSupMatWithin_fin (paperHyp0_of_p2 hc h0 hM) (fun n => convex_toLp_preimage (hP.calU_convex n))
    (ball_toLp_preimage hP.calU_ball) hP.H_convex hP.H_compact hP.η0_mem hP.H1_sub hc₁ hspec
    (h3.mono fun n hn => hM.bessel n hn) (hM.hf4 h4) h5' hw hN1 hE' hC2 hmix

end P2

/-! ### Part 3 -/

section P3

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **`PaperHyp0` for the covariance data of a Part 3 model** (as `paperHyp0_of_p2`). -/
theorem paperHyp0_of_p3 (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) : PaperHyp0 hc.cov F V where
  η₀_eq := h0.η₀_eq
  whitens := whitensCov_of_p3RepMatches h0 hM fun _ _ _ => rfl
  deriv n η a := hM.derivN η n a
  loc := h0.loc

/-- **`P3LkSupMatWithin` from the paper's hypotheses** (as `p2LkSupMatWithin_of_paperHyps`). -/
theorem p3LkSupMatWithin_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hA : P3AllMatches M hc.cov F) : P3LkSupMatWithin M nobs hc.cov := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1, hE', hC2, hmix, -⟩ := hA.reg calU H h5 hE hN
  have hspec : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  exact lkSupMatWithin_fin (paperHyp0_of_p3 hc h0 hM) (fun n => convex_toLp_preimage (hP.calU_convex n))
    (ball_toLp_preimage hP.calU_ball) hP.H_convex hP.H_compact hP.η0_mem hP.H1_sub hc₁ hspec
    (h3.mono fun n hn => hM.bessel n hn) (hM.hf4 h4) h5' hw hN1 hE' hC2 hmix

end P3

end MLEJets.Bridge
