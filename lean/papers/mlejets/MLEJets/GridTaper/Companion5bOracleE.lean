import MLEJets.GridTaper.Companion5bPgramW
import MLEJets.GridTaper.Companion5bThmC2
import MLEJets.GridTaper.CompanionBoundaryJ
/-!
# Companion Theorem 5(b), conclusion (3): the extended CLT at the truth (step (e) of Proposition `onestep`)

(supplement `app:unknownbeta`, Proposition `onestep`, step (e); `app:gridbeta`, proof of Theorem 5(b).)

The oracle regression of `Z_k = |X^h_k|²/B^h_0(k;β)` on the extended regressors `a^e_k = (a^h_0, …, a^h_J, λ^h_N)(k)`
(`aE`), with `B^h_0` at the true `β`, estimates `(μ, 0)`. This file proves its CLT

  `D^{e 1/2}_N(μ̂^e_N - (μ, 0)) ⇒ N(0, μ_0²κ_χ G_{e,c}⁻¹)`   (`oracleE_clt`)

from the model of Theorem 5(a) at the true `β`, Assumption 4, and the inputs on the smoothness regressor `λ^h_N`
collected in `LamRegInputs` (Lindeberg-type bound, Riemann-sum limit `H̃^e_N → G_{e,c}`, Step-2 limits).
All inputs on `a^h_0, …, a^h_J`, on the data (Lemma `lem:loc`, (C2), (C3)) and `G_{e,c} ≻ 0` are discharged here
(reusing the full Theorem 5(a) chain `GridModelPaper.gridRegJ` → `PgramInputs`), as is `D^e_{N,ββ} → ∞`
(from conclusion (2), `thm5b'_diag`).

The unbounded regressor `λ^h_N = O(log(1/h))` is handled by `periodogram_regression_clt_w`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- The full Theorem 5(a) chain gives `PgramInputs` for the model (`gridRegJ` → … → `toPgramInputs`). -/
theorem _root_.Microergodic.GridModelPaper.pgramInputs {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaper D f μ e β γ γR) :
    PgramInputs (D.S f) D.K D.w D.a D.B0 μ (μ 0) (kappaChi D.χ D.L) (gridGc e β γ D.c) :=
  (M.toGridInputs (M.toAnalytic (M.toAnalyticF_J ((M.gridRegJ.toRestJ2 M).toRestJ M)))).toPgramInputs
    M.design.L_pos (fun ω => (M.density.pos ω).le) (M.density.integrable M.two_beta) M.b_int

lemma snoc_castSucc (v : Fin (J + 1) → ℝ) (x : ℝ) (j : Fin (J + 1)) : snoc v x j.castSucc = v j := by
  simp [snoc]

lemma snoc_last (v : Fin (J + 1) → ℝ) (x : ℝ) : snoc v x (Fin.last _) = x := by
  simp [snoc]

lemma snoc_dot_snoc_zero (v μ : Fin (J + 1) → ℝ) (x : ℝ) : snoc v x ⬝ᵥ snoc μ 0 = v ⬝ᵥ μ := by
  simp [dotProduct, Fin.sum_univ_castSucc, snoc_castSucc, snoc_last]

section

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

lemma aE_castSucc (N : ℕ) (m : Fin d → ℤ) (j : Fin (J + 1)) :
    aE D bβ N μ β m j.castSucc = (withBasis D (bβ β)).a N m j := by
  simp [aE, snoc_castSucc]

lemma gramDiag_aE_castSucc (N : ℕ) (j : Fin (J + 1)) :
    gramDiag (D.K N) (aE D bβ N μ β) j.castSucc = gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j := by
  simp only [gramDiag, aE_castSucc]; rfl

/-- **The inputs on the smoothness regressor `λ^h_N`** still needed for the extended CLT (all are statements about
the deterministic regressors `aE`; the paper obtains them from Lemma `gridlambda` and the Riemann sums with the
log weight, `app:gridbeta`). -/
structure LamRegInputs (G : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (f : Freq d → ℝ) : Prop where
  /-- `|λ^h_N(k)| ≤ A_N` on `𝒦_N`, `A_N/D^{e 1/2}_{N,ββ} → 0` (`A_N = O(log(1/h))`, `D^e_{N,ββ} ≍ h^{-d}`) -/
  lam_small : ∃ A : ℕ → ℝ, (∀ N, ∀ k ∈ D.K N, |aE D bβ N μ β k (Fin.last _)| ≤ A N) ∧
    Tendsto (fun N => A N / Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))) atTop (𝓝 0)
  /-- the Riemann-sum limit `H̃^e_N → G_{e,c}` -/
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β)) atTop (𝓝 G)
  /-- the four Step-2 limits for the extended weights `u^e_t` -/
  step2_factors : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      (|epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0) k| +
        ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
          |epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0) l|)) atTop (𝓝 0)
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (aE D bβ N μ β) t k - uW (D.K N) (aE D bβ N μ β) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (aE D bβ N μ β) t k| *
      |uW (D.K N) (aE D bβ N μ β) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

end

section Oracle

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `D^e_{N,ββ} → ∞`, from conclusion (2) (`thm5b'_diag`) and `∫ Φ_β² > 0`. -/
theorem gramDiag_aE_last_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)) atTop atTop := by
  set I : ℝ := ∫ u in closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 :=
      integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold PhiB; ring
    rw [e] at h; exact h
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  have hL : 0 < D.L := Mo.design.L_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hh0 : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Mo.design.h_tendsto, Eventually.of_forall hh⟩
  have hX : Tendsto (fun N => D.L / (2 * π * D.h N)) atTop atTop := by
    have : Tendsto (fun N => (D.L / (2 * π)) * (D.h N)⁻¹) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hh0).const_mul_atTop (by positivity)
    refine this.congr fun N => ?_
    have := hh N; field_simp
  have hXd : Tendsto (fun N => (D.L / (2 * π * D.h N)) ^ d) atTop atTop :=
    (tendsto_pow_atTop (Nat.pos_iff_ne_zero.1 Mo.d_pos)).comp hX
  have hden : Tendsto (fun N => μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I) atTop atTop := by
    have := hXd.const_mul_atTop (show 0 < μ 0 ^ 2 * (1 / 2) * I by positivity)
    exact this.congr fun N => by ring
  have hprod := (thm5b'_diag R Mo A).pos_mul_atTop one_pos hden
  refine hprod.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with N hN
  exact div_mul_cancel₀ _ hN.ne'

/-- **The inputs of `periodogram_regression_clt_w` for the extended oracle regression**: the model at the true `β`,
Assumption 4 and `LamRegInputs`. -/
theorem pgramInputsW_aE (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f) :
    PgramInputsW (D.S f) D.K D.w (aE D bβ · μ β) ((withBasis D (bβ β)).B0) (snoc μ 0) (μ 0)
      (kappaChi D.χ D.L) (gridGec (eβ β) (ℓ β 0) β γ D.c) := by
  have P0 := Mo.pgramInputs
  obtain ⟨A0, hA0⟩ := P0.regressor_bdd
  obtain ⟨AL, hAL, hALs⟩ := H.lam_small
  have hdiag : ∀ j, Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) j) atTop atTop := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact gramDiag_aE_last_tendsto R Mo A
    · exact (P0.diag_tendsto i).congr fun N => (gramDiag_aE_castSucc D bβ μ β N i).symm
  exact
  { posSemidef := P0.posSemidef
    mu0_ne := P0.mu0_ne
    kappa_nonneg := P0.kappa_nonneg
    gram_posDef := thm5b_posDef Mo A
    diag_tendsto := hdiag
    normGram_tendsto := H.normGram_tendsto
    regressor_small := by
      refine ⟨fun N j => Fin.lastCases (AL N) (fun _ => A0) j, fun N k hk j => ?_, fun j => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using hAL N k hk
        · simpa [aE_castSucc] using hA0 N k hk i
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using hALs
        · have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hdiag i.castSucc))).const_mul A0
          simpa [div_eq_mul_inv] using this
    B0_ne := P0.B0_ne
    var_pos := P0.var_pos
    remainder := by
      obtain ⟨η, hη, hr⟩ := P0.remainder
      refine ⟨η, hη, fun N k hk => ?_⟩
      have e : aE D bβ N μ β k ⬝ᵥ snoc μ 0 = (withBasis D (bβ β)).a N k ⬝ᵥ μ := by
        simp only [aE]; exact snoc_dot_snoc_zero _ _ _
      rw [e]; exact hr N k hk
    eps_bdd := P0.eps_bdd
    loc_rowSum := P0.loc_rowSum
    loc_sqRowSum := P0.loc_sqRowSum
    step2_factors := H.step2_factors
    step2_symm := H.step2_symm
    step2_complete := H.step2_complete
    step2_conj := H.step2_conj }

/-- **Step (e) of Proposition `onestep` (extended CLT at the truth)**: the oracle regression on the extended
regressors `a^e = (a^h_0, …, a^h_J, λ^h_N)` satisfies
`D^{e 1/2}_N(μ̂^e_N - (μ, 0)) ⇒ N(0, μ_0²κ_χ G_{e,c}⁻¹)`. -/
theorem oracleE_clt (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
        (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) (aE D bβ N μ β) ((withBasis D (bβ β)).B0 N) (ξ N ω).ofLp) -
          WithLp.toLp 2 (snoc μ 0)))
      atTop Y P P' :=
  periodogram_regression_clt_w (pgramInputsW_aE R Mo A H) ξ hξ hY

end Oracle

end Microergodic.C5b
