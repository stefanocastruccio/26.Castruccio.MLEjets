import Mathlib
import GaussianLean.SamplePaths.CoeffVectorLaw_52s

/-!
# Periodogram regression from the covariances of the coefficients alone

`periodogram_regression_clt` (`PeriodogramRegression/Normality.lean`) is stated for a finite data vector
`ξ_N ~ N(0, S_N)` and coefficients `X_k = ∑_t w_k(t) ξ_t`. Every input it uses (`PgramInputs`) depends on `(S_N, w_N)`
only through the covariances `Σ_{kℓ} = E[X_k conj X_ℓ]` and pseudo-covariances `Π_{kℓ} = E[X_k X_ℓ]` of the
coefficients at the used frequencies. This file restates the inputs in those terms (`SpecInputs_52s`) and proves the
CLT for **any** family of complex coefficients `X_k` whose real and imaginary parts are jointly centered Gaussian
(`clt_of_specInputs_52s`). This is the form needed for a continuously observed field (companion paper,
Theorem `thm:clt`), where `X_k = ∫ χ(t) e^{-ik·t} Y(t) dt` and `Σ, Π` are the spectral integrals
`∫ χ̂(k - ω) conj χ̂(ℓ - ω) f(ω) dω`, `∫ χ̂(k - ω) χ̂(ℓ + ω) f(ω) dω` (`SamplePaths/SpectralCov.lean`).

* `contEst_52s`: the estimator `μ̂ = H⁻¹ ∑_{k ∈ 𝒦} a(k) |X_k|²/B₀(k)` as a function of the coefficients;
* `SpecInputs_52s`: the fields of `PgramInputs` with `coefCov`, `coefPCov` replaced by `Σ`, `Π`;
* `SpecInputs_52s.toPgramInputs`: transfer to any `(S_N, w_N)` with the same `Σ`, `Π` on `𝒦_N`;
* **`clt_of_specInputs_52s`**: `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex
open scoped Topology ComplexConjugate

namespace GaussianLean.ContPathR52s

variable {ι : Type*} {p : ℕ}

/-- The estimator `μ̂ = H⁻¹ ∑_{k ∈ 𝒦} a(k) |X_k|²/B₀(k)` from the coefficients `X`. -/
noncomputable def contEst_52s (K : Finset ι) (a : ι → Fin p → ℝ) (B0 : ι → ℝ) (X : ι → ℂ) : Fin p → ℝ :=
  (gramOn K a)⁻¹ *ᵥ ∑ k ∈ K, (Complex.normSq (X k) / B0 k) • a k

/-- `v_k = Re Σ_{kk}`. -/
def specVar_52s (Sg : ι → ι → ℂ) (k : ι) : ℝ := (Sg k k).re

/-- `|r_{kℓ}|² = |Σ_{kℓ}|²/(v_k v_ℓ)`. -/
noncomputable def specRSq_52s (Sg : ι → ι → ℂ) (k l : ι) : ℝ :=
  ‖Sg k l‖ ^ 2 / (specVar_52s Sg k * specVar_52s Sg l)

/-- `|p_{kℓ}|² = |Π_{kℓ}|²/(v_k v_ℓ)`. -/
noncomputable def specPSq_52s (Sg Pg : ι → ι → ℂ) (k l : ι) : ℝ :=
  ‖Pg k l‖ ^ 2 / (specVar_52s Sg k * specVar_52s Sg l)

/-- The normalized row sum `∑_{ℓ ∈ 𝒦} (|Σ_{kℓ}| + |Π_{kℓ}|)/√(v_k v_ℓ)`. -/
noncomputable def specRowSum_52s (Sg Pg : ι → ι → ℂ) (K : Finset ι) (k : ι) : ℝ :=
  ∑ l ∈ K, (‖Sg k l‖ + ‖Pg k l‖) / Real.sqrt (specVar_52s Sg k * specVar_52s Sg l)

/-- `ε_k`: `v_k/B₀(k) = μ₀(1 + ε_k)`. -/
noncomputable def specEps_52s (Sg : ι → ι → ℂ) (B0 : ι → ℝ) (μ0 : ℝ) (k : ι) : ℝ :=
  specVar_52s Sg k / (μ0 * B0 k) - 1

/-- **The inputs of the proof of `thm:clt`** (companion paper, Section `app:grid`, "Conclusion"), stated through
the covariances `Σ` and pseudo-covariances `Π` of the coefficients. Field by field as `PgramInputs`. -/
structure SpecInputs_52s (Sg Pg : ι → ι → ℂ) (K : ℕ → Finset ι) (a : ℕ → ι → Fin p → ℝ) (B0 : ℕ → ι → ℝ)
    (μ : Fin p → ℝ) (μ0 κ : ℝ) (G : Matrix (Fin p) (Fin p) ℝ) : Prop where
  mu0_ne : μ0 ≠ 0
  kappa_nonneg : 0 ≤ κ
  gram_posDef : G.PosDef
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop
  normGram_tendsto : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G)
  regressor_bdd : ∃ A, ∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A
  B0_ne : ∀ N, ∀ k ∈ K N, B0 N k ≠ 0
  var_pos : ∀ N, ∀ k ∈ K N, 0 < specVar_52s Sg k
  remainder : ∃ η : ι → ℝ, (Summable fun k => η k ^ 2) ∧
    ∀ N, ∀ k ∈ K N, |specVar_52s Sg k / B0 N k - a N k ⬝ᵥ μ| ≤ η k
  eps_bdd : ∃ E, 0 ≤ E ∧ ∀ N, ∀ k ∈ K N, |specEps_52s Sg (B0 N) μ0 k| ≤ E
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ K N, specRowSum_52s Sg Pg (K N) k ≤ ρ
  loc_sqRowSum : ∃ CW, ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, (specRSq_52s Sg k l + specPSq_52s Sg Pg k l) ≤ CW
  step2_factors : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      (|specEps_52s Sg (B0 N) μ0 k| + ∑ l ∈ K N, (specRSq_52s Sg k l + specPSq_52s Sg Pg k l) *
        |specEps_52s Sg (B0 N) μ0 l|)) atTop (𝓝 0)
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, specRSq_52s Sg k l *
      (uW (K N) (a N) t k - uW (K N) (a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      |∑ l ∈ K N, specRSq_52s Sg k l - κ|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |uW (K N) (a N) t k| *
      |uW (K N) (a N) t l| * specPSq_52s Sg Pg k l) atTop (𝓝 0)

section Transfer

variable {d : ℕ → ℕ} {S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ} {w : (N : ℕ) → ι → Fin (d N) → ℂ}
  {Sg Pg : ι → ι → ℂ} {K : ℕ → Finset ι}

/-- **Transfer**: `SpecInputs_52s` give `PgramInputs` for every `(S_N, w_N)` whose coefficient covariances on `𝒦_N`
are `Σ`, `Π`. -/
theorem SpecInputs_52s.toPgramInputs {a : ℕ → ι → Fin p → ℝ} {B0 : ℕ → ι → ℝ} {μ : Fin p → ℝ} {μ0 κ : ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} (H : SpecInputs_52s Sg Pg K a B0 μ μ0 κ G) (hS : ∀ N, (S N).PosSemidef)
    (hcov : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, coefCov (S N) (w N k) (w N l) = Sg k l)
    (hpcov : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, coefPCov (S N) (w N k) (w N l) = Pg k l) :
    PgramInputs S K w a B0 μ μ0 κ G := by
  have hv : ∀ N, ∀ k ∈ K N, coefVar (S N) (w N) k = specVar_52s Sg k := fun N k hk => by
    simp only [coefVar, specVar_52s, hcov N k hk k hk]
  have hr : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, rSq (S N) (w N) k l = specRSq_52s Sg k l := fun N k hk l hl => by
    simp only [rSq, specRSq_52s, hcov N k hk l hl, hv N k hk, hv N l hl]
  have hp : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, pSq (S N) (w N) k l = specPSq_52s Sg Pg k l := fun N k hk l hl => by
    simp only [pSq, specPSq_52s, hpcov N k hk l hl, hv N k hk, hv N l hl]
  have he : ∀ N, ∀ k ∈ K N, epsC (S N) (w N) (B0 N) μ0 k = specEps_52s Sg (B0 N) μ0 k := fun N k hk => by
    simp only [epsC, specEps_52s, hv N k hk]
  have hrow : ∀ N, ∀ k ∈ K N, locRowSum (S N) (w N) (K N) k = specRowSum_52s Sg Pg (K N) k :=
    fun N k hk => Finset.sum_congr rfl fun l hl => by
      rw [hcov N k hk l hl, hpcov N k hk l hl, hv N k hk, hv N l hl]
  refine
    { posSemidef := hS
      mu0_ne := H.mu0_ne
      kappa_nonneg := H.kappa_nonneg
      gram_posDef := H.gram_posDef
      diag_tendsto := H.diag_tendsto
      normGram_tendsto := H.normGram_tendsto
      regressor_bdd := H.regressor_bdd
      B0_ne := H.B0_ne
      var_pos := fun N k hk => (hv N k hk).symm ▸ H.var_pos N k hk
      remainder := ?_
      eps_bdd := ?_
      loc_rowSum := ?_
      loc_sqRowSum := ?_
      step2_factors := ?_
      step2_symm := ?_
      step2_complete := ?_
      step2_conj := ?_ }
  · obtain ⟨η, hη, hb⟩ := H.remainder
    exact ⟨η, hη, fun N k hk => by rw [hv N k hk]; exact hb N k hk⟩
  · obtain ⟨E, hE, hb⟩ := H.eps_bdd
    exact ⟨E, hE, fun N k hk => by rw [he N k hk]; exact hb N k hk⟩
  · obtain ⟨ρ, hb⟩ := H.loc_rowSum
    exact ⟨ρ, fun N k hk => by rw [hrow N k hk]; exact hb N k hk⟩
  · obtain ⟨CW, hb⟩ := H.loc_sqRowSum
    refine ⟨CW, fun N k hk => ?_⟩
    have e : ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) =
        ∑ l ∈ K N, (specRSq_52s Sg k l + specPSq_52s Sg Pg k l) :=
      Finset.sum_congr rfl fun l hl => by rw [hr N k hk l hl, hp N k hk l hl]
    rw [e]
    exact hb N k hk
  · intro t
    refine (H.step2_factors t).congr fun N => Finset.sum_congr rfl fun k hk => ?_
    have e : ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) * |epsC (S N) (w N) (B0 N) μ0 l| =
        ∑ l ∈ K N, (specRSq_52s Sg k l + specPSq_52s Sg Pg k l) * |specEps_52s Sg (B0 N) μ0 l| :=
      Finset.sum_congr rfl fun l hl => by rw [hr N k hk l hl, hp N k hk l hl, he N l hl]
    rw [e, he N k hk]
  · intro t
    refine (H.step2_symm t).congr fun N => Finset.sum_congr rfl fun k hk =>
      Finset.sum_congr rfl fun l hl => ?_
    rw [hr N k hk l hl]
  · intro t
    refine (H.step2_complete t).congr fun N => Finset.sum_congr rfl fun k hk => ?_
    have e : ∑ l ∈ K N, rSq (S N) (w N) k l = ∑ l ∈ K N, specRSq_52s Sg k l :=
      Finset.sum_congr rfl fun l hl => hr N k hk l hl
    rw [e]
  · intro t
    refine (H.step2_conj t).congr fun N => Finset.sum_congr rfl fun k hk =>
      Finset.sum_congr rfl fun l hl => ?_
    rw [hp N k hk l hl]

end Transfer

/-- `lsPgram` on the coefficient vector is the estimator of the coefficients. -/
lemma lsPgram_coefData_52s {Ω : Type*} [DecidableEq ι] (K : Finset ι) (X : ι → Ω → ℂ) (a : ι → Fin p → ℝ)
    (B0 : ι → ℝ) (ω : Ω) :
    lsPgram K (selW_52s K) a B0 (coefData_52s K X ω) = contEst_52s K a B0 (fun k => X k ω) := by
  unfold lsPgram contEst_52s
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coefVal_selW_52s hk]

/-- **Asymptotic normality of the periodogram regression estimator for Gaussian coefficients**: if the real and
imaginary parts of the coefficients `X_k`, `k ∈ 𝒦_N`, are jointly Gaussian and centered, with covariances `Σ` and
pseudo-covariances `Π`, then under `SpecInputs_52s`, `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)`. -/
theorem clt_of_specInputs_52s {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] [DecidableEq ι]
    {Sg Pg : ι → ι → ℂ} {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {B0 : ℕ → ι → ℝ} {μ : Fin p → ℝ}
    {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ} (X : ι → Ω → ℂ)
    (hX : ∀ N, HasGaussianLaw (fun ω (q : K N × Bool) => if q.2 then (X q.1 ω).re else (X q.1 ω).im) P)
    (hre : ∀ k, ∫ ω, (X k ω).re ∂P = 0) (him : ∀ k, ∫ ω, (X k ω).im ∂P = 0)
    (hSg : ∀ k l, ∫ ω, X k ω * conj (X l ω) ∂P = Sg k l) (hPg : ∀ k l, ∫ ω, X k ω * X l ω ∂P = Pg k l)
    (H : SpecInputs_52s Sg Pg K a B0 μ μ0 κ G)
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 ((μ0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))
        (toLp 2 (contEst_52s (K N) (a N) (B0 N) (fun k => X k ω)) - toLp 2 μ))
      atTop Y (fun _ => P) P' := by
  set ξ : (N : ℕ) → Ω → Fin (coefDim_52s (K N)) → ℝ := fun N => coefData_52s (K N) X with hξdef
  have hG : ∀ N, HasGaussianLaw (ξ N) P := fun N => hasGaussianLaw_coefData_52s (hX N)
  have hc : ∀ N i, ∫ ω, ξ N ω i ∂P = 0 := by
    intro N i
    simp only [hξdef, coefData_52s]
    split_ifs
    · exact hre _
    · exact him _
  have hmem : ∀ N i, MemLp (fun ω => ξ N ω i) 2 P := fun N i => ((hG N).eval i).memLp_two
  have hlaw : ∀ N, HasLaw (fun ω => toLp 2 (ξ N ω)) (multivariateGaussian 0 (secondMoment_52s P (ξ N))) P :=
    fun N => hasLaw_multivariateGaussian_52s (hG N) (hc N)
  have hcov : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
      coefCov (secondMoment_52s P (ξ N)) (selW_52s (K N) k) (selW_52s (K N) l) = Sg k l := by
    intro N k hk l hl
    rw [coefCov_secondMoment_52s (hmem N), ← hSg k l]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hξdef, coefVal_selW_52s hk, coefVal_selW_52s hl]
  have hpcov : ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
      coefPCov (secondMoment_52s P (ξ N)) (selW_52s (K N) k) (selW_52s (K N) l) = Pg k l := by
    intro N k hk l hl
    rw [coefPCov_secondMoment_52s (hmem N), ← hPg k l]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hξdef, coefVal_selW_52s hk, coefVal_selW_52s hl]
  have HP := H.toPgramInputs (S := fun N => secondMoment_52s P (ξ N)) (w := fun N => selW_52s (K N))
    (fun N => secondMoment_posSemidef_52s (hmem N)) hcov hpcov
  have hclt := periodogram_regression_clt (Ω := fun _ => Ω) (P := fun _ => P) HP
    (fun N ω => toLp 2 (ξ N ω)) hlaw hY
  refine hclt.congr (fun N => Eventually.of_forall fun ω => ?_) (ae_eq_refl _)
  simp only [hξdef, lsPgram_coefData_52s]

end GaussianLean.ContPathR52s
