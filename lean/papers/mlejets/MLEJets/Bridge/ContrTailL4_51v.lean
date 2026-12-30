import MLEJets.Bridge.L2TailHSNuisL4
import MLEJets.Bridge.L2RemlContr

/-!
# the Hilbert–Schmidt far bound of the contrast data with unbounded envelopes (`L⁴` route)

`L2Rep.tailHSBody_nuis_L4` gives `TailHSBody` over a compact convex nuisance set for a representation with
unbounded symbols and envelopes. Here it is applied to the **compressed representation** `Rᴬ = R.contr Q`
(`Q = (AᵀΣ₀A)^{-1/2}AᵀV`, `L2Rep.whitens_contr`): symbols, derivatives, envelopes and measure are those of `R`; the
weighted integrals only decrease (`chrW (Qφ) ≤ chrW φ`, `chrW_coMap_le`). Result:

* `L2Rep.tailHSBody_contr_L4`: `TailHSBody (contrCov C A hA) U H₁` from the hypotheses of `tailHSBody_nuis_L4` for the
  full-data representation `R` and `IntSymb` of the symbols;
* `L2Rep.hF4_contr_L4`: (F4) for the compression from `EnvInt` (no bounded envelopes).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis AsymptoticStats MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.MeanE
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L2Rep

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
  [MeasurableSpace X]

/-- Weighted integrals against `chrW` decrease under compression (nonnegative weights). -/
lemma integrable_contr_chrW (R : L2Rep q N m X) {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ}
    {hQ : ∀ n, Q n * (Q n)ᵀ = 1} {n : ℕ} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgm : AEStronglyMeasurable g (R.ν n)) (hi : Integrable (fun x => g x * chrW (R.φ n) x) (R.ν n)) :
    Integrable (fun x => g x * chrW ((R.contr Q hQ).φ n) x) (R.ν n) ∧
      ∫ x, g x * chrW ((R.contr Q hQ).φ n) x ∂R.ν n ≤ ∫ x, g x * chrW (R.φ n) x ∂R.ν n := by
  have hm : AEStronglyMeasurable (fun x => g x * chrW ((R.contr Q hQ).φ n) x) (R.ν n) :=
    hgm.mul (aestronglyMeasurable_chrW ((R.contr Q hQ).ortho n))
  have hle : ∀ x, g x * chrW ((R.contr Q hQ).φ n) x ≤ g x * chrW (R.φ n) x := fun x =>
    mul_le_mul_of_nonneg_left (R.contr_chrW_le n x) (hg0 x)
  have hnn : ∀ x, 0 ≤ g x * chrW ((R.contr Q hQ).φ n) x := fun x => mul_nonneg (hg0 x) (chrW_nonneg _ x)
  have hi' : Integrable (fun x => g x * chrW ((R.contr Q hQ).φ n) x) (R.ν n) :=
    hi.mono' hm (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hnn x)]; exact hle x)
  exact ⟨hi', integral_mono hi' hi hle⟩

/-- **(F4) for the compression, unbounded envelopes** (as `hF4_contr`, with the integrability of `EnvInt` in place of
`Reg`). -/
theorem hF4_contr_L4 (R : L2Rep q N m X) {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ}
    {hQ : ∀ n, Q n * (Q n)ᵀ = 1} (h4 : R.HF4) (hI : ∀ᶠ n in atTop, R.EnvInt n) : (R.contr Q hQ).HF4 := by
  obtain ⟨h0, ⟨C, hC⟩, h4t, hsup⟩ := h4
  have hle : ∀ (p : ℕ) n a, Integrable (fun x => R.M n a x ^ p * chrW (R.φ n) x) (R.ν n) →
      ∫ x, R.M n a x ^ p * chrW ((R.contr Q hQ).φ n) x ∂R.ν n ≤ ∫ x, R.M n a x ^ p * chrW (R.φ n) x ∂R.ν n :=
    fun p n a hi => by
      have hp : ∀ x, 0 ≤ R.M n a x ^ p := fun x => pow_nonneg (h0 n a x) p
      exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hp x) (chrW_nonneg _ x)) hi
        (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (R.contr_chrW_le n x) (hp x))
  refine ⟨h0, ⟨C, ?_⟩, fun a => ?_, hsup⟩
  · filter_upwards [hC, hI] with n hn hr a
    exact (hle 2 n a (hr.2 a).1).trans (hn a)
  · refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
      mul_nonneg (pow_nonneg (h0 n a x) 4) (chrW_nonneg _ x)) ?_ (h4t a)
    filter_upwards [hI] with n hr
    exact hle 4 n a (hr.2 a).2

set_option maxHeartbeats 1000000 in
/-- **`TailHSBody` of the contrast data, unbounded envelopes**: `tailHSBody_nuis_L4` on the compressed
representation. -/
theorem tailHSBody_contr_L4 [FiniteDimensional ℝ N] {C : CovData m q N}
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (h𝒰c : ∀ n, Convex ℝ (𝒰 n)) (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) {H H₁ : Set N} (hHc : Convex ℝ H) (hHk : IsCompact H)
    (hH0 : C.η₀ ∈ H) (hH₁ : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hF1 : R.SpecOn 𝒰 H c₁ C₁) (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hE : R.HE 𝒰 H)
    (Gη : ℕ → (Fin q → ℝ) → N → X → (N →L[ℝ] ℝ)) (Kη : ℕ → X → ℝ)
    (hj : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      HasFDerivAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x)
        ((R.Dr n u η x).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N) +
          (Gη n u η x).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)) (u, η))
    (hGm : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, AEStronglyMeasurable (Gη n u η) (R.ν n))
    (hGb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ‖Gη n u η x‖ ≤ Kη n x)
    (hKm : ∀ n, AEStronglyMeasurable (Kη n) (R.ν n))
    (hKi : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun x => Kη n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, Kη n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ CK)
    (hDc : ∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => R.Dr n w.1 w.2 x) (𝒰 n ×ˢ H))
    (hGc : ∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => Gη n w.1 w.2 x) (𝒰 n ×ˢ H))
    (hdiff : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      Integrable (fun x => (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cd) :
    TailHSBody (contrCov C A hA) U H₁ := by
  set Q := contrQ C A hA V with hQdef
  have hQ : ∀ n, Q n * (Q n)ᵀ = 1 := contrQ_mul_transpose_l2 C A hA hW hη
  set RA := R.contr Q hQ with hRA
  have hWA : RA.WhitensCov (contrCov C A hA).Sig (contrW C A hA) := R.whitens_contr C A hA hW hη hint
  have hIA : ∀ᶠ n in atTop, RA.EnvInt n := by
    filter_upwards [hI] with n hn
    refine ⟨hn.1, fun a => ⟨?_, ?_⟩⟩
    · exact (R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => sq_nonneg _) ((hn.1 a).pow 2) (hn.2 a).1).1
    · exact (R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _) ((hn.1 a).pow 4) (hn.2 a).2).1
  have hKiA : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun x => Kη n x ^ 2 * chrW (RA.φ n) x) (RA.ν n) ∧
      ∫ x, Kη n x ^ 2 * chrW (RA.φ n) x ∂RA.ν n ≤ CK := by
    obtain ⟨CK, hCK⟩ := hKi
    refine ⟨CK, ?_⟩
    filter_upwards [hCK] with n hn
    obtain ⟨h1, h2⟩ := R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => sq_nonneg (Kη n x))
      ((hKm n).pow 2) hn.1
    exact ⟨h1, h2.trans hn.2⟩
  have hdiffA : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      Integrable (fun x => (RA.r n u η x - RA.r n u RA.η₀ x) ^ 2 * chrW (RA.φ n) x) (RA.ν n) ∧
      ∫ x, (RA.r n u η x - RA.r n u RA.η₀ x) ^ 2 * chrW (RA.φ n) x ∂RA.ν n ≤ Cd := by
    obtain ⟨Cd, hCd⟩ := hdiff
    refine ⟨Cd, ?_⟩
    filter_upwards [hCd] with n hn u hu η hη
    obtain ⟨h1, h2⟩ := R.integrable_contr_chrW (Q := Q) (hQ := hQ)
      (fun x => sq_nonneg (R.r n u η x - R.r n u R.η₀ x)) (((hrm n u η).sub (hrm n u R.η₀)).pow 2)
      (hn u hu η hη).1
    exact ⟨h1, h2.trans (hn u hu η hη).2⟩
  exact tailHSBody_nuis_L4 (R := RA) (C := contrCov C A hA) (V := contrW C A hA) hWA hη h𝒰c h𝒰b hhull hHc hHk
    hH0 hH₁ hc₁ (R.specOn_contr hint hF1) (R.hF4_contr_L4 h4 hI) hMm hIA hrm hE Gη Kη hj hGm hGb hKm hKiA hDc hGc
    hdiffA

end L2Rep

end MLEJets.Bridge
