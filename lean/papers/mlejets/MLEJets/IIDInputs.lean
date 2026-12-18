import MLEJets.RandomDesigns
import MLEJets.Part1Partials
import AsymptoticStats.SymmetricIIDProved
import AsymptoticStats.McDiarmid

/-!
# Discharging the Mathlib-gap inputs of `prop:random` and `prop:gdconc` (round 24b)

* `prop_random_iid`: `prop:random` (a)–(d) with the named inputs `EfronSteinSymm` and `HewittSavage` discharged
  (library `AsymptoticStats.efronSteinSymm_holds`, `AsymptoticStats.hewittSavage_holds`).
* `mcDiarmidTail_of_boundedDiff`: the named input `McDiarmidTail` holds for `Z_n = f_n(U_0,…,U_{n-1})` with
  `U_i` i.i.d. and `f_n` measurable with bounded differences `K` (library `AsymptoticStats.mcDiarmid`).
* `prop_gdconc_boundedDiff`: `prop:gdconc` from bounded differences of the information as a function of the
  points (instead of `McDiarmidTail`).
-/

namespace MLEJets.IIDInputs

open MeasureTheory Filter Topology ProbabilityTheory AsymptoticStats MLEJets.RandomDesigns
open scoped ENNReal

section Random

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **`prop:random`** (a)–(d) without named inputs: Efron–Stein and Hewitt–Savage are proved in the library. -/
theorem prop_random_iid (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E) (hUm : ∀ i, Measurable (U i))
    (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (F Fe FΦ : Set E → ℝ) (hFm : ∀ n, Measurable fun u : ℕ → E => F (ptSet u n))
    (hFem : ∀ n, Measurable fun u : ℕ → E => Fe (ptSet u n))
    (hFΦm : ∀ n, Measurable fun u : ℕ → E => FΦ (ptSet u n))
    {α CΦ B Le C' : ℝ} (hα : 0 < α)
    (hFe : ∀ S, 0 ≤ Fe S ∧ Fe S ≤ F S) (hbessel : ∀ S, F S ≤ FΦ S / 2)
    (hΦle : ∀ n ω, FΦ (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α)
    (hincF : ∀ S t, 0 ≤ F (insert t S) - F S ∧ F (insert t S) - F S ≤ 3 / 2 * (FΦ (insert t S) - FΦ S))
    (hincΦ : ∀ S t, 0 ≤ FΦ (insert t S) - FΦ S ∧ FΦ (insert t S) - FΦ S ≤ B ^ 2)
    (hLe : 0 ≤ Le) (hC' : 0 ≤ C')
    (hincE : ∀ n, 1 ≤ n → ∀ ω, 0 ≤ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ∧
      Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤ Le ∧ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤
        2 * (FΦ (Tn U n ω) - FΦ (Tn U (n - 1) ω)) + 2 * C' * (n : ℝ) ^ (α - 1)) :
    -- (a)
    (∀ n ω, 0 ≤ Fe (Tn U n ω) / (n : ℝ) ^ α ∧ Fe (Tn U n ω) / (n : ℝ) ^ α ≤ F (Tn U n ω) / (n : ℝ) ^ α ∧
      F (Tn U n ω) / (n : ℝ) ^ α ≤ CΦ / 2) ∧
    -- (b)
    (∀ᵐ ω ∂P, limsup (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    (∀ᵐ ω ∂P, limsup (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    -- (c)
    (∀ L, Tendsto (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    (∀ L, Tendsto (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    -- (d)
    (∀ G : Set E → ℝ, (∀ n, Measurable fun u : ℕ → E => G (ptSet u n)) →
      (∃ L, ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
      (∃ L, ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L)) :=
  prop_random P U hUm hind hid (efronSteinSymm_holds P U) (hewittSavage_holds P U) F Fe FΦ hFm hFem hFΦm hα
    hFe hbessel hΦle hincF hincΦ hLe hC' hincE

/-- **`prop:random`(d) with the range `[0,M]`**, `M = C_Φ/2`: for every functional `G` of the design with
`0 ≤ G ≤ F` (the efficient information for any nuisance set `N` lies between `0` and `(I_T)_{jj}`), `limsup_n` and
`liminf_n` of `n^{-α}G(T_n)` are a.s. equal to constants in `[0,M]`. -/
theorem prop_random_iid_d (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E) (hUm : ∀ i, Measurable (U i))
    (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (F Fe FΦ : Set E → ℝ) (hFm : ∀ n, Measurable fun u : ℕ → E => F (ptSet u n))
    (hFem : ∀ n, Measurable fun u : ℕ → E => Fe (ptSet u n))
    (hFΦm : ∀ n, Measurable fun u : ℕ → E => FΦ (ptSet u n))
    {α CΦ B Le C' : ℝ} (hα : 0 < α)
    (hFe : ∀ S, 0 ≤ Fe S ∧ Fe S ≤ F S) (hbessel : ∀ S, F S ≤ FΦ S / 2)
    (hΦle : ∀ n ω, FΦ (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α)
    (hincF : ∀ S t, 0 ≤ F (insert t S) - F S ∧ F (insert t S) - F S ≤ 3 / 2 * (FΦ (insert t S) - FΦ S))
    (hincΦ : ∀ S t, 0 ≤ FΦ (insert t S) - FΦ S ∧ FΦ (insert t S) - FΦ S ≤ B ^ 2)
    (hLe : 0 ≤ Le) (hC' : 0 ≤ C')
    (hincE : ∀ n, 1 ≤ n → ∀ ω, 0 ≤ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ∧
      Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤ Le ∧ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤
        2 * (FΦ (Tn U n ω) - FΦ (Tn U (n - 1) ω)) + 2 * C' * (n : ℝ) ^ (α - 1))
    (G : Set E → ℝ) (hGm : ∀ n, Measurable fun u : ℕ → E => G (ptSet u n)) (hG : ∀ S, 0 ≤ G S ∧ G S ≤ F S) :
    (∃ L, 0 ≤ L ∧ L ≤ CΦ / 2 ∧ ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
    (∃ L, 0 ≤ L ∧ L ≤ CΦ / 2 ∧ ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) := by
  obtain ⟨ha, -, -, -, -, hd⟩ := prop_random_iid P U hUm hind hid F Fe FΦ hFm hFem hFΦm hα hFe hbessel hΦle hincF
    hincΦ hLe hC' hincE
  obtain ⟨⟨L1, h1⟩, ⟨L2, h2⟩⟩ := hd G hGm
  have hx : ∀ ω n, 0 ≤ G (Tn U n ω) / (n : ℝ) ^ α ∧ G (Tn U n ω) / (n : ℝ) ^ α ≤ CΦ / 2 := fun ω n => by
    have hp : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact ⟨div_nonneg (hG _).1 hp, (div_le_div_of_nonneg_right (hG _).2 hp).trans (ha n ω).2.2⟩
  obtain ⟨ω1, hω1⟩ := h1.exists
  obtain ⟨ω2, hω2⟩ := h2.exists
  have r1 := limsup_liminf_mem_Icc (hx ω1)
  have r2 := limsup_liminf_mem_Icc (hx ω2)
  exact ⟨⟨L1, hω1 ▸ r1.1.1, hω1 ▸ r1.1.2, h1⟩, ⟨L2, hω2 ▸ r2.2.1, hω2 ▸ r2.2.2, h2⟩⟩

end Random

section Gdconc

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **McDiarmid's inequality discharges `McDiarmidTail`**: for i.i.d. `U_i` and measurable `f_n` with bounded
differences `K`, `Z_n = f_n(U_0,…,U_{n-1})` satisfies `P(|Z_n - EZ_n| ≥ t) ≤ 2exp(-2t²/(nK²))`. -/
theorem mcDiarmidTail_of_boundedDiff (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E)
    (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (f : ∀ n : ℕ, (Fin n → E) → ℝ) (hf : ∀ n, Measurable (f n)) {K : ℝ}
    (hfc : ∀ n, BoundedDiff (f n) fun _ => K) :
    MLEJets.Part1Partials.McDiarmidTail P (fun n ω => f n fun i => U i ω)
      (fun n => ∫ ω, f n (fun i => U i ω) ∂P) K := by
  intro n _ t ht
  have : IsProbabilityMeasure (P.map (U 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hUm 0).aemeasurable).2 inferInstance
  have h := mcDiarmid P (P.map (U 0)) (fun i : Fin n => U i) (fun i => hUm i)
    (hind.precomp Fin.val_injective) (fun i => (hid i).map_eq) (hf n) (hfc n) ht.le
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- **`prop:gdconc`** from bounded differences: `Z_n = f_n(U_0,…,U_{n-1})`, `Z^eff_n = f^eff_n(…)` with
`U_i` i.i.d., `f_n`, `f^eff_n` measurable with bounded differences `3/2 B²`, `3/2(B+C)²`
(finite-dimensional form: `gdconc_replace`). Conclusions (1)–(3) of `prop_gdconc` with `m_n = EZ_n`. -/
theorem prop_gdconc_boundedDiff (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E)
    (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (f feff : ∀ n : ℕ, (Fin n → E) → ℝ) (hf : ∀ n, Measurable (f n)) (hfeff : ∀ n, Measurable (feff n))
    {B C d γ : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hd : 0 < d) (hγd : γ < d / 4)
    (hfc : ∀ n, BoundedDiff (f n) fun _ => 3 / 2 * B ^ 2)
    (hfeffc : ∀ n, BoundedDiff (feff n) fun _ => 3 / 2 * (B + C) ^ 2) :
    (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      P {ω | t ≤ |f n (fun i => U i ω) - ∫ ω', f n (fun i => U i ω') ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-(8 * t ^ 2 / (9 * n * B ^ 4))))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / d)) *
      (f n (fun i => U i ω) - ∫ ω', f n (fun i => U i ω') ∂P)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / d)) *
      (feff n (fun i => U i ω) - ∫ ω', feff n (fun i => U i ω') ∂P)) atTop (𝓝 0)) :=
  MLEJets.Part1Partials.prop_gdconc P hB hC hd hγd
    (mcDiarmidTail_of_boundedDiff P U hUm hind hid f hf hfc)
    (mcDiarmidTail_of_boundedDiff P U hUm hind hid feff hfeff hfeffc)

end Gdconc

end MLEJets.IIDInputs
