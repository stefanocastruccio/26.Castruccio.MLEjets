import MLEJets.Bridge.P1TruncVerify
import MLEJets.Bridge.L2LogEnvelope

/-!
# From the skeleton hypotheses of `toRepTr` to the `L²` local hypotheses of `l2Rep` (unbounded envelopes)

For `C : P1CovData` (noiseless data on an arbitrary design), the skeleton representation `C.toRepTr Wh DrE D2rE Me …`
and the `L²` representation `C.l2Rep Wh DrE D2rE Me` share the symbols, derivative fields and envelopes; the skeleton
integrates against the design measure `μ_T = D_n dω`, the `L²` form against `Π dν`. The trace link for unbounded
symbols (`integral_fst_mul_chrW`) turns one into the other.

* `l2_HF2_of_tr`, `l2_HE_of_tr`: (F2), (E) transfer verbatim;
* `integrable_pow_gD_of_lintegral`: `∫⁻ M^k dμ_T < ∞ ⇒ M^k D_n ∈ L¹`;
* **`l2_HF4_of_tr`**: (F4) (envelope part, `L²` form) from the skeleton (F4), with `Mₐ²Π`, `Mₐ⁴Π ∈ L¹` eventually;
* **`l2_localM_of_tr`**, **`l2_regL4_of_tr`**: `LocalM` (at `η₀`) and `RegL4` of `C.l2Rep` from the skeleton (F2),
  (F4), (E) of `toRepTr` on a sequence of sets containing every ball eventually.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : P1CovData q N d}
  (Wh : C.Whitening)
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- (F2) transfers verbatim. -/
theorem l2_HF2_of_tr {H₀ : Set N} (h : HF2 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) H₀) :
    (C.l2Rep Wh DrE D2rE Me).HF2 H₀ := h

/-- (E) transfers verbatim. -/
theorem l2_HE_of_tr {𝒰' : ℕ → Set (Fin q → ℝ)} {H' : Set N}
    (h : HE (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰' H') : (C.l2Rep Wh DrE D2rE Me).HE 𝒰' H' :=
  h.mono fun n hn u hu η hη x => hn u hu η hη x.1

/-- A finite `μ_T`-lintegral of a nonnegative measurable `g` gives `g D_n ∈ L¹`, with the integral its real value. -/
theorem integrable_gD_of_lintegral (Wh : C.Whitening) (n : ℕ) {g : E → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hgm : Measurable g)
    (hfin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂C.μT n ≠ ⊤) :
    Integrable (fun ω => g ω * C.gD n ω) ∧
      ∫ ω, g ω * C.gD n ω = (∫⁻ ω, ENNReal.ofReal (g ω) ∂C.μT n).toReal := by
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => gramDens_nonneg Wh n ω
  have e : ∫⁻ ω, ENNReal.ofReal (g ω) ∂C.μT n = ∫⁻ ω, ENNReal.ofReal (g ω * C.gD n ω) := by
    show ∫⁻ ω, ENNReal.ofReal (g ω) ∂(volume.withDensity (C.DT n)) = _
    rw [show (fun ω => ENNReal.ofReal (g ω)) = ENNReal.ofReal ∘ g from rfl,
      lintegral_withDensity_eq_lintegral_mul _ (C.measurable_DT n) (ENNReal.measurable_ofReal.comp hgm)]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply, DT, Function.comp]
    rw [← ENNReal.ofReal_mul (gramDens_nonneg Wh n ω), mul_comm]
    rfl
  have hm : AEStronglyMeasurable (fun ω => g ω * C.gD n ω) volume :=
    (hgm.mul (C.measurable_gD n)).aestronglyMeasurable
  have hint : Integrable (fun ω => g ω * C.gD n ω) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => mul_nonneg (hg0 ω) (hgD0 ω)), ← e]
    exact lt_top_iff_ne_top.2 hfin
  refine ⟨hint, ?_⟩
  rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (hg0 ω) (hgD0 ω)) hm]

/-- **(F4), `L²` form, from the skeleton (F4) of `toRepTr`**, together with the integrability of `Mₐ²Π`, `Mₐ⁴Π`
for all large `n`. -/
theorem l2_HF4_of_tr {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hMm : ∀ n a, Measurable (Me n a))
    (h : HF4 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) Γ) :
    (C.l2Rep Wh DrE D2rE Me).HF4 ∧
      ∀ᶠ n in atTop, ∀ a, Integrable (fun x => (C.l2Rep Wh DrE D2rE Me).M n a x ^ 2 *
          chrW ((C.l2Rep Wh DrE D2rE Me).φ n) x) ((C.l2Rep Wh DrE D2rE Me).ν n) ∧
        Integrable (fun x => (C.l2Rep Wh DrE D2rE Me).M n a x ^ 4 *
          chrW ((C.l2Rep Wh DrE D2rE Me).φ n) x) ((C.l2Rep Wh DrE D2rE Me).ν n) := by
  obtain ⟨-, hM0, ⟨C2, hC2⟩, h4, hsup⟩ := h
  -- the two lintegrals are finite eventually
  have hfin4 : ∀ a, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (Me n a ω ^ 4) ∂C.μT n ≠ ⊤ := fun a =>
    ((h4 a).eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => (hn.trans ENNReal.one_lt_top).ne
  have hfin4' : ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal (Me n a ω ^ 4) ∂C.μT n ≠ ⊤ :=
    eventually_all.2 hfin4
  have hfin2 : ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal (Me n a ω ^ 2) ∂C.μT n ≠ ⊤ :=
    hC2.mono fun n hn a => ((hn a).trans_lt ENNReal.ofReal_lt_top).ne
  -- the trace link
  have link : ∀ n a (k : ℕ), ∫⁻ ω, ENNReal.ofReal (Me n a ω ^ k) ∂C.μT n ≠ ⊤ →
      Integrable (fun x => (C.l2Rep Wh DrE D2rE Me).M n a x ^ k * chrW ((C.l2Rep Wh DrE D2rE Me).φ n) x)
        ((C.l2Rep Wh DrE D2rE Me).ν n) ∧
      ∫ x, (C.l2Rep Wh DrE D2rE Me).M n a x ^ k * chrW ((C.l2Rep Wh DrE D2rE Me).φ n) x
        ∂(C.l2Rep Wh DrE D2rE Me).ν n = (∫⁻ ω, ENNReal.ofReal (Me n a ω ^ k) ∂C.μT n).toReal := by
    intro n a k hk
    obtain ⟨hi, he⟩ := integrable_gD_of_lintegral Wh n (g := fun ω => Me n a ω ^ k)
      (fun ω => pow_nonneg (hM0 n a ω) k) ((hMm n a).pow_const k) hk
    refine ⟨integrable_fst_mul_chrW Wh n ((hMm n a).pow_const k).aestronglyMeasurable hi, ?_⟩
    rw [← he]
    exact integral_fst_mul_chrW Wh n ((hMm n a).pow_const k).aestronglyMeasurable hi
  refine ⟨⟨fun n a x => hM0 n a x.1, ⟨max C2 0, ?_⟩, fun a => ?_, fun a A ε hε => ?_⟩, ?_⟩
  · filter_upwards [hC2, hfin2] with n hn hfn a
    rw [(link n a 2 (hfn a)).2]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((hn a).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h4 a)
    simp only [ENNReal.toReal_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hfin4 a] with n hn
    exact (link n a 4 hn).2.symm
  · filter_upwards [hsup a A ε hε] with n hn x hx
    exact hn x.1 hx
  · filter_upwards [hfin2, hfin4'] with n h2 h4' a
    exact ⟨(link n a 2 (h2 a)).1, (link n a 4 (h4' a)).1⟩

/-- **`LocalM` of `C.l2Rep` at `η₀`** from the skeleton (F2), (F4), (E) of `toRepTr`, (E) on a sequence `𝒰'`
containing every ball eventually, with `η₀ ∈ H'`. -/
theorem l2_localM_of_tr {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hMm : ∀ n a, Measurable (Me n a))
    {𝒰' : ℕ → Set (Fin q → ℝ)} {H' : Set N} (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰' n)
    (hη : C.η0 ∈ H')
    (h2 : HF2 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) {C.η0})
    (h4 : HF4 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) Γ)
    (hE : HE (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) 𝒰' H') :
    (C.l2Rep Wh DrE D2rE Me).LocalM := by
  refine ⟨l2_HF2_of_tr Wh h2, (l2_HF4_of_tr Wh hMm h4).1, fun T => ?_⟩
  filter_upwards [hball T, l2_HE_of_tr Wh hE] with n hb hn u hu η hη'
  rw [mem_singleton_iff.1 hη']
  exact hn u (hb hu) C.η0 hη

/-- **`RegL4` of `C.l2Rep`** from measurability and the skeleton (F4). -/
theorem l2_regL4_of_tr {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hMm : ∀ n a, Measurable (Me n a))
    (hdr : ∀ n a, Measurable fun ω => DrE n 0 C.η0 ω (Pi.single a 1))
    (h4 : HF4 (C.toRepTr Wh DrE D2rE Me 𝒰 H kl₁ kl₂) Γ) :
    (C.l2Rep Wh DrE D2rE Me).RegL4 := by
  refine ⟨fun n u => ?_, fun n a => ?_, fun n a => ((hMm n a).comp measurable_fst).aestronglyMeasurable,
    (l2_HF4_of_tr Wh hMm h4).2⟩
  · exact ((((C.F_meas n u C.η0).div C.f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable
  · exact ((hdr n a).comp measurable_fst).aestronglyMeasurable

end P1CovData

end MLEJets.Bridge
