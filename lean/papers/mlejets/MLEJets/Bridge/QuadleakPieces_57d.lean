import Mathlib
import MLEJets.Bridge.QuadleakIIContPath_53i
import MLEJets.Bridge.QuadleakIIntegrable_53e

/-!
# `lem:quadleak`: centring, exact formula, and the bounds with the paper's `δ_Y`

* `condExp_fst_zero_57d`: `E(E_k | Y) = 0` from the section integrals;
* `quadErrI_centred_57d`, `quadErrII_centred_57d`: `E(E_k | Y) = 0`, for every path and as a conditional expectation;
* `integral_quadErrI_sq_eq_57d`: `e_k² = n⁻¹(σ_Y²∫χ²/p - v_k)`, design (I);
* `integral_quadErrII_sq_le_57d`, `quadErrII_cross_57d`: the bounds with an arbitrary admissible `δ`;
* `deltaYsup_57d`: the paper's `δ_Y(h) = sup_{|x| ≤ √d h} E{Y(x) - Y(0)}²`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate NNReal InnerProductSpace

namespace MLEJets.QuadleakR57d

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.QuadCoupR53e
open MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

/-- If every section integral vanishes, the conditional expectation given the first coordinate vanishes. -/
theorem condExp_fst_zero_57d {Ω Θ : Type*} [m₁ : MeasurableSpace Ω] [m₂ : MeasurableSpace Θ] (P : Measure Ω) (Q : Measure Θ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {G : Ω × Θ → ℂ} (hG : Integrable G (P.prod Q))
    (h0 : ∀ ω, ∫ θ, G (ω, θ) ∂Q = 0) : (P.prod Q)[G | MeasurableSpace.comap Prod.fst m₁] =ᵐ[P.prod Q] 0 := by
  have hle : MeasurableSpace.comap (Prod.fst : Ω × Θ → Ω) m₁ ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hG (fun s _ _ => integrableOn_zero) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rintro s ⟨A, hA, rfl⟩ -
  have e : (Prod.fst ⁻¹' A : Set (Ω × Θ)) = A ×ˢ Set.univ := by ext; simp
  rw [e, setIntegral_prod _ (hG.integrableOn)]
  simp [h0]

section Concrete

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]

section I

variable {Y' : Freq d → (Freq d → ℝ) → ℝ} {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0}
  {p₀ : ℝ}

/-- **`E(E_k | Y) = 0`, design (I)**: for every path of the field, and as a conditional expectation. -/
theorem quadErrI_centred_57d (hD : DesignI volume ρ p χ p₀) {n : ℕ} (hn : 0 < n)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    (∀ y, ∫ Θ, quadErrI_53e n p Y' χ x (y, Θ) ∂(Measure.infinitePi fun _ : ℕ => ρ) = 0) ∧
    ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))[quadErrI_53e n p Y' χ x |
      MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[(gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)] 0 := by
  have hY := isContMod_53e hYcont hm hmod
  have h1 : ∀ y, ∫ Θ, quadErrI_53e n p Y' χ x (y, Θ) ∂(Measure.infinitePi fun _ : ℕ => ρ) = 0 := fun y => by
    have hL := memLp_quadErrI_section_53e hD hYcont n x y
    have e : ∫ Θ, quadErrI_53e n p Y' χ x (y, Θ) ∂(Measure.infinitePi fun _ : ℕ => ρ) =
        ∫ θ, (quadCoeffI n p Y' χ x y θ - pathX volume Y' χ x y) ∂(Measure.pi fun _ : Fin n => ρ) := by
      rw [← infinitePi_map_firstN_53e ρ n, integral_map (measurable_firstN_53e n).aemeasurable
        (by rw [infinitePi_map_firstN_53e]; exact hL.aestronglyMeasurable)]
      rfl
    have hi : Integrable (fun θ => quadCoeffI n p Y' χ x y θ) (Measure.pi fun _ : Fin n => ρ) := by
      have := (hL.integrable one_le_two).add (integrable_const (pathX volume Y' χ x y))
      refine this.congr (Eventually.of_forall fun θ => ?_)
      simp
    rw [e, integral_sub hi (integrable_const _), quadleakI_unbiased hY hD hn]
    simp
  refine ⟨h1, condExp_fst_zero_57d _ _ ?_ h1⟩
  exact ((memLp_two_iff_integrable_sq_norm (measurable_quadErrI_53e hYcont hm hD.meas hD.cont.measurable n x).aestronglyMeasurable).2
    (integrable_quadErrI_sq_53e hD hn hYcont hm hmod x)).integrable one_le_two

/-- **`e_k² = n⁻¹(σ_Y²∫χ²/p - v_k)`, design (I)** (over field and design). -/
theorem integral_quadErrI_sq_eq_57d (hD : DesignI volume ρ p χ p₀) {n : ℕ} (hn : 0 < n)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    ∫ ω, ‖quadErrI_53e n p Y' χ x ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) =
      (n : ℝ)⁻¹ * (spectralCov (specMeasure_52s f) 0 * (∫ t, χ t ^ 2 / p t) -
        ∫ ω, ‖pathCoeff_52s volume χ Y' x ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f))) := by
  have hY := isContMod_53e hYcont hm hmod
  have hI := integrable_quadErrI_sq_53e hD hn hYcont hm hmod x
  have hG : Measurable (Function.uncurry fun (ω : Freq d → ℝ) (θ : Fin n → Freq d) =>
      ‖quadCoeffI n p Y' χ x ω θ - pathX volume Y' χ x ω‖ ^ 2) :=
    (measurable_quadErr_uncurry_53e hD hYcont hm n x).norm.pow_const 2
  have := integral_prod_firstN_53e (f := f) (ρ := ρ) n hG hI
  rw [show (fun ω => ‖quadErrI_53e n p Y' χ x ω‖ ^ 2) = fun ω : (Freq d → ℝ) × (ℕ → Freq d) =>
    ‖quadCoeffI n p Y' χ x ω.1 (firstN_53e n ω.2) - pathX volume Y' χ x ω.1‖ ^ 2 from rfl, this,
    quadleakI_ek2 hY hD hn x]
  rfl

end I

section II

variable {Y' : Freq d → (Freq d → ℝ) → ℝ}

omit [IsFiniteMeasure (specMeasure_52s f)] in
lemma integral_mp_57d {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {F : β → ℂ} (hF : AEStronglyMeasurable F ν) : ∫ a, F (g a) ∂μ = ∫ b, F b ∂ν := by
  rw [← hg.map_eq, integral_map hg.measurable.aemeasurable (by rw [hg.map_eq]; exact hF)]

/-- The section integral on the `i`-th design. -/
lemma quadErrII_section_57d {J : Type*} [Fintype J] {cell : J → Set (Freq d)} {U : J → Measure (Freq d)}
    [∀ j, IsProbabilityMeasure (U j)] {vol r L M : ℝ} (hD : DesignII volume χ cell U vol r L M)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) (y : Freq d → ℝ) :
    AEStronglyMeasurable (fun θ => quadCoeffII vol Y' χ x y θ - pathX volume Y' χ x y) (Measure.pi U) ∧
    ∫ θ, (quadCoeffII vol Y' χ x y θ - pathX volume Y' χ x y) ∂(Measure.pi U) = 0 := by
  have hY := isContMod_53e hYcont hm hmod
  have hct : Continuous fun t => ew x t * (Y' t y : ℂ) :=
    (continuous_ew x).mul (Complex.continuous_ofReal.comp (hYcont y))
  have hi : Integrable (fun θ => quadCoeffII vol Y' χ x y θ) (Measure.pi U) := by
    obtain ⟨G, hG⟩ : ∃ G : Freq d → ℂ, G = fun t => (χ t : ℂ) * (ew x t * (Y' t y : ℂ)) := ⟨_, rfl⟩
    have h1 : ∀ j, MemLp G 1 (U j) := fun j => by
      rw [hG]; exact hD.memLp_g (h := fun t => ew x t * (Y' t y : ℂ)) hct j
    have h2 : ∀ j, Integrable (fun θ : J → Freq d => G (θ j)) (Measure.pi U) :=
      fun j => memLp_one_iff_integrable.1 (memLp_comp_eval U j (h1 j))
    have h3 := (integrable_finsetSum Finset.univ fun j _ => h2 j).const_mul (vol : ℂ)
    refine h3.congr (Eventually.of_forall fun θ => ?_)
    simp only [quadCoeffII, mul_assoc, hG]
  refine ⟨(hi.sub (integrable_const _)).aestronglyMeasurable, ?_⟩
  rw [integral_sub hi (integrable_const _), quadleakII_unbiased hY hD]
  simp

lemma measurePreserving_eval_57d (D : Set (Freq d)) {ι : Type*} (hs : ι → ℝ) (i : ι) :
    MeasurePreserving (fun Θ : StratSpace_53i D hs => Θ i) (stratLaw_53i D hs)
      (Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1) :=
  measurePreserving_eval_infinitePi (fun i => Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1) i

/-- **`E(E_k | Y) = 0`, design (II)**: for every path of the field, and as a conditional expectation. -/
theorem quadErrII_centred_57d {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {L M : ℝ}
    (hD : DesignII volume χ (fun j : ↥(cellsF_53i D (hs i)) => cube (hs i) j.1) (fun j => cubeU_53i (hs i) j.1)
      (hs i ^ d) (Real.sqrt d * hs i) L M)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    (∀ y, ∫ Θ, quadErrII_53i (D := D) (hs := hs) i Y' χ x (y, Θ) ∂(stratLaw_53i D hs) = 0) ∧
    ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs))[quadErrII_53i (D := D) (hs := hs) i Y' χ x |
      MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[(gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)] 0 := by
  have h1 : ∀ y, ∫ Θ, quadErrII_53i (D := D) (hs := hs) i Y' χ x (y, Θ) ∂(stratLaw_53i D hs) = 0 := fun y => by
    obtain ⟨h2, h3⟩ := quadErrII_section_57d hD hYcont hm hmod x y
    exact (integral_mp_57d (measurePreserving_eval_57d D hs i) h2).trans h3
  refine ⟨h1, condExp_fst_zero_57d _ _ ?_ h1⟩
  exact ((memLp_two_iff_integrable_sq_norm (measurable_quadErrII_53i hYcont hm hD.cont.measurable i x).aestronglyMeasurable).2
    (integrable_quadErrII_sq_53i i hD.bdd hD.cont hD.supp hYcont hm hmod x)).integrable one_le_two

/-- **`lem:quadleak` (II), `e_k²`, on the concrete field**: for the product-space integral,
`E|E_k|² ≤ h^d C_e {min(1, h²|k|²) + h² + δ}`, with any admissible `δ ≥ sup E|Y(x)-Y(y)|²`, `C_e = quadIIConstE A L M √d σ_Y²`. -/
theorem integral_quadErrII_sq_le_57d {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {L M A : ℝ}
    (hD : DesignII volume χ (fun j : ↥(cellsF_53i D (hs i)) => cube (hs i) j.1) (fun j => cubeU_53i (hs i) j.1)
      (hs i ^ d) (Real.sqrt d * hs i) L M) (hL : 0 ≤ L) (hh : 0 ≤ hs i)
    (hA : (Fintype.card ↥(cellsF_53i D (hs i)) : ℝ) * hs i ^ d ≤ A)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x y : Freq d, dist x y ≤ Real.sqrt d * hs i →
      2 * (spectralCov (specMeasure_52s f) 0 - spectralCov (specMeasure_52s f) (x - y)) ≤ δ)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    ∫ ω, ‖quadErrII_53i (D := D) (hs := hs) i Y' χ x ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) ≤
      hs i ^ d * quadIIConstE A L M (Real.sqrt d) (spectralCov (specMeasure_52s f) 0) *
        (min 1 (hs i ^ 2 * ‖x‖ ^ 2) + hs i ^ 2 + δ) := by
  have hY := isContMod_53e hYcont hm hmod
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hR : 0 ≤ hs i ^ d * quadIIConstE A L M (Real.sqrt d) (spectralCov (specMeasure_52s f) 0) *
      (min 1 (hs i ^ 2 * ‖x‖ ^ 2) + hs i ^ 2 + δ) := by
    have := quadIIConstE_nonneg_53i (L := L) (M := M) (ρ := Real.sqrt d)
      (σ2 := spectralCov (specMeasure_52s f) 0) hA0
    have : 0 ≤ min 1 (hs i ^ 2 * ‖x‖ ^ 2) := le_min zero_le_one (by positivity)
    positivity
  by_cases hI : Integrable (fun ω => ‖quadErrII_53i (D := D) (hs := hs) i Y' χ x ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs))
  · have hG : Measurable (Function.uncurry fun (ω : Freq d → ℝ) (θ : ↥(cellsF_53i D (hs i)) → Freq d) =>
        ‖quadCoeffII (hs i ^ d) Y' χ x ω θ - pathX volume Y' χ x ω‖ ^ 2) :=
      (measurable_quadErr_uncurryII_53i hYcont hm hD.cont.measurable _ x).norm.pow_const 2
    have := integral_prod_eval_53i (f := f) D hs i hG hI
    rw [show (fun ω => ‖quadErrII_53i (D := D) (hs := hs) i Y' χ x ω‖ ^ 2) =
      fun ω : (Freq d → ℝ) × StratSpace_53i D hs =>
        ‖quadCoeffII (hs i ^ d) Y' χ x ω.1 (ω.2 i) - pathX volume Y' χ x ω.1‖ ^ 2 from rfl, this]
    exact quadleakII_ek2_order hY hD hL (Real.sqrt_nonneg _) hh hA (hδ0)
      hδ x
  · rw [integral_undef hI]; exact hR

/-- **`lem:quadleak` (II), cross term, on the concrete field**: with the Schur bound `‖Γ‖ ≤ G` (`hΓ`) and
`|freqPt L k| ≤ N` on `Ks`, `E|Σ_k c_k conj(X_k)E_k|² ≤ h^d C_η {h²N² + h² + δ} Σ_k |c_k|²v_k`. -/
theorem quadErrII_cross_57d {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {L M A : ℝ}
    (hD : DesignII volume χ (fun j : ↥(cellsF_53i D (hs i)) => cube (hs i) j.1) (fun j => cubeU_53i (hs i) j.1)
      (hs i ^ d) (Real.sqrt d * hs i) L M) (hLc : 0 ≤ L)
    (hA : (Fintype.card ↥(cellsF_53i D (hs i)) : ℝ) * hs i ^ d ≤ A)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x y : Freq d, dist x y ≤ Real.sqrt d * hs i →
      2 * (spectralCov (specMeasure_52s f) 0 - spectralCov (specMeasure_52s f) (x - y)) ≤ δ)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) {Lf : ℝ} (hLf : 0 < Lf)
    (Ks : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) {G : ℝ} (hG : 0 ≤ G)
    (hΓ : ∀ w : (Fin d → ℤ) → ℂ, ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathCoeff_52s volume χ Y' (freqPt Lf k) ω)‖ ^ 2
        ∂(gaussianField (specMeasure_52s f)) ≤
      G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt Lf k) ω‖ ^ 2
        ∂(gaussianField (specMeasure_52s f)))
    {N : ℝ} (hN : ∀ k ∈ Ks, ‖freqPt Lf k‖ ≤ N) :
    ∫ ω, ‖∑ k ∈ Ks, c k * conj (pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1) *
        quadErrII_53i (D := D) (hs := hs) i Y' χ (freqPt Lf k) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) ≤
      hs i ^ d * quadIIConstEta A L M (Real.sqrt d) (spectralCov (specMeasure_52s f) 0) G *
        (hs i ^ 2 * N ^ 2 + hs i ^ 2 + δ) *
        ∑ k ∈ Ks, ‖c k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hv := hD.vol_pos
  have hA0 : 0 ≤ A := le_trans (mul_nonneg (Nat.cast_nonneg _) hv.le) hA
  have hS : 0 ≤ ∑ k ∈ Ks, ‖c k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1‖ ^ 2
      ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  by_cases hI : Integrable (fun ω : (Freq d → ℝ) × StratSpace_53i D hs => ‖∑ k ∈ Ks, c k *
      conj (pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1) *
        quadErrII_53i (D := D) (hs := hs) i Y' χ (freqPt Lf k) ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs))
  swap
  · rw [integral_undef hI]
    have := quadIIConstEta_nonneg_53i (L := L) (M := M) (ρ := Real.sqrt d)
      (σ2 := spectralCov (specMeasure_52s f) 0) hA0 hG
    have : 0 ≤ hs i ^ 2 * N ^ 2 + hs i ^ 2 + δ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hv.le (by assumption)) this) hS
  set x : (Fin d → ℤ) → Freq d := freqPt Lf with hx
  have hinj : ∀ a ∈ Ks, ∀ b ∈ Ks, x a = x b → a = b := fun a _ b _ h => freqPt_injective_53e hLf h
  set g := Function.invFunOn x (Ks : Set (Fin d → ℤ))
  have hgx : ∀ k ∈ Ks, g (x k) = k := fun k hk =>
    Set.InjOn.leftInvOn_invFunOn (fun a ha b hb h => hinj a ha b hb h) hk
  set Ks' := Ks.image x
  set c' : Freq d → ℂ := fun y => c (g y)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : ℂ → Freq d → M),
      ∑ k ∈ Ks, F (c k) (x k) = ∑ y ∈ Ks', F (c' y) y := by
    intro M _ F
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun k hk => by simp only [c', hgx k hk]
  have hΓ' : ∀ w : Freq d → ℂ, ∫ ω, ‖∑ y ∈ Ks', w y * conj (pathX volume Y' χ y ω)‖ ^ 2
      ∂(gaussianField (specMeasure_52s f)) ≤
      G * ∑ y ∈ Ks', ‖w y‖ ^ 2 * coeffVar (specMeasure_52s f) volume Y' χ y := by
    intro w
    simp only [Ks', Finset.sum_image hinj]
    exact hΓ fun k => w (x k)
  have hN' : ∀ y ∈ Ks', ‖y‖ ≤ N := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact hN k hk
  set Gf : (Freq d → ℝ) → (↥(cellsF_53i D (hs i)) → Freq d) → ℝ := fun ω θ => ‖∑ k ∈ Ks, c k *
    conj (pathX volume Y' χ (x k) ω) * (quadCoeffII (hs i ^ d) Y' χ (x k) ω θ - pathX volume Y' χ (x k) ω)‖ ^ 2
  have hGm : Measurable (Function.uncurry Gf) := by
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    have hX : Measurable fun q : (Freq d → ℝ) × (↥(cellsF_53i D (hs i)) → Freq d) =>
        pathX volume Y' χ (x k) q.1 :=
      (stronglyMeasurable_pathCoeff_53e hYcont hm hD.cont.measurable (x k)).measurable.comp measurable_fst
    exact (measurable_const.mul (Complex.continuous_conj.measurable.comp hX)).mul
      ((measurable_uncurry_quadCoeffII_53i hYcont hm hD.cont.measurable _ (x k)).sub hX)
  have hI' : Integrable (fun ω : (Freq d → ℝ) × StratSpace_53i D hs => Gf ω.1 (ω.2 i))
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) := hI
  have hint := integral_prod_eval_53i (f := f) D hs i hGm hI'
  have e1 : ∀ ω θ, Gf ω θ = ‖∑ y ∈ Ks', c' y * conj (pathX volume Y' χ y ω) *
      (quadCoeffII (hs i ^ d) Y' χ y ω θ - pathX volume Y' χ y ω)‖ ^ 2 := fun ω θ => by
    simp only [Gf]
    rw [hsum (fun c y => c * conj (pathX volume Y' χ y ω) *
      (quadCoeffII (hs i ^ d) Y' χ y ω θ - pathX volume Y' χ y ω))]
  have e2 : ∑ k ∈ Ks, ‖c k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1‖ ^ 2
      ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) =
      ∑ y ∈ Ks', ‖c' y‖ ^ 2 * coeffVar (specMeasure_52s f) volume Y' χ y := by
    have hfst : ∀ k, ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) =
        coeffVar (specMeasure_52s f) volume Y' χ (x k) := fun k => by
      rw [integral_fun_fst (fun ω => ‖pathCoeff_52s volume χ Y' (freqPt Lf k) ω‖ ^ 2), probReal_univ, one_smul]
      rfl
    simp only [hfst]
    exact hsum (fun c y => ‖c‖ ^ 2 * coeffVar (specMeasure_52s f) volume Y' χ y)
  calc ∫ ω, ‖∑ k ∈ Ks, c k * conj (pathCoeff_52s volume χ Y' (freqPt Lf k) ω.1) *
        quadErrII_53i (D := D) (hs := hs) i Y' χ (freqPt Lf k) ω‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs))
      = ∫ ω, ∫ θ, Gf ω θ ∂(Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1)
          ∂(gaussianField (specMeasure_52s f)) := hint
    _ = ∫ ω, ∫ θ, ‖∑ y ∈ Ks', c' y * conj (pathX volume Y' χ y ω) *
        (quadCoeffII (hs i ^ d) Y' χ y ω θ - pathX volume Y' χ y ω)‖ ^ 2
          ∂(Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1)
          ∂(gaussianField (specMeasure_52s f)) := by simp only [e1]
    _ ≤ _ := quadleakII_cross_order hY hD hLc hA (hδ0)
          hδ Ks' c' hG hΓ' hN'
    _ = _ := by rw [e2]

/-- The paper's `δ_Y(h) = sup_{|x| ≤ √d h} E{Y(x) - Y(0)}²`. -/
noncomputable def deltaYsup_57d (f : Freq d → ℝ) [IsFiniteMeasure (specMeasure_52s f)] (Y' : Freq d → (Freq d → ℝ) → ℝ)
    (h : ℝ) : ℝ :=
  ⨆ x : closedBall (0 : Freq d) (Real.sqrt d * h),
    ∫ ω, (Y' x.1 ω - Y' 0 ω) ^ 2 ∂(gaussianField (specMeasure_52s f))

lemma deltaYsup_facts_57d (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ deltaYsup_57d f Y' h ∧ deltaYsup_57d f Y' h ≤ deltaII_53i f h ∧
    ∀ x y : Freq d, dist x y ≤ Real.sqrt d * h →
      2 * (spectralCov (specMeasure_52s f) 0 - spectralCov (specMeasure_52s f) (x - y)) ≤ deltaYsup_57d f Y' h := by
  have hY := isContMod_53e hYcont hm hmod
  have e : ∀ x, ∫ ω, (Y' x ω - Y' 0 ω) ^ 2 ∂(gaussianField (specMeasure_52s f)) =
      2 * (spectralCov (specMeasure_52s f) 0 - spectralCov (specMeasure_52s f) x) := fun x => by
    rw [hY.integral_sub_sq, sub_zero]
  have hle : ∀ x : closedBall (0 : Freq d) (Real.sqrt d * h),
      ∫ ω, (Y' x.1 ω - Y' 0 ω) ^ 2 ∂(gaussianField (specMeasure_52s f)) ≤ deltaII_53i f h := fun x => by
    rw [e]
    have := delta_le_spectral (specMeasure_52s f) x.1 0 (mem_closedBall.1 x.2)
    rwa [sub_zero] at this
  have hbdd : BddAbove (Set.range fun x : closedBall (0 : Freq d) (Real.sqrt d * h) =>
      ∫ ω, (Y' x.1 ω - Y' 0 ω) ^ 2 ∂(gaussianField (specMeasure_52s f))) :=
    ⟨deltaII_53i f h, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  haveI : Nonempty (closedBall (0 : Freq d) (Real.sqrt d * h)) := ⟨⟨0, mem_closedBall_self (by positivity)⟩⟩
  refine ⟨Real.iSup_nonneg fun x => integral_nonneg fun _ => sq_nonneg _, ciSup_le hle, fun x y hxy => ?_⟩
  have := le_ciSup hbdd ⟨x - y, by rwa [mem_closedBall_zero_iff, ← dist_eq_norm]⟩
  simp only at this
  rwa [e] at this

/-- `σ_Y² = Var Y(0) = K(0)`. -/
lemma variance_eq_57d (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (t : Freq d) :
    Var[Y' t; gaussianField (specMeasure_52s f)] = spectralCov (specMeasure_52s f) 0 := by
  have hY := isContMod_53e hYcont hm hmod
  have h0 : ∫ ω, Y' t ω ∂(gaussianField (specMeasure_52s f)) = 0 :=
    (integral_congr_ae (hmod t)).trans (integral_eval_gaussianField _ t)
  rw [variance_of_integral_eq_zero (hm t).aemeasurable h0]
  exact hY.integral_sq t

end II

end Concrete

end MLEJets.QuadleakR57d
