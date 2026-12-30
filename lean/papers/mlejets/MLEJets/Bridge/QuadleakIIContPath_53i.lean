import Mathlib
import MLEJets.Bridge.StratSpace_53i
import MLEJets.Bridge.QuadleakIIntegrable_53e
import GaussianLean.Quadrature.QuadleakOrders

/-!
# `lem:quadleak` (II) on the concrete field and the stratified design

Design (II) of the paper on the design space `StratSpace_53i D h` (all cell sizes at once, `stratLaw_53i`): at the
index `i`, `X^T_k = h^d Σ_{Q_j ⊆ D} χ(t_j)e^{-ik·t_j}Y(t_j)` (`quadCoeffII`) and `E_k = X^T_k - X_k`
(`quadErrII_53i`) on `field × design`.

* `measurable_quadErrII_53i`; `integral_prod_eval_53i`, `integrable_eval_53i` (the `i`-th design has law
  `∏_j U(Q_j)`);
* **`integral_quadErrII_sq_le_53i`**: `e_k² ≤ h^d C_e {min(1, h²|k|²) + h² + δ_Y(√d h)}` (`quadleakII_ek2_order`);
* **`quadErrII_cross_53i`**: the cross term with `η = h^d C_η {h²N² + h² + δ_Y(√d h)}` (`quadleakII_cross_order`);
* **`integrable_quadErrII_sq_53i`**, **`integrable_pathCoeff_mul_quadErrII_sq_53i`**: `E|E_k|²`, `E|X_kE_k|² < ∞`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate NNReal InnerProductSpace

namespace MLEJets.StratInfoR53i

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.QuadCoupR53e
open AsymptoticStats.RandomDesign

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]

/-- `E_k = X^T_k - X_k` for design (II) at the index `i` on `field × design`. -/
noncomputable def quadErrII_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι)
    (Y' : Freq d → (Freq d → ℝ) → ℝ) (χ : Freq d → ℝ) (x : Freq d)
    (ω : (Freq d → ℝ) × StratSpace_53i D hs) : ℂ :=
  quadCoeffII (hs i ^ d) Y' χ x ω.1 (ω.2 i) - pathCoeff_52s volume χ Y' x ω.1

/-- The modulus `δ_Y(√d h) = ∫ min(4, d h²|ω|²) dF`. -/
noncomputable def deltaII_53i (f : Freq d → ℝ) (h : ℝ) : ℝ :=
  ∫ ω, min 4 (‖ω‖ ^ 2 * (Real.sqrt d * h) ^ 2) ∂(specMeasure_52s f)

omit [IsFiniteMeasure (specMeasure_52s f)] in
lemma deltaII_nonneg_53i (h : ℝ) : 0 ≤ deltaII_53i f h :=
  integral_nonneg fun ω => le_min (by norm_num) (by positivity)

lemma measurable_uncurry_quadCoeffII_53i {Y' : Freq d → (Freq d → ℝ) → ℝ}
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t)) (hχm : Measurable χ)
    {J : Type*} [Fintype J] (vol : ℝ) (x : Freq d) :
    Measurable (fun q : (Freq d → ℝ) × (J → Freq d) => quadCoeffII vol Y' χ x q.1 q.2) := by
  have hYm : Measurable (Function.uncurry Y') :=
    (stronglyMeasurable_uncurry_of_continuous hYcont hm).measurable
  unfold quadCoeffII
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  have htj : Measurable fun q : (Freq d → ℝ) × (J → Freq d) => q.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  refine ((Complex.measurable_ofReal.comp (hχm.comp htj)).mul
    ((continuous_ew x).measurable.comp htj)).mul (Complex.measurable_ofReal.comp ?_)
  exact hYm.comp (htj.prodMk measurable_fst)

lemma measurable_quadErr_uncurryII_53i {Y' : Freq d → (Freq d → ℝ) → ℝ}
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t)) (hχm : Measurable χ)
    {J : Type*} [Fintype J] (vol : ℝ) (x : Freq d) :
    Measurable (fun q : (Freq d → ℝ) × (J → Freq d) =>
      quadCoeffII vol Y' χ x q.1 q.2 - pathX volume Y' χ x q.1) :=
  (measurable_uncurry_quadCoeffII_53i hYcont hm hχm vol x).sub
    ((stronglyMeasurable_pathCoeff_53e hYcont hm hχm x).measurable.comp measurable_fst)

lemma measurable_evalPair_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) :
    Measurable fun ω : (Freq d → ℝ) × StratSpace_53i D hs => (ω.1, ω.2 i) :=
  measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

lemma measurable_quadErrII_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} {Y' : Freq d → (Freq d → ℝ) → ℝ}
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t)) (hχm : Measurable χ) (i : ι)
    (x : Freq d) : StronglyMeasurable (quadErrII_53i (D := D) (hs := hs) i Y' χ x) :=
  ((measurable_quadErr_uncurryII_53i hYcont hm hχm (J := ↥(cellsF_53i D (hs i))) (hs i ^ d) x).comp
    (measurable_evalPair_53i i)).stronglyMeasurable

lemma measurePreserving_evalPair_53i (D : Set (Freq d)) {ι : Type*} (hs : ι → ℝ) (i : ι) :
    MeasurePreserving (fun ω : (Freq d → ℝ) × StratSpace_53i D hs => (ω.1, ω.2 i))
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs))
      ((gaussianField (specMeasure_52s f)).prod
        (Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1)) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval_infinitePi
    (fun i => Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1) i)

/-- Transport of integrability along the `i`-th design. -/
lemma integrable_eval_53i (D : Set (Freq d)) {ι : Type*} (hs : ι → ℝ) (i : ι)
    {g : (Freq d → ℝ) × (↥(cellsF_53i D (hs i)) → Freq d) → ℝ}
    (hg : Integrable g ((gaussianField (specMeasure_52s f)).prod
      (Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1))) :
    Integrable (fun ω : (Freq d → ℝ) × StratSpace_53i D hs => g (ω.1, ω.2 i))
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) :=
  ((measurePreserving_evalPair_53i (f := f) D hs i).integrable_comp hg.aestronglyMeasurable).2 hg

/-- Integrals over `field × design` of functions of the `i`-th design are iterated integrals. -/
lemma integral_prod_eval_53i (D : Set (Freq d)) {ι : Type*} (hs : ι → ℝ) (i : ι)
    {G : (Freq d → ℝ) → (↥(cellsF_53i D (hs i)) → Freq d) → ℝ} (hG : Measurable (Function.uncurry G))
    (hI : Integrable (fun ω : (Freq d → ℝ) × StratSpace_53i D hs => G ω.1 (ω.2 i))
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs))) :
    ∫ ω, G ω.1 (ω.2 i) ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) =
      ∫ ω, ∫ θ, G ω θ ∂(Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1)
        ∂(gaussianField (specMeasure_52s f)) := by
  have hmp := measurePreserving_evalPair_53i (f := f) D hs i
  have e : ∫ ω, G ω.1 (ω.2 i) ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) =
      ∫ q, Function.uncurry G q ∂((gaussianField (specMeasure_52s f)).prod
        (Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
    rfl
  rw [e, integral_prod _ ?_]
  · rfl
  · rw [← hmp.map_eq, integrable_map_measure hG.aestronglyMeasurable hmp.measurable.aemeasurable]
    exact hI

lemma quadIIConstE_nonneg_53i {A L M ρ σ2 : ℝ} (hA : 0 ≤ A) : 0 ≤ quadIIConstE A L M ρ σ2 := by
  unfold quadIIConstE
  exact mul_nonneg hA (le_max_of_le_right (le_max_of_le_right (by positivity)))

lemma quadIIConstEta_nonneg_53i {A L M ρ σ2 G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) :
    0 ≤ quadIIConstEta A L M ρ σ2 G := by
  unfold quadIIConstEta
  exact mul_nonneg hA (mul_nonneg (by positivity) (le_max_of_le_right (le_max_of_le_right (by positivity))))

variable {Y' : Freq d → (Freq d → ℝ) → ℝ}

/-- **`lem:quadleak` (II), `e_k²`, on the concrete field**: for the product-space integral,
`E|E_k|² ≤ h^d C_e {min(1, h²|k|²) + h² + δ_Y(√d h)}`, `C_e = quadIIConstE A L M √d σ_Y²`. -/
theorem integral_quadErrII_sq_le_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {L M A : ℝ}
    (hD : DesignII volume χ (fun j : ↥(cellsF_53i D (hs i)) => cube (hs i) j.1) (fun j => cubeU_53i (hs i) j.1)
      (hs i ^ d) (Real.sqrt d * hs i) L M) (hL : 0 ≤ L) (hh : 0 ≤ hs i)
    (hA : (Fintype.card ↥(cellsF_53i D (hs i)) : ℝ) * hs i ^ d ≤ A)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    ∫ ω, ‖quadErrII_53i (D := D) (hs := hs) i Y' χ x ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) ≤
      hs i ^ d * quadIIConstE A L M (Real.sqrt d) (spectralCov (specMeasure_52s f) 0) *
        (min 1 (hs i ^ 2 * ‖x‖ ^ 2) + hs i ^ 2 + deltaII_53i f (hs i)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hR : 0 ≤ hs i ^ d * quadIIConstE A L M (Real.sqrt d) (spectralCov (specMeasure_52s f) 0) *
      (min 1 (hs i ^ 2 * ‖x‖ ^ 2) + hs i ^ 2 + deltaII_53i f (hs i)) := by
    have := quadIIConstE_nonneg_53i (L := L) (M := M) (ρ := Real.sqrt d)
      (σ2 := spectralCov (specMeasure_52s f) 0) hA0
    have := deltaII_nonneg_53i (f := f) (hs i)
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
    exact quadleakII_ek2_order hY hD hL (Real.sqrt_nonneg _) hh hA (deltaII_nonneg_53i (hs i))
      (fun x y hxy => delta_le_spectral (specMeasure_52s f) x y hxy) x
  · rw [integral_undef hI]; exact hR

/-- **`lem:quadleak` (II), cross term, on the concrete field**: with the Schur bound `‖Γ‖ ≤ G` (`hΓ`) and
`|freqPt L k| ≤ N` on `Ks`, `E|Σ_k c_k conj(X_k)E_k|² ≤ h^d C_η {h²N² + h² + δ_Y(√d h)} Σ_k |c_k|²v_k`. -/
theorem quadErrII_cross_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {L M A : ℝ}
    (hD : DesignII volume χ (fun j : ↥(cellsF_53i D (hs i)) => cube (hs i) j.1) (fun j => cubeU_53i (hs i) j.1)
      (hs i ^ d) (Real.sqrt d * hs i) L M) (hLc : 0 ≤ L)
    (hA : (Fintype.card ↥(cellsF_53i D (hs i)) : ℝ) * hs i ^ d ≤ A)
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
        (hs i ^ 2 * N ^ 2 + hs i ^ 2 + deltaII_53i f (hs i)) *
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
    have := deltaII_nonneg_53i (f := f) (hs i)
    have : 0 ≤ hs i ^ 2 * N ^ 2 + hs i ^ 2 + deltaII_53i f (hs i) := by positivity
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
    _ ≤ _ := quadleakII_cross_order hY hD hLc hA (deltaII_nonneg_53i (hs i))
          (fun x y hxy => delta_le_spectral (specMeasure_52s f) x y hxy) Ks' c' hG hΓ' hN'
    _ = _ := by rw [e2]

/-! ### Integrability -/

omit [IsFiniteMeasure (specMeasure_52s f)] in
/-- A nonnegative measurable function on a product with a finite second factor is integrable when its sections are
integrable with uniformly bounded integrals. -/
lemma integrable_prod_of_section_53i {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {ν : Measure β} [IsFiniteMeasure ν] {F : α × β → ℝ} (hFm : Measurable F)
    (hF0 : ∀ q, 0 ≤ F q) (hsec : ∀ θ, Integrable (fun ω => F (ω, θ)) μ) {C : ℝ}
    (hC : ∀ θ, ∫ ω, F (ω, θ) ∂μ ≤ C) : Integrable F (μ.prod ν) := by
  refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨Eventually.of_forall hsec, ?_⟩
  refine (integrable_const C).mono' hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (Eventually.of_forall fun θ => ?_)
  have e : ∀ ω, ‖F (ω, θ)‖ = F (ω, θ) := fun ω => Real.norm_of_nonneg (hF0 _)
  simp only [e]
  rw [Real.norm_of_nonneg (integral_nonneg fun ω => hF0 _)]
  exact hC θ

omit [IsFiniteMeasure (specMeasure_52s f)] in
/-- `|X^T_k|² ≤ vol²·#cells·M²·Σ_j Y(t_j)²`. -/
lemma norm_quadCoeffII_sq_le_53i {J : Type*} [Fintype J] {M : ℝ} (hM : ∀ x, |χ x| ≤ M) (vol : ℝ)
    (x : Freq d) (ω : Freq d → ℝ) (θ : J → Freq d) :
    ‖quadCoeffII vol Y' χ x ω θ‖ ^ 2 ≤ vol ^ 2 * Fintype.card J * M ^ 2 * ∑ j, Y' (θ j) ω ^ 2 := by
  unfold quadCoeffII
  have hz : ∀ j, ‖(χ (θ j) : ℂ) * ew x (θ j) * (Y' (θ j) ω : ℂ)‖ ≤ M * |Y' (θ j) ω| := fun j => by
    rw [norm_mul, norm_mul, norm_ew, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have h1 : ‖∑ j, (χ (θ j) : ℂ) * ew x (θ j) * (Y' (θ j) ω : ℂ)‖ ≤ ∑ j, M * |Y' (θ j) ω| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hz j)
  have h2 : (∑ j, M * |Y' (θ j) ω|) ^ 2 ≤ Fintype.card J * ∑ j, (M * |Y' (θ j) ω|) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => M * |Y' (θ j) ω|)
    simpa using this
  have h3 : ∑ j, (M * |Y' (θ j) ω|) ^ 2 = M ^ 2 * ∑ j, Y' (θ j) ω ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, sq_abs]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h0 : 0 ≤ ‖∑ j, (χ (θ j) : ℂ) * ew x (θ j) * (Y' (θ j) ω : ℂ)‖ := norm_nonneg _
  calc vol ^ 2 * ‖∑ j, (χ (θ j) : ℂ) * ew x (θ j) * (Y' (θ j) ω : ℂ)‖ ^ 2
      ≤ vol ^ 2 * (∑ j, M * |Y' (θ j) ω|) ^ 2 := by gcongr
    _ ≤ vol ^ 2 * (Fintype.card J * ∑ j, (M * |Y' (θ j) ω|) ^ 2) := by gcongr
    _ = _ := by rw [h3]; ring

/-- **`E|E_k|² < ∞`** on `field × design` (design (II)). -/
theorem integrable_quadErrII_sq_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {M : ℝ}
    (hM : ∀ x, |χ x| ≤ M) (hχc : Continuous χ) (hχs : HasCompactSupport χ)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    Integrable (fun ω => ‖quadErrII_53i (D := D) (hs := hs) i Y' χ x ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχs
  set J := ↥(cellsF_53i D (hs i))
  set U := Measure.pi fun j : J => cubeU_53i (hs i) j.1
  set X : (Freq d → ℝ) → ℂ := pathX volume Y' χ x with hX
  have hXm : Measurable X := (stronglyMeasurable_pathCoeff_53e hYcont hm hχc.measurable x).measurable
  have hGC : GaussC (specMeasure_52s f) X := hY.gaussC_pathX hχi x
  set g : (Freq d → ℝ) × (J → Freq d) → ℝ := fun q =>
    ‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2 - X q.1‖ ^ 2
  have hgm : Measurable g := (measurable_quadErr_uncurryII_53i hYcont hm hχc.measurable _ x).norm.pow_const 2
  refine integrable_eval_53i (f := f) D hs i (g := g) ?_
  set K : ℝ := (hs i ^ d) ^ 2 * Fintype.card J * M ^ 2
  have hK : 0 ≤ K := by positivity
  set F : (Freq d → ℝ) × (J → Freq d) → ℝ := fun q =>
    2 * (K * ∑ j, Y' (q.2 j) q.1 ^ 2) + 2 * ‖X q.1‖ ^ 2
  have hYm := hY.measurable_uncurry
  have hFj : ∀ j : J, Measurable fun q : (Freq d → ℝ) × (J → Freq d) => Y' (q.2 j) q.1 ^ 2 := fun j =>
    (hYm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).pow_const 2
  have hFm : Measurable F :=
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ => hFj j))).add
      (measurable_const.mul ((hXm.comp measurable_fst).norm.pow_const 2))
  have hFi : Integrable F ((gaussianField (specMeasure_52s f)).prod U) := by
    have hσ := fun t => hY.integral_sq t
    refine integrable_prod_of_section_53i hFm (fun q => by positivity) (fun θ => ?_)
      (C := 2 * (K * ∑ _j : J, spectralCov (specMeasure_52s f) 0) +
        2 * ∫ ω, ‖X ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f))) (fun θ => le_of_eq ?_)
    · exact ((integrable_finsetSum _ fun j _ => (hY.inGauss (θ j)).integrable_sq hS_gauss).const_mul K
        |>.const_mul 2).add (hGC.integrable_normSq.const_mul 2)
    · simp only [F]
      rw [integral_add, integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum]
      · simp only [hσ]
      · exact fun j _ => (hY.inGauss (θ j)).integrable_sq hS_gauss
      · exact ((integrable_finsetSum _ fun j _ => (hY.inGauss (θ j)).integrable_sq hS_gauss).const_mul K
          |>.const_mul 2)
      · exact hGC.integrable_normSq.const_mul 2
  refine hFi.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := norm_quadCoeffII_sq_le_53i (Y' := Y') hM (hs i ^ d) x q.1 q.2
  have h2 : ‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2 - X q.1‖ ^ 2 ≤
      2 * ‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2‖ ^ 2 + 2 * ‖X q.1‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (quadCoeffII (hs i ^ d) Y' χ x q.1 q.2) (X q.1)) 2
    nlinarith [sq_nonneg (‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2‖ - ‖X q.1‖)]
  simp only [g, F]
  linarith

/-- **`E|X_kE_k|² < ∞`** on `field × design` (design (II)). -/
theorem integrable_pathCoeff_mul_quadErrII_sq_53i {D : Set (Freq d)} {ι : Type*} {hs : ι → ℝ} (i : ι) {M : ℝ}
    (hM : ∀ x, |χ x| ≤ M) (hχc : Continuous χ) (hχs : HasCompactSupport χ)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    Integrable (fun ω => ‖pathCoeff_52s volume χ Y' x ω.1 * quadErrII_53i (D := D) (hs := hs) i Y' χ x ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχs
  set J := ↥(cellsF_53i D (hs i))
  set U := Measure.pi fun j : J => cubeU_53i (hs i) j.1
  set X : (Freq d → ℝ) → ℂ := pathX volume Y' χ x with hX
  have hXm : Measurable X := (stronglyMeasurable_pathCoeff_53e hYcont hm hχc.measurable x).measurable
  have hGC : GaussC (specMeasure_52s f) X := hY.gaussC_pathX hχi x
  set g : (Freq d → ℝ) × (J → Freq d) → ℝ := fun q =>
    ‖X q.1 * (quadCoeffII (hs i ^ d) Y' χ x q.1 q.2 - X q.1)‖ ^ 2
  have hgm : Measurable g :=
    ((hXm.comp measurable_fst).mul (measurable_quadErr_uncurryII_53i hYcont hm hχc.measurable _ x)).norm.pow_const 2
  refine integrable_eval_53i (f := f) D hs i (g := g) ?_
  set K : ℝ := (hs i ^ d) ^ 2 * Fintype.card J * M ^ 2
  have hK : 0 ≤ K := by positivity
  set F : (Freq d → ℝ) × (J → Freq d) → ℝ := fun q =>
    2 * (K * ∑ j, Y' (q.2 j) q.1 ^ 2 * ‖X q.1‖ ^ 2) + 2 * (‖X q.1‖ ^ 2 * ‖X q.1‖ ^ 2)
  have hYm := hY.measurable_uncurry
  have hX2 : Measurable fun q : (Freq d → ℝ) × (J → Freq d) => ‖X q.1‖ ^ 2 :=
    (hXm.comp measurable_fst).norm.pow_const 2
  have hFj : ∀ j : J, Measurable fun q : (Freq d → ℝ) × (J → Freq d) => Y' (q.2 j) q.1 ^ 2 * ‖X q.1‖ ^ 2 :=
    fun j => ((hYm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).pow_const 2).mul hX2
  have hFm : Measurable F :=
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ => hFj j))).add
      (measurable_const.mul (hX2.mul hX2))
  set V := ∫ ω, ‖X ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f))
  set W := ∫ ω, ‖X ω‖ ^ 2 * ‖X ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f))
  set σ2 := spectralCov (specMeasure_52s f) 0
  have hsec : ∀ t, Integrable (fun ω => Y' t ω ^ 2 * ‖X ω‖ ^ 2) (gaussianField (specMeasure_52s f)) := fun t =>
    integrable_sq_mul_normSq hS_gauss (hY.inGauss t) hGC.1 hGC.2
  have hbd : ∀ t, ∫ ω, Y' t ω ^ 2 * ‖X ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) ≤ 3 * (σ2 * V) := fun t => by
    have := integral_sq_mul_normSq_le hS_gauss (hY.inGauss t) hGC.1 hGC.2
    rwa [hY.integral_sq t] at this
  have hXX := integrable_normSq_mul_normSq_53e hGC hGC
  have hFi : Integrable F ((gaussianField (specMeasure_52s f)).prod U) := by
    refine integrable_prod_of_section_53i hFm (fun q => by positivity) (fun θ => ?_)
      (C := 2 * (K * ∑ _j : J, 3 * (σ2 * V)) + 2 * W) (fun θ => ?_)
    · exact ((integrable_finsetSum _ fun j _ => hsec (θ j)).const_mul K |>.const_mul 2).add (hXX.const_mul 2)
    · simp only [F]
      rw [integral_add, integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum]
      · have : ∑ j, ∫ ω, Y' (θ j) ω ^ 2 * ‖X ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) ≤
            ∑ _j : J, 3 * (σ2 * V) := Finset.sum_le_sum fun j _ => hbd (θ j)
        have := mul_le_mul_of_nonneg_left this hK
        linarith
      · exact fun j _ => hsec (θ j)
      · exact ((integrable_finsetSum _ fun j _ => hsec (θ j)).const_mul K |>.const_mul 2)
      · exact hXX.const_mul 2
  refine hFi.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := norm_quadCoeffII_sq_le_53i (Y' := Y') hM (hs i ^ d) x q.1 q.2
  have h2 : ‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2 - X q.1‖ ^ 2 ≤
      2 * ‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2‖ ^ 2 + 2 * ‖X q.1‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (quadCoeffII (hs i ^ d) Y' χ x q.1 q.2) (X q.1)) 2
    nlinarith [sq_nonneg (‖quadCoeffII (hs i ^ d) Y' χ x q.1 q.2‖ - ‖X q.1‖)]
  have hX0 : 0 ≤ ‖X q.1‖ ^ 2 := by positivity
  have e : ∑ j, Y' (q.2 j) q.1 ^ 2 * ‖X q.1‖ ^ 2 = (∑ j, Y' (q.2 j) q.1 ^ 2) * ‖X q.1‖ ^ 2 := by
    rw [Finset.sum_mul]
  simp only [g, F, norm_mul, mul_pow, e]
  have h3 := mul_le_mul_of_nonneg_left h2 hX0
  have h4 := mul_le_mul_of_nonneg_left h1 hX0
  nlinarith

end MLEJets.StratInfoR53i
