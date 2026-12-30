import MLEJets.GridTaper.Companion5bCLTReduce
/-!
# Companion Theorem 5(b), conclusion (3): measurability of the one-step estimator

Conclusion (3) of `Thm5b'` is a convergence in distribution, which includes the (a.e.) measurability of
`ω ↦ D^{e 1/2}_N(θ̂^c - θ)` for every `N`. The estimator evaluates the basis `b(·; β̃)` at the random pilot value
`β̃`, also outside `𝓑 = (lo, hi)`, where `AssD`/`RegC2` say nothing about `β' ↦ b_j(·; β')`.

`thetaNorm_measurable`: if `β' ↦ B^h_j(k; β')` is measurable for every `j, k` (e.g. if `(β', ω) ↦ b_j(ω; β')` is jointly
measurable and suitably dominated), then `(β̃, y) ↦ D^{e 1/2}_N(θ̂^c - θ)` is measurable, hence so is the estimator for
every measurable pilot (`thetaNorm_aemeasurable`). The derivative `∂_βB^h_j` needs nothing more (`measurable_deriv`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

theorem measurable_matrix_inv {p : ℕ} : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ => M⁻¹) := by
  have : (fun M : Matrix (Fin p) (Fin p) ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  have h1 : Continuous fun M : Matrix (Fin p) (Fin p) ℝ => M.det := by fun_prop
  have h2 : Continuous fun M : Matrix (Fin p) (Fin p) ℝ => M.adjugate := continuous_id.matrix_adjugate
  exact (measurable_inv.comp h1.measurable).smul h2.measurable

lemma measurable_mulVec' {α : Type*} [MeasurableSpace α] {p : ℕ} {A : α → Matrix (Fin p) (Fin p) ℝ}
    {v : α → Fin p → ℝ} (hA : Measurable A) (hv : Measurable v) : Measurable fun x => A x *ᵥ v x :=
  (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hA.prodMk hv)

lemma measurable_gramOn {α : Type*} [MeasurableSpace α] {ι : Type*} {p : ℕ} (K : Finset ι)
    {g : α → ι → Fin p → ℝ} (hg : ∀ k, Measurable fun x => g x k) :
    Measurable fun x => gramOn K (g x) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [gramOn, Matrix.sum_apply, vecMulVec_apply]
  exact Finset.measurable_sum _ fun k _ => (measurable_pi_iff.1 (hg k) i).mul (measurable_pi_iff.1 (hg k) j)

lemma measurable_coefVal_normSq {n : ℕ} (w : Fin n → ℂ) :
    Measurable fun x : Fin n → ℝ => Complex.normSq (coefVal w x) := by
  have : Continuous fun x : Fin n → ℝ => Complex.normSq (coefVal w x) := by
    unfold coefVal; fun_prop
  exact this.measurable

lemma measurable_lsPgram' {α : Type*} [MeasurableSpace α] {ι : Type*} {n p : ℕ} (K : Finset ι)
    (w : ι → Fin n → ℂ) {a : α → ι → Fin p → ℝ} {B0 : α → ι → ℝ} {x : α → Fin n → ℝ}
    (ha : ∀ k, Measurable fun z => a z k) (hB : ∀ k, Measurable fun z => B0 z k) (hx : Measurable x) :
    Measurable fun z => lsPgram K w (a z) (B0 z) (x z) := by
  unfold lsPgram
  refine measurable_mulVec' (measurable_matrix_inv.comp (measurable_gramOn K ha)) ?_
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((measurable_coefVal_normSq (w k)).comp hx).div (hB k)).smul (ha k)

lemma measurable_snoc {α : Type*} [MeasurableSpace α] {v : α → Fin (J + 1) → ℝ} {x : α → ℝ}
    (hv : Measurable v) (hx : Measurable x) : Measurable fun z => snoc (v z) (x z) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snoc_last] using hx
  · simpa [snoc_castSucc] using measurable_pi_iff.1 hv j

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ)

lemma muTilde_eq (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    muTilde D bβ N βt y = lsPgram (D.K N) (D.w N) (fun m j => Bh D bβ N βt j m / Bh D bβ N βt 0 m)
      (fun m => Bh D bβ N βt 0 m) y := rfl

/-- **Measurability of the one-step estimator** in `(β̃, y)`, given that `β' ↦ B^h_j(k; β')` is measurable. -/
theorem thetaNorm_measurable (hB : ∀ j m, Measurable fun β' => Bh D bβ N β' j m) :
    Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => thetaNorm D bβ μ β N z.1 z.2 := by
  have hB1 : ∀ j m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => Bh D bβ N z.1 j m :=
    fun j m => (hB j m).comp measurable_fst
  have hdB : ∀ j m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => dBh D bβ N z.1 j m :=
    fun j m => (measurable_deriv (fun β'' => Bh D bβ N β'' j m)).comp measurable_fst
  have ha : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) =>
      (fun m j => Bh D bβ N z.1 j m / Bh D bβ N z.1 0 m) m :=
    fun m => measurable_pi_iff.2 fun j => (hB1 j m).div (hB1 0 m)
  have hmu : Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => muTilde D bβ N z.1 z.2 := by
    simp only [muTilde_eq]
    exact measurable_lsPgram' _ _ ha (fun m => hB1 0 m) measurable_snd
  have hg : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => gradm D bβ N (muTilde D bβ N z.1 z.2) z.1 m := by
    intro m
    refine measurable_snoc (measurable_pi_iff.2 fun j => (hB1 j m).div (hB1 0 m)) ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (((measurable_pi_apply j).comp hmu).mul (hdB j m)).div (hB1 0 m)
  have hZ : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => Zk D bβ N z.1 z.2 m :=
    fun m => ((measurable_coefVal_normSq (D.w N m)).comp measurable_snd).div (hB1 0 m)
  have hm : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) =>
      mk D bβ N z.1 (muTilde D bβ N z.1 z.2) z.1 m := by
    intro m
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (((measurable_pi_apply j).comp hmu).mul (hB1 j m)).div (hB1 0 m)
  have hgn : Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => gnStep D bβ N z.1 z.2 := by
    unfold gnStep
    refine (measurable_snoc hmu measurable_fst).add ?_
    refine measurable_mulVec' (measurable_matrix_inv.comp (measurable_gramOn _ hg)) ?_
    exact Finset.measurable_sum _ fun m _ => ((hZ m).sub (hm m)).smul (hg m)
  have hth : Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => thetaHatC D bβ N β z.1 z.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    unfold thetaHatC
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self]
      have h0 := (measurable_pi_apply 0).comp hgn
      have hl := (measurable_pi_apply (Fin.last _)).comp hgn
      exact h0.sub (((h0.const_mul 2).mul (hl.sub_const β)).mul_const _)
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp hgn
  unfold thetaNorm
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))).continuous.measurable.comp ?_
  exact ((PiLp.continuous_toLp 2 _).measurable.comp hth).sub_const _

/-- For a measurable pilot, the normalized estimator is a.e. measurable (the measurability part of conclusion (3)). -/
theorem thetaNorm_aemeasurable (hB : ∀ j m, Measurable fun β' => Bh D bβ N β' j m)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ξ : Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : AEMeasurable ξ P) (βt : (Fin (D.n N) → ℝ) → ℝ) (hβ : Measurable βt) :
    AEMeasurable (fun ω => thetaNorm D bβ μ β N (βt (ξ ω).ofLp) (ξ ω).ofLp) P := by
  have hof : Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => x.ofLp := (PiLp.continuous_ofLp 2 _).measurable
  have hF := (thetaNorm_measurable D bβ μ β N hB).comp ((hβ.comp hof).prodMk hof)
  exact hF.comp_aemeasurable hξ

end Microergodic.C5b
