import AsymptoticStats.SymmetricIID

/-!
# Independent atomless points are almost surely distinct

* `measure_eq_eq_zero_of_indep`: for independent `X ⟂ Y` with `P(Y = x) = 0` for every `x`, `P(X = Y) = 0`;
* `ae_injective_of_iIndep`: i.i.d. points with an atomless law are almost surely pairwise distinct;
* `tendsto_measure_of_sameLaw_pts`: a functional `g_n(U_0,…,U_{n-1})` converging a.s. converges in probability
  on every other family `W_n` of `n` points with the same law (from `tendsto_measure_of_sameLaw`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace AsymptoticStats

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measure_eq_eq_zero_of_indep [MeasurableEq E] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) (hat : ∀ x, P (Y ⁻¹' {x}) = 0) :
    P {ω | X ω = Y ω} = 0 := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  have hd : MeasurableSet (Set.diagonal E) := measurableSet_diagonal
  have e : {ω | X ω = Y ω} = (fun ω => (X ω, Y ω)) ⁻¹' Set.diagonal E := rfl
  rw [e, ← Measure.map_apply (hX.prodMk hY) hd, hmap, Measure.prod_apply hd]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  have : Prod.mk x ⁻¹' Set.diagonal E = {x} := by ext y; simp [eq_comm]
  simp only [this, Measure.map_apply hY (measurableSet_singleton x), hat x, Pi.zero_apply]

/-- I.i.d. points with an atomless law are almost surely pairwise distinct. -/
theorem ae_injective_of_iIndep [MeasurableEq E] (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E)
    (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hat : ∀ x, P (U 0 ⁻¹' {x}) = 0) : ∀ᵐ ω ∂P, Function.Injective fun i => U i ω := by
  have h : ∀ i j, i ≠ j → ∀ᵐ ω ∂P, U i ω ≠ U j ω := by
    intro i j hij
    have hj : ∀ x, P (U j ⁻¹' {x}) = 0 := fun x => by
      rw [← Measure.map_apply (hUm j) (measurableSet_singleton x), (hid j).map_eq,
        Measure.map_apply (hUm 0) (measurableSet_singleton x)]
      exact hat x
    have := measure_eq_eq_zero_of_indep P (hUm i) (hUm j) (hind.indepFun hij) hj
    rw [ae_iff]; simpa using this
  have h2 : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → U i ω ≠ U j ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun ω h => absurd hij h
    · exact (h i j hij).mono fun ω hω _ => hω
  filter_upwards [h2] with ω hω i j hU
  by_contra hne; exact hω i j hne hU

/-- If `g_n(U_0,…,U_{n-1}) → L` a.s., then for every `W_n` with the law of `(U_0,…,U_{n-1})` (jointly distributed
in any way across `n`), `g_n(W_n) → L` in probability. -/
theorem tendsto_measure_of_sameLaw_pts {E : Type*} [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → E) (hUm : ∀ i, Measurable (U i)) (g : ∀ n : ℕ, (Fin n → E) → ℝ)
    (hg : ∀ n, Measurable (g n)) {L : ℝ}
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n => g n (fun i => U i ω)) atTop (𝓝 L))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (W : ∀ n : ℕ, Ω' → Fin n → E)
    (hWm : ∀ n, Measurable (W n)) (hlaw : ∀ n, P'.map (W n) = P.map fun ω (i : Fin n) => U i ω)
    (η : ℝ) (hη : 0 < η) : Tendsto (fun n => P' {ω' | η ≤ |g n (W n ω') - L|}) atTop (𝓝 0) := by
  have hV : ∀ n, Measurable fun ω (i : Fin n) => U i ω := fun n => measurable_pi_iff.2 fun i => hUm i
  refine tendsto_measure_of_sameLaw P (X := fun n ω => g n (fun i => U i ω)) (fun n => (hg n).comp (hV n)) hT P'
    (fun n ω' => g n (W n ω')) (fun n η => ?_) η hη
  have hA : MeasurableSet {y | η ≤ |g n y - L|} :=
    measurableSet_le measurable_const ((hg n).sub measurable_const).abs
  calc P' {ω | η ≤ |g n (W n ω) - L|} = P'.map (W n) {y | η ≤ |g n y - L|} := (Measure.map_apply (hWm n) hA).symm
    _ = P.map (fun ω (i : Fin n) => U i ω) {y | η ≤ |g n y - L|} := by rw [hlaw n]
    _ = P {ω | η ≤ |g n (fun i => U i ω) - L|} := Measure.map_apply (hV n) hA

end AsymptoticStats
