import AsymptoticStats.SymmetricIID
import AsymptoticStats.EfronStein
import AsymptoticStats.HewittSavage

/-!
# Efron–Stein and Hewitt–Savage for i.i.d. points: proofs of the named inputs

* `efronSteinSymm_holds`: the named input `EfronSteinSymm` holds for every i.i.d. sequence (from the product form
  `efronStein_pi` and exchangeability of `μ^{⊗n}`: `integral_comp_perm`);
* `hewittSavage_holds`: the named input `HewittSavage` holds for every i.i.d. sequence (`hewittSavage`).
-/

open MeasureTheory ProbabilityTheory

namespace AsymptoticStats

variable {E : Type*} [MeasurableSpace E]

/-- Permuting coordinates preserves `μ^{⊗n}`. -/
lemma measurePreserving_comp_perm {ι : Type*} [Fintype ι] (μ : Measure E) [SigmaFinite μ] (σ : Equiv.Perm ι) :
    MeasurePreserving (fun x : ι → E => x ∘ σ) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : ι => μ) σ.symm
  convert h using 1
  ext x i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-- Integrals against `μ^{⊗n}` are invariant under permutation of the coordinates. -/
lemma integral_comp_perm {ι : Type*} [Fintype ι] (μ : Measure E) [SigmaFinite μ] (σ : Equiv.Perm ι)
    (ψ : (ι → E) → ℝ) : ∫ x, ψ (x ∘ σ) ∂(Measure.pi fun _ => μ) = ∫ x, ψ x ∂(Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : ι => μ) σ.symm).integral_comp' ψ
  refine Eq.trans ?_ h
  congr 1; ext x; congr 1; ext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-- Extension of `x : Fin m → E` to a sequence (value `x₀` from `m` on). -/
def extSeq {m : ℕ} (x₀ : E) (x : Fin m → E) : ℕ → E := fun i => if h : i < m then x ⟨i, h⟩ else x₀

lemma measurable_extSeq {m : ℕ} (x₀ : E) : Measurable (extSeq (m := m) x₀) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold extSeq
  by_cases h : i < m
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

omit [MeasurableSpace E] in
lemma ptSet_eq_range (u : ℕ → E) (m : ℕ) : ptSet u m = Set.range fun i : Fin m => u i := by
  ext y; simp only [ptSet, Set.mem_image, Set.mem_Iio, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩

lemma ptSet_extSeq {m : ℕ} (x₀ : E) (x : Fin m → E) : ptSet (extSeq x₀ x) m = Set.range x := by
  rw [ptSet_eq_range]; congr 1; ext i; simp [extSeq]

/-- **Efron–Stein for symmetric functions of i.i.d. points**: the named input `EfronSteinSymm` holds. -/
theorem efronSteinSymm_holds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → E) : EfronSteinSymm P U := by
  intro hUm hind hid F hFm hF2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω₀⟩ := this
  set x₀ := U 0 ω₀
  set μ := P.map (U 0)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hUm 0).aemeasurable).2 inferInstance
  set ν := Measure.pi fun _ : Fin (k + 1) => μ
  set X : Ω → Fin (k + 1) → E := fun ω i => U i ω
  have hXm : Measurable X := measurable_pi_iff.2 fun i => hUm i
  have hlaw : P.map X = ν := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i : Fin (k + 1) => U i)
      (fun i => (hUm i).aemeasurable)).1 (hind.precomp Fin.val_injective)
    rw [h]; congr 1; ext1 i; exact (hid i).map_eq
  -- the functions on `E^{k+1}`
  set f : (Fin (k + 1) → E) → ℝ := fun x => F (ptSet (extSeq x₀ x) (k + 1))
  have hfm : Measurable f := (hFm (k + 1)).comp (measurable_extSeq x₀)
  have hfX : ∀ ω, f (X ω) = F (ptSet (fun i => U i ω) (k + 1)) := fun ω => by
    show F (ptSet (extSeq x₀ (X ω)) (k + 1)) = _
    rw [ptSet_extSeq, ptSet_eq_range]
  set σ : Fin (k + 1) → Equiv.Perm (Fin (k + 1)) := fun i => Equiv.swap i (Fin.last k)
  set gl : (Fin (k + 1) → E) → ℝ := fun x => F (ptSet (extSeq x₀ (fun j : Fin k => x j.castSucc)) k)
  have hglm : Measurable gl := (hFm k).comp ((measurable_extSeq x₀).comp
    (measurable_pi_iff.2 fun j => measurable_pi_apply _))
  have hglX : ∀ ω, gl (X ω) = F (ptSet (fun i => U i ω) k) := fun ω => by
    show F (ptSet (extSeq x₀ _) k) = _
    rw [ptSet_extSeq, ptSet_eq_range]; simp [X]
  set g : Fin (k + 1) → (Fin (k + 1) → E) → ℝ := fun i x => gl (x ∘ σ i)
  have hP := fun i => measurePreserving_comp_perm (ι := Fin (k + 1)) μ (σ i)
  have hgm : ∀ i, Measurable (g i) := fun i => hglm.comp (hP i).measurable
  have hfσ : ∀ i x, f (x ∘ σ i) = f x := fun i x => by
    simp only [f, ptSet_extSeq]; rw [EquivLike.range_comp]
  -- `L²` and laws
  have hf2 : MemLp f 2 ν := by
    rw [← hlaw, memLp_map_measure_iff hfm.aestronglyMeasurable hXm.aemeasurable]
    have e : f ∘ X = fun ω => F (ptSet (fun i => U i ω) (k + 1)) := funext hfX
    rw [e]; exact hF2 (k + 1)
  have hgl2 : MemLp gl 2 ν := by
    rw [← hlaw, memLp_map_measure_iff hglm.aestronglyMeasurable hXm.aemeasurable]
    have e : gl ∘ X = fun ω => F (ptSet (fun i => U i ω) k) := funext hglX
    rw [e]; exact hF2 k
  have hg2 : ∀ i, MemLp (g i) 2 ν := fun i => hgl2.comp_measurePreserving (hP i)
  have hgi : ∀ i, IndepOfCoord (g i) i := fun i x y hxy => by
    simp only [g, gl]
    congr 3; ext j
    simp only [Function.comp]
    refine hxy _ fun h => ?_
    have : σ i (j.castSucc) = σ i (Fin.last k) := by rw [h]; simp [σ]
    exact (Fin.castSucc_lt_last j).ne ((σ i).injective this)
  have hES := efronStein_pi μ (k + 1) f hfm hf2 g hgm hg2 hgi
  have hterm : ∀ i, ∫ x, (f x - g i x) ^ 2 ∂ν = ∫ x, (f x - gl x) ^ 2 ∂ν := fun i => by
    rw [← integral_comp_perm μ (σ i) fun x => (f x - gl x) ^ 2]
    simp only [g, hfσ]; rfl
  have hvar : Var[fun ω => F (ptSet (fun i => U i ω) (k + 1)); P] = Var[f; ν] := by
    rw [← hlaw, variance_map hfm.aemeasurable hXm.aemeasurable]
    exact congrArg (fun φ => Var[φ; P]) (funext hfX).symm
  have hint : ∫ x, (f x - gl x) ^ 2 ∂ν =
      ∫ ω, (F (ptSet (fun i => U i ω) (k + 1)) - F (ptSet (fun i => U i ω) k)) ^ 2 ∂P := by
    rw [← hlaw, integral_map hXm.aemeasurable (by fun_prop)]
    simp only [hfX, hglX]
  rw [hvar]
  refine hES.trans_eq ?_
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hint]

/-- **Hewitt–Savage zero–one law**: the named input `HewittSavage` holds. -/
theorem hewittSavage_holds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → E) : HewittSavage P U :=
  fun hUm hind hid _ hF hinv => hewittSavage P U hUm hind hid hF hinv

end AsymptoticStats
