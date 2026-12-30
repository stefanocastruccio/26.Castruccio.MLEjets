import MLEJets.Bridge.P3FoldModelABH

/-!
# `thm:semipar`, grid branches: the augmented nuisance coordinates `(η, t) ∈ ℝ^r × ℝ ≅ ℝ^{r+1}`

`supp/semipar.tex`, Setting: the augmented family `f_{ϑ,η,t} = f_{ϑ,η}(1 + t h_⋆)` has nuisance `(η,t) ∈ H × [0,1]`.
In the grid model `P3FoldModelABH q r d` the nuisance lives in `P3Vec r = ℝ^r`; the augmented nuisance lives in
`P3Vec (r+1)`, read through

* `augP : ℝ^{r+1} →L ℝ^r` (the first `r` coordinates, `η`) and `augL : ℝ^{r+1} →L ℝ` (the last one, `t`),
* `augJ η t ∈ ℝ^{r+1}` (the point with these coordinates), `augJ (augP e) (augL e) = e`,
* `augSet H T = {e | augP e ∈ H ∧ augL e ∈ T}` (`= H × T`): compact, convex, open, with nonempty interior as `H`, `T`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set Filter Topology GaussianLean.Skeleton

variable {r : ℕ}

/-- The point `(η, t) ∈ ℝ^{r+1}`. -/
noncomputable def augJ (η : P3Vec r) (t : ℝ) : P3Vec (r + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp η) t)

/-- The `η`-coordinates of `e ∈ ℝ^{r+1}`. -/
noncomputable def augP : P3Vec (r + 1) →L[ℝ] P3Vec r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin r => EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)

/-- The `t`-coordinate of `e ∈ ℝ^{r+1}`. -/
noncomputable def augL : P3Vec (r + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last r)

lemma augP_apply (e : P3Vec (r + 1)) (i : Fin r) :
    (augP e).ofLp i = e.ofLp (Fin.castSucc i) := rfl

lemma augL_apply (e : P3Vec (r + 1)) : augL e = e.ofLp (Fin.last r) := rfl

@[simp] lemma augP_J (η : P3Vec r) (t : ℝ) : augP (augJ η t) = η := by
  ext i; simp [augJ, augP_apply]

@[simp] lemma augL_J (η : P3Vec r) (t : ℝ) : augL (augJ η t) = t := by
  simp [augJ, augL_apply]

lemma augJ_PL (e : P3Vec (r + 1)) : augJ (augP e) (augL e) = e := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [augJ, augL_apply]
  · simp [augJ, augP_apply]

lemma continuous_augJ : Continuous fun p : P3Vec r × ℝ => augJ p.1 p.2 := by
  unfold augJ
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst

lemma norm_augL_le (e : P3Vec (r + 1)) : ‖augL e‖ ≤ ‖e‖ := by
  rw [augL_apply]; exact PiLp.norm_apply_le e (Fin.last r)

lemma norm_augP_le (e : P3Vec (r + 1)) : ‖augP e‖ ≤ ‖e‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [augP_apply]
  have h := Fin.sum_univ_castSucc (fun i : Fin (r + 1) => ‖e.ofLp i‖ ^ 2)
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma opNorm_augP_le : ‖(augP : P3Vec (r + 1) →L[ℝ] P3Vec r)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by simpa using norm_augP_le e

lemma opNorm_augL_le : ‖(augL : P3Vec (r + 1) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by simpa using norm_augL_le e

/-- `H × T` in `ℝ^{r+1}`. -/
def augSet (H : Set (P3Vec r)) (T : Set ℝ) : Set (P3Vec (r + 1)) := {e | augP e ∈ H ∧ augL e ∈ T}

lemma augJ_mem_augSet {H : Set (P3Vec r)} {T : Set ℝ} {η : P3Vec r} {t : ℝ} :
    augJ η t ∈ augSet H T ↔ η ∈ H ∧ t ∈ T := by
  simp [augSet]

lemma augSet_eq_image (H : Set (P3Vec r)) (T : Set ℝ) :
    augSet H T = (fun p : P3Vec r × ℝ => augJ p.1 p.2) '' (H ×ˢ T) := by
  ext e; constructor
  · intro he; exact ⟨(augP e, augL e), he, augJ_PL e⟩
  · rintro ⟨p, hp, rfl⟩; exact augJ_mem_augSet.2 hp

lemma augSet_compact {H : Set (P3Vec r)} {T : Set ℝ} (hH : IsCompact H) (hT : IsCompact T) :
    IsCompact (augSet H T) := by
  rw [augSet_eq_image]; exact (hH.prod hT).image continuous_augJ

lemma augSet_convex {H : Set (P3Vec r)} {T : Set ℝ} (hH : Convex ℝ H) (hT : Convex ℝ T) :
    Convex ℝ (augSet H T) :=
  (hH.linear_preimage (augP : P3Vec (r + 1) →L[ℝ] P3Vec r).toLinearMap).inter
    (hT.linear_preimage (augL : P3Vec (r + 1) →L[ℝ] ℝ).toLinearMap)

lemma augSet_open {H : Set (P3Vec r)} {T : Set ℝ} (hH : IsOpen H) (hT : IsOpen T) : IsOpen (augSet H T) :=
  (hH.preimage augP.continuous).inter (hT.preimage augL.continuous)

lemma augSet_mono {H H' : Set (P3Vec r)} {T T' : Set ℝ} (hH : H ⊆ H') (hT : T ⊆ T') :
    augSet H T ⊆ augSet H' T' := fun _ he => ⟨hH he.1, hT he.2⟩

lemma augSet_interior_nonempty {H : Set (P3Vec r)} {T : Set ℝ} (hH : (interior H).Nonempty)
    (hT : (interior T).Nonempty) : (interior (augSet H T)).Nonempty := by
  obtain ⟨η, hη⟩ := hH; obtain ⟨t, ht⟩ := hT
  refine ⟨augJ η t, ?_⟩
  have hsub : augSet (interior H) (interior T) ⊆ augSet H T :=
    augSet_mono interior_subset interior_subset
  refine interior_mono hsub ?_
  rw [(augSet_open isOpen_interior isOpen_interior).interior_eq]
  exact augJ_mem_augSet.2 ⟨hη, ht⟩

end SemiparGrid52e

end MLEJets.Bridge
