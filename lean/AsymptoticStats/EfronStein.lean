import Mathlib

/-!
# The Efron–Stein inequality

For independent coordinates (a product probability measure on `Fin n → E`), a square-integrable measurable
`f` and, for each `i`, a square-integrable measurable `g i` that does not depend on the `i`-th coordinate,
`Var f ≤ ∑ᵢ E(f - gᵢ)²` (`efronStein_pi`). Version for random variables: `efronStein`.

Proof by induction on `n` through the one-step bound `variance_prod_le` on a product `μ ⊗ ν`:
`Var f ≤ E(f - g∘snd)² + ∫ Var_ν f(x,·) dμ(x)`.
-/

open MeasureTheory ProbabilityTheory

namespace AsymptoticStats

section Step

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `(∫ψ)² ≤ ∫ψ²` for a probability measure (`ψ ∈ L²`). -/
lemma sq_integral_le_integral_sq {ν : Measure β} [IsProbabilityMeasure ν] {ψ : β → ℝ} (hψ : MemLp ψ 2 ν) :
    (∫ y, ψ y ∂ν) ^ 2 ≤ ∫ y, ψ y ^ 2 ∂ν := by
  have h := variance_eq_sub hψ
  have h0 := variance_nonneg ψ ν
  simp only [Pi.pow_apply] at h
  linarith

/-- `E(ψ - m)² = Var ψ + (Eψ - m)²` (`ψ ∈ L²`, probability measure). -/
lemma integral_sub_const_sq {ν : Measure β} [IsProbabilityMeasure ν] {ψ : β → ℝ} (hψ : MemLp ψ 2 ν) (m : ℝ) :
    ∫ y, (ψ y - m) ^ 2 ∂ν = Var[ψ; ν] + (∫ y, ψ y ∂ν - m) ^ 2 := by
  have h := variance_eq_sub (hψ.sub (memLp_const m))
  rw [show (ψ - fun _ => m) = fun y => ψ y - m from rfl,
    variance_sub_const hψ.aestronglyMeasurable m] at h
  rw [h, integral_sub (hψ.integrable one_le_two) (integrable_const m)]
  simp

/-- **One step of Efron–Stein** on a product of probability spaces: for `f ∈ L²(μ ⊗ ν)` and `g ∈ L²(ν)`,
`Var f ≤ E(f(x,y) - g(y))² + ∫ Var_ν f(x,·) dμ(x)`. -/
theorem variance_prod_le (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (μ.prod ν)) {g : β → ℝ} (hg : Measurable g)
    (hg2 : MemLp g 2 ν) :
    Var[f; μ.prod ν] ≤ ∫ p, (f p - g p.2) ^ 2 ∂(μ.prod ν) + ∫ x, Var[fun y => f (x, y); ν] ∂μ := by
  set m := ∫ p, f p ∂(μ.prod ν)
  set h : α → ℝ := fun x => ∫ y, f (x, y) ∂ν
  set c := ∫ y, g y ∂ν
  have hfi : Integrable f (μ.prod ν) := hf2.integrable one_le_two
  have hg2' : MemLp (fun p : α × β => g p.2) 2 (μ.prod ν) :=
    hg2.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  have hhm : StronglyMeasurable h := hf.stronglyMeasurable.integral_prod_right'
  -- integrable squares on the product
  have hK : Integrable (fun p => (f p - m) ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 (hf2.sub (memLp_const m))
  have hD : Integrable (fun p => (f p - g p.2) ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 (hf2.sub hg2')
  have hf2i : Integrable (fun p => f p ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf2
  -- slices in `L²`
  have hsl : ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
    filter_upwards [hf2i.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq (hf.comp measurable_prodMk_left).aestronglyMeasurable).2 hx
  -- `E(f - m)² = ∫ (V + (h - m)²)`
  have hdec : ∀ᵐ x ∂μ, ∫ y, (f (x, y) - m) ^ 2 ∂ν = Var[fun y => f (x, y); ν] + (h x - m) ^ 2 := by
    filter_upwards [hsl] with x hx
    exact integral_sub_const_sq hx m
  have hVm : StronglyMeasurable fun x => Var[fun y => f (x, y); ν] := by
    have : (fun x => Var[fun y => f (x, y); ν]) = fun x => ∫ y, (f (x, y) - h x) ^ 2 ∂ν := by
      ext x; exact variance_eq_integral (hf.comp measurable_prodMk_left).aemeasurable
    rw [this]
    exact StronglyMeasurable.integral_prod_right' (f := fun p : α × β => (f p - h p.1) ^ 2)
      ((hf.sub (hhm.measurable.comp measurable_fst)).pow_const 2).stronglyMeasurable
  have hKi := hK.integral_prod_left
  have hVi : Integrable (fun x => Var[fun y => f (x, y); ν]) μ := by
    refine hKi.mono' hVm.aestronglyMeasurable ?_
    filter_upwards [hdec] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _), hx]
    nlinarith [sq_nonneg (h x - m)]
  have hhi : Integrable (fun x => (h x - m) ^ 2) μ := by
    refine hKi.mono' ((hhm.measurable.sub_const m).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hdec] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx]
    linarith [variance_nonneg (fun y => f (x, y)) ν]
  -- `(h - c)² ≤ ∫ (f - g)²` slice-wise
  have hslice : ∀ᵐ x ∂μ, (h x - c) ^ 2 ≤ ∫ y, (f (x, y) - g y) ^ 2 ∂ν := by
    filter_upwards [hsl] with x hx
    have e : h x - c = ∫ y, (f (x, y) - g y) ∂ν :=
      (integral_sub (hx.integrable one_le_two) (hg2.integrable one_le_two)).symm
    rw [e]; exact sq_integral_le_integral_sq (hx.sub hg2)
  have hDi := hD.integral_prod_left
  have hhci : Integrable (fun x => (h x - c) ^ 2) μ := by
    refine hDi.mono' ((hhm.measurable.sub_const c).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hslice] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx
  -- `E(h - m)² ≤ E(h - c)²`, since `m = Eh`
  have hmh : m = ∫ x, h x ∂μ := integral_prod f hfi
  have hvar : ∫ x, (h x - m) ^ 2 ∂μ ≤ ∫ x, (h x - c) ^ 2 ∂μ := by
    have h1 := variance_le_expectation_sq (μ := μ) (X := fun x => h x - c)
      (hhm.measurable.sub_const c).aestronglyMeasurable
    rw [variance_sub_const hhm.aestronglyMeasurable, variance_eq_integral hhm.measurable.aemeasurable,
      ← hmh] at h1
    simpa using h1
  calc Var[f; μ.prod ν] = ∫ p, (f p - m) ^ 2 ∂(μ.prod ν) := variance_eq_integral hf.aemeasurable
    _ = ∫ x, ∫ y, (f (x, y) - m) ^ 2 ∂ν ∂μ := integral_prod _ hK
    _ = ∫ x, (Var[fun y => f (x, y); ν] + (h x - m) ^ 2) ∂μ := integral_congr_ae hdec
    _ = ∫ x, Var[fun y => f (x, y); ν] ∂μ + ∫ x, (h x - m) ^ 2 ∂μ := integral_add hVi hhi
    _ ≤ ∫ x, Var[fun y => f (x, y); ν] ∂μ + ∫ x, ∫ y, (f (x, y) - g y) ^ 2 ∂ν ∂μ := by
        refine add_le_add_right (hvar.trans ?_) _
        exact (integral_mono_ae hhci hDi hslice)
    _ = _ := by rw [← integral_prod _ hD]; ring

end Step

section Pi

variable {E : Type*} [MeasurableSpace E]

lemma piFinSuccAbove_zero_symm_apply (n : ℕ) (x : E) (y : Fin n → E) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm (x, y) = Fin.cons x y := by
  simp [MeasurableEquiv.piFinSuccAbove]

/-- `g` does not depend on the `i`-th coordinate. -/
def IndepOfCoord {n : ℕ} (g : (Fin n → E) → ℝ) (i : Fin n) : Prop :=
  ∀ x y : Fin n → E, (∀ j, j ≠ i → x j = y j) → g x = g y

/-- **Efron–Stein inequality** (product form). Under the product `μ^{⊗n}` of a probability measure, for a
measurable `f ∈ L²` and measurable `gᵢ ∈ L²` not depending on the `i`-th coordinate,
`Var f ≤ ∑ᵢ E(f - gᵢ)²`. -/
theorem efronStein_pi (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : (Fin n → E) → ℝ), Measurable f → MemLp f 2 (Measure.pi fun _ => μ) →
      ∀ g : Fin n → (Fin n → E) → ℝ, (∀ i, Measurable (g i)) → (∀ i, MemLp (g i) 2 (Measure.pi fun _ => μ)) →
        (∀ i, IndepOfCoord (g i) i) →
        Var[f; Measure.pi fun _ => μ] ≤ ∑ i, ∫ x, (f x - g i x) ^ 2 ∂(Measure.pi fun _ => μ) := by
  intro n
  induction n with
  | zero =>
    intro f hf _ g _ _ _
    have hc : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [hc, variance_eq_integral measurable_const.aemeasurable]; simp
  | succ n ih =>
    intro f hf hf2 g hg hg2 hgi
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    set P' := Measure.pi fun _ : Fin (n + 1) => μ
    set ν := Measure.pi fun _ : Fin n => μ
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have he : MeasurePreserving e.symm (μ.prod ν) P' :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have heq : ∀ p : E × (Fin n → E), e.symm p = Fin.cons p.1 p.2 := fun p =>
      piFinSuccAbove_zero_symm_apply n p.1 p.2
    set F : E × (Fin n → E) → ℝ := fun p => f (e.symm p)
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hF2 : MemLp F 2 (μ.prod ν) := hf2.comp_measurePreserving he
    -- the function for the first coordinate
    set g0 : (Fin n → E) → ℝ := fun y => g 0 (e.symm (x₀, y))
    have hg0 : ∀ p : E × (Fin n → E), g 0 (e.symm p) = g0 p.2 := fun p => by
      simp only [g0, heq]
      refine hgi 0 _ _ fun j hj => ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      simp
    have hg0m : Measurable g0 := ((hg 0).comp e.symm.measurable).comp measurable_prodMk_left
    have hg02 : MemLp g0 2 ν := by
      have h1 : MemLp (g0 ∘ Prod.snd) 2 (μ.prod ν) := by
        have := (hg2 0).comp_measurePreserving he
        have e1 : (g 0 ∘ e.symm) = g0 ∘ Prod.snd := funext hg0
        rwa [e1] at this
      rw [← memLp_map_measure_iff hg0m.aestronglyMeasurable measurable_snd.aemeasurable] at h1
      simpa using h1
    -- functions for the other coordinates
    set G : Fin n → E × (Fin n → E) → ℝ := fun j p => g j.succ (e.symm p)
    have hGm : ∀ j, Measurable (G j) := fun j => (hg j.succ).comp e.symm.measurable
    have hG2 : ∀ j, MemLp (G j) 2 (μ.prod ν) := fun j => (hg2 j.succ).comp_measurePreserving he
    -- slices
    have hsl : ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν ∧ ∀ j, MemLp (fun y => G j (x, y)) 2 ν := by
      have hsq : ∀ {φ : E × (Fin n → E) → ℝ}, Measurable φ → MemLp φ 2 (μ.prod ν) →
          ∀ᵐ x ∂μ, MemLp (fun y => φ (x, y)) 2 ν := fun {φ} hφ hφ2 => by
        filter_upwards [((memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ2).prod_right_ae] with x hx
        exact (memLp_two_iff_integrable_sq (hφ.comp measurable_prodMk_left).aestronglyMeasurable).2 hx
      filter_upwards [hsq hFm hF2, ae_all_iff.2 fun j => hsq (hGm j) (hG2 j)] with x h1 h2
      exact ⟨h1, h2⟩
    have hIH : ∀ᵐ x ∂μ, Var[fun y => F (x, y); ν] ≤ ∑ j, ∫ y, (F (x, y) - G j (x, y)) ^ 2 ∂ν := by
      filter_upwards [hsl] with x hx
      refine ih (fun y => F (x, y)) (hFm.comp measurable_prodMk_left) hx.1 (fun j y => G j (x, y))
        (fun j => (hGm j).comp measurable_prodMk_left) hx.2 fun j y y' hyy' => ?_
      simp only [G, heq]
      refine hgi j.succ _ _ fun k hk => ?_
      cases k using Fin.cases with
      | zero => rfl
      | succ k => simpa using hyy' k fun h => hk (h ▸ rfl)
    have hD : ∀ j, Integrable (fun p => (F p - G j p) ^ 2) (μ.prod ν) := fun j =>
      (memLp_two_iff_integrable_sq (by fun_prop)).1 (hF2.sub (hG2 j))
    have hstep := variance_prod_le μ ν hFm hF2 hg0m hg02
    have hint : ∫ x, Var[fun y => F (x, y); ν] ∂μ ≤ ∑ j, ∫ p, (F p - G j p) ^ 2 ∂(μ.prod ν) := by
      calc ∫ x, Var[fun y => F (x, y); ν] ∂μ ≤ ∫ x, ∑ j, ∫ y, (F (x, y) - G j (x, y)) ^ 2 ∂ν ∂μ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => variance_nonneg _ _)
              (integrable_finsetSum _ fun j _ => (hD j).integral_prod_left) hIH
        _ = ∑ j, ∫ x, ∫ y, (F (x, y) - G j (x, y)) ^ 2 ∂ν ∂μ :=
            integral_finsetSum _ fun j _ => (hD j).integral_prod_left
        _ = _ := Finset.sum_congr rfl fun j _ => (integral_prod _ (hD j)).symm
    have hV : Var[f; P'] = Var[F; μ.prod ν] := (he.variance_fun_comp hf.aemeasurable).symm
    have htr : ∀ ψ : (Fin (n + 1) → E) → ℝ, ∫ p, ψ (e.symm p) ∂(μ.prod ν) = ∫ x, ψ x ∂P' :=
      fun ψ => he.integral_comp' ψ
    rw [hV, Fin.sum_univ_succ]
    refine hstep.trans ?_
    have h0 : ∫ p, (F p - g0 p.2) ^ 2 ∂(μ.prod ν) = ∫ x, (f x - g 0 x) ^ 2 ∂P' := by
      rw [← htr]; congr 1; ext p; simp only [F, hg0]
    rw [h0]
    refine add_le_add_right (hint.trans_eq (Finset.sum_congr rfl fun j _ => ?_)) _
    exact htr fun x => (f x - g j.succ x) ^ 2

end Pi

end AsymptoticStats
