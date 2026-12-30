import AsymptoticStats.EfronStein

/-!
# McDiarmid's bounded-differences inequality

For a measurable `f : (Fin n → E) → ℝ` with bounded differences (`|f x - f y| ≤ cᵢ` whenever `x`, `y` differ only in
the `i`-th coordinate) and the product `μ^{⊗n}` of a probability measure:

* `abs_sub_le_sum_of_boundedDiff`: `|f x - f y| ≤ ∑ cᵢ` (so `f` is bounded);
* `mcDiarmid_mgf_pi`: `E exp(t(f - Ef)) ≤ exp(t²∑cᵢ²/8)` (induction on `n`, Hoeffding's lemma of Mathlib
  `hasSubgaussianMGF_of_mem_Icc` for the first coordinate);
* `hasSubgaussianMGF_boundedDiff`: `f - Ef` is sub-Gaussian with parameter `∑cᵢ²/4`;
* `mcDiarmid_pi`, `mcDiarmid_abs_pi`: `P(f - Ef ≥ t) ≤ exp(-2t²/∑cᵢ²)`, `P(|f - Ef| ≥ t) ≤ 2exp(-2t²/∑cᵢ²)`;
* `mcDiarmid`: the same for `f(X₁,…,Xₙ)` with independent identically distributed `Xᵢ`.
-/

open MeasureTheory ProbabilityTheory Real

namespace AsymptoticStats

variable {E : Type*}


/-- Bounded differences `cᵢ` in each coordinate. -/
def BoundedDiff {ι : Type*} (f : (ι → E) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ i (x y : ι → E), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i

/-- With bounded differences, `|f x - f y| ≤ ∑ cᵢ`. -/
lemma abs_sub_le_sum_of_boundedDiff {ι : Type*} [Fintype ι] {f : (ι → E) → ℝ} {c : ι → ℝ}
    (hf : BoundedDiff f c) (x y : ι → E) : |f x - f y| ≤ ∑ i, c i := by
  classical
  have key : ∀ s : Finset ι, |f x - f (fun j => if j ∈ s then y j else x j)| ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h2 := hf a (fun j => if j ∈ s then y j else x j) (fun j => if j ∈ insert a s then y j else x j)
        fun j hj => by simp [Finset.mem_insert, hj]
      calc _ ≤ |f x - f (fun j => if j ∈ s then y j else x j)| +
            |f (fun j => if j ∈ s then y j else x j) - f (fun j => if j ∈ insert a s then y j else x j)| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith
  simpa using key Finset.univ

lemma BoundedDiff.nonneg {ι : Type*} {f : (ι → E) → ℝ} {c : ι → ℝ} (hf : BoundedDiff f c) [Nonempty E]
    (i : ι) : 0 ≤ c i := by
  obtain ⟨e⟩ := ‹Nonempty E›
  simpa using hf i (fun _ => e) (fun _ => e) fun _ _ => rfl

variable [MeasurableSpace E]

/-- **McDiarmid, moment generating function**: `E exp(t(f - Ef)) ≤ exp(t²∑cᵢ²/8)` under `μ^{⊗n}`. -/
theorem mcDiarmid_mgf_pi (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : (Fin n → E) → ℝ) (c : Fin n → ℝ), Measurable f → BoundedDiff f c → ∀ t : ℝ,
      ∫ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi fun _ => μ))) ∂(Measure.pi fun _ => μ) ≤
        exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  intro n
  induction n with
  | zero =>
    intro f c _ _ t
    have hc : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [hc]; simp
  | succ n ih =>
    intro f c hf hfc t
    have hne := nonempty_of_isProbabilityMeasure μ
    have x₀ : E := hne.some
    set P' := Measure.pi fun _ : Fin (n + 1) => μ
    set ν := Measure.pi fun _ : Fin n => μ
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have he : MeasurePreserving e.symm (μ.prod ν) P' :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have heq : ∀ p : E × (Fin n → E), e.symm p = Fin.cons p.1 p.2 := fun p =>
      piFinSuccAbove_zero_symm_apply n p.1 p.2
    set F : E × (Fin n → E) → ℝ := fun p => f (e.symm p)
    have hFm : Measurable F := hf.comp e.symm.measurable
    -- boundedness
    set C := |f (fun _ => x₀)| + ∑ i, c i
    have hfb : ∀ x, |f x| ≤ C := fun x => by
      have := abs_sub_le_sum_of_boundedDiff hfc x (fun _ => x₀)
      have := abs_sub_abs_le_abs_sub (f x) (f fun _ => x₀)
      simp only [C]; linarith
    have hFb : ∀ p, ‖F p‖ ≤ C := fun p => hfb _
    have hFi : Integrable F (μ.prod ν) := Integrable.of_bound hFm.aestronglyMeasurable C
      (Filter.Eventually.of_forall hFb)
    have hsli : ∀ x, Integrable (fun y => F (x, y)) ν := fun x =>
      Integrable.of_bound (hFm.comp measurable_prodMk_left).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun y => hFb _)
    set h : E → ℝ := fun x => ∫ y, F (x, y) ∂ν
    have hhm : Measurable h := hFm.stronglyMeasurable.integral_prod_right'.measurable
    have hm : ∫ x, f x ∂P' = ∫ x, h x ∂μ := by
      rw [← he.integral_comp' f]; exact integral_prod F hFi
    -- slices have bounded differences `c ∘ succ`
    have hsl : ∀ x, BoundedDiff (fun y => F (x, y)) (fun j => c j.succ) := fun x j y y' hyy' => by
      simp only [F, heq]
      refine hfc j.succ _ _ fun k hk => ?_
      cases k using Fin.cases with
      | zero => rfl
      | succ k => simpa using hyy' k fun h => hk (h ▸ rfl)
    -- `h` has oscillation at most `c 0`
    have hosc : ∀ x x', h x - h x' ≤ c 0 := fun x x' => by
      have e1 : h x - h x' = ∫ y, (F (x, y) - F (x', y)) ∂ν := (integral_sub (hsli x) (hsli x')).symm
      rw [e1]
      refine (le_abs_self _).trans ?_
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := c 0) (f := fun y => F (x, y) - F (x', y))
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; simp only [F, heq]
          exact hfc 0 _ _ fun j hj => by
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
            simp)
      simpa using this
    have hhb : ∀ x, |h x| ≤ C := fun x => by
      have := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall fun y => hFb (x, y))
      simpa using this
    have hbdd : BddBelow (Set.range h) := ⟨-C, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (h x), hhb x]⟩
    set a := ⨅ x, h x
    have hIcc : ∀ x, h x ∈ Set.Icc a (a + c 0) := fun x =>
      ⟨ciInf_le hbdd x, by
        have : h x - c 0 ≤ a := le_ciInf fun x' => by linarith [hosc x x']
        linarith⟩
    have hc0 : 0 ≤ c 0 := hfc.nonneg 0
    have hHoe := (hasSubgaussianMGF_of_mem_Icc (μ := μ) hhm.aemeasurable (Filter.Eventually.of_forall hIcc)).mgf_le t
    have hHoe' : ∫ x, exp (t * (h x - ∫ x', h x' ∂μ)) ∂μ ≤ exp (t ^ 2 * c 0 ^ 2 / 8) := by
      refine (le_of_eq_of_le rfl hHoe).trans_eq ?_
      congr 1
      simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg hc0, NNReal.coe_ofNat]
      ring
    -- the inner integrals
    have hinner : ∀ x, ∫ y, exp (t * (F (x, y) - ∫ x', h x' ∂μ)) ∂ν ≤
        exp (t * (h x - ∫ x', h x' ∂μ)) * exp (t ^ 2 * (∑ j : Fin n, c j.succ ^ 2) / 8) := fun x => by
      have hih := ih (fun y => F (x, y)) (fun j => c j.succ) (hFm.comp measurable_prodMk_left) (hsl x) t
      have e1 : (fun y => exp (t * (F (x, y) - ∫ x', h x' ∂μ))) =
          fun y => exp (t * (h x - ∫ x', h x' ∂μ)) * exp (t * (F (x, y) - h x)) := by
        ext y; rw [← exp_add]; ring_nf
      rw [e1, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hih (exp_pos _).le
    -- integrability of the exponentials (bounded)
    have hexpb : ∀ (φ : E × (Fin n → E) → ℝ), Measurable φ → (∀ p, |φ p| ≤ 2 * C) →
        Integrable (fun p => exp (t * φ p)) (μ.prod ν) := fun φ hφ hb =>
      Integrable.of_bound (hφ.const_mul t).exp.aestronglyMeasurable (exp (|t| * (2 * C)))
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          refine exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb p) (abs_nonneg t))
    have hmC : |∫ x', h x' ∂μ| ≤ C := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hhb x)
      simpa using this
    have hI := hexpb (fun p => F p - ∫ x', h x' ∂μ) (hFm.sub_const _) fun p => by
      have := hFb p; rw [Real.norm_eq_abs] at this
      calc _ ≤ |F p| + |∫ x', h x' ∂μ| := abs_sub _ _
        _ ≤ _ := by linarith
    have hhexp : Integrable (fun x => exp (t * (h x - ∫ x', h x' ∂μ))) μ :=
      Integrable.of_bound ((hhm.sub_const _).const_mul t).exp.aestronglyMeasurable (exp (|t| * (2 * C)))
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          refine exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
          calc _ ≤ |h x| + |∫ x', h x' ∂μ| := abs_sub _ _
            _ ≤ _ := by linarith [hhb x])
    calc ∫ x, exp (t * (f x - ∫ y, f y ∂P')) ∂P'
        = ∫ p, exp (t * (F p - ∫ x', h x' ∂μ)) ∂(μ.prod ν) := by
          rw [hm, ← he.integral_comp' (fun x => exp (t * (f x - ∫ x', h x' ∂μ)))]
      _ = ∫ x, ∫ y, exp (t * (F (x, y) - ∫ x', h x' ∂μ)) ∂ν ∂μ := integral_prod _ hI
      _ ≤ ∫ x, exp (t * (h x - ∫ x', h x' ∂μ)) * exp (t ^ 2 * (∑ j : Fin n, c j.succ ^ 2) / 8) ∂μ :=
          integral_mono hI.integral_prod_left (hhexp.mul_const _) hinner
      _ = (∫ x, exp (t * (h x - ∫ x', h x' ∂μ)) ∂μ) * exp (t ^ 2 * (∑ j : Fin n, c j.succ ^ 2) / 8) :=
          integral_mul_const _ _
      _ ≤ exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t ^ 2 * (∑ j : Fin n, c j.succ ^ 2) / 8) :=
          mul_le_mul_of_nonneg_right hHoe' (exp_pos _).le
      _ = exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
          rw [← exp_add, Fin.sum_univ_succ]; ring_nf

/-- With bounded differences, `f - Ef` is sub-Gaussian with parameter `∑cᵢ²/4` under `μ^{⊗n}`. -/
theorem hasSubgaussianMGF_boundedDiff (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ}
    {f : (Fin n → E) → ℝ} {c : Fin n → ℝ} (hf : Measurable f) (hfc : BoundedDiff f c) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(Measure.pi fun _ => μ)) (∑ i, c i ^ 2 / 4).toNNReal
      (Measure.pi fun _ => μ) where
  integrable_exp_mul t := by
    have hne := nonempty_of_isProbabilityMeasure μ
    have x₀ : E := hne.some
    set m := ∫ y, f y ∂(Measure.pi fun _ => μ)
    refine Integrable.of_bound ((hf.sub_const m).const_mul t).exp.aestronglyMeasurable
      (exp (|t| * (|f fun _ => x₀| + ∑ i, c i + |m|))) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    have h1 := abs_sub_le_sum_of_boundedDiff hfc x (fun _ => x₀)
    have h2 := abs_sub_abs_le_abs_sub (f x) (f fun _ => x₀)
    have h3 := abs_sub (f x) m
    linarith
  mgf_le t := by
    have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
    refine (mcDiarmid_mgf_pi μ n f c hf hfc t).trans_eq ?_
    rw [Real.coe_toNNReal _ hS, ← Finset.sum_div]
    congr 1; ring

/-- **McDiarmid's inequality** (one-sided, product form): `P(f - Ef ≥ t) ≤ exp(-2t²/∑cᵢ²)`. -/
theorem mcDiarmid_pi (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ} {f : (Fin n → E) → ℝ}
    {c : Fin n → ℝ} (hf : Measurable f) (hfc : BoundedDiff f c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ => μ).real {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ => μ)} ≤
      exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
  refine ((hasSubgaussianMGF_boundedDiff μ hf hfc).measure_ge_le ht).trans_eq ?_
  rw [Real.coe_toNNReal _ hS, ← Finset.sum_div]
  congr 1; ring

/-- **McDiarmid's inequality** (two-sided, product form): `P(|f - Ef| ≥ t) ≤ 2exp(-2t²/∑cᵢ²)`. -/
theorem mcDiarmid_abs_pi (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ} {f : (Fin n → E) → ℝ}
    {c : Fin n → ℝ} (hf : Measurable f) (hfc : BoundedDiff f c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ => μ) {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi fun _ => μ)|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / ∑ i, c i ^ 2))) := by
  set ν := Measure.pi fun _ : Fin n => μ
  set m := ∫ y, f y ∂ν
  have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
  have h1 := mcDiarmid_pi μ hf hfc ht
  have h2 := (hasSubgaussianMGF_boundedDiff μ hf hfc).neg.measure_ge_le ht
  rw [Real.coe_toNNReal _ hS, ← Finset.sum_div] at h2
  have e2 : -t ^ 2 / (2 * ((∑ i, c i ^ 2) / 4)) = -(2 * t ^ 2 / ∑ i, c i ^ 2) := by ring
  rw [e2] at h2
  have hsub : {x | t ≤ |f x - m|} ⊆ {x | t ≤ f x - m} ∪ {x | t ≤ (-fun x => f x - m) x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Set.mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right; linarith
    · left; exact h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ν.real {x | t ≤ |f x - m|} ≤ ν.real ({x | t ≤ f x - m} ∪ {x | t ≤ (-fun x => f x - m) x}) :=
        measureReal_mono hsub
    _ ≤ ν.real {x | t ≤ f x - m} + ν.real {x | t ≤ (-fun x => f x - m) x} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **McDiarmid's inequality** for independent identically distributed `X₀,…,X_{n-1}` with law `μ`:
`P(|f(X) - Ef(X)| ≥ t) ≤ 2exp(-2t²/∑cᵢ²)`. -/
theorem mcDiarmid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → E) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ) {f : (Fin n → E) → ℝ} {c : Fin n → ℝ}
    (hf : Measurable f) (hfc : BoundedDiff f c) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t ≤ |f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / ∑ i, c i ^ 2))) := by
  have hX : Measurable fun ω i => X i ω := measurable_pi_iff.2 hXm
  have hmap : P.map (fun ω i => X i ω) = Measure.pi fun _ => μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hXm i).aemeasurable).1 hind]
    congr 1; ext1 i; exact hlaw i
  have hint : ∫ ω', f (fun i => X i ω') ∂P = ∫ y, f y ∂(Measure.pi fun _ => μ) := by
    rw [← hmap, integral_map hX.aemeasurable hf.aestronglyMeasurable]
  have h := mcDiarmid_abs_pi μ hf hfc ht
  set m := ∫ y, f y ∂(Measure.pi fun _ => μ)
  have hmeas : MeasurableSet {x : Fin n → E | t ≤ |f x - m|} :=
    measurableSet_le measurable_const ((hf.sub_const _).abs)
  have e : (Measure.pi fun _ => μ) {x : Fin n → E | t ≤ |f x - m|} =
      P {ω | t ≤ |f (fun i => X i ω) - m|} := by
    rw [← hmap, Measure.map_apply hX hmeas]; rfl
  rw [hint, ← e]; exact h

end AsymptoticStats
