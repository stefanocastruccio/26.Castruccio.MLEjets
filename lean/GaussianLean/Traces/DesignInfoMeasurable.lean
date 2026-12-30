import GaussianLean.Traces.DesignInfoSet

/-!
# Measurability of the information of a design as a function of the points

* `continuous_specCov`: `y ↦ specCov y w` is continuous for integrable `w` (dominated convergence);
* `measurable_inv_entry`, `measurable_mul_entry`: entries of inverses and products of matrices with measurable
  entries;
* `measurable_infoFin`, `measurable_phiFin`, `measurable_traceFin`, `measurable_effFin`;
* `measurable_image_of_mono` (general): a monotone nonnegative functional `F` of finite sets that agrees with a
  measurable `F_k` on injective families has `x ↦ F(image x)` measurable on `Fin n → V`
  (`F(image x) = max_J F_{|J|}(x|_J)` over the index sets `J` on which `x` is injective);
* `measurable_infoSet_image`, `measurable_phiSet_image`, `measurable_effSet_image`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace GaussianLean

open Matrix MeasureTheory
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

lemma continuous_specCov {k : ℕ} {w : V → ℝ} (hw : Integrable w μ) :
    Continuous fun y : Fin k → V => specCov μ y w := by
  refine continuous_matrix fun j l => ?_
  simp only [specCov, of_apply]
  refine continuous_of_dominated (bound := fun ω => ‖w ω‖) (fun y => ?_) (fun y => ?_) hw.norm ?_
  · exact (continuous_cos_inner _).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Real.abs_cos_le_one _)
  · refine Filter.Eventually.of_forall fun ω => ?_
    exact (Real.continuous_cos.comp (continuous_const.inner
      ((continuous_apply j).sub (continuous_apply l)))).mul continuous_const

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma measurable_inv_entry {A : X → Matrix ι ι ℝ} (hA : Continuous A) (a b : ι) :
    Measurable fun x => (A x)⁻¹ a b := by
  have e : ∀ x, (A x)⁻¹ a b = ((A x).det)⁻¹ * (A x).adjugate a b := fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp only [e]
  exact (hA.matrix_det.measurable.inv).mul ((hA.matrix_adjugate.matrix_elem a b).measurable)

lemma measurable_mul_entry {A B : X → Matrix ι ι ℝ} (hA : ∀ a b, Measurable fun x => A x a b)
    (hB : ∀ a b, Measurable fun x => B x a b) (a b : ι) : Measurable fun x => (A x * B x) a b := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun c _ => (hA a c).mul (hB c b)

lemma measurable_trace {A : X → Matrix ι ι ℝ} (hA : ∀ a b, Measurable fun x => A x a b) :
    Measurable fun x => (A x).trace := by
  simp only [Matrix.trace, diag_apply]
  exact Finset.measurable_sum _ fun c _ => hA c c

variable [SecondCountableTopology V]

lemma measurable_infoFin {f s : V → ℝ} {B : ℝ} (H : DesignHyp μ f s B) (k : ℕ) :
    Measurable fun y : Fin k → V => infoFin μ f s y := by
  have hG := continuous_specCov (k := k) H.f_int
  have hM := continuous_specCov (k := k) H.int_sf
  have hi := measurable_inv_entry hG
  have hm : ∀ a b, Measurable fun y : Fin k → V => specCov μ y (fun ω => s ω * f ω) a b := fun a b =>
    (hM.matrix_elem a b).measurable
  exact measurable_const.mul (measurable_trace (measurable_mul_entry (measurable_mul_entry
    (measurable_mul_entry hi hm) hi) hm))

lemma measurable_phiFin {f s : V → ℝ} {B : ℝ} (H : DesignHyp μ f s B) (k : ℕ) :
    Measurable fun y : Fin k → V => phiFin μ f s y := by
  have hG := continuous_specCov (k := k) H.f_int
  have hQ := continuous_specCov (k := k) H.int_ssf
  exact measurable_trace (measurable_mul_entry (measurable_inv_entry hG) fun a b => (hQ.matrix_elem a b).measurable)

lemma measurable_traceFin {f s : V → ℝ} {B : ℝ} (H : DesignHyp μ f s B) (k : ℕ) :
    Measurable fun y : Fin k → V => traceFin μ f s y := by
  have hG := continuous_specCov (k := k) H.f_int
  have hM := continuous_specCov (k := k) H.int_sf
  exact measurable_trace (measurable_mul_entry (measurable_inv_entry hG) fun a b => (hM.matrix_elem a b).measurable)

lemma measurable_effFin {f s : V → ℝ} {B : ℝ} (H : DesignHyp μ f s B) (k : ℕ) :
    Measurable fun y : Fin k → V => effFin μ f s y :=
  (measurable_infoFin H k).sub (((measurable_traceFin H k).pow_const 2).div_const _)

/-- **Measurability of a monotone functional of the point set.** -/
theorem measurable_image_of_mono [DecidableEq V] (F : Finset V → ℝ) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (h0 : ∀ S, 0 ≤ F S) (Ff : ∀ k : ℕ, (Fin k → V) → ℝ) (hFf : ∀ k (y : Fin k → V), Function.Injective y →
      F (Finset.univ.image y) = Ff k y) (hm : ∀ k, Measurable (Ff k)) (n : ℕ) :
    Measurable fun x : Fin n → V => F (Finset.univ.image x) := by
  classical
  set g : Finset (Fin n) → (Fin n → V) → ℝ := fun J x =>
    if Set.InjOn x (J : Set (Fin n)) then Ff J.card (x ∘ J.orderEmbOfFin rfl) else 0
  have hne : (Finset.univ : Finset (Finset (Fin n))).Nonempty := Finset.univ_nonempty
  have hemb : ∀ J : Finset (Fin n), ∀ x : Fin n → V, Set.InjOn x J →
      Function.Injective (x ∘ J.orderEmbOfFin rfl) := fun J x hJ i j hij =>
    (J.orderEmbOfFin rfl).injective (hJ (J.orderEmbOfFin_mem rfl i) (J.orderEmbOfFin_mem rfl j) hij)
  have himg : ∀ J : Finset (Fin n), ∀ x : Fin n → V,
      Finset.univ.image (x ∘ J.orderEmbOfFin rfl) = J.image x := fun J x => by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, J.orderEmbOfFin_mem rfl i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have : j ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by rw [hi]⟩
  have heq : (fun x : Fin n → V => F (Finset.univ.image x)) = Finset.univ.sup' hne g := by
    funext x
    rw [Finset.sup'_apply]
    refine le_antisymm ?_ (Finset.sup'_le hne _ fun J _ => ?_)
    · have hs : Set.SurjOn x Set.univ (Set.range x) := fun p ⟨i, hi⟩ => ⟨i, trivial, hi⟩
      obtain ⟨u, -, hu, hux⟩ := hs.exists_subset_injOn_image_eq
      refine Finset.le_sup'_of_le (fun J => g J x) (b := u.toFinset) (Finset.mem_univ _) ?_
      have hu' : Set.InjOn x (u.toFinset : Set (Fin n)) := by simpa using hu
      simp only [g, ite_eq_left hu']
      rw [← hFf _ _ (hemb _ x hu'), himg]
      apply le_of_eq; congr 1
      ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩
        have : x i ∈ x '' u := hux ▸ Set.mem_range_self i
        obtain ⟨j, hj, hji⟩ := this
        exact ⟨j, hj, hji⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, rfl⟩
    · simp only [g]
      split_ifs with hJ
      · rw [← hFf _ _ (hemb _ x hJ), himg]
        exact hmono _ _ (Finset.image_subset_image (Finset.subset_univ J))
      · exact h0 _
  rw [heq]
  refine Finset.measurable_sup' hne fun J _ => ?_
  have hset : MeasurableSet {x : Fin n → V | Set.InjOn x (J : Set (Fin n))} := by
    have : {x : Fin n → V | Set.InjOn x (J : Set (Fin n))} =
        ⋂ i ∈ J, ⋂ j ∈ J, {x : Fin n → V | x i = x j → i = j} := by
      ext x; simp [Set.InjOn]
    rw [this]
    refine Finset.measurableSet_biInter _ fun i _ => Finset.measurableSet_biInter _ fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · have : {x : Fin n → V | x i = x j → i = j} = {x | x i = x j}ᶜ := by ext x; simp [hij]
      rw [this]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  exact Measurable.ite hset ((hm _).comp (by fun_prop))
    measurable_const

variable {f s : V → ℝ} {B : ℝ}

instance isEmpty_fin_card_empty : IsEmpty (Fin (∅ : Finset V).card) := by
  rw [Finset.card_empty]; infer_instance

lemma trace_card_empty (A : Matrix (Fin (∅ : Finset V).card) (Fin (∅ : Finset V).card) ℝ) : A.trace = 0 := by
  rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]

lemma infoSet_empty : infoSet μ f s ∅ = 0 := by
  simp only [infoSet, infoFin]; rw [trace_card_empty, mul_zero]
lemma phiSet_empty : phiSet μ f s ∅ = 0 := by
  simp only [phiSet, phiFin]; rw [trace_card_empty]
lemma effSet_empty : effSet μ f s ∅ = 0 := by
  simp only [effSet, effFin, infoFin, traceFin]; rw [trace_card_empty, trace_card_empty]; simp

lemma infoSet_nonneg (H : DesignHyp μ f s B) (S : Finset V) : 0 ≤ infoSet μ f s S := by
  have := (infoSet_mono_sub H (Finset.empty_subset S)).1; rw [infoSet_empty] at this; linarith
lemma phiSet_nonneg (H : DesignHyp μ f s B) (S : Finset V) : 0 ≤ phiSet μ f s S := by
  have := (infoSet_mono_sub H (Finset.empty_subset S)).2.2.1; rw [phiSet_empty] at this; linarith
lemma effSet_nonneg (H : DesignHyp μ f s B) (S : Finset V) : 0 ≤ effSet μ f s S := by
  have := (effSet_mono_sub H (Finset.empty_subset S)).1; rw [effSet_empty] at this; linarith

theorem measurable_infoSet_image [DecidableEq V] (H : DesignHyp μ f s B) (n : ℕ) :
    Measurable fun x : Fin n → V => infoSet μ f s (Finset.univ.image x) :=
  measurable_image_of_mono _ (fun _ _ h => by linarith [(infoSet_mono_sub H h).1]) (infoSet_nonneg H)
    (fun k y => infoFin μ f s y) (fun _ y hy => (infoSet_image H y hy).1) (measurable_infoFin H) n

theorem measurable_phiSet_image [DecidableEq V] (H : DesignHyp μ f s B) (n : ℕ) :
    Measurable fun x : Fin n → V => phiSet μ f s (Finset.univ.image x) :=
  measurable_image_of_mono _ (fun _ _ h => by linarith [(infoSet_mono_sub H h).2.2.1]) (phiSet_nonneg H)
    (fun k y => phiFin μ f s y) (fun _ y hy => (infoSet_image H y hy).2.1) (measurable_phiFin H) n

theorem measurable_effSet_image [DecidableEq V] (H : DesignHyp μ f s B) (n : ℕ) :
    Measurable fun x : Fin n → V => effSet μ f s (Finset.univ.image x) :=
  measurable_image_of_mono _ (fun _ _ h => by linarith [(effSet_mono_sub H h).1]) (effSet_nonneg H)
    (fun k y => effFin μ f s y) (fun _ y hy => effSet_image H y hy) (measurable_effFin H) n

end GaussianLean
