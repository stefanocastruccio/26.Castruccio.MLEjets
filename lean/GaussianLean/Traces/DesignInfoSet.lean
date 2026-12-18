import GaussianLean.Traces.GramBessel
import GaussianLean.Matrices.GramIncrement

/-!
# The information of a design as a function of its point set

For a spectral density `f ≥ 0` (integrable) and a bounded score `s` (`|s| ≤ B`), the information of the points
`x_1, …, x_k` in direction `s` is `infoFin x = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` (`Σ = specCov x f`, `Σ̇ = specCov x (s f)`), and
`phiFin x = tr(Σ⁻¹ specCov x (s² f)) = ∫ s² dμ_T`. For a finite set `S`, `infoSet S` is `infoFin` of an enumeration.

* `infoFin_sub`: for injective `x` and a sub-design `x ∘ e` (`e` injective):
  `0 ≤ Z(x) - Z(x∘e) ≤ Φ(x) - Φ(x∘e) ≤ B²(m - k)` (library `gram_info_increment`, the update identity of `prop:random`);
* `infoSet_image`: `infoSet (image y) = infoFin y` for injective `y` (so `infoSet` is a function of the set);
* `infoSet_mono_sub`: `S ⊆ T ⇒ 0 ≤ Z(T) - Z(S) ≤ Φ(T) - Φ(S) ≤ B²(|T| - |S|)`;
* efficient information with a constant nuisance score (`s_τ ≡ 1`): `effFin x = Z - (tr Σ⁻¹Σ̇)²/(2k)`,
  `effFin_le` (`≤ Z_{s-c}` for every `c`), `effFin_eq` (`= Z_{s-c*}`, `c* = tr(Σ⁻¹Σ̇)/k`), `abs_traceFin_le`
  (`|c*| ≤ B`), `effSet_mono_sub`: `0 ≤ Z^eff(T) - Z^eff(S) ≤ 4B²(|T| - |S|)`;
* `measurable_infoSet_image`, `measurable_effSet_image`: `x ↦ Z(image x)` is measurable on `(Fin n → V)`.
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

/-! ### `specCov` as a function of the weight -/

lemma specCov_comp {m k : ℕ} (x : Fin m → V) (e : Fin k → Fin m) (w : V → ℝ) :
    specCov μ (x ∘ e) w = (specCov μ x w).submatrix e e := by
  ext i j; simp [specCov]

lemma specCov_const_mul {k : ℕ} (x : Fin k → V) (c : ℝ) (w : V → ℝ) :
    specCov μ x (fun ω => c * w ω) = c • specCov μ x w := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [specCov, of_apply]
  rw [← integral_const_mul]; congr 1; funext ω; ring

lemma specCov_sub' {k : ℕ} (x : Fin k → V) {w₁ w₂ : V → ℝ} (h₁ : Integrable w₁ μ) (h₂ : Integrable w₂ μ) :
    specCov μ x (fun ω => w₁ ω - w₂ ω) = specCov μ x w₁ - specCov μ x w₂ := by
  ext i j
  rw [Matrix.sub_apply]
  simp only [specCov, of_apply]
  have hb : ∀ w : V → ℝ, Integrable w μ → Integrable (fun ω => Real.cos ⟪ω, x i - x j⟫_ℝ * w ω) μ := fun w hw =>
    hw.bdd_mul (continuous_cos_inner _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
  rw [← integral_sub (hb _ h₁) (hb _ h₂)]; congr 1; funext ω; ring

/-- Monotonicity of the quadratic form of `specCov` in the weight. -/
lemma dot_specCov_le {k : ℕ} (x : Fin k → V) {w₁ w₂ : V → ℝ} (h₁ : Integrable w₁ μ) (h₂ : Integrable w₂ μ)
    (h : ∀ ω, w₁ ω ≤ w₂ ω) (a : Fin k → ℝ) :
    a ⬝ᵥ (specCov μ x w₁ *ᵥ a) ≤ a ⬝ᵥ (specCov μ x w₂ *ᵥ a) := by
  rw [dotProduct_specCov x a a h₁, dotProduct_specCov x a a h₂]
  set P : V → ℝ := fun ω => ∑ j, ∑ k, (a j * a k) * Real.cos ⟪ω, x j - x k⟫_ℝ
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => by
    simp only [P, sum_cos_sub]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hPb : ∀ ω, ‖P ω‖ ≤ ∑ j, ∑ k, |a j * a k| := fun ω => by
    refine (Real.norm_eq_abs _ ▸ Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hPm : AEStronglyMeasurable P μ :=
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_cos_inner _)).aestronglyMeasurable
  exact integral_mono (h₁.bdd_mul hPm (Filter.Eventually.of_forall hPb))
    (h₂.bdd_mul hPm (Filter.Eventually.of_forall hPb)) fun ω => mul_le_mul_of_nonneg_left (h ω) (hP0 ω)

/-! ### Hypotheses and the functionals -/

/-- Standing hypotheses: `f ≥ 0` integrable, `s` measurable with `|s| ≤ B`, and `Σ ≻ 0` for distinct points. -/
structure DesignHyp (μ : Measure V) (f s : V → ℝ) (B : ℝ) : Prop where
  f_nonneg : ∀ ω, 0 ≤ f ω
  f_int : Integrable f μ
  s_meas : AEStronglyMeasurable s μ
  s_bound : ∀ ω, |s ω| ≤ B
  posDef : ∀ {k : ℕ} (x : Fin k → V), Function.Injective x → (specCov μ x f).PosDef

namespace DesignHyp

variable {f s : V → ℝ} {B : ℝ}

lemma B_nonneg (H : DesignHyp μ f s B) : 0 ≤ B := (abs_nonneg _).trans (H.s_bound 0)

lemma int_sf (H : DesignHyp μ f s B) : Integrable (fun ω => s ω * f ω) μ :=
  H.f_int.bdd_mul H.s_meas (Filter.Eventually.of_forall fun ω => by simpa using H.s_bound ω)

lemma int_ssf (H : DesignHyp μ f s B) : Integrable (fun ω => s ω ^ 2 * f ω) μ :=
  H.f_int.bdd_mul (H.s_meas.pow 2) (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (H.s_bound ω) 2)

lemma int_cf (H : DesignHyp μ f s B) (c : ℝ) : Integrable (fun ω => c * f ω) μ := H.f_int.const_mul c

/-- The shifted score `s - c` satisfies the hypotheses with bound `B + |c|`. -/
lemma shift (H : DesignHyp μ f s B) (c : ℝ) : DesignHyp μ f (fun ω => s ω - c) (B + |c|) where
  f_nonneg := H.f_nonneg
  f_int := H.f_int
  s_meas := H.s_meas.sub aestronglyMeasurable_const
  s_bound ω := (abs_sub _ _).trans (by linarith [H.s_bound ω])
  posDef := H.posDef

end DesignHyp

/-- `vᵀI_Tv = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` for the points `x`. -/
def infoFin (μ : Measure V) (f s : V → ℝ) {k : ℕ} (x : Fin k → V) : ℝ :=
  (1 / 2 : ℝ) * ((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω * f ω) * (specCov μ x f)⁻¹ *
    specCov μ x (fun ω => s ω * f ω)).trace

/-- `Φ = tr(Σ⁻¹ specCov(s²f)) = ∫ s² dμ_T`. -/
def phiFin (μ : Measure V) (f s : V → ℝ) {k : ℕ} (x : Fin k → V) : ℝ :=
  ((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω ^ 2 * f ω)).trace

/-- `tr(Σ⁻¹Σ̇) = ∫ s dμ_T` (twice the cross information with a constant score). -/
def traceFin (μ : Measure V) (f s : V → ℝ) {k : ℕ} (x : Fin k → V) : ℝ :=
  ((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω * f ω)).trace

/-- Efficient information when the only nuisance score is constant (`s_τ ≡ 1`): `Z - (tr Σ⁻¹Σ̇)²/(2k)`. -/
def effFin (μ : Measure V) (f s : V → ℝ) {k : ℕ} (x : Fin k → V) : ℝ :=
  infoFin μ f s x - traceFin μ f s x ^ 2 / (2 * k)

/-- An enumeration of a finite set. -/
def enumF (S : Finset V) : Fin S.card → V := fun i => (S.equivFin.symm i : V)

lemma enumF_injective (S : Finset V) : Function.Injective (enumF S) := fun i j h =>
  S.equivFin.symm.injective (Subtype.ext h)

lemma enumF_mem (S : Finset V) (i : Fin S.card) : enumF S i ∈ S := (S.equivFin.symm i).2

def infoSet (μ : Measure V) (f s : V → ℝ) (S : Finset V) : ℝ := infoFin μ f s (enumF S)
def phiSet (μ : Measure V) (f s : V → ℝ) (S : Finset V) : ℝ := phiFin μ f s (enumF S)
def effSet (μ : Measure V) (f s : V → ℝ) (S : Finset V) : ℝ := effFin μ f s (enumF S)

variable {f s : V → ℝ} {B : ℝ}

/-! ### Sub-designs -/

/-- **Adding points** (matrix form of the update identity of `prop:random`). -/
theorem infoFin_sub (H : DesignHyp μ f s B) {m k : ℕ} (x : Fin m → V) (hx : Function.Injective x)
    (e : Fin k → Fin m) (he : Function.Injective e) :
    0 ≤ infoFin μ f s x - infoFin μ f s (x ∘ e) ∧
      infoFin μ f s x - infoFin μ f s (x ∘ e) ≤ phiFin μ f s x - phiFin μ f s (x ∘ e) ∧
      0 ≤ phiFin μ f s x - phiFin μ f s (x ∘ e) ∧
      phiFin μ f s x - phiFin μ f s (x ∘ e) ≤ B ^ 2 * (m - k) := by
  have h := gram_info_increment (specCov μ x f) (specCov μ x fun ω => s ω * f ω)
    (specCov μ x fun ω => s ω ^ 2 * f ω) (H.posDef x hx) (specCov_symm x _) (specCov_symm x _)
    (specCov_block_nonneg x H.f_nonneg H.f_int H.int_sf H.int_ssf) e he
  simp only [Fintype.card_fin] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hB : ∀ a : Fin m → ℝ, a ⬝ᵥ (specCov μ x (fun ω => s ω ^ 2 * f ω) *ᵥ a) ≤
      B ^ 2 * a ⬝ᵥ (specCov μ x f *ᵥ a) := fun a => by
    have := dot_specCov_le (μ := μ) x H.int_ssf (H.int_cf (B ^ 2)) (fun ω => by
      refine mul_le_mul_of_nonneg_right ?_ (H.f_nonneg ω)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.s_bound ω) 2) a
    rwa [specCov_const_mul, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  simp only [infoFin, phiFin, specCov_comp]
  exact ⟨h1, h2, h3, h4 _ hB⟩

/-- Two injective enumerations of the same set have the same information. -/
theorem infoFin_eq_of_range (H : DesignHyp μ f s B) {m k : ℕ} (x : Fin m → V) (y : Fin k → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (h : Set.range x = Set.range y) :
    infoFin μ f s x = infoFin μ f s y ∧ phiFin μ f s x = phiFin μ f s y ∧
      traceFin μ f s x = traceFin μ f s y ∧ m = k := by
  have hxy : ∀ i, ∃ j, y j = x i := fun i => by
    have : x i ∈ Set.range y := h ▸ Set.mem_range_self i
    exact this
  have hyx : ∀ j, ∃ i, x i = y j := fun j => by
    have : y j ∈ Set.range x := h ▸ Set.mem_range_self j
    exact this
  choose e he using hxy
  choose e' he' using hyx
  have hei : Function.Injective e := fun i i' hii => hx (by rw [← he i, ← he i', hii])
  have hei' : Function.Injective e' := fun j j' hjj => hy (by rw [← he' j, ← he' j', hjj])
  have hc : y ∘ e = x := funext he
  have hc' : x ∘ e' = y := funext he'
  have hmk : m = k := le_antisymm (by simpa using Fintype.card_le_of_injective e hei)
    (by simpa using Fintype.card_le_of_injective e' hei')
  have a1 := infoFin_sub H y hy e hei
  have a2 := infoFin_sub H x hx e' hei'
  rw [hc] at a1; rw [hc'] at a2
  refine ⟨by linarith [a1.1, a2.1], by linarith [a1.1, a2.1, a1.2.1, a2.2.1, a1.2.2.1, a2.2.2.1], ?_, hmk⟩
  -- the trace: `tr(Σ⁻¹Σ̇)` is invariant under the bijection `e`
  subst hmk
  have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨hei, rfl⟩
  set σ := Equiv.ofBijective e hbij
  have hxσ : x = y ∘ σ := hc.symm
  simp only [traceFin, hxσ, specCov_comp]
  change ((((specCov μ y f).submatrix σ σ)⁻¹ * (specCov μ y (fun ω => s ω * f ω)).submatrix σ σ)).trace = _
  rw [inv_submatrix_equiv, submatrix_mul_equiv, trace_submatrix_equiv]
  where
  trace_submatrix_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n ≃ Fin n) :
      (A.submatrix σ σ).trace = A.trace := by
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp σ (fun i => A i i)

theorem infoSet_image (H : DesignHyp μ f s B) [DecidableEq V] {k : ℕ} (y : Fin k → V)
    (hy : Function.Injective y) :
    infoSet μ f s (Finset.univ.image y) = infoFin μ f s y ∧ phiSet μ f s (Finset.univ.image y) = phiFin μ f s y ∧
      traceFin μ f s (enumF (Finset.univ.image y)) = traceFin μ f s y ∧ (Finset.univ.image y).card = k := by
  have hr : Set.range (enumF (Finset.univ.image y)) = Set.range y := by
    ext p; constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (enumF_mem _ i)
      exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      have hm : y j ∈ Finset.univ.image y := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact ⟨(Finset.univ.image y).equivFin ⟨y j, hm⟩, by simp [enumF]⟩
  exact infoFin_eq_of_range H _ y (enumF_injective _) hy hr

/-- **Monotonicity in the set**: `S ⊆ T ⇒ 0 ≤ Z(T) - Z(S) ≤ Φ(T) - Φ(S) ≤ B²(|T| - |S|)`. -/
theorem infoSet_mono_sub (H : DesignHyp μ f s B) {S T : Finset V} (hST : S ⊆ T) :
    0 ≤ infoSet μ f s T - infoSet μ f s S ∧ infoSet μ f s T - infoSet μ f s S ≤ phiSet μ f s T - phiSet μ f s S ∧
      0 ≤ phiSet μ f s T - phiSet μ f s S ∧
      phiSet μ f s T - phiSet μ f s S ≤ B ^ 2 * (T.card - S.card) := by
  set e : Fin S.card → Fin T.card := fun i => T.equivFin ⟨enumF S i, hST (enumF_mem S i)⟩
  have hce : enumF T ∘ e = enumF S := funext fun i => by simp [e, enumF]
  have hei : Function.Injective e := fun i j h => by
    have := congrArg (enumF T) h
    simp only [e, enumF, Equiv.symm_apply_apply] at this
    exact enumF_injective S this
  have h := infoFin_sub H (enumF T) (enumF_injective T) e hei
  rw [hce] at h
  exact h

/-! ### Efficient information with a constant nuisance score -/

lemma infoFin_shift (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) (c : ℝ) :
    infoFin μ f (fun ω => s ω - c) x = infoFin μ f s x - c * traceFin μ f s x + c ^ 2 * k / 2 := by
  have hdet : IsUnit (specCov μ x f).det := isUnit_iff_ne_zero.2 (H.posDef x hx).det_pos.ne'
  have e : specCov μ x (fun ω => (s ω - c) * f ω) = specCov μ x (fun ω => s ω * f ω) - c • specCov μ x f := by
    rw [← specCov_const_mul, ← specCov_sub' x H.int_sf (H.int_cf c)]
    congr 1; funext ω; ring
  have := efficient_quadratic (specCov μ x f) (specCov μ x fun ω => s ω * f ω) hdet c
  simp only [Fintype.card_fin] at this
  simp only [infoFin, traceFin, e]
  exact this

lemma traceFin_shift (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) (c : ℝ) :
    traceFin μ f (fun ω => s ω - c) x = traceFin μ f s x - c * k := by
  have hdet : IsUnit (specCov μ x f).det := isUnit_iff_ne_zero.2 (H.posDef x hx).det_pos.ne'
  have e : specCov μ x (fun ω => (s ω - c) * f ω) = specCov μ x (fun ω => s ω * f ω) - c • specCov μ x f := by
    rw [← specCov_const_mul, ← specCov_sub' x H.int_sf (H.int_cf c)]
    congr 1; funext ω; ring
  simp only [traceFin, e, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet, trace_sub, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul]

/-- `|tr(Σ⁻¹Σ̇)| ≤ Bk` (`|∫ s dμ_T| ≤ B μ_T(V)`), so the minimiser `c* = tr(Σ⁻¹Σ̇)/k` has `|c*| ≤ B`. -/
theorem abs_traceFin_le (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) :
    |traceFin μ f s x| ≤ B * k := by
  have hG := H.posDef x hx
  have hdet : IsUnit (specCov μ x f).det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * traceFin μ f s x ≤ B * k := by
    intro σ hσ
    have hY : (B • specCov μ x f - σ • specCov μ x (fun ω => s ω * f ω)).PosSemidef := by
      refine posSemidef_of_dot ?_ fun a => ?_
      · simp [transpose_sub, specCov_symm]
      have := dot_specCov_le (μ := μ) x ((H.int_sf).const_mul σ) (H.int_cf B) (fun ω => by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (H.f_nonneg ω)
        have := H.s_bound ω
        rcases hσ with rfl | rfl
        · linarith [le_abs_self (s ω)]
        · linarith [neg_abs_le (s ω)]) a
      rw [specCov_const_mul, specCov_const_mul, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul] at this
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      linarith
    have h := trace_mul_nonneg_of_posSemidef hG.inv.posSemidef hY
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
      Matrix.nonsing_inv_mul _ hdet, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at h
    simp only [traceFin]; linarith
  rw [abs_le]; constructor
  · linarith [key (-1) (Or.inr rfl)]
  · linarith [key 1 (Or.inl rfl)]

/-- The efficient information is at most `Z_{s-c}` for every `c`. -/
theorem effFin_le (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) (c : ℝ) :
    effFin μ f s x ≤ infoFin μ f (fun ω => s ω - c) x := by
  rw [infoFin_shift H x hx, effFin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [traceFin, Matrix.trace]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : traceFin μ f s x ^ 2 / (2 * k) = (traceFin μ f s x) ^ 2 / (2 * k) := rfl
  have key : 0 ≤ (c * k - traceFin μ f s x) ^ 2 / (2 * k) := by positivity
  have e : (c * k - traceFin μ f s x) ^ 2 / (2 * k) = c ^ 2 * k / 2 - c * traceFin μ f s x +
      traceFin μ f s x ^ 2 / (2 * k) := by field_simp; ring
  linarith

/-- ... with equality at `c* = tr(Σ⁻¹Σ̇)/k`. -/
theorem effFin_eq (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) :
    effFin μ f s x = infoFin μ f (fun ω => s ω - traceFin μ f s x / k) x := by
  rw [infoFin_shift H x hx, effFin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp; ring

/-- **Efficient information, adding points**: `0 ≤ Z^eff(x) - Z^eff(x∘e) ≤ 4B²(m - k)`, and
`Z^eff(x) - Z^eff(x∘e) ≤ Φ_{s-c'}(x) - Φ_{s-c'}(x∘e)` with `c'` the minimiser of the sub-design. -/
theorem effFin_sub (H : DesignHyp μ f s B) {m k : ℕ} (x : Fin m → V) (hx : Function.Injective x)
    (e : Fin k → Fin m) (he : Function.Injective e) :
    0 ≤ effFin μ f s x - effFin μ f s (x ∘ e) ∧
      effFin μ f s x - effFin μ f s (x ∘ e) ≤
        phiFin μ f (fun ω => s ω - traceFin μ f s (x ∘ e) / k) x -
          phiFin μ f (fun ω => s ω - traceFin μ f s (x ∘ e) / k) (x ∘ e) ∧
      effFin μ f s x - effFin μ f s (x ∘ e) ≤ 4 * B ^ 2 * (m - k) := by
  have hxe : Function.Injective (x ∘ e) := hx.comp he
  set c' := traceFin μ f s (x ∘ e) / k
  have hc' : |c'| ≤ B := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [c', hk, H.B_nonneg]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [abs_div, abs_of_pos hk', div_le_iff₀ hk']
    exact abs_traceFin_le H _ hxe
  set c := traceFin μ f s x / m
  have l1 := infoFin_sub (H.shift c) x hx e he
  have l2 := infoFin_sub (H.shift c') x hx e he
  have u1 := effFin_eq H x hx
  have u2 := effFin_eq H (x ∘ e) hxe
  have v1 := effFin_le H x hx c'
  have v2 := effFin_le H (x ∘ e) hxe c
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast (by simpa using Fintype.card_le_of_injective e he)
  have hB2 : (B + |c'|) ^ 2 ≤ 4 * B ^ 2 := by nlinarith [abs_nonneg c', H.B_nonneg]
  refine ⟨by linarith [l1.1], by linarith [l2.2.1], ?_⟩
  have := l2.2.2.2
  nlinarith [l2.2.1, mul_le_mul_of_nonneg_right hB2 (sub_nonneg.2 hkm)]

theorem effSet_mono_sub (H : DesignHyp μ f s B) {S T : Finset V} (hST : S ⊆ T) :
    0 ≤ effSet μ f s T - effSet μ f s S ∧ effSet μ f s T - effSet μ f s S ≤ 4 * B ^ 2 * (T.card - S.card) := by
  set e : Fin S.card → Fin T.card := fun i => T.equivFin ⟨enumF S i, hST (enumF_mem S i)⟩
  have hce : enumF T ∘ e = enumF S := funext fun i => by simp [e, enumF]
  have hei : Function.Injective e := fun i j h => by
    have := congrArg (enumF T) h
    simp only [e, enumF, Equiv.symm_apply_apply] at this
    exact enumF_injective S this
  have h := effFin_sub H (enumF T) (enumF_injective T) e hei
  rw [hce] at h
  exact ⟨h.1, h.2.2⟩

theorem effSet_image (H : DesignHyp μ f s B) [DecidableEq V] {k : ℕ} (y : Fin k → V)
    (hy : Function.Injective y) : effSet μ f s (Finset.univ.image y) = effFin μ f s y := by
  obtain ⟨h1, -, h3, h4⟩ := infoSet_image H y hy
  simp only [effSet, effFin, ← h1, infoSet, h3, h4]

end GaussianLean
