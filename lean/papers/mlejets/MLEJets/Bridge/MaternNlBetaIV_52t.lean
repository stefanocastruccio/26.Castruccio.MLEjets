import MLEJets.Bridge.MaternNlBetaReal_52t
import MLEJets.NlBetaQuWitnessGram
import MLEJets.LowerHilbert
import MLEJets.LowerPaper
import MLEJets.Bridge.P1CorVerifyGridWitnessFull

/-!
# `ass:nlbeta`(iv) for the Matérn `(τ, a, β)` family in every dimension `d ≥ 4`

Paper: `supp/part2.tex` l.546–566: `ass:nlbeta`(iv) ("identifiability near the truth") and its verification for
Matérn with `d ≥ 4`, where the range `a = α²` is a jet coordinate:
`ℓ = log(f_ϑ/f_{ϑ₀}) = (τᶜ−τᶜ₀) + (β−β₀)L_a − β₀(a−a₀)B̄`, `|ℓ| ≤ M` on `{|ω| ≤ K}`, and the normalised Gram matrix
of `1, L_a, B̄` has eigenvalues bounded away from zero.

The Matérn log spectral density, with the coordinates `ϑ = (τ, a, β)` (`ϑ 0 = τ`, `ϑ 1 = a`, `ϑ 2 = β`), is
`mEll ϑ ω = τ − β log(a + |ω|²)` (`f = e^τ(a+|ω|²)^{-β}`, `a = α²`, `β = ν + d/2`).

`Q^{(K)}` is written exactly as `NlBetaFamily.QK_52m` of the 52m package (`MLEJets/Bridge/NlBetaAss_52m.lean`) for
`iτ = 0`, `iβ = 2`, `γ ≡ 2` (the order of the range score `∂_a log f = −β/(a+|ω|²)`; `2 ≤ d/2` iff `d ≥ 4`):
`Q^{(K)}(ϑ) = Σₐ(ϑᶜₐ − ϑᶜ₀ₐ)²∫_{|ω|≤K}(m^{(K)}ₐ)²` with `τᶜ = τ − 2(β−β₀)log K`, `m_τ = 1`,
`m_β = 1 + |log((1+|ω|)/K)|`, `m_a = (1+|ω|)^{-2}`.

* **`matern_nearID_52t`**: for every `d ≥ 4`, `a₀ > 0`, `β₀ > 0` and every parameter set on which `a ∈ [a_l,a_u]`,
  `a_l > 0`, and `|τ − τ₀| ≤ T`: for every `C₀` there are `c, C₁ > 0` with, for all large `K` and every `ϑ` in the set
  with `|β−β₀| ≤ C₀/log K`, `c·Q^{(K)}(ϑ) − C₁ ≤ ∫_{|ω|≤K}(f_ϑ/f_{ϑ₀} − 1)²`. This is the `nearID` field of
  `NlBetaAss_52m` for the Matérn family (no bound on `β` is needed beyond the near condition).

Proof (the Gram argument in explicit form, `MaternNlBetaReal_52t`): along each ray `t = |ω|²`, the log-scale differences
`ℓ(2ω) − ℓ(ω)` and `ℓ(4ω) − 2ℓ(2ω) + ℓ(ω)` remove `1` and `1, L_a` (up to `O(t⁻¹)`), so on `R₀ ≤ |ω| ≤ K/4`
(`R₀² ≥ 14a_u`) `(β−β₀)² + β₀²(a−a₀)²|ω|⁻⁴ ≤ 8000(ℓ(ω)² + ℓ(2ω)² + ℓ(4ω)²)` (`key_real_52t`); integrating and
rescaling, `(β−β₀)²|A| + β₀²(a−a₀)²∫_A|ω|⁻⁴ ≤ 24000∫_{R₀≤|ω|≤K}ℓ²`. On the outer shell `K/2 ≤ |ω| ≤ K` (where
`|L_a| ≤ log 4`, `|B̄| ≤ 4/K²`) the constant `τᶜ − τᶜ₀` is read off. `|ℓ| ≤ M` on `{|ω| ≤ K}` gives
`(e^ℓ − 1)² ≥ e^{-2M}ℓ²`. Upper bounds of `Q^{(K)}`: `|B_K| = K^d|B₁|`, `∫_{|ω|≤K}(1+|ω|)^{-4} ≤ |B_{R₀}| + ∫_A|ω|⁻⁴
+ (4/K)⁴|B_K|` and `∫_{|ω|≤K}m_β² ≤ 6K∫_{|ω|≤K}(1+|ω|)⁻¹ = O(K^d)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1
open scoped Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The Matérn log spectral density and `Q^{(K)}` -/

/-- **Matérn log spectral density** in the coordinates `(τ, a, β)`: `log f = τ − β log(a + |ω|²)`. -/
def mEll (θ : Fin 3 → ℝ) (ω : E) : ℝ := θ 0 - θ 2 * Real.log (θ 1 + ‖ω‖ ^ 2)

/-- The coordinates centred at `K` (`centK_52m` with `iτ = 0`, `iβ = 2`). -/
def centK (K : ℝ) (θ0 θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => if a = 0 then θ a - 2 * (θ 2 - θ0 2) * Real.log K else θ a

/-- The envelopes of `Q^{(K)}` (`envK_52m` with `iτ = 0`, `iβ = 2`, `γ ≡ 2`). -/
def envK (K : ℝ) (a : Fin 3) (ω : E) : ℝ :=
  if a = 0 then 1 else if a = 2 then 1 + |Real.log ((1 + ‖ω‖) / K)| else GaussianLean.R1.wP 2 ω

/-- `Q^{(K)}(ϑ)` (`QK_52m` with `iτ = 0`, `iβ = 2`, `γ ≡ 2`). -/
def QK (K : ℝ) (θ0 θ : Fin 3 → ℝ) : ℝ :=
  ∑ a, (centK K θ0 θ a - centK K θ0 θ0 a) ^ 2 * ∫ ω in {ω : E | ‖ω‖ ≤ K}, envK K a ω ^ 2

lemma QK_eq (K : ℝ) (θ0 θ : Fin 3 → ℝ) :
    QK (d := d) K θ0 θ =
      (θ 0 - θ0 0 - 2 * (θ 2 - θ0 2) * Real.log K) ^ 2 * (∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 : ℝ)) +
      (θ 1 - θ0 1) ^ 2 * (∫ ω in {ω : E | ‖ω‖ ≤ K}, GaussianLean.R1.wP 2 ω ^ 2) +
      (θ 2 - θ0 2) ^ 2 * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 := by
  simp only [QK, Fin.sum_univ_three, centK, envK]
  simp only [Fin.isValue, ↓reduceIte, one_pow, Fin.reduceEq, sub_self, mul_zero, zero_mul, sub_zero]
  have e : θ 0 - 2 * (θ 2 - θ0 2) * Real.log K - θ0 0 = θ 0 - θ0 0 - 2 * (θ 2 - θ0 2) * Real.log K := by ring
  rw [e]

/-! ### Helpers -/

lemma continuous_log_add_sq {a : ℝ} (ha : 0 < a) : Continuous fun ω : E => Real.log (a + ‖ω‖ ^ 2) :=
  (continuous_const.add (continuous_norm.pow 2)).log fun ω => (add_pos_of_pos_of_nonneg ha (sq_nonneg _)).ne'

lemma continuous_mEll {θ : Fin 3 → ℝ} (ha : 0 < θ 1) : Continuous (mEll (d := d) θ) :=
  continuous_const.sub (continuous_const.mul (continuous_log_add_sq ha))

lemma mEll_smul (θ : Fin 3 → ℝ) (s : ℝ) (ω : E) :
    mEll θ (s • ω) = θ 0 - θ 2 * Real.log (θ 1 + s ^ 2 * ‖ω‖ ^ 2) := by
  simp only [mEll, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

lemma setBall_eq (K : ℝ) : {ω : E | ‖ω‖ ≤ K} = closedBall (0 : E) K := by
  ext ω; simp

lemma closedAnnulus_sub_ball {r1 r2 K : ℝ} (h : r2 ≤ K) :
    (closedAnnulus r1 r2 : Set E) ⊆ {ω : E | ‖ω‖ ≤ K} := fun ω hω => hω.2.trans h

lemma closedAnnulus_sub {r1 r2 s1 s2 : ℝ} (h1 : s1 ≤ r1) (h2 : r2 ≤ s2) :
    (closedAnnulus r1 r2 : Set E) ⊆ closedAnnulus s1 s2 := fun ω hω => ⟨h1.trans hω.1, hω.2.trans h2⟩

lemma isCompact_setBall (K : ℝ) : IsCompact {ω : E | ‖ω‖ ≤ K} := by
  rw [setBall_eq]; exact isCompact_closedBall _ _

lemma measurableSet_setBall (K : ℝ) : MeasurableSet {ω : E | ‖ω‖ ≤ K} := by
  rw [setBall_eq]; exact measurableSet_closedBall

/-- Integrating a pointwise bound `c + k·g ≤ F` over a set of finite measure. -/
lemma int_le_helper {S : Set E} (hS : MeasurableSet S) (hSf : volume S < ⊤) {g F : E → ℝ}
    (hg : IntegrableOn g S) (hF : IntegrableOn F S) {c k : ℝ} (h : ∀ ω ∈ S, c + k * g ω ≤ F ω) :
    c * volume.real S + k * ∫ ω in S, g ω ≤ ∫ ω in S, F ω := by
  have hc : IntegrableOn (fun _ : E => c) S := integrableOn_const hSf.ne
  have h1 : ∫ ω in S, (c + k * g ω) ≤ ∫ ω in S, F ω :=
    setIntegral_mono_on (hc.add (hg.const_mul k)) hF hS h
  rw [integral_add hc (hg.const_mul k), integral_const_mul, setIntegral_const, smul_eq_mul] at h1
  linarith

/-- `∫_{s ∪ t} f ≤ ∫_s f + ∫_t f` for `f ≥ 0`. -/
lemma setIntegral_union_le' {s t : Set E} {f : E → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hfs : IntegrableOn f s) (hft : IntegrableOn f t) :
    ∫ ω in s ∪ t, f ω ≤ (∫ ω in s, f ω) + ∫ ω in t, f ω := by
  rw [← integral_add_measure hfs hft]
  exact integral_mono_measure (Measure.restrict_union_le s t) (Eventually.of_forall hf0) (Integrable.add_measure hfs hft)


/-- `|log u − log v| ≤ |u − v|/m` for `u, v ≥ m > 0`. -/
lemma abs_log_sub_le {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hu0 : 0 < u := hm.trans_le hu
  have hv0 : 0 < v := hm.trans_le hv
  have h1 : Real.log u - Real.log v ≤ |u - v| / m := by
    rw [← Real.log_div hu0.ne' hv0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu0 hv0)).trans ?_
    rw [div_sub_one hv0.ne']
    calc (u - v) / v ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
      _ ≤ |u - v| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hv
  have h2 : Real.log v - Real.log u ≤ |u - v| / m := by
    rw [← Real.log_div hv0.ne' hu0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv0 hu0)).trans ?_
    rw [div_sub_one hu0.ne']
    calc (v - u) / u ≤ |u - v| / u := div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hu0.le
      _ ≤ |u - v| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hu
  rw [abs_le]; constructor <;> linarith

lemma integrableOn_cont_annulus {F : E → ℝ} (hF : Continuous F) (r1 r2 : ℝ) :
    IntegrableOn F (closedAnnulus r1 r2 : Set E) :=
  hF.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)

lemma integrableOn_cont_ball {F : E → ℝ} (hF : Continuous F) (K : ℝ) :
    IntegrableOn F {ω : E | ‖ω‖ ≤ K} :=
  hF.continuousOn.integrableOn_compact (isCompact_setBall K)

lemma integrableOn_inv_sq_sq {r1 r2 : ℝ} (hr : 0 < r1) :
    IntegrableOn (fun ω : E => 1 / (‖ω‖ ^ 2) ^ 2) (closedAnnulus r1 r2 : Set E) := by
  refine ContinuousOn.integrableOn_compact (closedAnnulus_isCompact _ _) ?_
  refine continuousOn_const.div ((continuous_norm.pow 2).pow 2).continuousOn fun ω hω => ?_
  have : 0 < ‖ω‖ := hr.trans_le hω.1
  show (‖ω‖ ^ 2) ^ 2 ≠ 0
  positivity

/-- **Rescaling**: `∫_{R₀≤|ω|≤K/4} F(sω) ≤ ∫_{R₀≤|ω|≤K} F` for `F ≥ 0` continuous, `1 ≤ s ≤ 4`. -/
lemma scale_int_le {F : E → ℝ} (hF : Continuous F) (hF0 : ∀ ω, 0 ≤ F ω) {s R0 K : ℝ} (hs : 1 ≤ s)
    (hs4 : s ≤ 4) (hK : 0 ≤ K) :
    ∫ ω in (closedAnnulus R0 (K / 4) : Set E), F (s • ω) ≤ ∫ ω in (closedAnnulus R0 K : Set E), F ω := by
  have hs0 : 0 < s := by linarith
  rw [Measure.setIntegral_comp_smul_of_pos volume F _ hs0, smul_eq_mul]
  have hsub : s • (closedAnnulus R0 (K / 4) : Set E) ⊆ closedAnnulus R0 K := by
    rintro y ⟨x, hx, rfl⟩
    have hn : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    refine ⟨?_, ?_⟩
    · rw [hn]; nlinarith [hx.1]
    · rw [hn]; nlinarith [hx.2]
  have h1 : ∫ ω in s • (closedAnnulus R0 (K / 4) : Set E), F ω ≤ ∫ ω in (closedAnnulus R0 K : Set E), F ω :=
    setIntegral_mono_set (integrableOn_cont_annulus hF _ _) (Eventually.of_forall hF0) (Eventually.of_forall fun x hx => hsub hx)
  have h2 : 0 ≤ ∫ ω in s • (closedAnnulus R0 (K / 4) : Set E), F ω := integral_nonneg hF0
  have h3 : (s ^ Module.finrank ℝ E)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  have h4 : 0 ≤ (s ^ Module.finrank ℝ E)⁻¹ := by positivity
  nlinarith

/-- `ℓ = log(f_ϑ/f_{ϑ₀})` along a ray, in the form of `key_real_52t`. -/
lemma ell_smul_eq (θ θ0 : Fin 3 → ℝ) (s : ℝ) (ω : E) :
    mEll θ (s • ω) - mEll θ0 (s • ω) = (θ 0 - θ0 0) - θ 2 * Real.log (θ 1 + s ^ 2 * ‖ω‖ ^ 2) +
      θ0 2 * Real.log (θ0 1 + s ^ 2 * ‖ω‖ ^ 2) := by
  rw [mEll_smul, mEll_smul]; ring

/-- **Step 1 (the ray argument, integrated)**: on `A = {R₀ ≤ |ω| ≤ K/4}`, `R₀² ≥ 14a_u`,
`(β−β₀)²|A| + β₀²(a−a₀)²∫_A|ω|⁻⁴ ≤ 24000∫_{R₀≤|ω|≤K}ℓ²`. -/
theorem ray_int_52t {θ θ0 : Fin 3 → ℝ} {au R0 K : ℝ} (ha : 0 < θ 1) (ha0 : 0 < θ0 1) (hau : θ 1 ≤ au)
    (ha0u : θ0 1 ≤ au) (hβ0 : 0 < θ0 2) (hR0 : 14 * au ≤ R0 ^ 2) (hR01 : 0 < R0) (hK : 0 ≤ K) :
    (θ 2 - θ0 2) ^ 2 * volume.real (closedAnnulus R0 (K / 4) : Set E) +
        θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 * ∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2 ≤
      24000 * ∫ ω in (closedAnnulus R0 K : Set E), (mEll θ ω - mEll θ0 ω) ^ 2 := by
  set A : Set E := closedAnnulus R0 (K / 4)
  set ℓ : E → ℝ := fun ω => mEll θ ω - mEll θ0 ω with hℓ
  have hℓc : Continuous ℓ := (continuous_mEll ha).sub (continuous_mEll ha0)
  have hsc : ∀ s : ℝ, Continuous fun ω : E => ℓ (s • ω) ^ 2 :=
    fun s => (hℓc.comp (continuous_const_smul s)).pow 2
  have hA : MeasurableSet A := closedAnnulus_measurableSet _ _
  have hAf : volume A < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
  have hpt : ∀ ω ∈ A, (θ 2 - θ0 2) ^ 2 + θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 * (1 / (‖ω‖ ^ 2) ^ 2) ≤
      8000 * (ℓ ((1 : ℝ) • ω) ^ 2 + ℓ ((2 : ℝ) • ω) ^ 2 + ℓ ((4 : ℝ) • ω) ^ 2) := by
    intro ω hω
    have hρ : R0 ≤ ‖ω‖ := hω.1
    have ht : 0 < ‖ω‖ ^ 2 := by have := hR01.trans_le hρ; positivity
    have htR : R0 ^ 2 ≤ ‖ω‖ ^ 2 := pow_le_pow_left₀ hR01.le hρ 2
    have key := key_real_52t (c := θ 0 - θ0 0) (β := θ 2) ha.le ha0.le (by linarith) (by linarith) ht hβ0
    simp only [hℓ, ell_smul_eq]
    rw [show (1 : ℝ) ^ 2 * ‖ω‖ ^ 2 = ‖ω‖ ^ 2 by ring, show (2 : ℝ) ^ 2 * ‖ω‖ ^ 2 = 4 * ‖ω‖ ^ 2 by ring,
      show (4 : ℝ) ^ 2 * ‖ω‖ ^ 2 = 16 * ‖ω‖ ^ 2 by ring]
    have e : θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 * (1 / (‖ω‖ ^ 2) ^ 2) = θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 / (‖ω‖ ^ 2) ^ 2 := by
      ring
    rw [e]; exact key
  have hint := int_le_helper hA hAf (integrableOn_inv_sq_sq hR01)
    (integrableOn_cont_annulus (continuous_const.mul (((hsc 1).add (hsc 2)).add (hsc 4))) R0 (K / 4)) hpt
  have hsplit : ∫ ω in A, 8000 * (ℓ ((1 : ℝ) • ω) ^ 2 + ℓ ((2 : ℝ) • ω) ^ 2 + ℓ ((4 : ℝ) • ω) ^ 2) =
      8000 * ((∫ ω in A, ℓ ((1 : ℝ) • ω) ^ 2) + (∫ ω in A, ℓ ((2 : ℝ) • ω) ^ 2) + ∫ ω in A, ℓ ((4 : ℝ) • ω) ^ 2) := by
    have i1 : IntegrableOn (fun ω => ℓ ((1 : ℝ) • ω) ^ 2) A := integrableOn_cont_annulus (hsc 1) _ _
    have i2 : IntegrableOn (fun ω => ℓ ((2 : ℝ) • ω) ^ 2) A := integrableOn_cont_annulus (hsc 2) _ _
    have i4 : IntegrableOn (fun ω => ℓ ((4 : ℝ) • ω) ^ 2) A := integrableOn_cont_annulus (hsc 4) _ _
    rw [integral_const_mul, integral_add _ i4, integral_add i1 i2]
    exact i1.add i2
  have hF2 : Continuous fun ω => ℓ ω ^ 2 := hℓc.pow 2
  have s1 := scale_int_le (R0 := R0) hF2 (fun ω => sq_nonneg _) (le_refl 1) (by norm_num) hK
  have s2 := scale_int_le (R0 := R0) hF2 (fun ω => sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2) (by norm_num) hK
  have s4 := scale_int_le (R0 := R0) hF2 (fun ω => sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4) le_rfl hK
  have hint' := le_trans hint (le_of_eq hsplit)
  simp only [ℓ, one_smul] at hint' s1 s2 s4 ⊢
  linarith

/-- **Step 2 (the outer shell)**: on `{K/2 ≤ |ω| ≤ K}`, `|L_a| ≤ log 4` and `|log(a+|ω|²) − log(a₀+|ω|²)| ≤
4|a−a₀|/K²`, so `(τᶜ−τᶜ₀)²|A_out| ≤ 3∫_{A_out}ℓ² + (3(log 4)²(β−β₀)² + 48β₀²(a−a₀)²/K⁴)|A_out|`. -/
theorem outer_int_52t {θ θ0 : Fin 3 → ℝ} {au K : ℝ} (ha : 0 < θ 1) (ha0 : 0 < θ0 1) (hau : θ 1 ≤ au)
    (ha0u : θ0 1 ≤ au) (hK : 1 ≤ K) (hKa : au ≤ K ^ 2) :
    (θ 0 - θ0 0 - 2 * (θ 2 - θ0 2) * Real.log K) ^ 2 * volume.real (closedAnnulus (K / 2) K : Set E) ≤
      3 * (∫ ω in (closedAnnulus (K / 2) K : Set E), (mEll θ ω - mEll θ0 ω) ^ 2) +
      (3 * Real.log 4 ^ 2 * (θ 2 - θ0 2) ^ 2 + 48 * θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 / K ^ 4) *
        volume.real (closedAnnulus (K / 2) K : Set E) := by
  set S : Set E := closedAnnulus (K / 2) K
  set x := θ 0 - θ0 0 - 2 * (θ 2 - θ0 2) * Real.log K
  set W := 3 * Real.log 4 ^ 2 * (θ 2 - θ0 2) ^ 2 + 48 * θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 / K ^ 4
  have hK0 : 0 < K := by linarith
  have hℓc : Continuous fun ω : E => (mEll θ ω - mEll θ0 ω) ^ 2 :=
    ((continuous_mEll ha).sub (continuous_mEll ha0)).pow 2
  have hS : MeasurableSet S := closedAnnulus_measurableSet _ _
  have hSf : volume S < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
  have hpt : ∀ ω ∈ S, (x ^ 2 - W) + 0 * (fun _ : E => (0 : ℝ)) ω ≤ 3 * (mEll θ ω - mEll θ0 ω) ^ 2 := by
    intro ω hω
    have hρ1 : K / 2 ≤ ‖ω‖ := hω.1
    have hρ2 : ‖ω‖ ≤ K := hω.2
    set t := ‖ω‖ ^ 2 with ht
    have ht1 : K ^ 2 / 4 ≤ t := by
      have := pow_le_pow_left₀ (by linarith) hρ1 2; rw [ht]; nlinarith
    have ht2 : t ≤ K ^ 2 := by rw [ht]; exact pow_le_pow_left₀ (norm_nonneg _) hρ2 2
    have hK2 : 0 < K ^ 2 / 4 := by positivity
    set F := Real.log (θ 1 + t)
    set F0 := Real.log (θ0 1 + t)
    have hlK : Real.log (K ^ 2) = 2 * Real.log K := by rw [Real.log_pow]; push_cast; ring
    have hl4 : Real.log (K ^ 2 / 4) = 2 * Real.log K - Real.log 4 := by
      rw [Real.log_div (by positivity) (by norm_num), hlK]
    have hl2 : Real.log (2 * K ^ 2) = Real.log 2 + 2 * Real.log K := by
      rw [Real.log_mul (by norm_num) (by positivity), hlK]
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hD : |2 * Real.log K - F| ≤ Real.log 4 := by
      have l1 : Real.log (K ^ 2 / 4) ≤ F := Real.log_le_log hK2 (by linarith)
      have l2 : F ≤ Real.log (2 * K ^ 2) := Real.log_le_log (by linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith
    have hFF : |F - F0| ≤ |θ 1 - θ0 1| / (K ^ 2 / 4) := by
      have := abs_log_sub_le hK2 (u := θ 1 + t) (v := θ0 1 + t) (by linarith) (by linarith)
      simpa [F, F0, show θ 1 + t - (θ0 1 + t) = θ 1 - θ0 1 by ring] using this
    have hx : x = (mEll θ ω - mEll θ0 ω) - (θ 2 - θ0 2) * (2 * Real.log K - F) + θ0 2 * (F - F0) := by
      simp only [x, mEll, F, F0, t]; ring
    have hD2 : (2 * Real.log K - F) ^ 2 ≤ Real.log 4 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have hFF2 : (F - F0) ^ 2 ≤ 16 * (θ 1 - θ0 1) ^ 2 / K ^ 4 := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hFF 2).trans (le_of_eq ?_)
      rw [div_pow, sq_abs]; field_simp; ring
    have h3 : x ^ 2 ≤ 3 * (mEll θ ω - mEll θ0 ω) ^ 2 + 3 * (θ 2 - θ0 2) ^ 2 * (2 * Real.log K - F) ^ 2 +
        3 * θ0 2 ^ 2 * (F - F0) ^ 2 := by
      rw [hx]
      nlinarith [sq_nonneg ((mEll θ ω - mEll θ0 ω) + (θ 2 - θ0 2) * (2 * Real.log K - F)),
        sq_nonneg ((mEll θ ω - mEll θ0 ω) - θ0 2 * (F - F0)),
        sq_nonneg ((θ 2 - θ0 2) * (2 * Real.log K - F) + θ0 2 * (F - F0))]
    have h4 : 3 * (θ 2 - θ0 2) ^ 2 * (2 * Real.log K - F) ^ 2 ≤ 3 * Real.log 4 ^ 2 * (θ 2 - θ0 2) ^ 2 := by
      nlinarith [sq_nonneg (θ 2 - θ0 2)]
    have h5 : 3 * θ0 2 ^ 2 * (F - F0) ^ 2 ≤ 48 * θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 / K ^ 4 := by
      have := mul_le_mul_of_nonneg_left hFF2 (by positivity : (0:ℝ) ≤ 3 * θ0 2 ^ 2)
      calc 3 * θ0 2 ^ 2 * (F - F0) ^ 2 ≤ 3 * θ0 2 ^ 2 * (16 * (θ 1 - θ0 1) ^ 2 / K ^ 4) := this
        _ = 48 * θ0 2 ^ 2 * (θ 1 - θ0 1) ^ 2 / K ^ 4 := by ring
    simp only [W, zero_mul, add_zero]
    linarith
  have h := int_le_helper (F := fun ω => 3 * (mEll θ ω - mEll θ0 ω) ^ 2) hS hSf (integrableOn_const hSf.ne)
    (integrableOn_cont_annulus (continuous_const.mul hℓc) _ _) hpt
  rw [integral_const_mul] at h
  simp only [zero_mul, add_zero] at h
  nlinarith [h]

/-- **Step 3 (boundedness of `ℓ` on the near region)**: `|ℓ| ≤ M` on `{|ω| ≤ K}` when `|β−β₀| ≤ C₀/log K`. -/
theorem ell_bound_52t {θ θ0 : Fin 3 → ℝ} {al au T C0 K : ℝ} (hal : 0 < al) (ha : al ≤ θ 1) (ha0 : al ≤ θ0 1)
    (hau : θ 1 ≤ au) (ha0u : θ0 1 ≤ au) (hβ0 : 0 < θ0 2) (hT : |θ 0 - θ0 0| ≤ T) (hK0 : 0 < K)
    (hK : 1 ≤ Real.log K) (hKa : au ≤ K ^ 2) (hβ : |θ 2 - θ0 2| ≤ C0 / Real.log K) (ω : E) (hω : ‖ω‖ ≤ K) :
    |mEll θ ω - mEll θ0 ω| ≤ T + |C0| * (|Real.log al| + Real.log 2 + 2) + θ0 2 * ((au - al) / al) := by
  set t := ‖ω‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have htK : t ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
  set F := Real.log (θ 1 + t)
  set F0 := Real.log (θ0 1 + t)
  have hlK0 : 0 < Real.log K := by linarith
  have hC0 : 0 ≤ C0 := by
    have := (abs_nonneg _).trans hβ
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hlK0))
  have hF : |F| ≤ |Real.log al| + Real.log 2 + 2 * Real.log K := by
    have l1 : Real.log al ≤ F := Real.log_le_log hal (by linarith)
    have l2 : F ≤ Real.log (2 * K ^ 2) := Real.log_le_log (by linarith) (by linarith)
    have hl2 : Real.log (2 * K ^ 2) = Real.log 2 + 2 * Real.log K := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log al)]
    · linarith [le_abs_self (Real.log al), abs_nonneg (Real.log al)]
  have hFF : |F - F0| ≤ (au - al) / al := by
    have := abs_log_sub_le hal (u := θ 1 + t) (v := θ0 1 + t) (by linarith) (by linarith)
    refine this.trans (div_le_div_of_nonneg_right ?_ hal.le)
    rw [show θ 1 + t - (θ0 1 + t) = θ 1 - θ0 1 by ring, abs_le]; constructor <;> linarith
  have he : mEll θ ω - mEll θ0 ω = (θ 0 - θ0 0) - (θ 2 - θ0 2) * F - θ0 2 * (F - F0) := by
    simp only [mEll, F, F0, t]; ring
  have hyF : |(θ 2 - θ0 2) * F| ≤ |C0| * (|Real.log al| + Real.log 2 + 2) := by
    rw [abs_mul, abs_of_nonneg hC0]
    have hp : 0 ≤ |Real.log al| + Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity
    calc |θ 2 - θ0 2| * |F| ≤ C0 / Real.log K * (|Real.log al| + Real.log 2 + 2 * Real.log K) :=
          mul_le_mul hβ hF (abs_nonneg _) (div_nonneg hC0 hlK0.le)
      _ = C0 * (|Real.log al| + Real.log 2) / Real.log K + 2 * C0 := by field_simp
      _ ≤ C0 * (|Real.log al| + Real.log 2) + 2 * C0 := by
          gcongr
          exact div_le_self (mul_nonneg hC0 hp) hK
      _ = C0 * (|Real.log al| + Real.log 2 + 2) := by ring
  have hbF : |θ0 2 * (F - F0)| ≤ θ0 2 * ((au - al) / al) := by
    rw [abs_mul, abs_of_pos hβ0]; exact mul_le_mul_of_nonneg_left hFF hβ0.le
  rw [he]
  calc |θ 0 - θ0 0 - (θ 2 - θ0 2) * F - θ0 2 * (F - F0)|
      ≤ |θ 0 - θ0 0| + |(θ 2 - θ0 2) * F| + |θ0 2 * (F - F0)| := by
        refine (abs_sub _ _).trans ?_; gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

/-- `(e^ℓ − 1)² ≥ e^{-2M}ℓ²` integrated over `{|ω| ≤ K}`. -/
theorem exp_int_lower_52t {θ θ0 : Fin 3 → ℝ} (ha : 0 < θ 1) (ha0 : 0 < θ0 1) {K M : ℝ}
    (hM : ∀ ω : E, ‖ω‖ ≤ K → |mEll θ ω - mEll θ0 ω| ≤ M) :
    Real.exp (-2 * M) * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (mEll θ ω - mEll θ0 ω) ^ 2 ≤
      ∫ ω in {ω : E | ‖ω‖ ≤ K}, (Real.exp (mEll θ ω - mEll θ0 ω) - 1) ^ 2 := by
  have hc : Continuous fun ω : E => mEll θ ω - mEll θ0 ω := (continuous_mEll ha).sub (continuous_mEll ha0)
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ (measurableSet_setBall K) fun ω hω => exp_sub_one_sq_ge (hM ω hω)
  · exact integrableOn_cont_ball (continuous_const.mul (hc.pow 2)) K
  · exact integrableOn_cont_ball ((Real.continuous_exp.comp hc).sub continuous_const |>.pow 2) K

/-! ### Volumes -/

lemma vol_setBall (hd : 0 < d) {K : ℝ} (hK : 0 ≤ K) :
    volume.real {ω : E | ‖ω‖ ≤ K} = K ^ d * volume.real (ball (0 : E) 1) := by
  rw [setBall_eq]
  simp only [Measure.real]
  rw [Measure.addHaar_closedBall _ _ hK, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hK d)]

lemma vol_ball_pos (hd : 0 < d) : 0 < volume.real (ball (0 : E) 1) := by
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- `|{r₁ ≤ |ω| ≤ r₂}| ≥ r₂^d|B₁|/2` when `2^d r₁^d ≤ r₂^d`, i.e. `2r₁ ≤ r₂`. -/
lemma vol_annulus_ge (hd : 0 < d) {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : 2 * r1 ≤ r2) :
    r2 ^ d * volume.real (ball (0 : E) 1) / 2 ≤ volume.real (closedAnnulus r1 r2 : Set E) := by
  rw [MLEJets.NlBeta.vol_closedAnnulus hd h1 (by linarith)]
  have hV := (vol_ball_pos (d := d) hd).le
  have hp : (2 * r1) ^ d ≤ r2 ^ d := pow_le_pow_left₀ (by linarith) h12 d
  have h2d : 2 ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hr : 2 * r1 ^ d ≤ r2 ^ d := by
    rw [mul_pow] at hp
    nlinarith [pow_nonneg h1 d]
  nlinarith [pow_nonneg h1 d]

lemma vol_annulus_le (hd : 0 < d) {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    volume.real (closedAnnulus r1 r2 : Set E) ≤ r2 ^ d * volume.real (ball (0 : E) 1) := by
  rw [MLEJets.NlBeta.vol_closedAnnulus hd h1 h12]
  have hV := (vol_ball_pos (d := d) hd).le
  nlinarith [pow_nonneg h1 d]

/-! ### Upper bounds of the `Q^{(K)}` integrals -/

lemma wP2_sq_eq (ω : E) : GaussianLean.R1.wP 2 ω ^ 2 = 1 / ((1 + ‖ω‖) ^ 2) ^ 2 := by
  unfold GaussianLean.R1.wP
  have h : 0 < 1 + ‖ω‖ := by positivity
  rw [Real.rpow_neg h.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

lemma continuous_wP2_sq : Continuous fun ω : E => 1 / ((1 + ‖ω‖) ^ 2) ^ 2 :=
  continuous_const.div ((continuous_const.add continuous_norm).pow 2 |>.pow 2) fun ω =>
    (pow_pos (pow_pos (by positivity : (0:ℝ) < 1 + ‖ω‖) 2) 2).ne'

/-- `∫_{|ω|≤K}(1+|ω|)^{-4} ≤ |B_{R₀}| + ∫_{R₀≤|ω|≤K/4}|ω|⁻⁴ + (4/K)⁴|B_K|`. -/
theorem int_wP2_le (hd : 0 < d) {R0 K : ℝ} (hR0 : 0 < R0) (hK : 0 < K) :
    ∫ ω in {ω : E | ‖ω‖ ≤ K}, GaussianLean.R1.wP 2 ω ^ 2 ≤
      volume.real {ω : E | ‖ω‖ ≤ R0} + (∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2) +
        (4 / K) ^ 4 * volume.real {ω : E | ‖ω‖ ≤ K} := by
  simp_rw [wP2_sq_eq]
  set f : E → ℝ := fun ω => 1 / ((1 + ‖ω‖) ^ 2) ^ 2
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by simp only [f]; positivity
  have hfc : Continuous f := continuous_wP2_sq
  set B0 : Set E := {ω | ‖ω‖ ≤ R0}
  set A1 : Set E := closedAnnulus R0 (K / 4)
  set A2 : Set E := closedAnnulus (K / 4) K
  have hsub : {ω : E | ‖ω‖ ≤ K} ⊆ B0 ∪ (A1 ∪ A2) := by
    intro ω hω
    by_cases h1 : ‖ω‖ ≤ R0
    · exact Or.inl h1
    · by_cases h2 : ‖ω‖ ≤ K / 4
      · exact Or.inr (Or.inl ⟨(not_le.1 h1).le, h2⟩)
      · exact Or.inr (Or.inr ⟨(not_le.1 h2).le, hω⟩)
  have iB0 : IntegrableOn f B0 := integrableOn_cont_ball hfc R0
  have iA1 : IntegrableOn f A1 := integrableOn_cont_annulus hfc _ _
  have iA2 : IntegrableOn f A2 := integrableOn_cont_annulus hfc _ _
  have step1 : ∫ ω in {ω : E | ‖ω‖ ≤ K}, f ω ≤ ∫ ω in B0 ∪ (A1 ∪ A2), f ω :=
    setIntegral_mono_set (iB0.union (iA1.union iA2)) (Eventually.of_forall hf0)
      (Eventually.of_forall fun x hx => hsub hx)
  have step2 := setIntegral_union_le' hf0 iB0 (iA1.union iA2)
  have step3 := setIntegral_union_le' hf0 iA1 iA2
  have hB0 : ∫ ω in B0, f ω ≤ volume.real B0 := by
    have : ∫ ω in B0, f ω ≤ ∫ ω in B0, (1 : ℝ) :=
      setIntegral_mono_on iB0 (integrableOn_const (isCompact_setBall R0).measure_lt_top.ne)
        (measurableSet_setBall R0) fun ω _ => by
          simp only [f]
          rw [div_le_one (by positivity)]
          have : 1 ≤ (1 + ‖ω‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg ω])
          nlinarith
    simpa using this
  have hA1 : ∫ ω in A1, f ω ≤ ∫ ω in A1, 1 / (‖ω‖ ^ 2) ^ 2 :=
    setIntegral_mono_on iA1 (integrableOn_inv_sq_sq hR0) (closedAnnulus_measurableSet _ _) fun ω hω => by
      have hρ : 0 < ‖ω‖ := hR0.trans_le hω.1
      simp only [f]
      apply one_div_le_one_div_of_le (by positivity)
      have : ‖ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 := pow_le_pow_left₀ hρ.le (by linarith) 2
      exact pow_le_pow_left₀ (by positivity) this 2
  have hA2 : ∫ ω in A2, f ω ≤ (4 / K) ^ 4 * volume.real {ω : E | ‖ω‖ ≤ K} := by
    have hA2f : volume A2 < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
    have : ∫ ω in A2, f ω ≤ ∫ ω in A2, (4 / K) ^ 4 :=
      setIntegral_mono_on iA2 (integrableOn_const hA2f.ne) (closedAnnulus_measurableSet _ _) fun ω hω => by
        have hρ : K / 4 ≤ ‖ω‖ := hω.1
        simp only [f]
        rw [div_le_iff₀ (by positivity)]
        have h1 : K / 4 ≤ 1 + ‖ω‖ := by linarith
        have h2 : (K / 4) ^ 4 ≤ ((1 + ‖ω‖) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (4 / K) ^ 4 * (K / 4) ^ 4 = 1 := by
          rw [← mul_pow]; field_simp
        nlinarith [pow_pos (show (0:ℝ) < 4 / K by positivity) 4]
    rw [setIntegral_const, smul_eq_mul] at this
    have hv : volume.real A2 ≤ volume.real {ω : E | ‖ω‖ ≤ K} :=
      measureReal_mono (fun ω hω => hω.2) (isCompact_setBall K).measure_lt_top.ne
    nlinarith [pow_pos (show (0:ℝ) < 4 / K by positivity) 4]
  linarith

/-- `(1 + |log u|)² ≤ 6/u` for `0 < u ≤ 2`. -/
lemma one_add_abs_log_sq_le {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) : (1 + |Real.log u|) ^ 2 ≤ 6 / u := by
  rcases le_or_gt 1 u with h1 | h1
  · have hl : 0 ≤ Real.log u := Real.log_nonneg h1
    have hl2 : Real.log u ≤ Real.log 2 := Real.log_le_log hu hu2
    have h7 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
    rw [abs_of_nonneg hl]
    have : (1 + Real.log u) ^ 2 ≤ 2.89 := by nlinarith
    rw [le_div_iff₀ hu]; nlinarith
  · have hl : Real.log u < 0 := Real.log_neg hu h1
    rw [abs_of_neg hl]
    set v := -Real.log u
    have hv : 0 ≤ v := by simp only [v]; linarith
    have hev : Real.exp v = 1 / u := by
      simp only [v]; rw [Real.exp_neg, Real.exp_log hu, one_div]
    have h1' : 1 + v / 2 ≤ Real.exp (v / 2) := by have := Real.add_one_le_exp (v / 2); linarith
    have h2 : Real.exp (v / 2) ^ 2 = Real.exp v := by rw [← Real.exp_natCast_mul]; ring_nf
    have h3 : (1 + v) ^ 2 ≤ 4 * Real.exp v := by
      rw [← h2]; nlinarith
    rw [hev] at h3
    have : 4 * (1 / u) ≤ 6 / u := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hu.le
    linarith

/-- `∫_{|ω|≤K}(1 + |log((1+|ω|)/K)|)² ≤ 6K(|B₁| + V_d2^dK^{d−1}/(d−1))` for `d ≥ 2`, `K ≥ 1`. -/
theorem int_envβ_le (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤
      6 * K * (volume.real {ω : E | ‖ω‖ ≤ 1} +
        MLEJets.Part1Lower.Vd d * 2 ^ d * K ^ ((d : ℝ) - 1) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have hK0 : 0 < K := by linarith
  set g : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-(1 : ℝ))
  have hg : ∀ ω : E, g ω = 1 / (1 + ‖ω‖) := fun ω => by
    simp only [g]; rw [Real.rpow_neg_one, one_div]
  have hgc : Continuous g := by
    have : g = fun ω => 1 / (1 + ‖ω‖) := funext hg
    rw [this]
    exact continuous_const.div (continuous_const.add continuous_norm) fun ω =>
      (by positivity : (0:ℝ) < 1 + ‖ω‖).ne'
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => by rw [hg]; positivity
  have hcEnv : Continuous fun ω : E => (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 :=
    (continuous_const.add ((Real.continuousOn_log.comp_continuous
      ((continuous_const.add continuous_norm).div_const K) fun ω => by
        have : 0 < (1 + ‖ω‖) / K := by positivity
        exact this.ne').abs)).pow 2
  have step1 : ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤
      ∫ ω in {ω : E | ‖ω‖ ≤ K}, 6 * K * g ω := by
    refine setIntegral_mono_on (integrableOn_cont_ball hcEnv K)
      (integrableOn_cont_ball (continuous_const.mul hgc) K) (measurableSet_setBall K) fun ω hω => ?_
    have hω' : ‖ω‖ ≤ K := hω
    have hu : 0 < (1 + ‖ω‖) / K := by positivity
    have hu2 : (1 + ‖ω‖) / K ≤ 2 := by rw [div_le_iff₀ hK0]; linarith
    refine (one_add_abs_log_sq_le hu hu2).trans (le_of_eq ?_)
    rw [hg]; field_simp
  rw [integral_const_mul] at step1
  have hsub : {ω : E | ‖ω‖ ≤ K} ⊆ {ω : E | ‖ω‖ ≤ 1} ∪ closedAnnulus 1 K := by
    intro ω hω
    by_cases h : ‖ω‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr ⟨(not_le.1 h).le, hω⟩
  have i1 : IntegrableOn g {ω : E | ‖ω‖ ≤ 1} := integrableOn_cont_ball hgc 1
  have i2 : IntegrableOn g (closedAnnulus 1 K : Set E) := integrableOn_cont_annulus hgc _ _
  have s2 : ∫ ω in {ω : E | ‖ω‖ ≤ K}, g ω ≤ ∫ ω in {ω : E | ‖ω‖ ≤ 1} ∪ closedAnnulus 1 K, g ω :=
    setIntegral_mono_set (i1.union i2) (Eventually.of_forall hg0) (Eventually.of_forall fun x hx => hsub hx)
  have s3 := setIntegral_union_le' hg0 i1 i2
  have s4 : ∫ ω in {ω : E | ‖ω‖ ≤ 1}, g ω ≤ volume.real {ω : E | ‖ω‖ ≤ 1} := by
    have : ∫ ω in {ω : E | ‖ω‖ ≤ 1}, g ω ≤ ∫ ω in {ω : E | ‖ω‖ ≤ 1}, (1 : ℝ) :=
      setIntegral_mono_on i1 (integrableOn_const (isCompact_setBall 1).measure_lt_top.ne)
        (measurableSet_setBall 1) fun ω _ => by
          rw [hg, div_le_one (by positivity)]; linarith [norm_nonneg ω]
    simpa using this
  have s5 := MLEJets.Part1Lower.integral_wpow_annulus_le_pow hd0 (p := 1) zero_le_one
    (by exact_mod_cast (show 1 < d by omega)) hK
  have hsum : ∫ ω in {ω : E | ‖ω‖ ≤ K}, g ω ≤ volume.real {ω : E | ‖ω‖ ≤ 1} +
      MLEJets.Part1Lower.Vd d * 2 ^ d * K ^ ((d : ℝ) - 1) / ((d : ℝ) - 1) := by
    simp only [g] at s2 s3 s4 ⊢; linarith
  have h6K : 0 ≤ 6 * K := by linarith
  exact step1.trans (mul_le_mul_of_nonneg_left hsum h6K)

/-- `∫_{R₀≤|ω|≤K/4}|ω|⁻⁴ ≥ (4/K)⁴|{K/8 ≤ |ω| ≤ K/4}|` for `R₀ ≤ K/8`. -/
theorem J_lower (hd : 0 < d) {R0 K : ℝ} (hR0 : 0 < R0) (hRK : R0 ≤ K / 8) :
    (4 / K) ^ 4 * volume.real (closedAnnulus (K / 8) (K / 4) : Set E) ≤
      ∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2 := by
  have hK : 0 < K := by linarith
  have hsub : (closedAnnulus (K / 8) (K / 4) : Set E) ⊆ closedAnnulus R0 (K / 4) :=
    closedAnnulus_sub hRK le_rfl
  have hf0 : ∀ ω ∈ (closedAnnulus R0 (K / 4) : Set E), 0 ≤ 1 / (‖ω‖ ^ 2) ^ 2 := fun ω _ => by positivity
  have h1 : ∫ ω in (closedAnnulus (K / 8) (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2 ≤
      ∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2 :=
    setIntegral_mono_set (integrableOn_inv_sq_sq hR0)
      (by
        rw [EventuallyLE, ae_restrict_iff' (closedAnnulus_measurableSet _ _)]
        exact Eventually.of_forall fun ω hω => by simp only [Pi.zero_apply]; positivity)
      (Eventually.of_forall fun x hx => hsub hx)
  have hAf : volume (closedAnnulus (K / 8) (K / 4) : Set E) < ⊤ :=
    (closedAnnulus_isCompact _ _).measure_lt_top
  have h2 : ∫ ω in (closedAnnulus (K / 8) (K / 4) : Set E), (4 / K) ^ 4 ≤
      ∫ ω in (closedAnnulus (K / 8) (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2 :=
    setIntegral_mono_on (integrableOn_const hAf.ne) (integrableOn_inv_sq_sq (by positivity))
      (closedAnnulus_measurableSet _ _) fun ω hω => by
        have hρ1 : K / 8 ≤ ‖ω‖ := hω.1
        have hρ2 : ‖ω‖ ≤ K / 4 := hω.2
        have hρ : 0 < ‖ω‖ := by linarith
        rw [le_div_iff₀ (by positivity)]
        have h4 : (‖ω‖ ^ 2) ^ 2 ≤ (K / 4) ^ 4 := by
          rw [← pow_mul]; exact pow_le_pow_left₀ hρ.le hρ2 4
        have h3 : (4 / K) ^ 4 * (K / 4) ^ 4 = 1 := by
          rw [← mul_pow]; field_simp
        nlinarith [pow_pos (show (0:ℝ) < 4 / K by positivity) 4]
  rw [setIntegral_const, smul_eq_mul] at h2
  linarith

/-! ### `ass:nlbeta`(iv) for Matérn, `d ≥ 4` -/

set_option maxHeartbeats 1600000 in
/-- **`ass:nlbeta`(iv) for the Matérn `(τ, a, β)` family, every `d ≥ 4`** (`supp/part2.tex` l.551–553, verified
l.556–566): for every `C₀` there are `c, C₁ > 0` such that for all large `K` and every `ϑ` of the parameter set with
`|β − β₀| ≤ C₀/log K`, `c·Q^{(K)}(ϑ) − C₁ ≤ ∫_{|ω|≤K}(f_ϑ/f_{ϑ₀} − 1)²`. The parameter set only needs the range in
`[a_l, a_u]`, `a_l > 0`, and `|τ − τ₀| ≤ T` (the paper's compact box `Θ` gives both). -/
theorem matern_nearID_52t (hd : 4 ≤ d) {θ0 : Fin 3 → ℝ} {Θ : Set (Fin 3 → ℝ)} {al au T : ℝ} (hal : 0 < al)
    (hβ0 : 0 < θ0 2) (ha0 : al ≤ θ0 1 ∧ θ0 1 ≤ au)
    (hΘ : ∀ θ ∈ Θ, al ≤ θ 1 ∧ θ 1 ≤ au ∧ |θ 0 - θ0 0| ≤ T) :
    ∀ C0 : ℝ, ∃ c' C1 : ℝ, 0 < c' ∧ 0 < C1 ∧ ∀ᶠ K in atTop, ∀ θ ∈ Θ, |θ 2 - θ0 2| ≤ C0 / Real.log K →
      c' * QK (d := d) K θ0 θ - C1 ≤
        ∫ ω in {ω : E | ‖ω‖ ≤ K}, (Real.exp (mEll θ ω - mEll θ0 ω) - 1) ^ 2 := by
  intro C0
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hau : 0 < au := hal.trans_le (ha0.1.trans ha0.2)
  set b := θ0 2
  set R0 : ℝ := 1 + 14 * au with hR0def
  have hR01 : 1 ≤ R0 := by linarith
  have hR0 : 14 * au ≤ R0 ^ 2 := by nlinarith
  set M := T + |C0| * (|Real.log al| + Real.log 2 + 2) + b * ((au - al) / al)
  set V := volume.real (ball (0 : E) 1) with hVdef
  have hV : 0 < V := vol_ball_pos hd0
  set c4 : ℝ := (4 : ℝ) ^ d
  have hc4 : 0 < c4 := by positivity
  set Vb1 := volume.real {ω : E | ‖ω‖ ≤ 1}
  have hVb1 : 0 ≤ Vb1 := measureReal_nonneg
  set VR0 := volume.real {ω : E | ‖ω‖ ≤ R0}
  have hVR0 : 0 ≤ VR0 := measureReal_nonneg
  set Cb := 6 * (Vb1 + MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1))
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hCb : 0 ≤ Cb := by
    have := MLEJets.Part1Lower.Vd_nonneg d; positivity
  set CY := 48000 * c4 / V
  set CZ := 24000 / b ^ 2
  set CQ := 6 + 6 * Real.log 4 ^ 2 * V * CY + 96 * b ^ 2 * (2 * c4 * CZ) / 256 + CZ + 2 * c4 * CZ + Cb * CY
  have hCY : 0 ≤ CY := by positivity
  have hCZ : 0 ≤ CZ := by positivity
  have hCQ : 0 < CQ := by
    have : 0 ≤ Real.log 4 ^ 2 := sq_nonneg _
    positivity
  refine ⟨Real.exp (-2 * M) / CQ, Real.exp (-2 * M) * ((au - al) ^ 2 * VR0) / CQ + 1, by positivity,
    by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (8 * R0) 3)] with K hKmax
  intro θ hθ hβ
  obtain ⟨ha, hau', hT⟩ := hΘ θ hθ
  have hK8 : 8 * R0 ≤ K := (le_max_left _ _).trans hKmax
  have hK3 : 3 ≤ K := (le_max_right _ _).trans hKmax
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK : 1 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le hK0]
    have := Real.exp_one_lt_d9; linarith
  have hKa : au ≤ K ^ 2 := by nlinarith
  have hθa : 0 < θ 1 := hal.trans_le ha
  have hθ0a : 0 < θ0 1 := hal.trans_le ha0.1
  set Y := (θ 2 - θ0 2) ^ 2
  set Z := (θ 1 - θ0 1) ^ 2
  set X := (θ 0 - θ0 0 - 2 * (θ 2 - θ0 2) * Real.log K) ^ 2
  have hY : 0 ≤ Y := sq_nonneg _
  have hZ : 0 ≤ Z := sq_nonneg _
  have hX : 0 ≤ X := sq_nonneg _
  have hZb : Z ≤ (au - al) ^ 2 := by
    have h1 : |θ 1 - θ0 1| ≤ au - al := by rw [abs_le]; constructor <;> linarith [ha0.1, ha0.2]
    calc Z = |θ 1 - θ0 1| ^ 2 := (sq_abs _).symm
      _ ≤ (au - al) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  set G := ∫ ω in (closedAnnulus R0 K : Set E), (mEll θ ω - mEll θ0 ω) ^ 2
  set J := ∫ ω in (closedAnnulus R0 (K / 4) : Set E), 1 / (‖ω‖ ^ 2) ^ 2
  have hJ0 : 0 ≤ J := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => by positivity
  have hG0 : 0 ≤ G := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
  -- Step 1
  have h1 := ray_int_52t (d := d) hθa hθ0a hau' ha0.2 hβ0 hR0 (by linarith) hK0.le
  -- Step 2
  have h2 := outer_int_52t (d := d) (θ := θ) (θ0 := θ0) hθa hθ0a hau' ha0.2 hK1 hKa
  have hGout : ∫ ω in (closedAnnulus (K / 2) K : Set E), (mEll θ ω - mEll θ0 ω) ^ 2 ≤ G :=
    setIntegral_mono_set (integrableOn_cont_annulus (((continuous_mEll hθa).sub (continuous_mEll hθ0a)).pow 2) _ _)
      (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall fun x hx => (closedAnnulus_sub (d := d) (by linarith) le_rfl) hx)
  -- volumes
  have hKd : 0 < K ^ d := by positivity
  have hK4d : (K / 4) ^ d = K ^ d / c4 := div_pow K 4 d
  have hA : K ^ d * V / (2 * c4) ≤ volume.real (closedAnnulus R0 (K / 4) : Set E) := by
    have := vol_annulus_ge (d := d) hd0 (r1 := R0) (r2 := K / 4) (by linarith) (by linarith)
    rw [hK4d] at this
    calc K ^ d * V / (2 * c4) = K ^ d / c4 * V / 2 := by field_simp
      _ ≤ _ := this
  have hAout1 : K ^ d * V / 2 ≤ volume.real (closedAnnulus (K / 2) K : Set E) :=
    vol_annulus_ge (d := d) hd0 (by linarith) (by linarith)
  have hAout2 : volume.real (closedAnnulus (K / 2) K : Set E) ≤ K ^ d * V :=
    vol_annulus_le (d := d) hd0 (by linarith) (by linarith)
  have hJl : (4 / K) ^ 4 * (K ^ d * V) ≤ 2 * c4 * J := by
    have h := J_lower (d := d) hd0 (R0 := R0) (K := K) (by linarith) (by linarith)
    have hv := vol_annulus_ge (d := d) hd0 (r1 := K / 8) (r2 := K / 4) (by linarith) (by linarith)
    rw [hK4d] at hv
    have h4 : 0 < (4 / K) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hv h4.le
    have e : (4 / K) ^ 4 * (K ^ d * V) = 2 * c4 * ((4 / K) ^ 4 * (K ^ d / c4 * V / 2)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (this.trans h) (by positivity)
  -- (a1), (a2)
  have hb2 : 0 < b ^ 2 := by positivity
  have hYA : Y * volume.real (closedAnnulus R0 (K / 4) : Set E) ≤ 24000 * G := by
    have : 0 ≤ b ^ 2 * Z * J := by positivity
    linarith
  have hZJ' : b ^ 2 * (Z * J) ≤ 24000 * G := by
    have : 0 ≤ Y * volume.real (closedAnnulus R0 (K / 4) : Set E) :=
      mul_nonneg hY measureReal_nonneg
    nlinarith
  have a2 : Z * J ≤ CZ * G := by
    simp only [CZ]; rw [div_mul_eq_mul_div, le_div_iff₀ hb2]; linarith
  have a1 : Y * K ^ d ≤ CY * G := by
    have h := mul_le_mul_of_nonneg_left hA hY
    have e : Y * (K ^ d * V / (2 * c4)) = Y * K ^ d * (V / (2 * c4)) := by ring
    rw [e] at h
    have hp : 0 < V / (2 * c4) := by positivity
    have : Y * K ^ d ≤ 24000 * G / (V / (2 * c4)) := by rw [le_div_iff₀ hp]; linarith
    calc Y * K ^ d ≤ 24000 * G / (V / (2 * c4)) := this
      _ = CY * G := by simp only [CY]; field_simp; ring
  -- (a3)
  have a3 : Z * ((4 / K) ^ 4 * (K ^ d * V)) ≤ 2 * c4 * CZ * G := by
    calc Z * ((4 / K) ^ 4 * (K ^ d * V)) ≤ Z * (2 * c4 * J) := mul_le_mul_of_nonneg_left hJl hZ
      _ = 2 * c4 * (Z * J) := by ring
      _ ≤ 2 * c4 * (CZ * G) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = 2 * c4 * CZ * G := by ring
  -- (a4)
  have a4 : X * (K ^ d * V) ≤ 6 * G + 6 * Real.log 4 ^ 2 * V * (Y * K ^ d) +
      96 * b ^ 2 * (Z * ((4 / K) ^ 4 * (K ^ d * V))) / 256 := by
    set Ao := volume.real (closedAnnulus (K / 2) K : Set E)
    have e1 : X * (K ^ d * V) ≤ 2 * (X * Ao) := by nlinarith
    have e2 : (3 * Real.log 4 ^ 2 * Y + 48 * b ^ 2 * Z / K ^ 4) * Ao ≤
        (3 * Real.log 4 ^ 2 * Y + 48 * b ^ 2 * Z / K ^ 4) * (K ^ d * V) :=
      mul_le_mul_of_nonneg_left hAout2 (by positivity)
    have e3 : (3 * Real.log 4 ^ 2 * Y + 48 * b ^ 2 * Z / K ^ 4) * (K ^ d * V) =
        3 * Real.log 4 ^ 2 * V * (Y * K ^ d) + 48 * b ^ 2 * (Z * ((4 / K) ^ 4 * (K ^ d * V))) / 256 := by
      field_simp; ring
    linarith
  -- the `Q` integrals
  have hQ := QK_eq (d := d) K θ0 θ
  have hq1 : ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 : ℝ) = K ^ d * V := by
    rw [setIntegral_const, smul_eq_mul, mul_one, vol_setBall hd0 hK0.le]
  have hq2 := int_wP2_le (d := d) hd0 (R0 := R0) (K := K) (by linarith) hK0
  rw [vol_setBall hd0 hK0.le] at hq2
  have hq3 := int_envβ_le (d := d) hd2 hK1
  have hq3' : ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤ Cb * K ^ d := by
    refine hq3.trans (le_of_eq_of_le rfl ?_)
    have hKK : K * K ^ ((d : ℝ) - 1) = K ^ d := by
      rw [Real.rpow_sub hK0, Real.rpow_one, Real.rpow_natCast]; field_simp
    have hKd' : K ≤ K ^ d := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ d := pow_le_pow_right₀ hK1 (by omega)
    have hVd := MLEJets.Part1Lower.Vd_nonneg d
    have e : 6 * K * (Vb1 + MLEJets.Part1Lower.Vd d * 2 ^ d * K ^ ((d : ℝ) - 1) / ((d : ℝ) - 1)) =
        6 * Vb1 * K + 6 * (MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1)) * (K * K ^ ((d : ℝ) - 1)) := by
      ring
    rw [e, hKK]
    simp only [Cb]
    have : 0 ≤ MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1) := by positivity
    nlinarith
  have hQb : QK (d := d) K θ0 θ ≤ CQ * G + Z * VR0 := by
    rw [hQ, hq1]
    have t2 := mul_le_mul_of_nonneg_left hq2 hZ
    have t3 := mul_le_mul_of_nonneg_left hq3' hY
    have t3' : Y * (Cb * K ^ d) ≤ Cb * (CY * G) := by
      rw [show Y * (Cb * K ^ d) = Cb * (Y * K ^ d) by ring]
      exact mul_le_mul_of_nonneg_left a1 hCb
    have t4 : 6 * Real.log 4 ^ 2 * V * (Y * K ^ d) ≤ 6 * Real.log 4 ^ 2 * V * (CY * G) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have t5 : 96 * b ^ 2 * (Z * ((4 / K) ^ 4 * (K ^ d * V))) / 256 ≤ 96 * b ^ 2 * (2 * c4 * CZ * G) / 256 := by
      gcongr
    have e : Z * (VR0 + J + (4 / K) ^ 4 * (K ^ d * V)) = Z * VR0 + Z * J + Z * ((4 / K) ^ 4 * (K ^ d * V)) := by
      ring
    rw [e] at t2
    have key : X * (K ^ d * V) + Z * (∫ ω in {ω : E | ‖ω‖ ≤ K}, GaussianLean.R1.wP 2 ω ^ 2) +
        Y * (∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2) ≤
        6 * G + 6 * Real.log 4 ^ 2 * V * (CY * G) + 96 * b ^ 2 * (2 * c4 * CZ * G) / 256 + Z * VR0 +
          CZ * G + 2 * c4 * CZ * G + Cb * (CY * G) := by
      linarith
    refine key.trans (le_of_eq ?_)
    simp only [CQ]; ring
  -- lower bound of the divergence integral
  have hM : ∀ ω : E, ‖ω‖ ≤ K → |mEll θ ω - mEll θ0 ω| ≤ M := fun ω hω =>
    ell_bound_52t hal ha ha0.1 hau' ha0.2 hβ0 hT hK0 hlogK hKa hβ ω hω
  have hI := exp_int_lower_52t (d := d) hθa hθ0a hM
  have hGB : G ≤ ∫ ω in {ω : E | ‖ω‖ ≤ K}, (mEll θ ω - mEll θ0 ω) ^ 2 :=
    setIntegral_mono_set (integrableOn_cont_ball (((continuous_mEll hθa).sub (continuous_mEll hθ0a)).pow 2) K)
      (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall fun x hx => (closedAnnulus_sub_ball (d := d) le_rfl) hx)
  have hE : 0 < Real.exp (-2 * M) := Real.exp_pos _
  have hfin : Real.exp (-2 * M) / CQ * QK (d := d) K θ0 θ - (Real.exp (-2 * M) * ((au - al) ^ 2 * VR0) / CQ + 1) ≤
      Real.exp (-2 * M) * G := by
    have hZV : Z * VR0 ≤ (au - al) ^ 2 * VR0 := mul_le_mul_of_nonneg_right hZb hVR0
    have h := mul_le_mul_of_nonneg_left (hQb.trans (by linarith : CQ * G + Z * VR0 ≤ CQ * G + (au - al) ^ 2 * VR0))
      (div_nonneg hE.le hCQ.le)
    have e : Real.exp (-2 * M) / CQ * (CQ * G + (au - al) ^ 2 * VR0) =
        Real.exp (-2 * M) * G + Real.exp (-2 * M) * ((au - al) ^ 2 * VR0) / CQ := by
      field_simp
    linarith
  calc _ ≤ Real.exp (-2 * M) * G := hfin
    _ ≤ Real.exp (-2 * M) * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (mEll θ ω - mEll θ0 ω) ^ 2 :=
        mul_le_mul_of_nonneg_left hGB hE.le
    _ ≤ _ := hI

end MLEJets.Bridge.MaternNlBetaR52t
