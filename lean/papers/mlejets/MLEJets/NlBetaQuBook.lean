import MLEJets.NlBetaLogBook
import MLEJets.NlPbBook

/-!
# `prop:quorders`, unknown smoothness: the `E_lat`, `E_diag` bookkeeping for mixed envelopes

Paper: `supp/part1.tex` l.623-627 (proof of `prop:quorders`, *Lower bound*): "By Lemma `lem:tv-sum`, with
`∫_{|ω|≤2K}(1+|log{(1+|ω|)/K}|)² ≤ CK^d` and `∫_{|ω|≤2K}w₁² = o(K^d)` for the logarithmic part,
`E_diag ≤ (Cτ_R² + Cϵ² + o(1))Q + …`; in `E_lat` the cross terms […] are `o(Q)` by `2xy ≤ ϵx² + ϵ⁻¹y²`".

The envelope of `s_v − c` is a sum of terms `|a_i|φ_i` (power envelopes `C|v_a|w_{γ_a}`, the logarithmic one
`C|v_β|Λ_K`, and the constant `|c|`, dominated by `|c|Λ_K`), with `o ≤ (1+|ω|)⁻¹Σ|a_i|φ_i`. By Cauchy–Schwarz
`(Σ_i|a_i|φ_i)² ≤ N Σ_ia_i²φ_i²` (`N` the number of terms), which disposes of all cross terms at once:

* **`elat_ediag_sum_le`**: `E_lat ≤ C_cNΣ_ia_i²{∫_{½≤|ω|≤2K}(1+|ω|)⁻¹φ_i² + ∫_Nφ_i²}` and
  `E_diag ≤ C_bNΣ_ia_i²{R²∫_{1≤|ω|≤2K}(1+|ω|)⁻²φ_i² + (τ² + ε'²)∫_{½≤|ω|≤2K}φ_i²}`.

The per-term integrals are then `o` of, resp. `O` of, the order of the term in `Q` (`intLam_*`, `wpow_ratio_tendsto`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma sum_abs_mul_sq_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (φ : ι → E → ℝ) (ω : E) :
    (∑ i, |a i| * φ i ω) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, a i ^ 2 * φ i ω ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => |a i| * φ i ω)
  simp only [Finset.card_univ] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, sq_abs]

/-- Integrals of continuous nonnegative functions over subsets of a closed ball are monotone. -/
lemma setIntegral_mono_ball {F G : E → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hG : Continuous G) {T T' : Set E} {R : ℝ}
    (hT : MeasurableSet T) (hT' : MeasurableSet T') (hTT' : T ⊆ T') (hT'B : T' ⊆ closedBall (0 : E) R)
    (hFG : ∀ ω ∈ T, F ω ≤ G ω) (hG0 : ∀ ω ∈ T', 0 ≤ G ω) :
    ∫ ω in T, F ω ≤ ∫ ω in T', G ω := by
  have hGi : IntegrableOn G (closedBall (0 : E) R) :=
    hG.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have h1 : ∫ ω in T, F ω ≤ ∫ ω in T, G ω :=
    integral_mono_of_nonneg (Eventually.of_forall fun ω => hF0 ω) (hGi.mono_set (hTT'.trans hT'B))
      ((ae_restrict_iff' hT).2 (Eventually.of_forall hFG))
  exact h1.trans (setIntegral_mono_set (hGi.mono_set hT'B) (ae_restrict_of_forall_mem hT' hG0)
    (Eventually.of_forall hTT'))

lemma integral_sum_mul_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (φ : ι → E → ℝ) (w : E → ℝ)
    (hφc : ∀ i, Continuous (φ i)) (hw : Continuous w) {T : Set E} {R : ℝ} (hTB : T ⊆ closedBall (0 : E) R) :
    ∫ ω in T, w ω * ((Fintype.card ι : ℝ) * ∑ i, a i ^ 2 * φ i ω ^ 2) =
      (Fintype.card ι : ℝ) * ∑ i, a i ^ 2 * ∫ ω in T, w ω * φ i ω ^ 2 := by
  have hi : ∀ i, Integrable (fun ω => a i ^ 2 * (w ω * φ i ω ^ 2)) (volume.restrict T) := fun i =>
    (((hw.mul ((hφc i).pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      hTB).const_mul _
  have e : (fun ω => w ω * ((Fintype.card ι : ℝ) * ∑ i, a i ^ 2 * φ i ω ^ 2)) =
      fun ω => (Fintype.card ι : ℝ) * ∑ i, a i ^ 2 * (w ω * φ i ω ^ 2) := by
    funext ω; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [e, integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

/-- **`E_lat` and `E_diag` for a sum of envelope terms** (see the module docstring). -/
theorem elat_ediag_sum_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (φ : ι → E → ℝ)
    (hφc : ∀ i, Continuous (φ i)) (hφ0 : ∀ i ω, 0 ≤ φ i ω)
    {Cc Cb r ρ K R τ ε' c : ℝ} (hCc : 0 ≤ Cc) (hCb : 0 ≤ Cb) (hrK : r ≤ K) (hρ2 : 2 ≤ ρ)
    (hρK : ρ ≤ K) {m o : E → ℝ} (hm0 : ∀ ω, 0 ≤ m ω) (ho0 : ∀ ω, 0 ≤ o ω)
    (hm : ∀ ω : E, ‖ω‖ ≤ 2 * K → |c| + m ω ≤ ∑ i, |a i| * φ i ω)
    (ho : ∀ ω : E, ‖ω‖ ≤ 2 * K → o ω ≤ (1 + ‖ω‖)⁻¹ * ∑ i, |a i| * φ i ω) :
    ElatC d Cc r ρ K c m o ≤ Cc * ((Fintype.card ι : ℝ) * ∑ i, a i ^ 2 *
        ((∫ ω in closedAnnulus (1 / 2) (2 * K), (1 + ‖ω‖)⁻¹ * φ i ω ^ 2) +
          ∫ ω in latN d ρ K r, 1 * φ i ω ^ 2)) ∧
    EdiagC d Cb R τ ε' ρ K m o ≤ Cb * ((Fintype.card ι : ℝ) * ∑ i, a i ^ 2 *
        (R ^ 2 * (∫ ω in closedAnnulus 1 (2 * K), ((1 + ‖ω‖) ^ 2)⁻¹ * φ i ω ^ 2) +
          (τ ^ 2 + ε' ^ 2) * ∫ ω in closedAnnulus (1 / 2) (2 * K), 1 * φ i ω ^ 2)) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set S : E → ℝ := fun ω => ∑ i, |a i| * φ i ω
  set Q : E → ℝ := fun ω => N * ∑ i, a i ^ 2 * φ i ω ^ 2
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hφ0 i ω)
  have hSQ : ∀ ω, S ω ^ 2 ≤ Q ω := fun ω => sum_abs_mul_sq_le a φ ω
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => (sq_nonneg _).trans (hSQ ω)
  have hQc : Continuous Q := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((hφc i).pow 2))
  have hw1c : Continuous fun ω : E => (1 + ‖ω‖)⁻¹ := Continuous.inv₀ (continuous_const.add continuous_norm) fun ω =>
    (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hw2c : Continuous fun ω : E => ((1 + ‖ω‖) ^ 2)⁻¹ :=
    Continuous.inv₀ ((continuous_const.add continuous_norm).pow 2) fun ω =>
      pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hK0 : 0 < K := by linarith
  set B : Set E := closedBall (0 : E) (2 * K)
  set An : Set E := closedAnnulus (ρ / 2) (2 * K)
  set A1 : Set E := closedAnnulus 1 (2 * K)
  set Ah : Set E := closedAnnulus (1 / 2) (2 * K)
  set Nn : Set E := latN d ρ K r
  have hAnm : MeasurableSet An := closedAnnulus_measurableSet _ _
  have hA1m : MeasurableSet A1 := closedAnnulus_measurableSet _ _
  have hAhm : MeasurableSet Ah := closedAnnulus_measurableSet _ _
  have hNm : MeasurableSet Nn := (Part1Lower.latN_isCompact ρ K r).isClosed.measurableSet
  have hAhB : Ah ⊆ B := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hA1B : A1 ⊆ B := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hAnA1 : An ⊆ A1 := fun ω hω => ⟨le_trans (by linarith) hω.1, hω.2⟩
  have hAnAh : An ⊆ Ah := fun ω hω => ⟨le_trans (by linarith) hω.1, hω.2⟩
  have hNB : Nn ⊆ B := fun ω hω => by
    rw [mem_closedBall_zero_iff]
    rcases hω with h | h
    · have := (abs_le.1 h).2; linarith
    · have := (abs_le.1 h).2; linarith
  have hnB : ∀ ω ∈ B, ‖ω‖ ≤ 2 * K := fun ω hω => mem_closedBall_zero_iff.1 hω
  have hcm : ∀ ω, 0 ≤ |c| + m ω := fun ω => add_nonneg (abs_nonneg _) (hm0 ω)
  constructor
  · unfold ElatC
    have e1 : ∫ ω in An, o ω * (|c| + m ω) ≤ ∫ ω in Ah, (1 + ‖ω‖)⁻¹ * Q ω := by
      refine setIntegral_mono_ball (G := fun ω => (1 + ‖ω‖)⁻¹ * Q ω) (fun ω => mul_nonneg (ho0 ω) (hcm ω)) (hw1c.mul hQc) hAnm hAhm hAnAh hAhB
        (fun ω hω => ?_) (fun ω _ => mul_nonneg (by positivity) (hQ0 ω))
      have hb := hnB ω (hAhB (hAnAh hω))
      have h1 := ho ω hb
      have h2 := hm ω hb
      have hw : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
      calc o ω * (|c| + m ω) ≤ ((1 + ‖ω‖)⁻¹ * S ω) * S ω :=
            mul_le_mul h1 h2 (hcm ω) (mul_nonneg hw (hS0 ω))
        _ = (1 + ‖ω‖)⁻¹ * S ω ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hSQ ω) hw
    have e2 : ∫ ω in Nn, (c ^ 2 + m ω ^ 2) ≤ ∫ ω in Nn, 1 * Q ω := by
      refine setIntegral_mono_ball (G := fun ω => 1 * Q ω) (fun ω => by positivity) (continuous_const.mul hQc) hNm hNm le_rfl hNB
        (fun ω hω => ?_) (fun ω _ => by rw [one_mul]; exact hQ0 ω)
      have h2 := hm ω (hnB ω (hNB hω))
      have : c ^ 2 + m ω ^ 2 ≤ (|c| + m ω) ^ 2 := by
        have := hm0 ω; have := abs_nonneg c; nlinarith [sq_abs c]
      rw [one_mul]
      exact this.trans ((pow_le_pow_left₀ (hcm ω) h2 2).trans (hSQ ω))
    rw [integral_sum_mul_le a φ _ hφc hw1c hAhB] at e1
    rw [integral_sum_mul_le a φ _ hφc continuous_const hNB] at e2
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((add_le_add e1 e2).trans (le_of_eq ?_)) hCc
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · unfold EdiagC
    have hint : ∀ F : E → ℝ, Continuous F → IntegrableOn F An := fun F hF =>
      (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * K))).mono_set (hAnAh.trans hAhB)
    have hoS : ∀ ω ∈ An, o ω ^ 2 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ * Q ω := fun ω hω => by
      have hb := hnB ω (hAhB (hAnAh hω))
      have h1 := ho ω hb
      have hw : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
      calc o ω ^ 2 ≤ ((1 + ‖ω‖)⁻¹ * S ω) ^ 2 := pow_le_pow_left₀ (ho0 ω) h1 2
        _ = ((1 + ‖ω‖) ^ 2)⁻¹ * S ω ^ 2 := by rw [mul_pow, inv_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hSQ ω) (by positivity)
    have hmS : ∀ ω ∈ An, m ω ^ 2 ≤ 1 * Q ω := fun ω hω => by
      have hb := hnB ω (hAhB (hAnAh hω))
      have h2 := hm ω hb
      have : m ω ≤ S ω := by linarith [abs_nonneg c]
      rw [one_mul]; exact (pow_le_pow_left₀ (hm0 ω) this 2).trans (hSQ ω)
    have e0 : ∫ ω in An, (R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2) ≤
        ∫ ω in An, (R ^ 2 * (((1 + ‖ω‖) ^ 2)⁻¹ * Q ω) + (τ ^ 2 + ε' ^ 2) * (1 * Q ω)) := by
      refine setIntegral_mono_ball (G := fun ω => R ^ 2 * (((1 + ‖ω‖) ^ 2)⁻¹ * Q ω) + (τ ^ 2 + ε' ^ 2) * (1 * Q ω))
        (fun ω => by positivity) ((continuous_const.mul (hw2c.mul hQc)).add
        (continuous_const.mul (continuous_const.mul hQc))) hAnm hAnm le_rfl (hAnAh.trans hAhB)
        (fun ω hω => ?_) (fun ω _ => by have := hQ0 ω; positivity)
      have := hoS ω hω; have := hmS ω hω
      have hR : 0 ≤ R ^ 2 := sq_nonneg _
      have hτ : 0 ≤ τ ^ 2 + ε' ^ 2 := by positivity
      nlinarith
    have hsplit : ∫ ω in An, (R ^ 2 * (((1 + ‖ω‖) ^ 2)⁻¹ * Q ω) + (τ ^ 2 + ε' ^ 2) * (1 * Q ω)) =
        R ^ 2 * (∫ ω in An, ((1 + ‖ω‖) ^ 2)⁻¹ * Q ω) + (τ ^ 2 + ε' ^ 2) * ∫ ω in An, 1 * Q ω := by
      rw [integral_add (hint (fun ω => R ^ 2 * (((1 + ‖ω‖) ^ 2)⁻¹ * Q ω)) (continuous_const.mul (hw2c.mul hQc)))
        (hint (fun ω => (τ ^ 2 + ε' ^ 2) * (1 * Q ω)) (continuous_const.mul (continuous_const.mul hQc))),
        integral_const_mul, integral_const_mul]
    rw [hsplit] at e0
    have e1 : ∫ ω in An, ((1 + ‖ω‖) ^ 2)⁻¹ * Q ω ≤ ∫ ω in A1, ((1 + ‖ω‖) ^ 2)⁻¹ * Q ω :=
      setIntegral_mono_ball (G := fun ω => ((1 + ‖ω‖) ^ 2)⁻¹ * Q ω) (fun ω => mul_nonneg (by positivity) (hQ0 ω)) (hw2c.mul hQc) hAnm hA1m hAnA1 hA1B
        (fun _ _ => le_rfl) (fun ω _ => mul_nonneg (by positivity) (hQ0 ω))
    have e2 : ∫ ω in An, 1 * Q ω ≤ ∫ ω in Ah, 1 * Q ω :=
      setIntegral_mono_ball (F := fun ω => 1 * Q ω) (G := fun ω => 1 * Q ω) (fun ω => by rw [one_mul]; exact hQ0 ω) (continuous_const.mul hQc) hAnm hAhm hAnAh
        hAhB (fun _ _ => le_rfl) (fun ω _ => by rw [one_mul]; exact hQ0 ω)
    rw [integral_sum_mul_le a φ _ hφc hw2c hA1B] at e1
    rw [integral_sum_mul_le a φ _ hφc continuous_const hAhB] at e2
    have hR : 0 ≤ R ^ 2 := sq_nonneg _
    have hτ : 0 ≤ τ ^ 2 + ε' ^ 2 := by positivity
    have := add_le_add (mul_le_mul_of_nonneg_left e1 hR) (mul_le_mul_of_nonneg_left e2 hτ)
    refine (mul_le_mul_of_nonneg_left (e0.trans this) hCb).trans (le_of_eq ?_)
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end MLEJets.NlBeta
