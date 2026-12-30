import MLEJets.LowerEnvSys
import MLEJets.LowerShells
import MLEJets.NlBetaQuRho
import MLEJets.NlPbBook
import MLEJets.KLIntPaper

/-!
# envelope systems and lattice errors for `prop:density`(b)

* `envSys_gen_56f`: the power envelope system of `BoundaryScoreAss.envSys_pow` from its two pointwise bounds only.
* `latt_err_56f`, `elat_le_56f`: the error of `lem:tv-sum`(c) for power envelopes by `∑_a B_a²`-sums.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower

namespace MLEJets.DensityR56f

variable {d : ℕ}

/-- **Power envelope system** for symbols with `|s_b| ≤ C_ew_{γ_b}`, `|∇s_b| ≤ C_gw_{γ_b+1}`, `0 ≤ γ_b ≤ d/2`; the constants do not depend
on the symbols. -/
theorem envSys_gen_56f (d : ℕ) {Ce Cg : ℝ} (hCe0 : 0 ≤ Ce) :
    ∃ C₀ Cs : ℝ, 0 ≤ C₀ ∧ 2 * Ce ≤ C₀ ∧ ∀ {q : ℕ} (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ),
      (∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) → (∀ a, Differentiable ℝ (s a)) → (∀ a ω, |s a ω| ≤ Ce * wP (γ a) ω) →
      (∀ a ω, ‖fderiv ℝ (s a) ω‖ ≤ Cg * wP (γ a + 1) ω) →
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (v : Fin q → ℝ),
      EnvSys K (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs := by
  set G : ℝ := (d : ℝ) / 2 + 1 with hGdef
  have hG1 : 1 ≤ G := by simp only [hGdef]; have : (0 : ℝ) ≤ d / 2 := by positivity
                         linarith
  set T : ℝ := (2 : ℝ) ^ G with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by linarith)
  set C₀ : ℝ := max (2 * Ce) (max Cg 0 * T) with hC₀
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C₀, T ^ 2, hC₀0, le_max_left _ _, fun {q} s γ hγ hdiff hCe hCg K v => ?_⟩
  have hγG : ∀ a, γ a ≤ G := fun a => by have := (hγ a).2; simp only [hGdef]; linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hnear : ∀ (ω k : EuclideanSpace ℝ (Fin d)), ‖ω - k‖ ≤ ‖k‖ / 2 → ∀ a,
      wP (γ a) ω ≤ T * wP (γ a) k ∧ wP (γ a) k ≤ T * wP (γ a) ω := fun ω k h a =>
    rpow_neg_near h (hγ a).1 (hγG a)
  have hnear1 : ∀ (ω k : EuclideanSpace ℝ (Fin d)), ‖ω - k‖ ≤ ‖k‖ / 2 →
      wP 1 ω ≤ T * wP 1 k ∧ wP 1 k ≤ T * wP 1 ω := fun ω k h =>
    rpow_neg_near h zero_le_one hG1
  have hT0 : 0 < T := by linarith
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω k h => ?_, fun ω k h => ?_, fun ω _ => ?_, fun k _ ω => ?_,
    fun k _ ω h => ?_⟩
  · unfold powM
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _))
  · unfold powO
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (wP_nonneg _ _)) (wP_nonneg _ _))
  · -- `m` comparable
    have hup : ∑ a, |v a| * wP (γ a) ω ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).1 (abs_nonneg (v a))
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) k)) (abs_nonneg (v a))
      nlinarith
    have hlo : ∑ a, |v a| * wP (γ a) k ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).2 (abs_nonneg (v a))
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) ω)) (abs_nonneg (v a))
      nlinarith
    unfold powM
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- `o` comparable
    have hprod : ∀ a, |v a| * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * (|v a| * wP (γ a) k * wP 1 k) ∧
        |v a| * wP (γ a) k * wP 1 k ≤ T ^ 2 * (|v a| * wP (γ a) ω * wP 1 ω) := by
      intro a
      obtain ⟨h1, h2⟩ := hnear ω k h a
      obtain ⟨h3, h4⟩ := hnear1 ω k h
      have := wP_nonneg (γ a) k; have := wP_nonneg (γ a) ω; have := wP_nonneg 1 k; have := wP_nonneg 1 ω
      have hv := abs_nonneg (v a)
      constructor
      · have : wP (γ a) ω * wP 1 ω ≤ (T * wP (γ a) k) * (T * wP 1 k) := mul_le_mul h1 h3 (by positivity) (by positivity)
        nlinarith
      · have : wP (γ a) k * wP 1 k ≤ (T * wP (γ a) ω) * (T * wP 1 ω) := mul_le_mul h2 h4 (by positivity) (by positivity)
        nlinarith
    have hup : ∑ a, |v a| * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) k * wP 1 k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).1
    have hlo : ∑ a, |v a| * wP (γ a) k * wP 1 k ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) ω * wP 1 ω := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).2
    unfold powO
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- (S1a)
    unfold powM
    calc |∑ b, v b * s b ω| ≤ ∑ b, |v b| * |s b ω| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (Ce * wP (γ b) ω) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hCe b ω) (abs_nonneg _)
      _ = Ce * ∑ b, |v b| * wP (γ b) ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ C₀ * ∑ b, |v b| * wP (γ b) ω := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _)
            (wP_nonneg _ _))
          exact le_trans (by linarith) (le_max_left _ _)
  · -- (S1b), Peetre
    rw [finrank_euclideanSpace_fin]
    have hP : 1 ≤ 1 + ‖ω - k‖ := by linarith [norm_nonneg (ω - k)]
    set P : ℝ := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have hP1 : 1 ≤ P := Real.one_le_rpow hP (by positivity)
    have hb : ∀ b, |s b ω - s b k| ≤ 2 * Ce * P * wP (γ b) k := by
      intro b
      have h1 : wP (γ b) ω ≤ P * wP (γ b) k := by
        unfold wP
        refine (peetre_rpow ω k (hγ b).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact Real.rpow_le_rpow_of_exponent_le hP (hγ b).2
      have := hCe b ω; have := hCe b k; have := wP_nonneg (γ b) k
      calc |s b ω - s b k| ≤ |s b ω| + |s b k| := abs_sub _ _
        _ ≤ Ce * wP (γ b) ω + Ce * wP (γ b) k := add_le_add (hCe b ω) (hCe b k)
        _ ≤ Ce * (P * wP (γ b) k) + Ce * (P * wP (γ b) k) := by
            gcongr; nlinarith
        _ = 2 * Ce * P * wP (γ b) k := by ring
    unfold powM
    calc |∑ b, v b * s b ω - ∑ b, v b * s b k| = |∑ b, v b * (s b ω - s b k)| := by
          rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
      _ ≤ ∑ b, |v b| * |s b ω - s b k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (2 * Ce * P * wP (γ b) k) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
      _ = P * (2 * Ce * ∑ b, |v b| * wP (γ b) k) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ P * (C₀ * ∑ b, |v b| * wP (γ b) k) := by
          gcongr
          · exact Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
          · exact le_max_left _ _
  · -- (S2), mean value theorem on `B(k, |k|/2)`
    have hb : ∀ b, |s b ω - s b k| ≤ ‖ω - k‖ * (max Cg 0 * T * (wP (γ b) k * wP 1 k)) := by
      intro b
      have hconv : Convex ℝ (Metric.closedBall k (‖k‖ / 2)) := convex_closedBall _ _
      have hbd : ∀ ξ ∈ Metric.closedBall k (‖k‖ / 2), ‖fderiv ℝ (s b) ξ‖ ≤ max Cg 0 * T * (wP (γ b) k * wP 1 k) := by
        intro ξ hξ
        rw [Metric.mem_closedBall, dist_eq_norm] at hξ
        have h1 := (rpow_neg_near hξ (by linarith [(hγ b).1] : 0 ≤ γ b + 1)
          (by linarith [hγG b, (hγ b).2] : γ b + 1 ≤ G)).1
        have h1' : wP (γ b + 1) ξ ≤ T * (wP (γ b) k * wP 1 k) := by
          have : wP (γ b + 1) ξ ≤ T * wP (γ b + 1) k := h1
          rwa [wP_add_one (γ b) k] at this
        refine (hCg b ξ).trans ?_
        have := wP_nonneg (γ b + 1) ξ
        calc Cg * wP (γ b + 1) ξ ≤ max Cg 0 * wP (γ b + 1) ξ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) this
          _ ≤ max Cg 0 * (T * (wP (γ b) k * wP 1 k)) := by
              exact mul_le_mul_of_nonneg_left h1' (le_max_right _ _)
          _ = _ := by ring
      have hk : k ∈ Metric.closedBall k (‖k‖ / 2) := Metric.mem_closedBall_self (by positivity)
      have hω : ω ∈ Metric.closedBall k (‖k‖ / 2) := by rw [Metric.mem_closedBall, dist_eq_norm]; exact h
      have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun ξ _ => ((hdiff b) ξ)) hbd hk hω
      rw [Real.norm_eq_abs] at this
      linarith
    unfold powO
    calc |∑ b, v b * s b ω - ∑ b, v b * s b k| = |∑ b, v b * (s b ω - s b k)| := by
          rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
      _ ≤ ∑ b, |v b| * |s b ω - s b k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (‖ω - k‖ * (max Cg 0 * T * (wP (γ b) k * wP 1 k))) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
      _ = ‖ω - k‖ * (max Cg 0 * T * ∑ b, |v b| * wP (γ b) k * wP 1 k) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ ≤ ‖ω - k‖ * (C₀ * ∑ b, |v b| * wP (γ b) k * wP 1 k) := by
          gcongr
          · exact Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (abs_nonneg _) (wP_nonneg _ _))
              (wP_nonneg _ _)
          · exact le_max_right _ _


local notation "E" => EuclideanSpace ℝ (Fin d)

lemma sum_sq_le_56f {q : ℕ} (x : Fin q → ℝ) : (∑ a, x a) ^ 2 ≤ q * ∑ a, x a ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  simpa using this

/-- `m² ≤ C₀²q∑B_a²w_{γ_a}²`. -/
lemma powM_sq_le_56f {q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) (ω : E) :
    powM C₀ B γ ω ^ 2 ≤ C₀ ^ 2 * q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) := by
  unfold powM
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_sq_le_56f _).trans (le_of_eq ?_)) (sq_nonneg _)
  simp_rw [mul_pow, wP_sq]

/-- **The error of `lem:tv-sum`(c) for power envelopes**: for `0 < ζ ≤ 1`,
`E_lat ≤ C q{∑B_a²(ζ⁻¹ϑ_a(K) + ζb_a(K)²) + ∑B_a²∫_N w_{γ_a}²}`. -/
theorem elat_le_56f (C C₀ r : ℝ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (q : ℕ) (B γ : Fin q → ℝ), (∀ a, 0 ≤ B a) → 0 ≤ C₀ → (∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) →
      ∀ (ζ ρ K : ℝ), 0 < ζ → 1 ≤ ρ → 2 ≤ K →
      ElatC d C r ρ K 0 (powM C₀ B γ) (powO C₀ B γ) ≤
        C' * q * ∑ a, B a ^ 2 * (ζ⁻¹ * varthetaP d (γ a) K + ζ * bSqP d (γ a) K +
          ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ a))) := by
  obtain ⟨C', hC', h⟩ := lem_tv_sum_power (d := d) C C₀ hC
  refine ⟨C' + C * C₀ ^ 2, by positivity, fun q B γ hB hC₀ hγ ζ ρ K hζ hρ hK => ?_⟩
  have h1 := h q B γ hγ (Real.sqrt ζ⁻¹) (Real.sqrt ζ) 0 ρ K hρ hK
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hζ.le] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
  have hAnn : IsCompact (closedAnnulus (ρ / 2) (2 * K) : Set E) := closedAnnulus_isCompact _ _
  have hmc := continuous_powM (d := d) C₀ B γ
  have hoc := continuous_powO (d := d) C₀ B γ
  have hm0 : ∀ ω : E, 0 ≤ powM C₀ B γ ω := fun ω =>
    mul_nonneg hC₀ (Finset.sum_nonneg fun a _ => mul_nonneg (hB a) (wP_nonneg _ _))
  have ho0 : ∀ ω : E, 0 ≤ powO C₀ B γ ω := fun ω =>
    mul_nonneg hC₀ (Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg (hB a) (wP_nonneg _ _)) (wP_nonneg _ _))
  have h2 : C * (∫ ω in (closedAnnulus (ρ / 2) (2 * K) : Set E), powO C₀ B γ ω * (|(0 : ℝ)| + powM C₀ B γ ω)) ≤
      EdiagC d C (Real.sqrt ζ⁻¹) (Real.sqrt ζ) 0 ρ K (powM C₀ B γ) (powO C₀ B γ) := by
    unfold EdiagC
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine setIntegral_mono_on ((by fun_prop : Continuous fun ω : E => powO C₀ B γ ω * (|(0 : ℝ)| + powM C₀ B γ ω)).continuousOn.integrableOn_compact hAnn)
      ((by fun_prop : Continuous fun ω : E => (Real.sqrt ζ⁻¹ ^ 2 * powO C₀ B γ ω ^ 2 + (Real.sqrt ζ ^ 2 + 0 ^ 2) * powM C₀ B γ ω ^ 2)).continuousOn.integrableOn_compact hAnn)
      (closedAnnulus_measurableSet _ _) fun ω _ => ?_
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hζ.le, abs_zero, zero_add]
    set o := powO C₀ B γ ω
    set m := powM C₀ B γ ω
    have e : ζ⁻¹ * o ^ 2 + (ζ + 0 ^ 2) * m ^ 2 - 2 * (o * m) = ζ⁻¹ * (o - ζ * m) ^ 2 := by field_simp; ring
    have : 0 ≤ ζ⁻¹ * (o - ζ * m) ^ 2 := by positivity
    have := mul_nonneg (ho0 ω) (hm0 ω)
    linarith
  have hNb : latN d ρ K r ⊆ Metric.closedBall (0 : E) (|ρ| + |K| + |r|) := by
    intro ω hω
    rw [mem_closedBall_zero_iff]
    rcases hω with h | h
    · have := (abs_le.1 h).2; linarith [le_abs_self ρ, le_abs_self r, abs_nonneg K]
    · have := (abs_le.1 h).2; linarith [le_abs_self K, le_abs_self r, abs_nonneg ρ]
  have hNm : MeasurableSet (latN d ρ K r) := by
    unfold latN
    exact (measurableSet_le ((measurable_norm.sub_const _).abs) measurable_const).union
      (measurableSet_le ((measurable_norm.sub_const _).abs) measurable_const)
  have hwc : ∀ a, Continuous fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ a)) := fun a =>
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hion : ∀ g : E → ℝ, Continuous g → IntegrableOn g (latN d ρ K r) := fun g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hNb
  have h3 : ∫ ω in latN d ρ K r, ((0 : ℝ) ^ 2 + powM C₀ B γ ω ^ 2) ≤
      C₀ ^ 2 * q * ∑ a, B a ^ 2 * ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ a)) := by
    have hi : ∀ a ∈ Finset.univ, Integrable (fun ω : E => B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a))) (volume.restrict (latN d ρ K r)) :=
      fun a _ => (hion _ (hwc a)).const_mul _
    calc ∫ ω in latN d ρ K r, ((0 : ℝ) ^ 2 + powM C₀ B γ ω ^ 2) ≤
        ∫ ω in latN d ρ K r, C₀ ^ 2 * q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) :=
          setIntegral_mono_on (hion _ (by fun_prop)) ((integrable_finsetSum _ hi).const_mul _) hNm fun ω _ => by
            have := powM_sq_le_56f C₀ B γ ω; simpa using this
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ hi]; simp_rw [integral_const_mul]
  have hN0 : ∀ a, 0 ≤ ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ a)) := fun a => integral_nonneg fun ω => by positivity
  have hb0 : ∀ a, 0 ≤ bSqP d (γ a) K := fun a => by unfold bSqP; exact integral_nonneg fun ω => sq_nonneg _
  have hϑ0 : ∀ a, 0 ≤ varthetaP d (γ a) K := fun a => by unfold varthetaP; exact integral_nonneg fun ω => by positivity
  set S1 := ∑ a, B a ^ 2 * (ζ⁻¹ * varthetaP d (γ a) K + ζ * bSqP d (γ a) K) with hS1
  set S2 := ∑ a, B a ^ 2 * ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ a)) with hS2
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun a _ => by have := hb0 a; have := hϑ0 a; positivity
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hN0 a)
  have hS : ∑ a, B a ^ 2 * (ζ⁻¹ * varthetaP d (γ a) K + ζ * bSqP d (γ a) K +
      ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-(2 * γ a))) = S1 + S2 := by
    rw [hS1, hS2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hS]
  have h4 : C * (∫ ω in latN d ρ K r, ((0 : ℝ) ^ 2 + powM C₀ B γ ω ^ 2)) ≤ C * (C₀ ^ 2 * q * S2) := mul_le_mul_of_nonneg_left h3 hC
  have h5 := h2.trans h1
  unfold ElatC
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h6 : 0 ≤ C * C₀ ^ 2 * q * S1 := by positivity
  have h7 : 0 ≤ C' * q * S2 := by positivity
  calc _ ≤ C' * q * S1 + C * (C₀ ^ 2 * q * S2) := add_le_add h5 h4
    _ ≤ _ := by nlinarith

/-- **Orders of the errors**: for `0 ≤ γ ≤ d/2` and every `ζ > 0`, `ϑ(K) ≤ ζb(K)²` for large `K`. -/
theorem vartheta_small_56f (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) :
    ∀ ζ > (0 : ℝ), ∀ᶠ K : ℝ in atTop, varthetaP d γ K ≤ ζ * bSqP d γ K := by
  intro ζ hζ
  have hb := bSqP_tendsto_atTop (d := d) hd hγ hγd
  rcases hγd.lt_or_eq with hlt | heq
  · filter_upwards [(vartheta_isLittleO (d := d) hγ (by linarith)).eventually (ge_mem_nhds hζ), hb.eventually_gt_atTop 0] with K h1 h2
    rwa [div_le_iff₀ h2] at h1
  · have hγe : γ = (d : ℝ) / 2 := by linarith
    subst hγe
    filter_upwards [hb.eventually_ge_atTop ((2 * d * (volume : Measure E).real (Metric.ball 0 1)) / ζ)] with K h1
    refine (vartheta_bdd_crit hd K).trans ?_
    have h1' := (div_le_iff₀ hζ).1 h1
    linarith

/-- The shells: `∫_N w_γ² ≤ ζb(K)²` for large `K`, fixed `ρ > r`. -/
theorem shellN_small_56f (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) {K : ℕ → ℝ}
    (hK : Tendsto K atTop atTop) :
    ∀ ζ > (0 : ℝ), ∀ᶠ n in atTop, ∫ ω in latN d ρ (K n) r, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ ζ * bSqP d γ (K n) := by
  intro ζ hζ
  have hb := (bSqP_tendsto_atTop (d := d) hd hγ hγd).comp hK
  have hev : ∀ᶠ n in atTop, r < ρ ∧ ρ ≤ K n := (hK.eventually_ge_atTop ρ).mono fun n hn => ⟨hrρ, hn⟩
  rcases hγd.lt_or_eq with hlt | heq
  · filter_upwards [(shell_sub_div_bSqP hd hγ (by linarith) hr hK hev).eventually (ge_mem_nhds hζ), hb.eventually_gt_atTop 0] with n h1 h2
    have h2' : 0 < bSqP d γ (K n) := h2
    rwa [div_le_iff₀ h2'] at h1
  · have hγe : γ = (d : ℝ) / 2 := by linarith
    subst hγe
    have hc := cLogCrit_pos (d := d) hd
    filter_upwards [(shell_crit_div_log hd hr hK hev).eventually (ge_mem_nhds (show 0 < ζ * cLogCrit d by positivity)),
      hK.eventually_ge_atTop 2] with n h1 h2
    have hl : 0 < Real.log (K n) := Real.log_pos (by linarith)
    rw [div_le_iff₀ hl] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_le_bSqP_crit hd (by linarith)) hζ.le

end MLEJets.DensityR56f
