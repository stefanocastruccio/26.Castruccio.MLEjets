import MLEJets.Bridge.SlFacts_58e
import MLEJets.Bridge.ChristTwoSided_58d

/-!
# `prop:secondlimit`: the limit argument

`SlBounds_58e`: the two-sided Christoffel bound and the test vectors of Step 2, uniformly in `h ≤ h₁`.
`secondlimit_core_58e`: the limit `I_{h,JJ} - Ĩ_{h,JJ} → L_D` from them.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Christoffel MLEJets.TraceR56g
open GaussianLean.Poisson GaussianLean.Skeleton MLEJets.SecondR58d MLEJets.SecondLimitStep4
open scoped Real InnerProductSpace ComplexConjugate ENNReal Pointwise

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Step 2, uniformly in `h ≤ h₁`: `Π_h(ω,ω) ≤ C₀`; for `ω ∈ C_h`, `|ω| ≥ ρ₁`: `Π_h(ω,ω) ≤ c_D + C₁|ω|^{-1/4}` and a test vector
with the matching lower bound, localised at radius `|ω|^{1/2}`. -/
def SlBounds_58e (cD : ℝ) (N : ℝ → ℕ) (m : ∀ h, Fin (N h) → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (C₀ C₁ ρ₁ h₁ : ℝ) : Prop :=
  ∀ h, 0 < h → h ≤ h₁ → (∀ ω, diagPi_56g h (m h) f ω ≤ C₀) ∧
    ∀ ω ∈ (Ch h : Set (EuclideanSpace ℝ (Fin d))), ρ₁ ≤ ‖ω‖ →
      diagPi_56g h (m h) f ω ≤ cD + C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ) ∧
      ∃ c : Fin (N h) → ℂ, ∃ Nn : ℝ, 0 < Nn ∧ Nn = ∫ η in Ch h, foldE h f η * ‖∑ j, c j * gwave h (m h j) η‖ ^ 2 ∧
        (cD - C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ)) * Nn ≤ foldE h f ω * ‖∑ j, c j * gwave h (m h j) ω‖ ^ 2 ∧
        ∫ η in Ch h ∩ {η | ‖ω‖ ^ (1 / 2 : ℝ) < distH h (η - ω)}, foldE h f η * ‖∑ j, c j * gwave h (m h j) η‖ ^ 2 ≤
          C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ) * Nn

lemma ev_mem_Ch_58e (ω : E) : ∀ᶠ h in 𝓝[>] (0 : ℝ), ω ∈ (Ch h : Set E) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / (1 + ‖ω‖) by positivity)] with h hh i
  have h1 : |ω i| ≤ ‖ω‖ := by simpa using PiLp.norm_apply_le ω i
  have h2 := hh.2.le
  rw [le_div_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ hh.1]
  nlinarith [hh.1, norm_nonneg ω]

lemma rpow_quarter_58e {x : ℝ} (hx : 1 ≤ x) : x ^ (-(1 / 4) : ℝ) ≤ 2 * (1 + x) ^ (-(1 / 4) : ℝ) := by
  have h1 : (1 + x) / 2 ≤ x := by linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans ?_
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

set_option maxHeartbeats 1600000 in
/-- **The limit argument** (Steps 0, 1, 3, 4). -/
theorem secondlimit_core_58e {D : Set E} (hL : LipBoundary_56e D) {Θ' : Set (P3Vec q)} (hΘ : IsOpen Θ')
    {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ} (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ')
    (J : Fin q) (hJ : γ J = d / 2) {N : ℝ → ℕ} {m : ∀ h, Fin (N h) → Fin d → ℤ} (hG : FullGrid_58e D N m)
    [IsFiniteMeasure (specMeas_56e (f θ))] {Ce : ℝ} (hE : EvSpec_58e (f θ) (-D) Ce) {C₀ C₁ ρ₁ h₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hρ₁ : 1 ≤ ρ₁) (hh₁ : 0 < h₁) (hh₁1 : h₁ ≤ 1)
    (hB : SlBounds_58e (volume.real D / (2 * π) ^ d) N m (f θ) C₀ C₁ ρ₁ h₁) :
    (∀ ω : E, ρ₁ ≤ ‖ω‖ → |diagD_58e (f θ) D ω - volume.real D / (2 * π) ^ d| ≤ C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ)) ∧
    Integrable (fun ω : E => (dJ_58d f θ J (WithLp.ofLp ω) / f θ (WithLp.ofLp ω)) ^ 2 *
      (diagD_58e (f θ) D ω - volume.real D / (2 * π) ^ d)) ∧
    Integrable (fun z : E × E => (dJ_58d f θ J (WithLp.ofLp z.1) / f θ (WithLp.ofLp z.1) -
      dJ_58d f θ J (WithLp.ofLp z.2) / f θ (WithLp.ofLp z.2)) ^ 2 * ‖PiD_58e (f θ) D z.1 z.2‖ ^ 2) (volume.prod volume) ∧
    Tendsto (fun h => fisherJJ_58d h (m h) f θ J - whittleJJ_58d D h f θ J) (𝓝[>] 0)
      (𝓝 (1 / 2 * (∫ ω : E, (dJ_58d f θ J (WithLp.ofLp ω) / f θ (WithLp.ofLp ω)) ^ 2 *
          (diagD_58e (f θ) D ω - volume.real D / (2 * π) ^ d)) -
        1 / 4 * ∫ z : E × E, (dJ_58d f θ J (WithLp.ofLp z.1) / f θ (WithLp.ofLp z.1) -
          dJ_58d f θ J (WithLp.ofLp z.2) / f θ (WithLp.ofLp z.2)) ^ 2 * ‖PiD_58e (f θ) D z.1 z.2‖ ^ 2 ∂(volume.prod volume))) := by
  classical
  set cD := volume.real D / (2 * π) ^ d
  have hcD : 0 ≤ cD := by positivity
  have hpos := pos_58d H hθ
  have hCpos := H.C_pos hθ
  -- the index set
  set ι := {h : ℝ // 0 < h ∧ h ≤ h₁}
  set l : Filter ι := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hrange : range (Subtype.val : ι → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT hh₁] with h hh
    exact ⟨⟨h, hh.1, hh.2⟩, rfl⟩
  have hlne : l.NeBot := NeBot.comap_of_range_mem inferInstance hrange
  have hval : Tendsto (Subtype.val : ι → ℝ) l (𝓝[>] 0) := tendsto_comap
  have hi1 : ∀ i : ι, i.1 ≤ 1 := fun i => i.2.2.trans hh₁1
  have hsym : ∀ i : ι, GridSymb_56g i.1 (f θ) := fun i => gridSymb_58d H hθ i.2.1
  have hinj : ∀ i : ι, Function.Injective (m i.1) := fun i => hG.inj i.1 i.2.1
  -- the objects, extended by zero
  set s : ι → E → ℝ := fun i => (Ch i.1).indicator (scoreS_58d i.1 f θ J)
  set k : ι → E × E → ℝ := fun i => ((Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E)).indicator fun z => ‖kerPi_56g i.1 (m i.1) (f θ) z.1 z.2‖ ^ 2
  set pd : ι → E → ℝ := fun i => (Ch i.1).indicator (diagPi_56g i.1 (m i.1) (f θ))
  set δ : ι → E → E → ℝ := fun i ω η => distH i.1 (η - ω)
  set sD : E → ℝ := fun ω => dJ_58d f θ J (WithLp.ofLp ω) / f θ (WithLp.ofLp ω)
  set kD : E × E → ℝ := fun z => ‖PiD_58e (f θ) D z.1 z.2‖ ^ 2
  set pdD : E → ℝ := diagD_58e (f θ) D
  have hCm : ∀ i : ι, MeasurableSet (Ch i.1 : Set E) := fun i => measurableSet_Ch _
  obtain ⟨K1, hK1, hs1⟩ := score_le_58d H hθ J
  obtain ⟨K2, hK2, hs2⟩ := score_lip_58e H hθ J
  set Cs := K1 ^ 2 + K2 ^ 2
  have hCs : 0 ≤ Cs := by positivity
  have hdg0 : ∀ (i : ι) ω, 0 ≤ diagPi_56g i.1 (m i.1) (f θ) ω := fun i ω => ker_diag_nonneg_58e i.2.1 (hsym i) hpos (hinj i) ω
  have hkn : ∀ i z, 0 ≤ k i z := fun i z => indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hks : ∀ i ω η, k i (ω, η) = k i (η, ω) := by
    intro i ω η
    simp only [k, indicator, mem_prod]
    rw [← ker_conj_58e ω η, RCLike.norm_conj]
    simp only [and_comm]
  have hksl : ∀ (i : ι) (ω : E), ω ∈ (Ch i.1 : Set E) → ∀ η, k i (ω, η) = (Ch i.1).indicator (fun η => ‖kerPi_56g i.1 (m i.1) (f θ) ω η‖ ^ 2) η := by
    intro i ω hω η
    by_cases hη : η ∈ (Ch i.1 : Set E)
    · rw [indicator_of_mem hη]; exact indicator_of_mem (show (ω, η) ∈ (Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E) from ⟨hω, hη⟩) _
    · rw [indicator_of_notMem hη]
      exact indicator_of_notMem (fun h2 : (ω, η) ∈ (Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E) => hη h2.2) _
  have hks0 : ∀ (i : ι) (ω : E), ω ∉ (Ch i.1 : Set E) → ∀ η, k i (ω, η) = 0 := fun i ω hω η =>
    indicator_of_notMem (fun h2 : (ω, η) ∈ (Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E) => hω h2.1) _
  have hkne : ∀ i ω η, k i (ω, η) ≠ 0 → ω ∈ (Ch i.1 : Set E) ∧ η ∈ (Ch i.1 : Set E) := fun i ω η hne => by
    by_contra hcon
    exact hne (indicator_of_notMem (fun h2 : (ω, η) ∈ (Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E) => hcon h2) _)
  have hkm : ∀ i, Measurable (k i) := fun i =>
    ((kerPi_meas_58e i.2.1 (hsym i) hpos).norm.pow_const 2).indicator ((hCm i).prod (hCm i))
  have hsm : ∀ i, Measurable (s i) := fun i =>
    (((measurable_foldSum ((H.c1 θ hθ).2 J).continuous.measurable i.1).comp (WithLp.measurable_ofLp ..)).div
      ((measurable_foldSum (H.c1 θ hθ).1.continuous.measurable i.1).comp (WithLp.measurable_ofLp ..))).indicator (hCm i)
  have hkint : ∀ (i : ι) ω, Integrable (fun η => ‖kerPi_56g i.1 (m i.1) (f θ) ω η‖ ^ 2) (volume.restrict (Ch i.1)) := fun i ω =>
    (ker_memLp_58e i.2.1 (hsym i) hpos ω).integrable_norm_pow two_ne_zero
  have hmarg : ∀ i ω, Integrable (fun η => k i (ω, η)) ∧ ∫ η, k i (ω, η) = pd i ω := by
    intro i ω
    by_cases hω : ω ∈ (Ch i.1 : Set E)
    · simp only [hksl i ω hω]
      refine ⟨(integrable_indicator_iff (hCm i)).2 (hkint i ω), ?_⟩
      rw [integral_indicator (hCm i), ker_marg_58e i.2.1 (hsym i) hpos (hinj i)]
      exact (indicator_of_mem hω _).symm
    · simp only [hks0 i ω hω]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact (indicator_of_notMem hω _).symm⟩
  have hpdle : ∀ i ω, pd i ω ≤ C₀ := fun i ω => indicator_le' (fun ω _ => (hB i.1 i.2.1 i.2.2).1 ω) (fun _ _ => hC₀) ω
  have hpdnn : ∀ i ω, 0 ≤ pd i ω := fun i ω => indicator_nonneg (fun ω _ => hdg0 i ω) ω
  have hkbd : ∀ i z, k i z ≤ C₀ ^ 2 := fun i z => by
    refine indicator_le' (fun z _ => ?_) (fun _ _ => sq_nonneg _) z
    refine (ker_cs_58e i.2.1 (hsym i) hpos (hinj i) z.1 z.2).trans ?_
    rw [sq]
    exact mul_le_mul ((hB i.1 i.2.1 i.2.2).1 _) ((hB i.1 i.2.1 i.2.2).1 _) (hdg0 i _) hC₀
  have hscore : ∀ i ω, s i ω ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ)) := by
    intro i ω
    by_cases hω : ω ∈ (Ch i.1 : Set E)
    · have h1 := (hs1 i.1 i.2.1 (hi1 i)).2 ω hω
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have e1 : s i ω = scoreS_58d i.1 f θ J ω := indicator_of_mem hω _
      rw [sq_abs, mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-(γ J))) 2, ← Real.rpow_mul (by positivity), hJ,
        show -((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(d : ℝ) by push_cast; ring] at h2
      rw [e1]
      exact h2.trans (mul_le_mul_of_nonneg_right (by simp only [Cs]; nlinarith [sq_nonneg K2]) (by positivity))
    · have e1 : s i ω = 0 := indicator_of_notMem hω _
      rw [e1, zero_pow two_ne_zero]; positivity
  have hchE : ∀ ω : E, ∀ᶠ i in l, ω ∈ (Ch i.1 : Set E) := fun ω => hval.eventually (ev_mem_Ch_58e ω)
  have hfb : ∀ ω, |f θ ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_pos (hpos ω)]; exact (sup_58d H hθ ω).2
  have hlims : ∀ ω, Tendsto (fun i => s i ω) l (𝓝 (sD ω)) := by
    intro ω
    have h1 := ((tendsto_fold_58e H.decay (dJ_dom_58d H hθ J) ω).div (tendsto_fold_58e H.decay hfb ω) (hpos _).ne').comp hval
    refine h1.congr' ?_
    filter_upwards [hchE ω] with i hi
    exact (indicator_of_mem hi (scoreS_58d i.1 f θ J)).symm
  have hlimK : ∀ ω η, Tendsto (fun i : ι => kerPi_56g i.1 (m i.1) (f θ) ω η) l (𝓝 (PiD_58e (f θ) D ω η)) := fun ω η =>
    (tendsto_kerPi_58e hL hG H.decay (H.c1 θ hθ).1.continuous.measurable (H.even θ hθ) hpos hfb hE ω η).comp hval
  have hlimk : ∀ z, Tendsto (fun i => k i z) l (𝓝 (kD z)) := by
    rintro ⟨ω, η⟩
    refine ((hlimK ω η).norm.pow 2).congr' ?_
    filter_upwards [hchE ω, hchE η] with i h1 h2
    exact (indicator_of_mem (show (ω, η) ∈ (Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E) from ⟨h1, h2⟩)
      fun z : E × E => ‖kerPi_56g i.1 (m i.1) (f θ) z.1 z.2‖ ^ 2).symm
  have hlimpd : ∀ ω, Tendsto (fun i => pd i ω) l (𝓝 (pdD ω)) := by
    intro ω
    refine ((Complex.continuous_re.tendsto _).comp (hlimK ω ω)).congr' ?_
    filter_upwards [hchE ω] with i h1
    exact (indicator_of_mem h1 (diagPi_56g i.1 (m i.1) (f θ))).symm
  -- Step 2
  have hstep2 : ∀ (i : ι) (ω : E), ω ∈ (Ch i.1 : Set E) → ρ₁ ≤ ‖ω‖ → |diagPi_56g i.1 (m i.1) (f θ) ω - cD| ≤ C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ) ∧
      ∫ η in Ch i.1 ∩ {η | ‖ω‖ ^ (1 / 2 : ℝ) < distH i.1 (η - ω)}, ‖kerPi_56g i.1 (m i.1) (f θ) ω η‖ ^ 2 ≤
        (8 * C₁ + 4 * (C₀ * C₁)) * (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) := by
    intro i ω hω hρ
    obtain ⟨b1, b2⟩ := hB i.1 i.2.1 i.2.2
    obtain ⟨b3, b4⟩ := b2 ω hω hρ
    have hx : 0 ≤ C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ) := by positivity
    obtain ⟨a1, a2⟩ := loc_of_taper_58e i.2.1 (hsym i) hpos (hinj i) (b1 ω) hC₀ hx b3 b4
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, a2.trans ?_⟩
    have h1 := rpow_quarter_58e (hρ₁.trans hρ)
    have h2 : 0 ≤ 4 * C₁ + 2 * (C₀ * C₁) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  set A := 8 * C₁ + 4 * (C₀ * C₁)
  have hA : 0 ≤ A := by positivity
  have hT : SlTail_58e l s k δ pd kD pdD Cs (C₀ ^ 2) C₀ A ρ₁ := by
    refine
      { Cs_nn := hCs
        A_nn := hA
        k_nn := hkn
        k_bdd := hkbd
        k_meas := hkm
        k_sym := hks
        s_meas := hsm
        δ_meas := fun i => ((continuous_distH_58e i.1).comp (continuous_snd.sub continuous_fst)).measurable
        δ_nn := fun i ω η => distH_nonneg _ _
        δ_sym := fun i ω η => by simp only [δ]; rw [← distH_neg_58e, neg_sub]
        marg := hmarg
        pd_le := hpdle
        score := hscore
        loc := fun i ω hω => ?_
        lip := fun i ω η hω hne hd => ?_
        tri := fun i ω η hne => distH_tri_58e i.2.1 (hkne i ω η hne).2
        lim_k := hlimk
        lim_pd := hlimpd
        margD := fun ω => PiD_marg_58e (H.c1 θ hθ).1.continuous.measurable hpos hE ω }
    · by_cases hωC : ω ∈ (Ch i.1 : Set E)
      · have h1 := (hstep2 i ω hωC hω).2
        rw [← Real.sqrt_eq_rpow] at h1
        have hTm : MeasurableSet {η : E | √‖ω‖ < distH i.1 (η - ω)} :=
          measurableSet_lt measurable_const ((continuous_distH_58e i.1).comp (continuous_id.sub continuous_const)).measurable
        have e : ∀ η, {η | √‖ω‖ < δ i ω η}.indicator (fun η => ENNReal.ofReal (k i (ω, η))) η =
            (Ch i.1 ∩ {η : E | √‖ω‖ < distH i.1 (η - ω)}).indicator
              (fun η => ENNReal.ofReal (‖kerPi_56g i.1 (m i.1) (f θ) ω η‖ ^ 2)) η := by
          intro η
          by_cases h2 : √‖ω‖ < distH i.1 (η - ω)
          · rw [indicator_of_mem (show η ∈ {η | √‖ω‖ < δ i ω η} from h2), hksl i ω hωC]
            by_cases h3 : η ∈ (Ch i.1 : Set E)
            · rw [indicator_of_mem h3, indicator_of_mem (show η ∈ (Ch i.1 : Set E) ∩ {η : E | √‖ω‖ < distH i.1 (η - ω)} from ⟨h3, h2⟩)]
            · rw [indicator_of_notMem h3, ENNReal.ofReal_zero,
                indicator_of_notMem (fun h4 : η ∈ (Ch i.1 : Set E) ∩ {η : E | √‖ω‖ < distH i.1 (η - ω)} => h3 h4.1)]
          · rw [indicator_of_notMem (fun h4 : η ∈ {η | √‖ω‖ < δ i ω η} => h2 h4),
              indicator_of_notMem (fun h4 : η ∈ (Ch i.1 : Set E) ∩ {η : E | √‖ω‖ < distH i.1 (η - ω)} => h2 h4.2)]
        simp only [e]
        rw [lintegral_indicator ((hCm i).inter hTm), ← ofReal_integral_eq_lintegral_ofReal
          (IntegrableOn.mono_set (hkint i ω) inter_subset_left) (ae_of_all _ fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal h1
      · simp only [hks0 i ω hωC, ENNReal.ofReal_zero, indicator_zero, lintegral_zero]; exact zero_le
    · obtain ⟨h1, h2⟩ := hkne i ω η hne
      have h3 := hs2 i.1 i.2.1 (hi1 i) ω h1 (hρ₁.trans hω) η hd
      have e1 : s i ω = scoreS_58d i.1 f θ J ω := indicator_of_mem h1 _
      have e2 : s i η = scoreS_58d i.1 f θ J η := indicator_of_mem h2 _
      rw [e1, e2, ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-(γ J + 1))) 2, ← Real.rpow_mul (by positivity), hJ,
        show -((d : ℝ) / 2 + 1) * ((2 : ℕ) : ℝ) = -((d : ℝ) + 2) by push_cast; ring]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)
      simp only [Cs]; nlinarith [sq_nonneg K1]
  -- integrability on `C_h × C_h`
  have hfin : ∀ i : ι, volume (Ch i.1 : Set E) < ⊤ := fun i => (isCompact_Ch i.1).measure_lt_top
  have hsb : ∀ i ω, |s i ω| ≤ √Cs := fun i ω => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ((hscore i ω).trans (mul_le_of_le_one_right hCs ?_))
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by simp)
  have hkI : ∀ i, Integrable (k i) (volume.prod volume) := by
    intro i
    refine (integrable_indicator_iff ((hCm i).prod (hCm i))).2 ?_
    refine Measure.integrableOn_of_bounded (M := C₀ ^ 2) ?_ ((kerPi_meas_58e i.2.1 (hsym i) hpos).norm.pow_const 2).aestronglyMeasurable ?_
    · rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (hfin i) (hfin i)).ne
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), sq C₀]
      exact (ker_cs_58e i.2.1 (hsym i) hpos (hinj i) z.1 z.2).trans
        (mul_le_mul ((hB i.1 i.2.1 i.2.2).1 _) ((hB i.1 i.2.1 i.2.2).1 _) (hdg0 i _) hC₀)
  have int1 : ∀ i, Integrable (fun z : E × E => s i z.1 ^ 2 * k i z) (volume.prod volume) := fun i =>
    (hkI i).bdd_mul (c := √Cs ^ 2) (((hsm i).comp measurable_fst).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsb i _) 2)
  have int2 : ∀ i, Integrable (fun z : E × E => s i z.1 * s i z.2 * k i z) (volume.prod volume) := fun i =>
    (hkI i).bdd_mul (c := √Cs * √Cs) (((hsm i).comp measurable_fst).mul ((hsm i).comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hsb i _) (hsb i _) (abs_nonneg _) (Real.sqrt_nonneg _))
  have int3 : ∀ i, Integrable (fun z : E × E => s i z.2 ^ 2 * k i z) (volume.prod volume) := fun i =>
    (hkI i).bdd_mul (c := √Cs ^ 2) (((hsm i).comp measurable_snd).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsb i _) 2)
  have intB : ∀ i, Integrable (fun z : E × E => (s i z.1 - s i z.2) ^ 2 * k i z) (volume.prod volume) := fun i => by
    refine (((int1 i).add (int3 i)).sub ((int2 i).const_mul 2)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have ind : ∀ (i : ι) (g : E → ℝ), Measurable g → (∃ B, ∀ ω, |g ω| ≤ B) → (∀ ω, ω ∉ (Ch i.1 : Set E) → g ω = 0) → Integrable g := by
    rintro i g hg ⟨B, hgB⟩ h0
    have e : g = (Ch i.1 : Set E).indicator g := by
      funext ω
      by_cases h1 : ω ∈ (Ch i.1 : Set E)
      · rw [indicator_of_mem h1]
      · rw [indicator_of_notMem h1, h0 ω h1]
    rw [e, integrable_indicator_iff (hCm i)]
    exact Measure.integrableOn_of_bounded (M := B) (hfin i).ne hg.aestronglyMeasurable (ae_of_all _ hgB)
  have hs0 : ∀ (i : ι) (ω : E), ω ∉ (Ch i.1 : Set E) → s i ω = 0 := fun i ω h1 => indicator_of_notMem h1 _
  have hpm : ∀ i, Measurable (pd i) := fun i => by
    have : pd i = fun ω => ∫ η, k i (ω, η) := funext fun ω => ((hmarg i ω).2).symm
    rw [this]
    exact ((hkm i).stronglyMeasurable.integral_prod_right').measurable
  have hs2b : ∀ i ω, |s i ω ^ 2| ≤ √Cs ^ 2 := fun i ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsb i _) 2
  have ints : ∀ i, Integrable (fun ω => s i ω ^ 2) := fun i =>
    ind i _ ((hsm i).pow_const 2) ⟨_, hs2b i⟩ fun ω h1 => by rw [hs0 i ω h1]; simp
  have intpd : ∀ i, Integrable (fun ω => s i ω ^ 2 * pd i ω) := fun i =>
    ind i _ (((hsm i).pow_const 2).mul (hpm i)) ⟨√Cs ^ 2 * C₀, fun ω => by
      rw [abs_mul, abs_of_nonneg (hpdnn i ω)]
      exact mul_le_mul (hs2b i ω) (hpdle i ω) (hpdnn i ω) (sq_nonneg _)⟩ fun ω h1 => by rw [hs0 i ω h1]; simp
  have trace : ∀ i : ι, 2 * fisherJJ_58d i.1 (m i.1) f θ J = ∫ z, s i z.1 * s i z.2 * k i z ∂(volume.prod volume) := by
    intro i
    rw [(fisher_dbl_58e H hΘ hθ J i.2.1 (hi1 i) (hinj i)).2, Measure.prod_restrict, ← integral_indicator ((hCm i).prod (hCm i))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ (Ch i.1 : Set E) ×ˢ (Ch i.1 : Set E)
    · rw [indicator_of_mem hz]
      simp only [s, k]
      rw [indicator_of_mem hz, indicator_of_mem hz.1, indicator_of_mem hz.2]
    · rw [indicator_of_notMem hz]
      simp only [k]; rw [indicator_of_notMem hz, mul_zero]
  have whittle : ∀ i : ι, 2 * whittleJJ_58d D i.1 f θ J = cD * ∫ ω, s i ω ^ 2 := by
    intro i
    have e : ∫ ω, s i ω ^ 2 = ∫ ω in Ch i.1, scoreS_58d i.1 f θ J ω ^ 2 := by
      rw [← integral_indicator (hCm i)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      by_cases h1 : ω ∈ (Ch i.1 : Set E)
      · rw [indicator_of_mem h1]; simp only [s]; rw [indicator_of_mem h1]
      · rw [indicator_of_notMem h1, hs0 i ω h1]; simp
    rw [e, whittleJJ_58d]
    simp only [cD]; field_simp
  -- Step 4
  obtain ⟨hBint, hBlim⟩ := P2_secondlimit_B (s := s) (k := k) (l := l) (sD := sD) (kD := kD) (Cs := √Cs) (Ck := C₀ ^ 2)
    { k_nn := hkn, s_bdd := hsb, k_bdd := hkbd, k_meas := hkm, lim_k := hlimk, intB := intB
      tail := sl_tail_58e hT fun _ => sq_nonneg _ } hks hsm hlims
  -- Step 3
  set Cd := Cs * (2 * C₁ + (C₀ + cD) * (1 + ρ₁) ^ (1 / 4 : ℝ))
  have hdom : ∀ i ω, |s i ω ^ 2 * (pd i ω - cD)| ≤ Cd * (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) := by
    intro i ω
    by_cases hω : ω ∈ (Ch i.1 : Set E)
    · have e1 : pd i ω = diagPi_56g i.1 (m i.1) (f θ) ω := indicator_of_mem hω _
      have h2 : |pd i ω - cD| ≤ (2 * C₁ + (C₀ + cD) * (1 + ρ₁) ^ (1 / 4 : ℝ)) * (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) := by
        rw [add_mul]
        have p1 : 0 ≤ 2 * C₁ * (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) := by positivity
        have p2 : 0 ≤ (C₀ + cD) * (1 + ρ₁) ^ (1 / 4 : ℝ) * (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) := by positivity
        by_cases hr : ρ₁ ≤ ‖ω‖
        · have h3 := (hstep2 i ω hω hr).1
          have h4 := mul_le_mul_of_nonneg_left (rpow_quarter_58e (hρ₁.trans hr)) hC₁
          rw [e1]; linarith
        · push Not at hr
          have h3 : |pd i ω - cD| ≤ C₀ + cD := abs_le.2 ⟨by linarith [hpdnn i ω], by linarith [hpdle i ω]⟩
          have h4 : 1 ≤ (1 + ρ₁) ^ (1 / 4 : ℝ) * (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) := by
            rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
            exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have h5 := le_mul_of_one_le_right (by positivity : 0 ≤ C₀ + cD) h4
          linarith
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul (hscore i ω) h2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [show -((d : ℝ) + 1 / 4) = -(d : ℝ) + -(1 / 4) by ring, Real.rpow_add (by positivity)]
      simp only [Cd]; ring
    · rw [hs0 i ω hω]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero]; positivity
  have hdi : Integrable fun ω : E => Cd * (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4)) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul Cd
  have hAlimpt : ∀ ω, Tendsto (fun i => s i ω ^ 2 * (pd i ω - cD)) l (𝓝 (sD ω ^ 2 * (pdD ω - cD))) := fun ω =>
    ((hlims ω).pow 2).mul ((hlimpd ω).sub_const cD)
  have hAm : ∀ i, Measurable fun ω => s i ω ^ 2 * (pd i ω - cD) := fun i => ((hsm i).pow_const 2).mul ((hpm i).sub_const _)
  have hAlim : Tendsto (fun i => ∫ ω, s i ω ^ 2 * (pd i ω - cD)) l (𝓝 (∫ ω, sD ω ^ 2 * (pdD ω - cD))) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun i => (hAm i).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ fun ω => hdom i ω) hdi (ae_of_all _ hAlimpt)
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hAint : Integrable fun ω => sD ω ^ 2 * (pdD ω - cD) := by
    refine hdi.mono' (measurable_of_tendsto_metrizable (f := fun n ω => s (u n) ω ^ 2 * (pd (u n) ω - cD))
      (fun n => hAm _) (tendsto_pi_nhds.2 fun ω => (hAlimpt ω).comp hu)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    exact le_of_tendsto (hAlimpt ω).norm (Eventually.of_forall fun i => hdom i ω)
  refine ⟨fun ω hω => ?_, hAint, hBint, ?_⟩
  · refine le_of_tendsto ((hlimpd ω).sub_const cD).abs ?_
    filter_upwards [hchE ω] with i hi
    have e1 : pd i ω = diagPi_56g i.1 (m i.1) (f θ) ω := indicator_of_mem hi _
    rw [e1]; exact (hstep2 i ω hi hω).1
  · -- Step 0 and the conclusion
    have hdec : ∀ i : ι, fisherJJ_58d i.1 (m i.1) f θ J - whittleJJ_58d D i.1 f θ J =
        1 / 2 * ((∫ ω, s i ω ^ 2 * (pd i ω - cD)) - P2slB (s i) (k i)) := by
      intro i
      have h1 := P2_secondlimit_decomp (c := cD) (Ih := fisherJJ_58d i.1 (m i.1) f θ J) (Jh := whittleJJ_58d D i.1 f θ J)
        (s i) (pd i) (k i) (hks i) (fun ω => (hmarg i ω).2) (int1 i) (int2 i) (ints i) (intpd i) (trace i) (whittle i)
      simp only [P2slA] at h1
      linarith
    have h2 : Tendsto (fun i : ι => fisherJJ_58d i.1 (m i.1) f θ J - whittleJJ_58d D i.1 f θ J) l
        (𝓝 (1 / 2 * ((∫ ω, sD ω ^ 2 * (pdD ω - cD)) - P2slB sD kD))) := by
      simp only [hdec]; exact (hAlim.sub hBlim).const_mul _
    have h3 : (1 / 2 * ((∫ ω, sD ω ^ 2 * (pdD ω - cD)) - P2slB sD kD)) = 1 / 2 * (∫ ω, sD ω ^ 2 * (pdD ω - cD)) -
        1 / 4 * ∫ z, (sD z.1 - sD z.2) ^ 2 * kD z ∂(volume.prod volume) := by
      simp only [P2slB]; ring
    rw [h3] at h2
    exact (tendsto_comap'_iff hrange).1 h2

/-! ## The paper statement -/

/-- `s = ∂_J log f_θ`, as a function of `ω`. -/
def logScore_58e (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ : P3Vec q) (J : Fin q) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t : ℝ => Real.log (f (θ + t • EuclideanSpace.single J 1) (WithLp.ofLp ω))) 0

/-- `L_D = ½∫s²{Π_D(ω,ω) - c_D}dω - ¼∬{s(ω)-s(η)}²|Π_D(ω,η)|²dωdη`. -/
def limLD_58e (D : Set (EuclideanSpace ℝ (Fin d))) (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)]
    (s : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  1 / 2 * (∫ ω, s ω ^ 2 * (diagD_58e f D ω - volume.real D / (2 * π) ^ d)) -
    1 / 4 * (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (s z.1 - s z.2) ^ 2 * ‖PiD_58e f D z.1 z.2‖ ^ 2
      ∂(volume.prod volume))

lemma logScore_eq_58e {Θ' : Set (P3Vec q)} (hΘ : IsOpen Θ') {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) (ω : E) :
    logScore_58e f θ J ω = dJ_58d f θ J (WithLp.ofLp ω) / f θ (WithLp.ofLp ω) := by
  have h0 : θ + (0 : ℝ) • EuclideanSpace.single J (1 : ℝ) = θ := by simp
  have h1 := line_deriv_58d H hΘ (θ := θ) J (t := 0) (by rw [h0]; exact hθ) (WithLp.ofLp ω)
  have h2 := h1.log (by rw [h0]; exact (pos_58d H hθ _).ne')
  rw [h0] at h2
  exact h2.deriv

/-- **`prop:secondlimit`** (second-order limit). `D` is bounded, `|D| > 0`, with a Lipschitz boundary; Assumptions A-B hold on
the open set `Θ'` (`AssAB_56a`), `θ ∈ Θ'` is the truth, `θ_J` has order `γ_J = d/2`; `m h` enumerates the full grid
`G_h = hℤ^d ∩ D` (`FullGrid_58e`). `f = f_θ`, `s = ∂_J log f`, `c_D = |D|(2π)^{-d}`, `e_t(ω) = e^{-i⟨t,ω⟩}` (`wave (-t)`).
Then `f(ω)dω` is finite and
* the objects: `HS_58e f (-D)` is the closed span `H_D` of `{e_t : t ∈ D}` in `L²(f dω)`; `K_D(ω,η) = ⟪k_ω,k_η⟫` (`KS_58e`)
  is its reproducing kernel: `k_η ∈ H_D`, `⟪k_η,e_t⟫ = e_t(η)` for `t ∈ D`, every `p ∈ H_D` has the version `ω ↦ ⟪k_ω,p⟫`;
  `Π_D(ω,η) = f(ω)^{1/2}f(η)^{1/2}K_D(ω,η)` (`PiD_58e`), `Π_D(ω,ω)` is real (`diagD_58e`);
* `|Π_D(ω,ω) - c_D| ≤ C|ω|^{-1/4}` for `|ω| ≥ ρ₀`;
* both integrals of `L_D` converge absolutely;
* `I_{h,JJ} - Ĩ_{h,JJ} → L_D` as `h ↓ 0` (`fisherJJ_58d`: the Fisher information `E_θ[(∂_Jℓ)²]` of the data on `G_h`;
  `whittleJJ_58d`), hence along any sequence `h_k ↓ 0`. -/
theorem prop_secondlimit_paper_58e {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D)
    (hL : LipBoundary_56e D) {Θ' : Set (P3Vec q)} (hΘ : IsOpen Θ') {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ}
    {c C β : ℝ} (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) (hJ : γ J = d / 2)
    {N : ℝ → ℕ} {m : ∀ h, Fin (N h) → Fin d → ℤ} (hG : FullGrid_58e D N m) :
    ∃ _ : IsFiniteMeasure (specMeas_56e (f θ)),
      ((∀ η : EuclideanSpace ℝ (Fin d), evVec_58e (f θ) (-D) η ∈ HS_58e (f θ) (-D) ∧
          (∀ t ∈ D, ⟪evVec_58e (f θ) (-D) η, waveLp_58e (f θ) (-t)⟫_ℂ = Complex.exp (-Complex.I * (⟪t, η⟫_ℝ : ℂ))) ∧
          PiD_58e (f θ) D η η = ((diagD_58e (f θ) D η : ℝ) : ℂ)) ∧
        ∀ p ∈ HS_58e (f θ) (-D), (fun ω => ⟪evVec_58e (f θ) (-D) ω, p⟫_ℂ) =ᵐ[specMeas_56e (f θ)] p) ∧
      (∃ C' ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ω : EuclideanSpace ℝ (Fin d), ρ₀ ≤ ‖ω‖ →
        |diagD_58e (f θ) D ω - volume.real D / (2 * π) ^ d| ≤ C' * ‖ω‖ ^ (-(1 / 4) : ℝ)) ∧
      Integrable (fun ω => logScore_58e f θ J ω ^ 2 * (diagD_58e (f θ) D ω - volume.real D / (2 * π) ^ d)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (logScore_58e f θ J z.1 - logScore_58e f θ J z.2) ^ 2 * ‖PiD_58e (f θ) D z.1 z.2‖ ^ 2) (volume.prod volume) ∧
      Tendsto (fun h => fisherJJ_58d h (m h) f θ J - whittleJJ_58d D h f θ J) (𝓝[>] 0)
        (𝓝 (limLD_58e D (f θ) (logScore_58e f θ J))) ∧
      ∀ hs : ℕ → ℝ, (∀ i, 0 < hs i) → Tendsto hs atTop (𝓝 0) →
        Tendsto (fun i => fisherJJ_58d (hs i) (m (hs i)) f θ J - whittleJJ_58d D (hs i) f θ J) atTop
          (𝓝 (limLD_58e D (f θ) (logScore_58e f θ J))) := by
  have hpos := pos_58d H hθ
  have hfin : IsFiniteMeasure (specMeas_56e (f θ)) :=
    SpecDens_56e.isFiniteMeasure ⟨fun ξ => (hpos ξ).le, (H.c1 θ hθ).1.continuous.measurable, 2 * β, H.decay, C,
      fun ξ => (sup_58d H hθ ξ).2⟩
  have hC := (H.C_pos hθ).le
  have hc' : 0 < c * (√(d : ℝ) + 1) ^ (-(2 * β)) := mul_pos H.c_pos (Real.rpow_pos_of_pos (by positivity) _)
  -- the evaluation vectors
  obtain ⟨CF, hCF, hR⟩ : ∃ CF : ℝ, 0 ≤ CF ∧ DensR_58e (f θ) CF (2 * β) := by
    have hs0 : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans H.decay.le
    refine ⟨C / c, div_nonneg hC H.c_pos.le, div_nonneg hC H.c_pos.le, hpos, (H.c1 θ hθ).1.continuous.measurable, fun ω ζ => ?_⟩
    have e : ∀ x : E, Partials19b.eNorm (WithLp.ofLp x) = ‖x‖ := fun x => by
      simp [Partials19b.eNorm, Partials19b.nsq, EuclideanSpace.norm_eq]
    have h1 := (H.bounds θ hθ (WithLp.ofLp ω)).2
    have h2 := (H.bounds θ hθ (WithLp.ofLp (ω - ζ))).1
    rw [e] at h1 h2
    have h3 : (1 + ‖ω‖) ^ (-(2 * β)) ≤ (1 + ‖ζ‖) ^ (2 * β) * (1 + ‖ω - ζ‖) ^ (-(2 * β)) := by
      have h4 : 1 + ‖ω - ζ‖ ≤ (1 + ‖ω‖) * (1 + ‖ζ‖) := by
        nlinarith [norm_sub_le ω ζ, mul_nonneg (norm_nonneg ω) (norm_nonneg ζ)]
      have h5 := Real.rpow_le_rpow (by positivity) h4 hs0
      rw [Real.mul_rpow (by positivity) (by positivity)] at h5
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith
    calc f θ (WithLp.ofLp ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * β)) := h1
      _ ≤ C * ((1 + ‖ζ‖) ^ (2 * β) * (1 + ‖ω - ζ‖) ^ (-(2 * β))) := mul_le_mul_of_nonneg_left h3 hC
      _ = C / c * (1 + ‖ζ‖) ^ (2 * β) * (c * (1 + ‖ω - ζ‖) ^ (-(2 * β))) := by
        have := H.c_pos.ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by have := H.c_pos; positivity)
  obtain ⟨Ce, -, hev⟩ := evVec_spec_58e (S := -D) hD.neg CF (2 * β) hCF
  have hE : EvSpec_58e (f θ) (-D) Ce := ⟨fun η => (hev (f θ) hR η).1, fun η => (hev (f θ) hR η).2.1, fun η => (hev (f θ) hR η).2.2⟩
  -- Step 2
  obtain ⟨C₁, ρ₁, h₁, hC₁, hρ₁, hh₁, hh₁1, hb1, hb2⟩ := twosided_58d H hD hD0 hL hθ
  have hB : SlBounds_58e (volume.real D / (2 * π) ^ d) N m (f θ) C₁ C₁ ρ₁ h₁ := by
    intro h hh hhh
    refine ⟨fun ω => (hb1 h hh (hhh.trans hh₁1) _ _ (hG.inj h hh) (fun k => (hG.mem h hh _).1 ⟨k, rfl⟩) ω).2, fun ω hω hρ => ?_⟩
    obtain ⟨a1, a, Nn, hNn, a2, a3, a4⟩ := hb2 h hh hhh _ _ (hG.inj h hh) (hG.mem h hh) ω hω hρ
    refine ⟨by linarith [(abs_le.1 a1).2], a, Nn, hNn, ?_⟩
    have hg := gridSymb_58d H hθ hh
    simp only [← uV_sq_58e hg hpos (m := m h)]
    exact ⟨a2, by rw [le_div_iff₀ hNn] at a3; exact a3, a4⟩
  obtain ⟨r1, r2, r3, r4⟩ := secondlimit_core_58e hL hΘ H hθ J hJ hG hE hC₁.le hC₁.le (by linarith) hh₁ hh₁1 hB
  simp only [← logScore_eq_58e hΘ H hθ J] at r2 r3 r4
  refine ⟨hfin, ⟨fun η => ⟨hE.mem η, fun t ht => ?_, ?_⟩, fun p hp => hE.rep_ae hp⟩, ⟨C₁, ρ₁, by linarith, r1⟩, r2, r3, r4, fun hs hs0 hsl => ?_⟩
  · rw [hE.eval η _ (Set.neg_mem_neg.2 ht)]
    unfold wave
    rw [inner_neg_left]; congr 1; push_cast; ring
  · have h1 : ⟪evVec_58e (f θ) (-D) η, evVec_58e (f θ) (-D) η⟫_ℂ = ((‖evVec_58e (f θ) (-D) η‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [diagD_58e, PiD_58e, KS_58e, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  · exact r4.comp (tendsto_nhdsWithin_iff.2 ⟨hsl, Eventually.of_forall hs0⟩)

/-- The full grid designs exist. -/
theorem exists_fullGrid_58e {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) :
    ∃ (N : ℝ → ℕ) (m : ∀ h, Fin (N h) → Fin d → ℤ), FullGrid_58e D N m := by
  classical
  have key : ∀ h : ℝ, ∃ x : Σ n : ℕ, Fin n → Fin d → ℤ, 0 < h → Function.Injective x.2 ∧
      ∀ z : Fin d → ℤ, (∃ k, x.2 k = z) ↔ h • (zE z : E) ∈ D := by
    intro h
    by_cases hh : 0 < h
    · have hfin : {z : Fin d → ℤ | h • (zE z : E) ∈ D}.Finite := by
        obtain ⟨R, hR⟩ := hD.exists_norm_le
        refine (Set.finite_Icc (fun _ : Fin d => -⌈R / h⌉) (fun _ => ⌈R / h⌉)).subset fun z hz => ?_
        have h1 : ∀ i, |(z i : ℝ)| ≤ R / h := fun i => by
          have h2 := (PiLp.norm_apply_le (h • (zE z : E)) i).trans (hR _ hz)
          have h3 : (h • (zE z : E)) i = h * z i := by simp [zE, zvec]
          rw [h3, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at h2
          rw [le_div_iff₀ hh]; linarith
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have h4 := (neg_le_of_abs_le (h1 i))
          have h5 := Int.le_ceil (R / h)
          have : (((-⌈R / h⌉ : ℤ)) : ℝ) ≤ z i := by push_cast; linarith
          exact_mod_cast this
        · have h4 := le_of_abs_le (h1 i)
          exact_mod_cast h4.trans (Int.le_ceil (R / h))
      set S := hfin.toFinset
      refine ⟨⟨S.card, fun k => (S.equivFin.symm k : Fin d → ℤ)⟩, fun _ => ⟨fun a b hab => ?_, fun z => ⟨?_, fun hz => ?_⟩⟩⟩
      · exact S.equivFin.symm.injective (Subtype.ext hab)
      · rintro ⟨k, rfl⟩
        have := (S.equivFin.symm k).2
        exact hfin.mem_toFinset.1 this
      · exact ⟨S.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩, by simp⟩
    · exact ⟨⟨0, Fin.elim0⟩, fun h' => absurd h' hh⟩
  choose x hx using key
  exact ⟨fun h => (x h).1, fun h => (x h).2, fun h hh => (hx h hh).1, fun h hh => (hx h hh).2⟩

end MLEJets.Bridge
#print axioms MLEJets.Bridge.secondlimit_core_58e
#print axioms MLEJets.Bridge.prop_secondlimit_paper_58e
#print axioms MLEJets.Bridge.exists_fullGrid_58e
