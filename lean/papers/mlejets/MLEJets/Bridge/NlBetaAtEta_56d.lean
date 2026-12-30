import MLEJets.Bridge.QuCommuteNlTruth_56d
import MLEJets.Bridge.NlBetaInfoEps_55f

/-!
# the hypotheses of `prop:qucommute` (noiseless half) at any fixed nuisance value

Paper: `supp/part1.tex` l.706 ("any nuisance fixed"). `atEta_56d`: the family `P` re-centred at `(ϑ₀, η)`. `ass:nlbeta`(ii) and the
limit `|ω|^ds_J² → A` are assumed at `η₀` only and transferred by the bound `|∂_η∂_a log f| ≤ Cw_{γ'}`, `2γ' > d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Part1Lower

/-- **Perturbation of a Gram bound** by functions of bounded norms. -/
lemma gram_pert_56d {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {q : ℕ} {f g : Fin q → Ω → ℝ}
    (hf : ∀ b, MemLp (f b) 2 μ) (hg : ∀ b, MemLp (g b) 2 μ) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hgB : ∀ b, ∫ ω, (g b ω - f b ω) ^ 2 ∂μ ≤ B) (hfB : ∀ b, 4 * q * B ≤ c * ∫ ω, f b ω ^ 2 ∂μ)
    (hfB' : ∀ b, B ≤ ∫ ω, f b ω ^ 2 ∂μ)
    (hG : ∀ v : Fin q → ℝ, c * ∑ b, v b ^ 2 * ∫ ω, f b ω ^ 2 ∂μ ≤ ∫ ω, (∑ b, v b * f b ω) ^ 2 ∂μ) (v : Fin q → ℝ) :
    c / 16 * ∑ b, v b ^ 2 * ∫ ω, g b ω ^ 2 ∂μ ≤ ∫ ω, (∑ b, v b * g b ω) ^ 2 ∂μ := by
  have hd : ∀ b, MemLp (fun ω => g b ω - f b ω) 2 μ := fun b => (hg b).sub (hf b)
  have hsf : MemLp (fun ω => ∑ b, v b * f b ω) 2 μ := memLp_finsetSum _ fun b _ => (hf b).const_mul (v b)
  have hsg : MemLp (fun ω => ∑ b, v b * g b ω) 2 μ := memLp_finsetSum _ fun b _ => (hg b).const_mul (v b)
  have h1 : ∫ ω, (∑ b, v b * f b ω) ^ 2 ∂μ ≤ 2 * ∫ ω, (∑ b, v b * g b ω) ^ 2 ∂μ +
      2 * ∑ b, (q : ℝ) * (v b ^ 2 * ∫ ω, (g b ω - f b ω) ^ 2 ∂μ) := by
    have hi : Integrable (fun ω => 2 * (∑ b, v b * g b ω) ^ 2 + 2 * ∑ b, (q : ℝ) * (v b ^ 2 * (g b ω - f b ω) ^ 2)) μ :=
      (hsg.integrable_sq.const_mul 2).add ((integrable_finsetSum _ fun b _ =>
        (((hd b).integrable_sq.const_mul (v b ^ 2)).const_mul (q : ℝ))).const_mul 2)
    have h2 := integral_mono hsf.integrable_sq hi fun ω => ?_
    · refine h2.trans (le_of_eq ?_)
      rw [integral_add (hsg.integrable_sq.const_mul 2) ((integrable_finsetSum _ fun b _ =>
        (((hd b).integrable_sq.const_mul (v b ^ 2)).const_mul (q : ℝ))).const_mul 2), integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun b _ => ((hd b).integrable_sq.const_mul (v b ^ 2)).const_mul (q : ℝ)]
      simp only [integral_const_mul]
    · have h3 : (∑ b, v b * (g b ω - f b ω)) ^ 2 ≤ ∑ b, (q : ℝ) * (v b ^ 2 * (g b ω - f b ω) ^ 2) := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => v b * (g b ω - f b ω))
        rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum] at this
        simpa only [mul_pow] using this
      have h4 : ∑ b, v b * (g b ω - f b ω) = ∑ b, v b * g b ω - ∑ b, v b * f b ω := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [h4] at h3
      show (∑ b, v b * f b ω) ^ 2 ≤ _
      nlinarith [sq_nonneg (2 * ∑ b, v b * g b ω - ∑ b, v b * f b ω)]
  have h2 : ∑ b, (q : ℝ) * (v b ^ 2 * ∫ ω, (g b ω - f b ω) ^ 2 ∂μ) ≤ c / 4 * ∑ b, v b ^ 2 * ∫ ω, f b ω ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h5 := mul_le_mul_of_nonneg_left (hgB b) (by positivity : 0 ≤ (q : ℝ) * v b ^ 2)
    have h6 := mul_le_mul_of_nonneg_left (hfB b) (sq_nonneg (v b))
    nlinarith
  have h3 : ∀ b, ∫ ω, g b ω ^ 2 ∂μ ≤ 4 * ∫ ω, f b ω ^ 2 ∂μ := fun b => by
    have h7 : ∫ ω, g b ω ^ 2 ∂μ ≤ ∫ ω, (2 * f b ω ^ 2 + 2 * (g b ω - f b ω) ^ 2) ∂μ :=
      integral_mono (hg b).integrable_sq (((hf b).integrable_sq.const_mul 2).add ((hd b).integrable_sq.const_mul 2))
        fun ω => by show g b ω ^ 2 ≤ _; nlinarith [sq_nonneg (2 * f b ω - g b ω)]
    rw [integral_add ((hf b).integrable_sq.const_mul 2) ((hd b).integrable_sq.const_mul 2), integral_const_mul,
      integral_const_mul] at h7
    linarith [hgB b, hfB' b]
  have h4 : c / 16 * ∑ b, v b ^ 2 * ∫ ω, g b ω ^ 2 ∂μ ≤ c / 4 * ∑ b, v b ^ 2 * ∫ ω, f b ω ^ 2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have := mul_le_mul_of_nonneg_left (h3 b) (by positivity : 0 ≤ c / 16 * v b ^ 2)
    nlinarith
  linarith [hG v]

namespace NlBetaFamily

variable {d q r : ℕ} (P : NlBetaFamily q r d)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma NlBetaAss_52m.th0_mem_56d (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : P.ϑ0 ∈ Θ' :=
  h.sub (interior_subset h.mem_int)

lemma NlBetaAss_52m.eta0_mem_56d (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : P.η0 ∈ H' := by
  obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem

/-- The family `P` with the nuisance `η ∈ H'` in the place of `η₀`: same densities, same `ϑ₀`. -/
def atEta_56d (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {η : P2Vec r} (hη : η ∈ H') : NlBetaFamily q r d :=
  { P with
    η0 := η
    c0 := c
    C0 := C
    c0_pos := h.c_pos
    lo := fun ω => by have := (h.twoSided _ (h.th0_mem_56d P) η hη ω).1; rwa [P.β0_eq] at this
    hi := fun ω => by have := (h.twoSided _ (h.th0_mem_56d P) η hη ω).2; rwa [P.β0_eq] at this
    Cβ := C + 2
    score_β := fun ω => by
      have h1 := h.Fβ _ (h.th0_mem_56d P) η hη ω
      have hn := norm_nonneg ω
      have h2 : |2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2)| ≤ 2 := by
        have a1 : Real.log (1 + ‖ω‖ ^ 2) ≤ 2 * Real.log (1 + ‖ω‖) := by
          rw [← Real.log_rpow (by positivity)]
          exact Real.log_le_log (by positivity) (by norm_num; nlinarith)
        have a2 : 2 * Real.log (1 + ‖ω‖) ≤ Real.log 2 + Real.log (1 + ‖ω‖ ^ 2) := by
          rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_rpow (by positivity)]
          exact Real.log_le_log (by positivity) (by norm_num; nlinarith [sq_nonneg (1 - ‖ω‖)])
        have a3 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
        rw [abs_le]; constructor <;> linarith
      calc _ = |(P.Dℓ P.ϑ0 η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) +
            (2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2) }

/-- `|s_a(η) − s_a(η₀)| ≤ Mw_{γ'}` on `H'`. -/
lemma NlBetaAss_52m.score_eta_56d (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {η : P2Vec r} (hη : η ∈ H') :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Fin q) (ω : E), |P.Dℓ P.ϑ0 η ω (Pi.single a 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1)| ≤
      M * (1 + ‖ω‖) ^ (-γ') := by
  obtain ⟨Cη, RH, hn⟩ := h.nuis
  have hC : 0 ≤ C := h.C_nonneg_52m
  refine ⟨C * ‖η - P.η0‖, by positivity, fun a ω => ?_⟩
  choose! G hG hGn using fun e (he : e ∈ H') => h.nuisMixed e he ω a
  have := hn.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hGn hn.mem hη
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  show C * (1 + ‖ω‖) ^ (-γ') * _ = _
  ring

lemma sigK_eq_phiK_56d (K' : ℝ) (b : Fin q) (ω : E) : P.sigK K' b ω = P.phiK K' b ω := by
  unfold sigK phiK
  by_cases h1 : b = P.iτ
  · subst h1; rw [if_neg P.τβ, if_pos rfl, add_zero]; exact P.score_τ _ _ _
  · by_cases h2 : b = P.iβ
    · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]; rfl
    · rw [if_neg h2, if_neg h1, if_neg h2, add_zero]; rfl

lemma annulus_finite_56d (K' : ℝ) : IsFiniteMeasure (volume.restrict (closedAnnulus 1 K' : Set E)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hs : (closedAnnulus 1 K' : Set E) ⊆ closedBall 0 K' := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  exact (measure_mono hs).trans_lt measure_closedBall_lt_top

lemma sigK_memLp_56d (K' : ℝ) (b : Fin q) : MemLp (P.sigK K' b) 2 (volume.restrict (closedAnnulus 1 K' : Set E)) := by
  have := annulus_finite_56d (d := d) K'
  obtain ⟨ε, hε, Kl, s', hs', hl⟩ := P.locDom P.ϑ0 P.η0
  have hm : Measurable (P.sigK K' b) := (P.measD P.ϑ0 P.η0 b).add_const _
  refine MemLp.of_bound hm.aestronglyMeasurable (|Kl| * (1 + Real.log (1 + K')) + |if b = P.iβ then 2 * Real.log K' else 0|) ?_
  refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
  have h1 := (hl P.ϑ0 (mem_ball_self hε) ω).2 b
  have hn := norm_nonneg ω
  have h2 : Real.log (1 + ‖ω‖) ≤ Real.log (1 + K') := Real.log_le_log (by positivity) (by linarith [hω.2])
  have h3 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) le_rfl)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))

/-- `∫_{1≤|ω|≤K}(σ_{K,b})² → ∞`. -/
lemma sigK_large_56d (hd : 1 ≤ d) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (R : ℝ) :
    ∀ᶠ K' : ℝ in atTop, ∀ b, R ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 := by
  obtain ⟨cφ, hcφ, hφ⟩ := NlBetaAss_52m.phiK_low_gen_55a P hd h
  have h1 : ∀ b, ∀ᶠ K' : ℝ in atTop, R / cφ ≤ wtK_53d d P.powS_55a γ K' b := fun b => by
    by_cases hb : b ∈ P.powS_55a
    · have hg := NlBetaAss_52m.gam_55a P h b
      filter_upwards [(bSqP_tendsto_atTop (d := d) hd hg.1 hg.2).eventually_ge_atTop (R / cφ)] with K' hK'
      unfold wtK_53d; rw [if_pos hb]; exact hK'.trans (bSqP_le_powW_53d _ _)
    · filter_upwards [(tendsto_pow_atTop (α := ℝ) (n := d) (by omega)).eventually_ge_atTop (R / cφ)] with K' hK'
      unfold wtK_53d; rw [if_neg hb]; exact hK'
  filter_upwards [hφ, Filter.eventually_all.2 h1] with K' h2 h3 b
  have h4 := h2 b
  have h5 := (div_le_iff₀ hcφ).1 (h3 b)
  simp only [P.sigK_eq_phiK_56d]
  linarith

/-- **`ass:nlbeta`(i)–(ii) at `η₀` give the hypotheses of the noiseless half of `prop:qucommute` at every `η ∈ H'`**; `ass:F`(iii)
(`hF`, `hdiff`) is used at `η` ("at every point, nuisance included"). -/
theorem NlBetaAss_52m.quTruth_at_56d (hd : 1 ≤ d) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {η : P2Vec r} (hη : η ∈ H')
    {CG : ℝ} (hF : (P.atEta_56d h hη).QuNearF3w Θ' γ CG) (hdiff : ∀ b, Differentiable ℝ ((P.atEta_56d h hη).sc b)) :
    (P.atEta_56d h hη).AssQuTruth_56d γ := by
  classical
  have h0 : P.ϑ0 ∈ Θ' := h.th0_mem_56d P
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
  obtain ⟨M, hM, hscore⟩ := h.score_eta_56d P hη
  set P' := P.atEta_56d h hη
  have hw : Integrable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ')) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hγ')
  set B : ℝ := M ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ')) with hBdef
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => by positivity)
  have hdif : ∀ (K' : ℝ) b, ∫ ω in (closedAnnulus 1 K' : Set E), (P'.sigK K' b ω - P.sigK K' b ω) ^ 2 ≤ B := fun K' b => by
    have := annulus_finite_56d (d := d) K'
    have h1 : ∀ ω : E, (P'.sigK K' b ω - P.sigK K' b ω) ^ 2 ≤ M ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := fun ω => by
      have e : P'.sigK K' b ω - P.sigK K' b ω = P.Dℓ P.ϑ0 η ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) :=
        add_sub_add_right_eq_sub _ _ _
      rw [e, ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hscore b ω) 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-γ')) 2, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    calc _ ≤ ∫ ω in (closedAnnulus 1 K' : Set E), M ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) :=
          integral_mono ((P'.sigK_memLp_56d K' b).sub (P.sigK_memLp_56d K' b)).integrable_sq (hw.const_mul _).integrableOn h1
      _ ≤ ∫ ω : E, M ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) :=
          setIntegral_le_integral (hw.const_mul _) (Eventually.of_forall fun ω => by positivity)
      _ = B := integral_const_mul _ _
  have hc := h.c_pos
  have hsig : ∀ (K' : ℝ) (b : Fin q) (ω : E), P.sigK K' b ω = P.gramSys_52m K' b ω := fun K' b ω => by
    rw [P.sigK_eq_phiK_56d]; rfl
  refine ⟨fun b => ⟨h.γ_nonneg b, by have := h.γ_le b; linarith⟩, ?_, hdiff,
    ⟨C, fun b h1 h2 ω => h.Fj _ h0 _ hη b h1 h2 ω⟩, ?_, ?_, ?_⟩
  · choose G hG using fun ω => h.gradω P.ϑ0 h0 η hη ω
    exact MLEJets.Bridge.slowVar_of_gradLog (ℓ0 := P.ℓ P.ϑ0 η) G h.C_nonneg_52m (fun ω _ => (hG ω).1)
      (fun ω _ => by
        rw [MLEJets.Bridge.wP_one_eq, one_div]
        exact (hG ω).2)
  · set M' : ℝ := max CG (∑ b, ‖fderiv ℝ (P'.sc b) 0‖) with hM'
    have hz : ∀ b, ‖fderiv ℝ (P'.sc b) 0‖ ≤ M' := fun b =>
      (Finset.single_le_sum (f := fun b => ‖fderiv ℝ (P'.sc b) 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
        (le_max_right _ _)
    refine ⟨M', fun b h1 h2 ω => ?_, fun ω => ?_⟩
    · by_cases hω : ω = 0
      · subst hω
        have : GaussianLean.R1.wP (γ b + 1) (0 : E) = 1 := by simp [GaussianLean.R1.wP]
        rw [this, mul_one]; exact hz b
      · exact (hF.gradj _ h0 b h1 h2 ω hω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by positivity) _))
    · by_cases hω : ω = 0
      · subst hω; simpa using hz P'.iβ
      · exact (hF.gradβ _ h0 ω hω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine ⟨c / 16, by positivity, ?_⟩
    filter_upwards [h.gram, P.sigK_large_56d hd h (4 * q * B / c + B)] with K' h1 h2 w
    have := annulus_finite_56d (d := d) K'
    refine gram_pert_56d (P.sigK_memLp_56d K') (P'.sigK_memLp_56d K') hc hB (hdif K') (fun b => ?_) (fun b => ?_)
      (fun v => by simp only [hsig]; exact h1 v) w
    · have h3 := h2 b
      have h4 : 4 * q * B / c ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 := by linarith
      rw [div_le_iff₀ hc] at h4; linarith
    · have h3 := h2 b
      have : 0 ≤ 4 * q * B / c := by positivity
      linarith
  · refine ⟨c / 4, by positivity, ?_⟩
    have hbT : ∀ b : Fin q, ∀ᶠ K' in atTop, 4 * B / c ≤ GaussianLean.R1.bSqP d (γ b) K' := fun b =>
      (bSqP_tendsto_atTop (d := d) hd (NlBetaAss_52m.gam_55a P h b).1 (NlBetaAss_52m.gam_55a P h b).2).eventually_ge_atTop _
    filter_upwards [h.nondeg_b, Filter.eventually_all.2 hbT] with K' h1 h2 b hb1 hb2
    have := annulus_finite_56d (d := d) K'
    have e : ∀ Q : NlBetaFamily q r d, b ≠ Q.iβ → ∀ ω, Q.sigK K' b ω = Q.sc b ω := fun Q hQ ω => by
      unfold sigK; rw [if_neg hQ, add_zero]
    have h3 : c * GaussianLean.R1.bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 := by
      simp only [e P hb2]; exact h1 b hb1 hb2
    have h4 := (div_le_iff₀ hc).1 (h2 b)
    have m1 := P.sigK_memLp_56d K' b
    have m2 := P'.sigK_memLp_56d K' b
    have h5 : ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (2 * P'.sigK K' b ω ^ 2 + 2 * (P'.sigK K' b ω - P.sigK K' b ω) ^ 2) :=
      integral_mono m1.integrable_sq ((m2.integrable_sq.const_mul 2).add ((m2.sub m1).integrable_sq.const_mul 2)) fun ω => by
        show P.sigK K' b ω ^ 2 ≤ _
        nlinarith [sq_nonneg (2 * P'.sigK K' b ω - P.sigK K' b ω)]
    have m3 : Integrable (fun ω => 2 * (P'.sigK K' b ω - P.sigK K' b ω) ^ 2) (volume.restrict (closedAnnulus 1 K' : Set E)) :=
      (m2.sub m1).integrable_sq.const_mul 2
    rw [integral_add (m2.integrable_sq.const_mul 2) m3, integral_const_mul, integral_const_mul] at h5
    have h6 := hdif K' b
    simp only [e P' hb2] at h5 h6
    linarith

/-- The limit `|ω|^ds_J² → A` does not depend on the nuisance value. -/
theorem NlBetaAss_52m.lim_at_56d (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {η : P2Vec r} (hη : η ∈ H') {J : Fin q}
    {A : ℝ} (hA : 0 < A) (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε) :
    ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * (P.atEta_56d h hη).sJ_55g J ω ^ 2 - A| ≤ ε := by
  intro ε hε
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
  obtain ⟨M, hM, hscore⟩ := h.score_eta_56d P hη
  set t0 : ℝ := min 1 (ε / (2 * (2 * A + 3)))
  have ht0 : 0 < t0 := lt_min one_pos (by positivity)
  have hT : Tendsto (fun x : ℝ => M * (1 + x) ^ (-(γ' - d / 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < γ' - d / 2)).comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
      tendsto_id)).const_mul M
    rw [mul_zero] at h1; exact h1
  obtain ⟨R1, hR1⟩ := eventually_atTop.1 (hT.eventually (ge_mem_nhds ht0))
  obtain ⟨R2, hR2⟩ := hlim (min 1 (ε / 2)) (lt_min one_pos (by positivity))
  refine ⟨max R1 R2, fun ω hω => ?_⟩
  have h1 := hR1 ‖ω‖ ((le_max_left _ _).trans hω)
  have h2 := hR2 ω ((le_max_right _ _).trans hω)
  have hn := norm_nonneg ω
  set s := P.sJ_55g J ω
  set s' := (P.atEta_56d h hη).sJ_55g J ω
  have hs : |s' - s| ≤ M * (1 + ‖ω‖) ^ (-γ') := hscore J ω
  set a := Real.sqrt (‖ω‖ ^ d)
  have ha : a ^ 2 = ‖ω‖ ^ d := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ (1 + ‖ω‖) ^ ((d : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt (pow_le_pow_left₀ hn (by linarith : ‖ω‖ ≤ 1 + ‖ω‖) d)).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have ht : |a * (s' - s)| ≤ t0 := by
    rw [abs_mul, abs_of_nonneg ha0]
    refine (mul_le_mul ha1 hs (abs_nonneg _) (by positivity)).trans (le_trans (le_of_eq ?_) h1)
    rw [mul_left_comm, ← Real.rpow_add (by positivity)]; congr 2; ring
  have hu : |a * s| ≤ A + 1 := by
    have h3 := (abs_le.1 (h2.trans (min_le_left _ _))).2
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ha]; nlinarith
  have e : ‖ω‖ ^ d * s' ^ 2 - A = (‖ω‖ ^ d * s ^ 2 - A) + (2 * (a * s) * (a * (s' - s)) + (a * (s' - s)) ^ 2) := by
    rw [← ha]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 : |2 * (a * s) * (a * (s' - s)) + (a * (s' - s)) ^ 2| ≤ ε / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_pow]
    set u := |a * s|
    set t := |a * (s' - s)|
    have ht1 : t ≤ 1 := ht.trans (min_le_left _ _)
    have ht2 : t ≤ ε / (2 * (2 * A + 3)) := ht.trans (min_le_right _ _)
    have ht3 : 0 ≤ t := abs_nonneg _
    rw [le_div_iff₀ (by positivity)] at ht2
    have h5 : 2 * u * t ≤ 2 * (A + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht3
    nlinarith
  linarith [h2.trans (min_le_right _ _)]

end NlBetaFamily

end MLEJets.NlBeta
end
