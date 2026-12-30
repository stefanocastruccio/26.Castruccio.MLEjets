import MLEJets.Bridge.QuCommuteNlCore_56d

/-!
# `prop:qucommute` without measurement error: the theorem at the truth

Paper: `supp/part1.tex`, proof of `prop:qucommute` (noiseless branch).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Part1Lower
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A lower bound on the quadratic form gives one on the diagonal. -/
lemma diag_low_56d {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} {m : Fin q → ℝ} {c : ℝ}
    (h : ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * m a ≤ v ⬝ᵥ (M *ᵥ v)) (b : Fin q) : c * m b ≤ M b b := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ a, (Pi.single b (1 : ℝ) : Fin q → ℝ) a ^ 2 * m a = m b := by
    rw [Finset.sum_eq_single b (fun a _ ha => by rw [Pi.single_eq_of_ne ha]; ring) (by simp)]; simp
  have e2 : (Pi.single b (1 : ℝ) : Fin q → ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M b b := by
    simp [mulVec_single_one, single_one_dotProduct]
  rwa [e1, e2] at h1

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ : Fin q → ℝ}
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (xd n))

/-- The inputs of `offdiag_56d` for the information `I^c`. -/
lemma offdiag_inputs_56d {C : ℝ} (hC : 0 ≤ C) (hγ0 : ∀ b, 0 ≤ γ b)
    (hsenv : ∀ b, b ∈ P.powS_55a → ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ C * (1 + ‖ω‖) ^ (-γ b)) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Real.log (Nq_56d d K n)) {CA : ℝ} (hCA : 0 ≤ CA) (hkb : P.DensB_56d K xd CA)
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d) (b : Fin q)
    (hγb : b ≠ P.iτ → b ≠ P.iβ → 2 * γ b < d) (hK1 : ∀ᶠ n in atTop, 1 ≤ K n) :
    ∃ C1 C2 : ℝ, 0 ≤ C2 ∧ (∀ᶠ n in atTop, 0 < wtK_53d d P.powS_55a γ (Nq_56d d K n) b) ∧
      (∀ᶠ n in atTop, (P.Iβ L K xd hx n J b - (∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kN_56d K xd n ω) / 2) ^ 2 ≤
        ((∫ ω, P.cs_55g L n J ω ^ 2 * P.kN_56d K xd n ω) / 2 - P.Iβ L K xd hx n J J) *
        ((∫ ω, P.cs_55g L n b ω ^ 2 * P.kN_56d K xd n ω) / 2 - P.Iβ L K xd hx n b b)) ∧
      (∀ᶠ n in atTop, P.Iβ L K xd hx n J J ≤ (∫ ω, P.cs_55g L n J ω ^ 2 * P.kN_56d K xd n ω) / 2) ∧
      (∀ᶠ n in atTop, 0 ≤ ∫ ω, P.cs_55g L n b ω ^ 2 * P.kN_56d K xd n ω) ∧
      (∀ᶠ n in atTop, |∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kN_56d K xd n ω| ≤
        C1 * Real.sqrt (wtK_53d d P.powS_55a γ (Nq_56d d K n) b)) ∧
      ∀ᶠ n in atTop, ∫ ω, P.cs_55g L n b ω ^ 2 * P.kN_56d K xd n ω ≤ C2 * wtK_53d d P.powS_55a γ (Nq_56d d K n) b := by
  obtain ⟨C1, hC1, hcr⟩ := P.cross_int_56d L K xd hC hγ0 hsenv hd hL hCA hkb hJτ hJβ hγJ b hγb
  obtain ⟨C2, hC2, hsq⟩ := P.sq_int_56d L K xd hC hγ0 hsenv hd hL hCA hkb b
  obtain ⟨C3, hC3, hsqJ⟩ := P.sq_int_56d L K xd hC hγ0 hsenv hd hL hCA hkb J
  refine ⟨C1, C2, hC2, ?_, ?_, ?_, ?_, hK1.mono fun n hn => hcr n hn, hK1.mono fun n hn => (hsq n hn).2⟩
  · filter_upwards [hK1] with n hn
    have hN : 0 < Nq_56d d K n := by linarith [Nq_one_le_56d (d := d) K hn]
    unfold wtK_53d; split_ifs with hb
    · exact powW_pos_53d (hγ0 b) hN hd
    · positivity
  · filter_upwards [hK1] with n hn
    have hq := trN_decouple_56d (xd n) P.f0_pos_55g P.f0_meas (P.integrable_exp _ _) (P.cs_meas_55g L n J) (hsqJ n hn).1
      (P.cs_meas_55g L n b) (hsq n hn).1
    rw [← P.Iβ_eq_trN_56d L K xd hx, ← P.Iβ_eq_trN_56d L K xd hx, ← P.Iβ_eq_trN_56d L K xd hx] at hq
    exact hq
  · filter_upwards [hK1] with n hn
    have := trN_self_le_56d (xd n) P.f0_pos_55g P.f0_meas (P.integrable_exp _ _) (P.cs_meas_55g L n J) (hsqJ n hn).1
    rw [← P.Iβ_eq_trN_56d L K xd hx] at this
    exact this
  · exact Eventually.of_forall fun n => integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (P.kN_nonneg_56d K xd n ω)

/-- `qucommute_truth_56d` for a general form of the centring. -/
theorem qucommute_core_56d (h : P.AssQuTruth_56d γ) (hd : 1 ≤ d) {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ)
    (hγJ : 2 * γ J = d) (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D) (hdes : AssDesign D xd)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (xd n i) y ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (xd n j) (xd n k)) 
    (hL : ∀ n, L n = Real.log (Nq_56d d K n)) (hLB : ∀ n, |L n - Real.log (K n) / d| ≤ 0) :
    Tendsto (fun n : ℕ => P.Iβ (fun _ => 0) K xd hx n J J / Real.log n) atTop (𝓝 (kapN_56d d D A)) ∧
    (∀ b, b ≠ J → Tendsto (fun n : ℕ => P.Iβ L K xd hx n J b /
      Real.sqrt (P.Iβ L K xd hx n J J * P.Iβ L K xd hx n b b)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => P2effInfo (P.Iβ (fun _ => 0) K xd hx n) J / Real.log n) atTop (𝓝 (kapN_56d d D A)) ∧
    Tendsto (fun n : ℕ => P2effInfo (P.Iβ (fun _ => 0) K xd hx n) J / P.Iβ (fun _ => 0) K xd hx n J J) atTop (𝓝 1) := by
  classical
  have hK : Tendsto K atTop atTop := by simp only [show K = id from funext hKn]; exact tendsto_id
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  obtain ⟨CA, hCA, hkb⟩ := P.densB_56d K xd hd hx hD hxD hcs hsep
  obtain ⟨Ce, hCe⟩ := h.env
  obtain ⟨Cg, hCg, hCgβ⟩ := h.grad
  have hγ0 : ∀ b, 0 ≤ γ b := fun b => (h.γ_rng b).1
  set C := max Ce 0
  have hC : 0 ≤ C := le_max_right _ _
  have hsenv : ∀ b, b ∈ P.powS_55a → ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ C * (1 + ‖ω‖) ^ (-γ b) :=
    fun b hb ω => by
      obtain ⟨h1, h2⟩ := P.mem_powS_55a.1 hb
      exact (hCe b h1 h2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  have hκ0 : 0 < kapN_56d d D A := by have := Vd_pos (d := d) hd; simp only [kapN_56d]; positivity
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJJ := P.info_JJ_56d L K xd hx h hd hJτ hJβ hγJ hA hlim hD hfr hvol hKn hxD hdes
  have hJJ0 := P.info_JJ_56d (fun _ => 0) K xd hx h hd hJτ hJβ hγJ hA hlim hD hfr hvol hKn hxD hdes
  have hup := P.sq_int_J_sharp_56d K xd h hd hJτ hJβ hA hlim hD hvol hKn hxD hx hkb
  -- the lower and upper bounds of `prop:quorders`
  obtain ⟨cl, hcl, hlow⟩ := P.nlbetaN_quorders_lower hd L K xd hx h.slow γ h.γ_rng h.sdiff hCe hCg hCgβ h.gram h.nondeg
    hK₂ hKR hfill hLB
  obtain ⟨Cup, hCup, hupp⟩ := P.info_diag_le_menv hd L K xd hx hD hxD hcs hsep hLB γ hγ0 hCe
  obtain ⟨Cw, hCw, hwm⟩ := P.wt_le_menv_56d K hd hγ0
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1
  have hlowd : ∀ᶠ n in atTop, ∀ b, cl * P.menvβ K γ n b ≤ P.Iβ L K xd hx n b b :=
    hlow.mono fun n hn b => diag_low_56d hn b
  set cw := cl / Cw
  have hcw : 0 < cw := by positivity
  have hwt : ∀ b, ∀ᶠ n in atTop, cw * wtK_53d d P.powS_55a γ (Nq_56d d K n) b ≤ P.Iβ L K xd hx n b b := fun b => by
    filter_upwards [hlowd, hK1] with n h1 h2
    refine le_trans ?_ (h1 b)
    have := mul_le_mul_of_nonneg_left (hwm n h2 b) hcw.le
    refine this.trans (le_of_eq ?_)
    simp only [cw]; field_simp
  have hoff : ∀ b, b ≠ J → Tendsto (fun n => P.Iβ L K xd hx n J b / Real.sqrt (P.Iβ L K xd hx n J J * P.Iβ L K xd hx n b b)) atTop (𝓝 0) := fun b hbJ => by
    obtain ⟨C1, C2, hC2, hw, h1, h2, h3, h4, h5⟩ := P.offdiag_inputs_56d L K xd hx hC hγ0 hsenv hd hL hCA hkb hJτ hJβ hγJ b
      (hγa b hbJ) hK1
    exact offdiag_56d hκ0 hcw hC2 hlogT hJJ hw (hwt b) h1 h2 h3
      (fun ε hε => by simp only [P.cs_eq_sJ_55g L hJβ]; exact hup ε hε) h4 h5
  have heff := effInfo_lim_56d hcl hCup hlogT (hK1.mono fun n hn b => P.menvβ_pos hd K γ n hn b) hlow
    (hK1.mono fun n hn a => hupp n hn a) (P.Iβ_symm_56d L K xd hx) hoff hJJ
  have heff0 : Tendsto (fun n : ℕ => P2effInfo (P.Iβ (fun _ => 0) K xd hx n) J / Real.log n) atTop (𝓝 (kapN_56d d D A)) :=
    heff.congr fun n => by rw [P.effInfoN_raw_eq_56d L K xd hx hJτ n]
  refine ⟨hJJ0, hoff, heff0, ?_⟩
  have h1 := heff0.div hJJ0 hκ0.ne'
  rw [div_self hκ0.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [hlogT.eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn.ne']

/-- **`prop:qucommute` without measurement error, at the truth `(ϑ₀, η₀)`**, nuisance known. Hypotheses of `prop:quorders` with
the smoothness unknown (`AssQuTruth_56d`; fill distance `≤ C_hn^{-1/d}` on a set with nonempty interior; points at least
`c_sn^{-1/d}` apart) and of `thm:designs`(ii) (`D` bounded, `|∂D| = 0`, `ass:design`, one coordinate `J` of the boundary order
with `|ω|^ds_J² → A`, the other jet coordinates of lower order). `I` is the information in raw coordinates, `I^c` that in the
coordinates centred at `(1/d)log n`:
(1) `I_{n,JJ}/log n → κ_J`; (2) the correlation of `θ_J` with every other centred coordinate tends to `0`; (3) the efficient
information about `θ_J`, all other jet coordinates and the smoothness unknown, divided by `log n`, tends to `κ_J`, and (4) divided
by `I_{n,JJ}` tends to `1`. -/
theorem qucommute_truth_56d (h : P.AssQuTruth_56d γ) (hd : 1 ≤ d) {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ)
    (hγJ : 2 * γ J = d) (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D) (hdes : AssDesign D xd)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (xd n i) y ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (xd n j) (xd n k)) :
    Tendsto (fun n : ℕ => P.Iβ (fun _ => 0) K xd hx n J J / Real.log n) atTop (𝓝 (kapN_56d d D A)) ∧
    (∀ b, b ≠ J → Tendsto (fun n : ℕ => P.Iβ (fun n => Real.log n / d) K xd hx n J b /
      Real.sqrt (P.Iβ (fun n => Real.log n / d) K xd hx n J J * P.Iβ (fun n => Real.log n / d) K xd hx n b b)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => P2effInfo (P.Iβ (fun _ => 0) K xd hx n) J / Real.log n) atTop (𝓝 (kapN_56d d D A)) ∧
    Tendsto (fun n : ℕ => P2effInfo (P.Iβ (fun _ => 0) K xd hx n) J / P.Iβ (fun _ => 0) K xd hx n J J) atTop (𝓝 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine P.qucommute_core_56d (fun n => Real.log n / d) K xd hx h hd hJτ hJβ hγJ hγa hA hlim hD hfr hvol hKn hxD hdes hK₂ hfill hcs hsep
    (fun n => ?_) (fun n => by rw [hKn]; simp)
  unfold Nq_56d
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [hKn, Real.zero_rpow (inv_ne_zero hdR.ne')]
  · rw [hKn, Real.log_rpow (by exact_mod_cast h0)]; ring

end NlBetaFamily

end MLEJets.NlBeta
end
