import Mathlib
import MLEJets.IntermediateAny
import MLEJets.DesignsAssWrap

/-!
# `gd-cor:intermediate` under the paper's hypotheses of `cor:quad`(b) (no `ass:regjet`)

Paper: `supp/part1.tex`, Corollary `gd-cor:intermediate` ("let `θ_j` have a bounded score symbol with
`|s_j| ≤ C(1+|ω|)^{-γ_j}`, `|∇s_j| ≤ C(1+|ω|)^{-γ_j-1}` and `b_j(K) ≥ cK^{d/2-γ_j}` … Under `ass:design`,
`log(I_{T_n})_{jj}/log n → 1-2γ_j/d`"), used in the proof of `prop:quad`(c) for design (I): "the hypotheses of
Corollary `gd-cor:intermediate` follow from Assumption `ass:nlnondeg` and Assumption `ass:ellip`".

The library's `designs_ii_intermediate_any` asks for `ass:regjet` (`s_j(ω)² ∼ A_j|ω|^{-2γ_j}`), which is not among
the hypotheses of `cor:quad`(b). Here the lower bound `b_j(K) ≥ cK^{d/2-γ_j}` is derived from the integral form of
`ass:nlnondeg`, `b_j(K)² ≥ c∫_{1≤|ω|≤K}(1+|ω|)^{-2γ_j}`, and the auxiliary two-coordinate argument of
`designs_ii_intermediate_any` is redone with it:

* `annulus_lower_53k`: `∫_{1≤|ω|≤K}(1+|ω|)^{-2γ} ≥ cK^{d-2γ}` for `0 ≤ γ < d/2`, `K` large;
* `blow_of_hbl_53k`: the integral form of `ass:nlnondeg` gives `b_j(K) ≥ cK^{d/2-γ_j}`;
* **`designs_ii_intermediate_nl_53k`**: `log(I_n)_{bb}/log n → 1-2γ_b/d` under `ass:ellip`, `|∇ log f| ≤ Cw₁`,
  `|s_b| ≤ Cw_{γ_b}`, `|∇s_b| ≤ Cw_{γ_b+1}`, `b_b(K)² ≥ c∫(1+|ω|)^{-2γ_b}` and `ass:design`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix Set Metric GaussianLean GaussianLean.R1 GaussianLean.Taper

namespace MLEJets.Part1Lower.IntR53k

open MLEJets.Part1Lower

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma measurableSet_closedAnnulus_53k (r₁ r₂ : ℝ) : MeasurableSet (closedAnnulus r₁ r₂ : Set E) := by
  have : (closedAnnulus r₁ r₂ : Set E) = {ω : E | r₁ ≤ ‖ω‖} ∩ {ω : E | ‖ω‖ ≤ r₂} := rfl
  rw [this]
  exact (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

lemma closedAnnulus_eq_53k {K : ℝ} : (closedAnnulus 1 K : Set E) = closedBall 0 K \ ball 0 1 := by
  ext ω
  simp only [closedAnnulus, Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
  tauto

/-- `∫_{1≤|ω|≤K}(1+|ω|)^{-2γ} ≥ cK^{d-2γ}` eventually, `0 ≤ γ < d/2`. -/
theorem annulus_lower_53k (hd : 0 < d) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∃ c > 0, ∀ᶠ K : ℝ in atTop, c * K ^ ((d : ℝ) - 2 * γ) ≤
      ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * γ)) := by
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set B := (volume (ball (0 : E) 1)).toReal
  have hB : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨(2 : ℝ) ^ (-(2 * γ)) * B / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with K hK
  have hK0 : 0 < K := by linarith
  have hd1 : (1 : ℕ) ≤ d := hd
  -- the integrand is at least `(2K)^{-2γ}` on the annulus
  set c0 := (2 * K) ^ (-(2 * γ))
  have hle : ∀ ω ∈ (closedAnnulus 1 K : Set E), c0 ≤ (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω hω => by
    simp only [closedAnnulus, Set.mem_ofPred_eq] at hω
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hω.2]) (by linarith)
  have hcontI : Continuous fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω =>
      Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + ‖ω‖; positivity))
  have hfin : volume (closedAnnulus 1 K : Set E) < ⊤ := by
    rw [closedAnnulus_eq_53k]
    exact (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  have hint : IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ))) (closedAnnulus 1 K) := by
    rw [closedAnnulus_eq_53k]
    exact (hcontI.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) K)).mono_set sdiff_subset
  have h1 := setIntegral_mono_on (integrableOn_const hfin.ne) hint (measurableSet_closedAnnulus_53k 1 K) hle
  rw [setIntegral_const, smul_eq_mul] at h1
  -- the volume of the annulus
  have hvol : (volume (closedAnnulus 1 K : Set E)).toReal = ((K : ℝ) ^ d - 1) * B := by
    rw [closedAnnulus_eq_53k, measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith))) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith)))) measure_closedBall_lt_top.ne, Measure.addHaar_closedBall volume 0 hK0.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    simp only [B]; ring
  have hKd : 2 ≤ K ^ d := le_trans hK (by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ d := pow_le_pow_right₀ (by linarith) hd1)
  rw [Measure.real, hvol] at h1
  have hc0 : c0 = (2 : ℝ) ^ (-(2 * γ)) * K ^ (-(2 * γ)) := Real.mul_rpow (by norm_num) hK0.le
  have hKr : K ^ ((d : ℝ) - 2 * γ) = K ^ (-(2 * γ)) * K ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hK0]; ring_nf
  have hKγ : 0 < K ^ (-(2 * γ)) := Real.rpow_pos_of_pos hK0 _
  calc (2 : ℝ) ^ (-(2 * γ)) * B / 2 * K ^ ((d : ℝ) - 2 * γ)
      = (2 : ℝ) ^ (-(2 * γ)) * K ^ (-(2 * γ)) * B * (K ^ d / 2) := by rw [hKr]; ring
    _ ≤ (2 : ℝ) ^ (-(2 * γ)) * K ^ (-(2 * γ)) * B * (K ^ d - 1) := by
        gcongr; linarith
    _ = ((K : ℝ) ^ d - 1) * B * c0 := by rw [hc0]; ring
    _ ≤ _ := h1

/-- **`b_j(K) ≥ cK^{d/2-γ_j}` from the integral form of `ass:nlnondeg`.** -/
theorem blow_of_hbl_53k (hd : 0 < d) {s : E → ℝ} (hs : Continuous s) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hbl : ∃ cb > 0, ∀ᶠ K : ℝ in atTop, cb * ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * γ)) ≤
      ∫ ω in (closedAnnulus 1 K : Set E), s ω ^ 2) :
    ∃ c > 0, ∀ᶠ K : ℝ in atTop, c * K ^ ((d : ℝ) / 2 - γ) ≤
      Real.sqrt (∫ ω in closedBall (0 : E) K, s ω ^ 2) := by
  obtain ⟨cb, hcb, hev⟩ := hbl
  obtain ⟨c, hc, hevc⟩ := annulus_lower_53k (d := d) hd hγ0
  refine ⟨Real.sqrt (cb * c), by positivity, ?_⟩
  filter_upwards [hev, hevc, eventually_ge_atTop (1 : ℝ)] with K h1 h2 hK
  have hK0 : 0 < K := by linarith
  have hint : IntegrableOn (fun ω : E => s ω ^ 2) (closedBall 0 K) :=
    (hs.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h3 : ∫ ω in (closedAnnulus 1 K : Set E), s ω ^ 2 ≤ ∫ ω in closedBall (0 : E) K, s ω ^ 2 := by
    refine setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _) ?_
    refine Eventually.of_forall fun ω hω => ?_
    rw [closedAnnulus_eq_53k] at hω
    exact hω.1
  have h4 : cb * c * K ^ ((d : ℝ) - 2 * γ) ≤ ∫ ω in closedBall (0 : E) K, s ω ^ 2 := by
    calc cb * c * K ^ ((d : ℝ) - 2 * γ) = cb * (c * K ^ ((d : ℝ) - 2 * γ)) := by ring
      _ ≤ cb * ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * γ)) :=
          mul_le_mul_of_nonneg_left h2 hcb.le
      _ ≤ _ := h1.trans h3
  have hsq : Real.sqrt (cb * c * K ^ ((d : ℝ) - 2 * γ)) = Real.sqrt (cb * c) * K ^ ((d : ℝ) / 2 - γ) := by
    rw [Real.sqrt_mul' _ (Real.rpow_nonneg hK0.le _), Real.sqrt_eq_rpow (K ^ _), ← Real.rpow_mul hK0.le]
    congr 2; ring
  rw [← hsq]
  exact Real.sqrt_le_sqrt h4

set_option maxHeartbeats 4000000 in
/-- **`gd-cor:intermediate` under the hypotheses of `cor:quad`(b)**: for a coordinate `b` of order
`0 ≤ γ_b < d/2` with `|s_b| ≤ Cw_{γ_b}`, `|∇s_b| ≤ Cw_{γ_b+1}`, `b_b(K)² ≥ c∫_{1≤|ω|≤K}(1+|ω|)^{-2γ_b}`, `f₀`
satisfying `ass:ellip` with `|∇ log f₀| ≤ C/(1+|ω|)`, and designs of `ass:design`:
`log(I_n)_{bb}/log n → 1-2γ_b/d`. No `ass:regjet`. -/
theorem designs_ii_intermediate_nl_53k (hd : 0 < d) {s : Fin q → E → ℝ} {γ : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hfd : Differentiable ℝ C.f0)
    {Cl : ℝ} (hlog : ∀ ω (k : Fin d),
      |fderiv ℝ (fun ξ => Real.log (C.f0 ξ)) ω (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (b : Fin q) (hγb0 : 0 ≤ γ b) (hb : γ b < (d : ℝ) / 2)
    {Ce : ℝ} (henv : ∀ ω, |s b ω| ≤ Ce * wP (γ b) ω) (hdiff : Differentiable ℝ (s b))
    {Cgr : ℝ} (hgrad : ∀ ω, ‖fderiv ℝ (s b) ω‖ ≤ Cgr * wP (γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K : ℝ in atTop, cb * ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * γ b)) ≤
      ∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2)
    (hseven : ∀ ω, s b (-ω) = s b ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η, Measurable fun ω => DrE n 0 η ω (Pi.single b 1))
    (hdri : ∀ n η, Integrable fun ω => DrE n 0 η ω (Pi.single b 1) * C.f0 ω)
    (hDs : ∀ n ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) :
    Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
      (𝓝 (1 - 2 * γ b / d)) := by
  set s' : Fin 2 → E → ℝ := ![sB d, s b] with hs'
  set γ' : Fin 2 → ℝ := ![(d : ℝ) / 2, γ b] with hγ'
  obtain ⟨Cg2, hCg2⟩ := sB_grad (d := d)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hwP : ∀ g ω, 0 ≤ wP g (ω : E) := fun g ω => by unfold wP; positivity
  have hs1 : s' 1 = s b := rfl
  have hs0 : s' 0 = sB d := rfl
  obtain ⟨c, hc, hev⟩ := blow_of_hbl_53k hd hdiff.continuous hγb0 hbl
  have hCb : ∀ ω, |s' 1 ω| ≤ max Ce 0 := fun ω => by
    show |s b ω| ≤ max Ce 0
    refine (henv ω).trans ?_
    calc Ce * wP (γ b) ω ≤ max Ce 0 * wP (γ b) ω := mul_le_mul_of_nonneg_right (le_max_left _ _) (hwP _ _)
      _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one hγb0 ω) (le_max_right _ _)
      _ = max Ce 0 := mul_one _
  have hgram := gram_one (s' := s') hdiff.continuous hCb hc (p := (d : ℝ) / 2 - γ b) (by linarith) hev
  have hB : BoundaryScoreAss d 2 0 s' γ' 1 :=
    { diff := fun a => by
        fin_cases a
        · exact sB_diff
        · exact hdiff
      bdd := ⟨max 1 (max Ce 0), fun a ω => by
        fin_cases a
        · show |sB d ω| ≤ _
          rw [abs_of_pos (sB_pos ω)]
          exact (sB_le_one ω).trans (le_max_left _ _)
        · exact (hCb ω).trans (le_max_right _ _)⟩
      γJ := rfl
      γa := fun a ha => by
        fin_cases a
        · exact absurd rfl ha
        · exact ⟨hγb0, hb⟩
      grad := ⟨max Cg2 Cgr, fun a ω => by
        fin_cases a
        · show ‖fderiv ℝ (sB d) ω‖ ≤ max Cg2 Cgr * wP ((d : ℝ) / 2 + 1) ω
          rw [← wP_mul_wP_one]
          exact (hCg2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (hwP _ _) (hwP _ _)))
        · show ‖fderiv ℝ (s b) ω‖ ≤ max Cg2 Cgr * wP (γ b + 1) ω
          exact (hgrad ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hwP _ _))⟩
      limJ := fun η hη => by
        obtain ⟨R, hR⟩ := sB_asymp hd η hη
        refine ⟨R, fun ω hω => ?_⟩
        have h := hR ω hω
        rwa [show 2 * ((d : ℝ) / 2) = (d : ℕ) by ring, Real.rpow_natCast] at h
      env := ⟨Ce, fun a ha ω => by
        fin_cases a
        · exact absurd rfl ha
        · exact henv ω⟩
      blow := ⟨c, hc, hev.mono fun K hK a ha => by
        fin_cases a
        · exact absurd rfl ha
        · exact hK⟩
      gram := hgram }
  have hDen := boundaryDensityAss_of_paper hE hfd hlog
  have hseven' : ∀ a ω, s' a (-ω) = s' a ω := fun a ω => by
    fin_cases a
    · exact sB_even ω
    · exact hseven ω
  have hpos' : ∀ n u η ω, 0 < (auxData C).F n u η ω := fun n _ η ω => hpos n 0 η ω
  have hsBm : Measurable (sB d) := sB_diff.continuous.measurable
  have hdrm' : ∀ n η a, Measurable fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) := fun n η a => by
    simp only [auxDrE_apply]
    exact (hsBm.mul_const _).add ((hdrm n η).mul_const _)
  have hsBf : Integrable fun ω => sB d ω * C.f0 ω := by
    refine C.f0_int.mono' (hsBm.mul C.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sB_pos ω), abs_of_pos (C.f0_pos ω)]
    exact mul_le_of_le_one_left (C.f0_pos ω).le (sB_le_one ω)
  have hdri' : ∀ n η a, Integrable fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) * (auxData C).f0 ω :=
    fun n η a => by
      have e : (fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) * (auxData C).f0 ω) = fun ω =>
          (Pi.single a 1 : Fin 2 → ℝ) 0 * (sB d ω * C.f0 ω) +
            (Pi.single a 1 : Fin 2 → ℝ) 1 * (DrE n 0 η ω (Pi.single b 1) * C.f0 ω) := funext fun ω => by
        rw [auxDrE_apply]; show _ * C.f0 ω = _; ring
      rw [e]
      exact (hsBf.const_mul _).add ((hdri n η).const_mul _)
  have hDs' : ∀ n a ω, auxDrE DrE b (sB d) n 0 C.η0 ω (Pi.single a 1) = s' a ω := fun n a ω => by
    rw [auxDrE_apply]
    fin_cases a
    · show sB d ω * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = sB d ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one]
    · show sB d ω * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = s b ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, mul_one, hDs]
  have h := designs_ii_intermediate_concrete hd 0 hB one_pos hseven' (auxData C) hDen hE.even hx hpos'
    hdrm' hdri' hDs' hD hfr hvol hKn hxD hdes 1 (by decide)
  refine h.congr fun n => ?_
  exact congrArg (fun t => Real.log t / Real.log n) (aux_info C hx hpos hpos' DrE b (sB d) n)

end MLEJets.Part1Lower.IntR53k
