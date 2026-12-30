import MLEJets.MaternDesignsF2

/-!
# `thm:designs`(ii) at intermediate orders without a boundary coordinate

`designs_ii_intermediate_concrete` (`gd-cor:intermediate`) is stated under `gd-ass:boundary`, which needs a
coordinate `θ_J` of the boundary order. The intermediate clause of `thm:designs`(ii) concerns one coordinate `θ_b`
of order `γ_b < d/2` and does not need one. Here: an auxiliary two-coordinate model with the same design and the
same `f₀`, score symbols `s'_0 = (1+|ω|²)^{-d/4}` (boundary order, `A = 1`) and `s'_1 = s_b`; its information
`(I'_n)_{11}` equals `(I_n)_{bb}`, its Gram condition is `1×1` and holds because `b_b(K) → ∞`.

* `sB` (`(1+|ω|²)^{-d/4}`): positive, even, differentiable, `≤ 2^{d/4}w_{d/2}`, gradient `≤ Cw_{d/2}w_1`,
  `|ω|^d sB² → 1`;
* `gram_one`: the `1×1` Gram condition from `b(K) → ∞` and `s` bounded;
* `auxData`, `auxDrE`, `aux_info`;
* **`designs_ii_intermediate_any`**: for every `b` with `γ_b < d/2`, under `ass:ellip`, `ass:score`(a),
  `ass:regjet` and `ass:design`: `log (I_n)_{bb}/log n → 1 - 2γ_b/d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The auxiliary boundary-order symbol `(1+|ω|²)^{-d/4}`. -/
abbrev sB (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := maternDens 1 ((d : ℝ) / 4)

lemma sB_eq (ω : E) : sB d ω = (1 + ‖ω‖ ^ 2) ^ (-((d : ℝ) / 4)) := rfl

lemma sB_pos (ω : E) : 0 < sB d ω := maternDens_pos one_pos _ ω

lemma sB_even (ω : E) : sB d (-ω) = sB d ω := maternDens_even _ _ ω

lemma sB_diff : Differentiable ℝ (sB d) := maternDens_differentiable one_pos _

lemma sB_le_one (ω : E) : sB d ω ≤ 1 := by
  rw [sB_eq]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg ω]) (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)

lemma sB_env (ω : E) : sB d ω ≤ 2 ^ ((d : ℝ) / 4) * wP ((d : ℝ) / 2) ω := by
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have hd4 : 0 ≤ (d : ℝ) / 4 := by positivity
  have h1 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  have hw : wP ((d : ℝ) / 2) ω = ((1 + r) ^ 2) ^ (-((d : ℝ) / 4)) := by
    unfold wP
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have h2 : (2 * (1 + r ^ 2)) ^ (-((d : ℝ) / 4)) ≤ ((1 + r) ^ 2) ^ (-((d : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  rw [hw, sB_eq]
  have h3 : (2 : ℝ) ^ ((d : ℝ) / 4) * (2 : ℝ) ^ (-((d : ℝ) / 4)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h4 : (0 : ℝ) < 2 ^ ((d : ℝ) / 4) := by positivity
  calc (1 + r ^ 2) ^ (-((d : ℝ) / 4))
      = 2 ^ ((d : ℝ) / 4) * ((2 : ℝ) ^ (-((d : ℝ) / 4)) * (1 + r ^ 2) ^ (-((d : ℝ) / 4))) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ 2 ^ ((d : ℝ) / 4) * ((1 + r) ^ 2) ^ (-((d : ℝ) / 4)) := mul_le_mul_of_nonneg_left h2 h4.le

lemma sB_grad : ∃ Cg, ∀ ω : E, ‖fderiv ℝ (sB d) ω‖ ≤ Cg * (wP ((d : ℝ) / 2) ω * wP 1 ω) := by
  set Cl := 2 * ((d : ℝ) / 4) * (3 / 2 + 1 / (2 * 1))
  refine ⟨2 ^ ((d : ℝ) / 4) * (d * Cl), fun ω => ?_⟩
  have hp := sB_pos (d := d) ω
  have hL : HasFDerivAt (fun ξ => Real.log (sB d ξ)) ((sB d ω)⁻¹ • fderiv ℝ (sB d) ω) ω :=
    (sB_diff ω).hasFDerivAt.log hp.ne'
  have hk : ∀ k : Fin d, |((sB d ω)⁻¹ • fderiv ℝ (sB d) ω) (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖) :=
    fun k => by
      rw [← hL.fderiv]
      exact maternDens_logGrad (d := d) (a₁ := 1) (a := 1) (β := (d : ℝ) / 4) one_pos le_rfl (by positivity) ω k
  have hsum := norm_clm_le_sum_single ((sB d ω)⁻¹ • fderiv ℝ (sB d) ω)
  have hsum' : ‖(sB d ω)⁻¹ • fderiv ℝ (sB d) ω‖ ≤ d * (Cl / (1 + ‖ω‖)) := by
    refine hsum.trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
    simp
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp] at hsum'
  have hfd : ‖fderiv ℝ (sB d) ω‖ ≤ sB d ω * (d * (Cl / (1 + ‖ω‖))) := by
    rw [inv_mul_le_iff₀ hp] at hsum'; exact hsum'
  have hw1 : wP 1 ω = 1 / (1 + ‖ω‖) := by unfold wP; rw [Real.rpow_neg_one, one_div]
  have hCl : 0 ≤ Cl := by positivity
  calc ‖fderiv ℝ (sB d) ω‖ ≤ sB d ω * (d * (Cl / (1 + ‖ω‖))) := hfd
    _ ≤ (2 ^ ((d : ℝ) / 4) * wP ((d : ℝ) / 2) ω) * (d * (Cl / (1 + ‖ω‖))) :=
        mul_le_mul_of_nonneg_right (sB_env ω) (by positivity)
    _ = 2 ^ ((d : ℝ) / 4) * (d * Cl) * (wP ((d : ℝ) / 2) ω * wP 1 ω) := by rw [hw1]; ring

lemma sB_asymp (hd : 0 < d) : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
    |‖ω‖ ^ (2 * ((d : ℝ) / 2)) * sB d ω ^ 2 - 1| ≤ η := by
  intro η hη
  set g : ℝ → ℝ := fun r => r ^ (2 * ((d : ℝ) / 2)) * ((1 + r ^ 2) ^ (-((d : ℝ) / 4))) ^ 2
  have hlim1 : Tendsto (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => 1 - 1 / (1 + r ^ 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    rw [sub_zero] at h
    refine h.congr fun r => ?_
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => (r ^ 2 / (1 + r ^ 2)) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
    have := hlim1.rpow_const (p := (d : ℝ) / 2) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have heq : ∀ r : ℝ, 0 < r → g r = (r ^ 2 / (1 + r ^ 2)) ^ ((d : ℝ) / 2) := fun r hr => by
    have h1 : ((1 + r ^ 2) ^ (-((d : ℝ) / 4))) ^ 2 = (1 + r ^ 2) ^ (-((d : ℝ) / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have h2 : r ^ (2 * ((d : ℝ) / 2)) = (r ^ 2) ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_mul hr.le, Real.rpow_two]
    simp only [g]
    rw [h1, h2, Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
    ring
  have hg : Tendsto g atTop (𝓝 1) :=
    hlim.congr' (eventually_gt_atTop 0 |>.mono fun r hr => (heq r hr).symm)
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 hg) η hη
  refine ⟨R, fun ω hω => ?_⟩
  have := hR ‖ω‖ hω
  rw [Real.dist_eq] at this
  exact this.le

/-- **The `1×1` Gram condition** for a two-symbol family whose second symbol is continuous, bounded, and has
`b_1(K) ≥ cK^p` (`p > 0`): `∫_{1≤|ω|≤K} s_1²/b_1(K)² ≥ 1/2` eventually. -/
lemma gram_one {s' : Fin 2 → E → ℝ} (hgc : Continuous (s' 1)) {Cb : ℝ} (hCb : ∀ ω, |s' 1 ω| ≤ Cb)
    {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (hblow : ∀ᶠ K in atTop, c * K ^ p ≤ bPaper s' 1 K) :
    ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin 2 // i ≠ 0} → ℝ,
      cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s' i ω / bPaper s' i K)) ^ 2 := by
  set M := volume.real (ball (0 : E) 1) * Cb ^ 2 with hM
  have hBt : Tendsto (bPaper s' 1) atTop atTop :=
    tendsto_atTop_mono' atTop hblow ((tendsto_rpow_atTop hp).const_mul_atTop hc)
  have hg2 : Continuous fun ω => s' 1 ω ^ 2 := hgc.pow 2
  set i₁ : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have hi₁ : ∀ i : {i : Fin 2 // i ≠ 0}, i = i₁ := fun i => by
    rcases i with ⟨v, hv⟩
    fin_cases v
    · exact absurd rfl hv
    · rfl
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hBt.eventually_ge_atTop (Real.sqrt (2 * M) + 1), eventually_ge_atTop (1 : ℝ)] with K hK hK1 x
  set b := bPaper s' 1 K
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hK
  have hI0 : 0 ≤ ∫ ω in closedBall (0 : E) K, s' 1 ω ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hb2 : b ^ 2 = ∫ ω in closedBall (0 : E) K, s' 1 ω ^ 2 := Real.sq_sqrt hI0
  have hb2M : 2 * M ≤ b ^ 2 := by
    have h1 : Real.sqrt (2 * M) ≤ b := by linarith
    have hM0 : 0 ≤ M := by positivity
    calc 2 * M = Real.sqrt (2 * M) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ b ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  -- `∫_{B_K} = ∫_{annulus} + ∫_{B_1}`
  have hunion : (closedAnnulus 1 K : Set E) ∪ ball 0 1 = closedBall 0 K := by
    ext ω
    simp only [closedAnnulus, mem_union, mem_ofPred_eq, mem_ball, mem_closedBall, dist_zero_right]
    constructor
    · rintro (⟨-, h⟩ | h) <;> linarith
    · intro h
      by_cases h1 : 1 ≤ ‖ω‖
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (lt_of_not_ge h1)
  have hdisj : Disjoint (closedAnnulus 1 K : Set E) (ball 0 1) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [closedAnnulus, mem_ofPred_eq] at h1
    rw [mem_ball, dist_zero_right] at h2
    linarith [h1.1]
  have hIK : IntegrableOn (fun ω => s' 1 ω ^ 2) (closedBall (0 : E) K) :=
    hg2.continuousOn.integrableOn_compact (isCompact_closedBall 0 K)
  have hsplit := setIntegral_union (μ := volume) (f := fun ω => s' 1 ω ^ 2) hdisj measurableSet_ball
    (hIK.mono_set (hunion ▸ subset_union_left)) (hIK.mono_set (hunion ▸ subset_union_right))
  rw [hunion] at hsplit
  have hB1 : ∫ ω in ball (0 : E) 1, s' 1 ω ^ 2 ≤ M := by
    have hle := setIntegral_mono_on (μ := volume) (s := ball (0 : E) 1) (f := fun ω => s' 1 ω ^ 2)
      (g := fun _ => Cb ^ 2) (hIK.mono_set (hunion ▸ subset_union_right))
      (integrableOn_const (measure_ball_lt_top).ne) measurableSet_ball (fun ω _ => by
        have h := hCb ω
        have : 0 ≤ Cb := (abs_nonneg _).trans h
        nlinarith [abs_nonneg (s' 1 ω), sq_abs (s' 1 ω)])
    rw [setIntegral_const, smul_eq_mul] at hle
    exact hle
  have hA : b ^ 2 / 2 ≤ ∫ ω in (closedAnnulus 1 K : Set E), s' 1 ω ^ 2 := by linarith
  -- the `1×1` reduction
  have hsum : ∀ ω, (∑ i, x i * (s' i ω / bPaper s' i K)) = x i₁ * (s' 1 ω / b) := fun ω =>
    Fintype.sum_eq_single i₁ (fun i hi => absurd (hi₁ i) hi)
  have hdot : x ⬝ᵥ x = x i₁ ^ 2 := by
    rw [dotProduct, Fintype.sum_eq_single i₁ (fun i hi => absurd (hi₁ i) hi)]; ring
  simp_rw [hsum]
  have e : (fun ω => (x i₁ * (s' 1 ω / b)) ^ 2) = fun ω => x i₁ ^ 2 / b ^ 2 * s' 1 ω ^ 2 :=
    funext fun ω => by field_simp
  rw [e, integral_const_mul, hdot]
  have hx2 : 0 ≤ x i₁ ^ 2 / b ^ 2 := by positivity
  calc 1 / 2 * x i₁ ^ 2 = x i₁ ^ 2 / b ^ 2 * (b ^ 2 / 2) := by field_simp
    _ ≤ x i₁ ^ 2 / b ^ 2 * ∫ ω in (closedAnnulus 1 K : Set E), s' 1 ω ^ 2 := mul_le_mul_of_nonneg_left hA hx2

/-- The auxiliary two-coordinate data: same design, `F'_u = F_0` (the information at `η₀` only reads `f₀`). -/
def auxData (C : Bridge.P1CovData q N d) : Bridge.P1CovData 2 N d where
  K := C.K
  x := C.x
  η0 := C.η0
  F n _ η := C.F n 0 η
  f0 := C.f0
  F_zero n := C.F_zero n
  f0_pos := C.f0_pos
  f0_meas := C.f0_meas
  F_int n _ η := C.F_int n 0 η
  F_meas n _ η := C.F_meas n 0 η

/-- The auxiliary derivative symbols `DrE' = s_B·proj₀ + DrE(e_b)·proj₁`. -/
def auxDrE (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (b : Fin q) (sJ : E → ℝ) :
    ℕ → (Fin 2 → ℝ) → N → E → ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  fun n _ η ω => sJ ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    DrE n 0 η ω (Pi.single b 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

lemma auxDrE_apply (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (b : Fin q) (sJ : E → ℝ)
    (n : ℕ) (u : Fin 2 → ℝ) (η : N) (ω : E) (v : Fin 2 → ℝ) :
    auxDrE DrE b sJ n u η ω v = sJ ω * v 0 + DrE n 0 η ω (Pi.single b 1) * v 1 := rfl

/-- `(I'_n)_{11} = (I_n)_{bb}`. -/
lemma aux_info (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω) (hpos' : ∀ n u η ω, 0 < (auxData C).F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (b : Fin q) (sJ : E → ℝ) (n : ℕ) :
    ((auxData C).toCovData hx hpos' (auxDrE DrE b sJ)).info n C.η0 1 1 =
      (C.toCovData hx hpos DrE).info n C.η0 b b := by
  have hd : (auxData C).dSigE (auxDrE DrE b sJ) n C.η0 1 = C.dSigE DrE n C.η0 b := by
    unfold Bridge.P1CovData.dSigE
    congr 1
    funext ω
    rw [auxDrE_apply]
    have h0 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [h0, Pi.single_eq_same, mul_zero, zero_add, mul_one]
    rfl
  show ((((auxData C).Sig n 0 C.η0)⁻¹ * (auxData C).dSigE (auxDrE DrE b sJ) n C.η0 1 *
    ((auxData C).Sig n 0 C.η0)⁻¹ * (auxData C).dSigE (auxDrE DrE b sJ) n C.η0 1).trace / 2) =
    ((C.Sig n 0 C.η0)⁻¹ * C.dSigE DrE n C.η0 b * (C.Sig n 0 C.η0)⁻¹ * C.dSigE DrE n C.η0 b).trace / 2
  rw [hd]
  rfl

set_option maxHeartbeats 2000000 in
/-- **`thm:designs`(ii), intermediate orders, without a boundary coordinate**: under `ass:ellip`, `ass:score`(a)
and `ass:regjet` at the truth (`hS`, for every coordinate; no coordinate of the boundary order is needed), even
score symbols, and `ass:design`, for every coordinate `b` of order `γ_b < d/2`:
`log (I_n)_{bb}/log n → 1 - 2γ_b/d`. -/
theorem designs_ii_intermediate_any (hd : 0 < d) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hseven : ∀ b ω, s b (-ω) = s b ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) (b : Fin q) (hb : γ b < (d : ℝ) / 2) :
    Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
      (𝓝 (1 - 2 * γ b / d)) := by
  set s' : Fin 2 → E → ℝ := ![sB d, s b] with hs'
  set γ' : Fin 2 → ℝ := ![(d : ℝ) / 2, γ b] with hγ'
  set A' : Fin 2 → ℝ := ![1, Acoef b] with hA'
  obtain ⟨Ce, hCe⟩ := hS.env
  obtain ⟨Cgr, hCgr⟩ := hS.grad
  obtain ⟨Cg2, hCg2⟩ := sB_grad (d := d)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hwP : ∀ g ω, 0 ≤ wP g (ω : E) := fun g ω => by unfold wP; positivity
  have hS' : AssScoreRegjet d 2 C.f0 s' γ' A' :=
    { γ_nonneg := fun a => by
        fin_cases a
        · exact hd2
        · exact hS.γ_nonneg b
      env := ⟨max (2 ^ ((d : ℝ) / 4)) Ce, fun a ω => by
        fin_cases a
        · show |sB d ω| ≤ max (2 ^ ((d : ℝ) / 4)) Ce * wP ((d : ℝ) / 2) ω
          rw [abs_of_pos (sB_pos ω)]
          exact (sB_env ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hwP _ _))
        · show |s b ω| ≤ max (2 ^ ((d : ℝ) / 4)) Ce * wP (γ b) ω
          exact (hCe b ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hwP _ _))⟩
      diff := fun a => by
        fin_cases a
        · exact sB_diff
        · exact hS.diff b
      grad := ⟨max Cg2 Cgr, fun a ω => by
        fin_cases a
        · show ‖fderiv ℝ (sB d) ω‖ ≤ max Cg2 Cgr * (wP ((d : ℝ) / 2) ω * wP 1 ω)
          exact (hCg2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (hwP _ _) (hwP _ _)))
        · show ‖fderiv ℝ (s b) ω‖ ≤ max Cg2 Cgr * (wP (γ b) ω * wP 1 ω)
          exact (hCgr b ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (hwP _ _) (hwP _ _)))⟩
      f_diff := hS.f_diff
      logGrad := hS.logGrad
      A_pos := fun a => by
        fin_cases a
        · exact one_pos
        · exact hS.A_pos b
      asymp := fun a => by
        fin_cases a
        · exact sB_asymp hd
        · exact hS.asymp b }
  have hγ1 : γ' 1 = γ b := rfl
  have hlow : ∀ a, a ≠ 0 → γ' a < (d : ℝ) / 2 := fun a ha => by
    fin_cases a
    · exact absurd rfl ha
    · exact hb
  obtain ⟨c, hc, hev⟩ := bPaper_blow_of_asymp hd hS'.γ_nonneg hS'.A_pos (fun a => (hS'.diff a).continuous)
    hS'.asymp
  have hgram := gram_one (s' := s') (hS.diff b).continuous (Cb := max Ce 0) (fun ω => by
      show |s b ω| ≤ max Ce 0
      refine (hCe b ω).trans ?_
      calc Ce * wP (γ b) ω ≤ max Ce 0 * wP (γ b) ω := mul_le_mul_of_nonneg_right (le_max_left _ _) (hwP _ _)
        _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one (hS.γ_nonneg b) ω) (le_max_right _ _)
        _ = max Ce 0 := mul_one _)
    hc (p := (d : ℝ) / 2 - γ b) (by linarith) (hev.mono fun K hK => by rw [← hγ1]; exact hK 1)
  have hB := boundaryScoreAss_of_paper hd 0 hS' rfl hlow hgram
  obtain ⟨Cg, hCg⟩ := hS.logGrad
  have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
  have hseven' : ∀ a ω, s' a (-ω) = s' a ω := fun a ω => by
    fin_cases a
    · exact sB_even ω
    · exact hseven b ω
  have hpos' : ∀ n u η ω, 0 < (auxData C).F n u η ω := fun n _ η ω => hpos n 0 η ω
  have hsBm : Measurable (sB d) := sB_diff.continuous.measurable
  have hdrm' : ∀ n η a, Measurable fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) := fun n η a => by
    simp only [auxDrE_apply]
    exact (hsBm.mul_const _).add ((hdrm n η b).mul_const _)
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
      exact (hsBf.const_mul _).add ((hdri n η b).const_mul _)
  have hDs' : ∀ n a ω, auxDrE DrE b (sB d) n 0 C.η0 ω (Pi.single a 1) = s' a ω := fun n a ω => by
    rw [auxDrE_apply]
    fin_cases a
    · show sB d ω * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = sB d ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one]
    · show sB d ω * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = s b ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, mul_one, hDs]
  have h := designs_ii_intermediate_concrete hd 0 hB (hS'.A_pos 0) hseven' (auxData C) hDen hE.even hx hpos'
    hdrm' hdri' hDs' hD hfr hvol hKn hxD hdes 1 (by decide)
  rw [hγ1] at h
  refine h.congr fun n => ?_
  exact congrArg (fun t => Real.log t / Real.log n) (aux_info C hx hpos hpos' DrE b (sB d) n)

end MLEJets.Part1Lower
