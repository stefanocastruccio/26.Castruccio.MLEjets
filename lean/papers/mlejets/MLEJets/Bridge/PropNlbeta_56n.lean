import MLEJets.Bridge.NlBetaInfoUnif_56n
import MLEJets.Bridge.ThmPart2_55j
import MLEJets.Bridge.SemiparReview_55l

/-!
# `prop:nlbeta` (unknown smoothness with noise), the bundle

* **`infoLin_consistent_56n`**: `thm:efficiency`(b), "standard errors from the Fisher information at the estimate are
  asymptotically correct": in the paper's coordinates (`σ_ε²` linear), nuisance at any `η* ∈ H`, the information at any estimate
  that is `O_P(1)` in local coordinates is consistent for `Γₙ`.
* **`eff_coverage_56n`**: the confidence intervals of an efficient estimator, with those standard errors, have the nominal
  coverage under every `P_{ϑ₀,η}`.
* **`nlbeta_lan_lin_56n`**: local asymptotic normality for `ϑᶜ` and `σ_ε²` itself: expansion and normal limit of the score.
* **`prop_nlbeta_paper_56n`**: the proposition, on both design classes.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open ProbabilityTheory
open GaussianLean.Skeleton.LK (LANAt ScoreCLT)
open scoped ENNReal Matrix

variable {d : ℕ}

/-- Entries of a symmetric matrix from its quadratic form. -/
lemma entry_le_of_eigIn_56n {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsSymm) {c C : ℝ} (hc : 0 ≤ c)
    (h : P2EigIn A c C) (i j : Fin q) : |A i j| ≤ 2 * |C| := by
  have hq : ∀ x : Fin q → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ |C| * (x ⬝ᵥ x) := fun x => by
    have h1 := h (WithLp.toLp 2 x)
    have e2 : ‖(WithLp.toLp 2 x : P2Vec q)‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [e2] at h1
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact ⟨(mul_nonneg hc hx).trans h1.1, h1.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx)⟩
  have e3 : ∀ i, (Pi.single i (1 : ℝ) : Fin q → ℝ) ⬝ᵥ Pi.single i 1 = 1 := fun i => by simp
  have e4 : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin q → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) ≤ 4 := by
    by_cases hij : i = j
    · subst hij; simp [dotProduct_add]; norm_num
    · simp [dotProduct_add, hij, Ne.symm hij]; norm_num
  have h1 := hq (Pi.single i 1 + Pi.single j 1)
  have h2 := hq (Pi.single i 1)
  have h3 := hq (Pi.single j 1)
  rw [e3] at h2 h3
  have h4 := mul_le_mul_of_nonneg_left e4 (abs_nonneg C)
  rw [MLEJets.Part1Lower.entry_eq_polar A hA i j, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma prod_close_56n {a b J G δ B : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ)
    (hJ : |J - G| ≤ δ) (hG : |G| ≤ B) : |a * J * b - G| ≤ δ * (3 * (B + 1) + 1) := by
  have hJ' : |J| ≤ B + 1 := by
    have := abs_add_le (J - G) G; rw [sub_add_cancel] at this; linarith
  have hab : |a * b - 1| ≤ 3 * δ := by
    have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
    rw [e]
    have h1 := abs_add_le ((a - 1) * (b - 1) + (a - 1)) (b - 1)
    have h2 := abs_add_le ((a - 1) * (b - 1)) (a - 1)
    rw [abs_mul] at h2
    nlinarith [abs_nonneg (a - 1), abs_nonneg (b - 1)]
  have e : a * J * b - G = (a * b - 1) * J + (J - G) := by ring
  rw [e]
  have h1 := abs_add_le ((a * b - 1) * J) (J - G)
  rw [abs_mul] at h1
  have h2 := mul_le_mul hab hJ' (abs_nonneg _) (by positivity)
  linarith

lemma abs_arrange_56n (a b x y z g : ℝ) : |a * (x * y * z) * b - g| = |x * (a * y * b) * z - g| := by
  congr 1; ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- `Γₙ` is symmetric. -/
lemma Γn_symm_56n (A : P2Atoms (q + 1) r K) (n : ℕ) (η : P2Vec r) :
    ((P.nlModel_55a L K xd σ0sq hσ A).Γn n η).IsSymm := by
  have h := (CovData.info_posSemidef
    (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData n η).1
  have e : (P.nlModel_55a L K xd σ0sq hσ A).Γn n η =
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.info n η :=
    ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel A).Γn_eq_info n η
  rw [e]
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using h

set_option maxHeartbeats 1600000 in
/-- **The information in the paper's coordinates converges uniformly over estimates within `B` standard errors.** -/
theorem infoLin_unif_56n (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {ηs : P2Vec r} (hηs : ηs ∈ H) (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : P2Vec (q + 1), ‖v‖ ≤ B → ∀ i j,
      |P2norm (P.natΔ L K xd σ0sq n) (P.infoLin_55a L K xd σ0sq hσ ηs n v) i j -
        (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Γn n P.η0 i j| ≤ ε := by
  set A := P2Atoms.triv (q + 1) r K with hAd
  have hI := P.nlbeta_infoUnif_star_56n L K xd σ0sq hσ D2ℓ h hLn hK hIE A hd hD hxD ηs hηs
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  obtain ⟨⟨cE, hcE, hEig⟩, -⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE A hd hD hxD
  set CE : ℝ := 2 * |((q + 1 : ℕ) : ℝ)| with hCE
  set δ : ℝ := min 1 (ε / (3 * (CE + 1) + 1)) with hδd
  have hCE0 : 0 ≤ CE := by positivity
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (3 * (CE + 1) + 1) ≤ ε := by
    have h1 : δ ≤ ε / (3 * (CE + 1) + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hB : (0 : ℝ) ≤ |B| := abs_nonneg _
  have hclose := P1ScoreFamily.noisyLinG_close (P.natΔ L K xd σ0sq) hσ
    (fun n => P.natΔ_pos L K xd σ0sq n (Fin.last q)) hnz.2 |B| 1 one_pos
  have hsm : Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.last q) / σ0sq * |B|) atTop (𝓝 0) := by
    simpa using (hnz.2.div_const σ0sq).mul_const |B|
  filter_upwards [hI (Real.sqrt ((q + 1 : ℕ) : ℝ) * (|B| + 1)) δ hδ, hclose, hEig,
    hsm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))] with n h1 h2 h3 h4 v hv i j
  have hvinf : ‖WithLp.ofLp v‖ ≤ |B| := (norm_ofLp_le_P2Vec v).trans (hv.trans (le_abs_self B))
  have hu : ‖linGP_53p (P.natΔ L K xd σ0sq) σ0sq n v‖ ≤ Real.sqrt ((q + 1 : ℕ) : ℝ) * (|B| + 1) := by
    refine (MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h5 := h2 _ hvinf
    have h6 := norm_add_le (P1ScoreFamily.noisyLinG (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp v) - WithLp.ofLp v)
      (WithLp.ofLp v)
    rw [sub_add_cancel] at h6
    show ‖P1ScoreFamily.noisyLinG (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp v)‖ ≤ _
    linarith
  have hk : ∀ i, |(kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp v) i)⁻¹ - 1| ≤ δ := by
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [kLin_last_53p]
      set t := P.natΔ L K xd σ0sq n (Fin.last q) / σ0sq * WithLp.ofLp v (Fin.last q) with ht
      have hp : 0 < P.natΔ L K xd σ0sq n (Fin.last q) / σ0sq := div_pos (P.natΔ_pos L K xd σ0sq n _) hσ
      have htb : |t| ≤ δ / 2 := by
        rw [ht, abs_mul, abs_of_pos hp]
        have h7 : |WithLp.ofLp v (Fin.last q)| ≤ |B| := by
          have := norm_le_pi_norm (WithLp.ofLp v) (Fin.last q); rw [Real.norm_eq_abs] at this
          exact this.trans hvinf
        exact (mul_le_mul_of_nonneg_left h7 hp.le).trans h4.le
      have ht1 := abs_le.1 htb
      have hpos : (1 : ℝ) / 2 ≤ 1 + t := by linarith
      have hne : (1 + t) ≠ 0 := by linarith
      have e : (1 + t)⁻¹ - 1 = -t / (1 + t) := by field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + t), div_le_iff₀ (by linarith)]
      nlinarith
    · have e : kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp v) (Fin.castSucc a) = 1 := by
        simp [kLin_53p, Function.update_of_ne (Fin.castSucc_ne_last a)]
      rw [e]; simpa using hδ.le
  have h8 := h1 _ hu i j
  rw [Matrix.sub_apply, P2norm_apply] at h8
  have h9 := entry_le_of_eigIn_56n (P.Γn_symm_56n L K xd σ0sq hσ A n P.η0) hcE.le h3 i j
  have h10 := prod_close_56n hδ.le hδ1 (hk i) (hk j) h8 h9
  refine le_trans (le_of_eq ?_) (h10.trans hδε)
  rw [P2norm_apply]
  exact abs_arrange_56n _ _ _ _ _ _

/-- An efficient estimator is within `O_P(1)` standard errors of the truth. -/
theorem op_of_eff_56n (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {η : P2Vec r} (hη : η ∈ H) {T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)} (hT : P.EffAt_55a L K xd σ0sq hσ T η) :
    P2OP ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM η) T := by
  set A1 := P2Atoms.triv (q + 1) r K
  obtain ⟨⟨cE, hcE, hEig⟩, hst⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE A1 hd hD hxD
  obtain ⟨-, -, -, hcon, hZ⟩ := hst η hη
  have hop0 := P.centre_op_55a L K xd σ0sq hσ h hLn hK hIE A1 hd
  set G := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss
  have hZst := G.isStageStat_score A1 (fun _ => 0) P.η0
  have hop : P2OP ((P.nlModel_55a L K xd σ0sq hσ A1).QM η) (fun n ω =>
      P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹ ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω)) :=
    G.op_stage_transfer_53l A1 hcon.2 (fun n ω ω' hω => congrArg _ (hZst n ω ω' hω)) hop0
  have hdiff := tim_trans_55a hT.1 (tim_act_55a hcE hEig hZ)
  intro ε hε
  obtain ⟨M, hM⟩ := hop (ε / 2) (half_pos hε)
  have h1 := (tendstoInMeasure_iff_norm.1 hdiff) 1 one_pos
  have h2 := h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))
  refine ⟨M + 1, ?_⟩
  filter_upwards [hM, h2] with n hn1 hn2
  refine (measure_mono (t := {ω | M < ‖P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹
      ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω)‖} ∪ {ω | 1 ≤ ‖T n ω - P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n
        P.η0)⁻¹ ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω) - (0 : (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) ω‖})
    fun ω hω => ?_).trans ((measure_union_le _ _).trans ?_)
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hc hω
    rw [show ((0 : (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) ω) = 0 from rfl, sub_zero] at hc
    have := norm_add_le (T n ω - P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹
      ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω)) (P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹
      ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω))
    rw [sub_add_cancel] at this
    linarith [hc.1, hc.2]
  · refine (add_le_add hn1 hn2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **The Fisher information at an estimate is consistent** (`thm:efficiency`(b)), nuisance at any `η* ∈ H`, under every
`P_{ϑ₀,η}`: `Δₙ I_n(T,η*) Δₙ − Γₙ → 0` in probability, paper's coordinates. -/
theorem infoLin_consistent_56n (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {ηs : P2Vec r} (hηs : ηs ∈ H) {μ : Measure (∀ n, Fin (K n) → ℝ)}
    {T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)} (hT : P2OP μ T) (i j : Fin (q + 1)) :
    TendstoInMeasure μ (fun n ω => P2norm (P.natΔ L K xd σ0sq n) (P.infoLin_55a L K xd σ0sq hσ ηs n (T n ω)) i j -
      (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Γn n P.η0 i j) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ⊤
  · subst hδt; exact Eventually.of_forall fun _ => le_top
  obtain ⟨B, hB⟩ := hT δ.toReal (ENNReal.toReal_pos hδ.ne' hδt)
  filter_upwards [hB, P.infoLin_unif_56n L K xd σ0sq hσ h hLn hK hIE hd hD hxD hηs B (ε / 2) (half_pos hε)]
    with n h1 h2
  rw [ENNReal.ofReal_toReal hδt] at h1
  refine (measure_mono fun ω hω => ?_).trans h1
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  by_contra hc
  exact absurd (h2 _ (not_lt.1 hc) i j) (by linarith)

/-- **Confidence intervals have the nominal coverage** (`thm:efficiency`(b)): any efficient measurable estimator `T`, standard
errors from the Fisher information at the estimate with the nuisance held at any `η* ∈ H`, every coordinate (centred jet or
`σ_ε²`), every `P_{ϑ₀,η}`. -/
theorem eff_coverage_56n (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    {ηs : P2Vec r} (hηs : ηs ∈ H) {η : P2Vec r} (hη : η ∈ H)
    {T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)} (hT : P.EffAt_55a L K xd σ0sq hσ T η)
    (hTm : ∀ n, AEMeasurable (T n) ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM η)) (a : Fin (q + 1))
    (hsm : ∀ n, AEMeasurable (fun ω => Real.sqrt ((P2norm (P.natΔ L K xd σ0sq n)
      (P.infoLin_55a L K xd σ0sq hσ ηs n (T n ω)))⁻¹ a a))
      ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM η)) (z : ℝ) :
    Tendsto (fun n => (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM η {ω | |T n ω a| ≤
      z * Real.sqrt ((P2norm (P.natΔ L K xd σ0sq n) (P.infoLin_55a L K xd σ0sq hσ ηs n (T n ω)))⁻¹ a a)}) atTop
      (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK
  exact P.part2_c_coverage_55i L K xd σ0sq hσ h hF3 hLn hK hd hD hQ η hη T hT hTm _ a hsm
    (P.infoLin_consistent_56n L K xd σ0sq hσ h hLn hK hIE hd hD hQ.mem_55f hηs
      (P.op_of_eff_56n L K xd σ0sq hσ h hLn hK hIE hd hD hQ.mem_55f hη hT)) z

set_option maxHeartbeats 1600000 in
/-- **Local asymptotic normality for `ϑᶜ` and `σ_ε²`** (`thm:lk-main`(a)), on the scale `Δₙ`: quadratic expansion with `σ_ε²`
itself as the last coordinate, and the normal limit of the score. -/
theorem nlbeta_lan_lin_56n (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    LANAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i P.η0 ∧
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun n => (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Γn (φ n) P.η0) atTop (𝓝 Γ) →
      TendstoInDistribution (fun n => (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Z (φ n) P.η0) atTop id
        (fun _ => (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM P.η0) (multivariateGaussian 0 Γ) := by
  have hxD := hQ.mem_55f
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hxD (hQ.lpr_55f hd P.dim_lt hK) hK
  set A : P2Atoms (q + 1) r K := P2Atoms.triv (q + 1) r K with hAd
  obtain ⟨⟨cE, hcE, hEig⟩, hst⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE A hd hD hxD
  refine ⟨?_, (hst P.η0 h.η0mem).1.2⟩
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hlog := P.nlbeta_lanAt_gen_55l L K xd σ0sq hσ D2ℓ h hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    hΔ0 hβL hnz hω A hD hxD
  have hE := eigBdd_of_tendsto_sub_55l (G := fun n => (P.nlModel_55a L K xd σ0sq hσ A).Γn n P.η0) hcE hEig
    (tendsto_const_nhds.congr fun n => (sub_self _).symm)
  refine lanAt_lin_55l _ hnz.2 ?_ hlog
  obtain ⟨c1, C1, h1, h2⟩ := hE
  refine ⟨c1, C1, h1, h2.mono fun n hn x => ?_⟩
  exact (congrArg (fun G => c1 * (x ⬝ᵥ x) ≤ GaussianLean.Skeleton.LK.quad G x ∧
      GaussianLean.Skeleton.LK.quad G x ≤ C1 * (x ⬝ᵥ x))
    (covData_Γ_eq_55l (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ) A n)).mpr (hn x)

/-- `Δ_{n,aa}⁻² = I_{n,aa}`. -/
lemma natΔ_sq_inv_56n {n : ℕ} {a : Fin (q + 1)} (hI : 0 < P.rawInfo L K xd σ0sq n a a) :
    ((P.natΔ L K xd σ0sq n a) ^ 2)⁻¹ = P.rawInfo L K xd σ0sq n a a := by
  have e : P.natΔ L K xd σ0sq n a = 1 / Real.sqrt (P.rawInfo L K xd σ0sq n a a) := by
    unfold natΔ; simp [hI]
  rw [e, div_pow, one_pow, Real.sq_sqrt hI.le, one_div, inv_inv]

include hσ in
/-- `ass:infoeps`, noise clause: `I_{n,εε} ≥ c n`. -/
theorem noise_info_ge_56n (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (hK : Tendsto K atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * (K n : ℝ) ≤ P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) := by
  refine ⟨1 / (4 * σ0sq ^ 2), by positivity, ?_⟩
  filter_upwards [P.nlbeta_noise_lower L K xd _ (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hD hxD (P2Atoms.triv (q + 1) r K) hK]
    with n hn
  rw [P.noisy_info_eq_raw L K xd _ _ σ0sq hσ _ n] at hn
  exact hn

/-- **`prop:nlbeta`, all clauses**, designs of `prop:nlorders` or `ass:nlregular` with `2m+2+d > 2(β₊+1)`
(`NlBetaDesign_55f`), centred coordinates, noise variance linear.

| clause | conjunct |
|---|---|
| (a) `ass:infoeps`, with `I_{n,εε} ≥ cn`; `Δ_{n,τᶜτᶜ}⁻²`, `Δ_{n,ββ}⁻²` of order `N_n^d` | 1 (with 5, first component), 2 |
| (b) LAN for `ϑᶜ` and `σ_ε²` with `Γₙ`: expansion, normal limit of the score | 3 |
| (b) stability in the nuisance (c1)–(c3); `thm:efficiency`(a), the minimax bound at every `η`; (b), the one-step estimator, nuisance at any `η*`, is efficient under every `P_{ϑ₀,η}` | 5 (`Part2C_55i`) |
| (b) standard errors from the information at the estimate; coverage | 4 |
| (c) every maximiser over `Θ × H₁ × S`; existence for compact sets; far region | 5 |
-/
theorem prop_nlbeta_paper_56n (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    (P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) ∧
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n in atTop, c₂ * (K n : ℝ) ≤ P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q)) ∧
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ a ∈ ({P.iτ, P.iβ} : Set (Fin q)),
      c₁ * noiseFreq P.β0 (K n) ^ d ≤ ((P.natΔ L K xd σ0sq n (Fin.castSucc a)) ^ 2)⁻¹ ∧
        ((P.natΔ L K xd σ0sq n (Fin.castSucc a)) ^ 2)⁻¹ ≤ C₁ * noiseFreq P.β0 (K n) ^ d) ∧
    (LANAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i P.η0 ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
        Tendsto (fun n => M.Γn (φ n) P.η0) atTop (𝓝 Γ) →
        TendstoInDistribution (fun n => M.Z (φ n) P.η0) atTop id (fun _ => M.QM P.η0) (multivariateGaussian 0 Γ)) ∧
    (∀ ηs ∈ H, ∀ η ∈ H, ∀ T, P.EffAt_55a L K xd σ0sq hσ T η →
      (∀ i j, TendstoInMeasure (M.QM η) (fun n ω => P2norm (P.natΔ L K xd σ0sq n)
        (P.infoLin_55a L K xd σ0sq hσ ηs n (T n ω)) i j - M.Γn n P.η0 i j) atTop 0) ∧
      ((∀ n, AEMeasurable (T n) (M.QM η)) → ∀ a : Fin (q + 1),
        (∀ n, AEMeasurable (fun ω => Real.sqrt ((P2norm (P.natΔ L K xd σ0sq n)
          (P.infoLin_55a L K xd σ0sq hσ ηs n (T n ω)))⁻¹ a a)) (M.QM η)) → ∀ z : ℝ,
        Tendsto (fun n => M.QM η {ω | |T n ω a| ≤ z * Real.sqrt ((P2norm (P.natΔ L K xd σ0sq n)
          (P.infoLin_55a L K xd σ0sq hσ ηs n (T n ω)))⁻¹ a a)}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))))) ∧
    P.Part2C_55i L K xd σ0sq hσ Θ H S γ := by
  intro M
  have hmain := P.thm_part2_c_paper_55i L K xd σ0sq hσ h hF3 hSc hSp hS hLn hK hd hD hQ
  have hIE := hmain.1.1
  refine ⟨⟨hIE, P.noise_info_ge_56n L K xd σ0sq hσ hd hD hQ.mem_55f hK⟩, ?_, P.nlbeta_lan_lin_56n L K xd σ0sq hσ h.base hF3 hLn hK hd hD hQ, fun ηs hηs η hη T hT => ⟨fun i j =>
    P.infoLin_consistent_56n L K xd σ0sq hσ h.base hLn hK hIE hd hD hQ.mem_55f hηs
      (P.op_of_eff_56n L K xd σ0sq hσ h.base hLn hK hIE hd hD hQ.mem_55f hη hT) i j,
    fun hTm a hsm z => P.eff_coverage_56n L K xd σ0sq hσ h.base hF3 hLn hK hd hD hQ hηs hη hT hTm a hsm z⟩, hmain⟩
  obtain ⟨c₁, C₁, hc₁, hev⟩ := hmain.1.2.1
  have hN := P.noiseFreq_tendsto_52u K hd hK
  refine ⟨c₁, C₁, hc₁, ?_⟩
  filter_upwards [hev, hN.eventually_gt_atTop 0] with n hn hNn a ha
  have eI : ∀ i j, M.Info n 0 M.η0 i j = P.rawInfo L K xd σ0sq n i j := fun i j =>
    congrFun (congrFun (P.noisy_info_eq_raw L K xd _ _ σ0sq hσ _ n) i) j
  obtain ⟨t1, t2, b1, b2, -⟩ := hn
  have hp : 0 < c₁ * noiseFreq P.β0 (K n) ^ d := by positivity
  rcases ha with ha | ha
  · subst ha
    have e1 := eI (Fin.castSucc P.iτ) (Fin.castSucc P.iτ)
    have h1 : c₁ * noiseFreq P.β0 (K n) ^ d ≤ P.rawInfo L K xd σ0sq n (Fin.castSucc P.iτ) (Fin.castSucc P.iτ) := e1 ▸ t1
    rw [P.natΔ_sq_inv_56n L K xd σ0sq (hp.trans_le h1)]
    exact ⟨h1, e1 ▸ t2⟩
  · rw [Set.mem_singleton_iff] at ha; subst ha
    have e1 := eI (Fin.castSucc P.iβ) (Fin.castSucc P.iβ)
    have h1 : c₁ * noiseFreq P.β0 (K n) ^ d ≤ P.rawInfo L K xd σ0sq n (Fin.castSucc P.iβ) (Fin.castSucc P.iβ) := e1 ▸ b1
    rw [P.natΔ_sq_inv_56n L K xd σ0sq (hp.trans_le h1)]
    exact ⟨h1, e1 ▸ b2⟩

end NlBetaFamily

end MLEJets.NlBeta
