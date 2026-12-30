import MLEJets.Bridge.NlBetaNoisyID1Sym_53c

/-!
# The band bound of (ID1) for the general noisy family from `ass:nlbeta`(iv)

Paper: `supp/part2.tex` l.551–553, `ass:nlbeta`(iv): for every `C₀` there are `c, C₁` with
`∫_{|ω|≤K}(f_ϑ/f₀ − 1)² ≥ cQ^{(K)}(ϑ) − C₁` for large `K` and `|β − β₀| ≤ C₀/log K`; proof of `prop:nlbeta`(b)–(c),
*(K) on `Uₙ`*: "In (ID1), Assumption `ass:nlbeta`(iv) at `K = K'` replaces Assumption `ass:nlglobal`".

* `QK_ge_QpT_53c`: `Q^{(K)}(ϑ) ≥ min(|B₁|, 1)·Q^p_K` (`QK_52m` of the package against `QpT` of `band_of_ball`):
  the `τ`-term in the coordinates centred at `K` is the same, `∫_{|ω|≤K}(1+|log((1+|ω|)/K)|)² ≥ |B₁|K^d` and
  `∫_{|ω|≤K}w_γ² ≥ b_γ(K)²`.
* `rE_eq_53c`: `r = e^{ℓ_ϑ − ℓ₀} − 1`.
* **`band_of_nearID_53c`**: the band bound of `nlbeta_c_eta0_paper_C_53c` from `nearID` (via `band_of_ball`), eventually on
  `P2near(raw Θ × S)`, when `2/Lₙ ≤ C₀/log K'ₙ` and `ρₙ^d(1+log(1+K'ₙ))² = o(K'^d_n)`, `ρₙ^d = o(b_{γ_a}(K'ₙ)²)`.
* **`nlbeta_c_eta0_paper_D_53c`**: `nlbeta_c_eta0_paper_C_53c` with the band bound derived; the (ID1)-specific
  inputs are `QuNearF3w`, the identification bound and the truncation remainder.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wQ" => GaussianLean.R1.wP

/-- `{|ω| ≤ K} = closedBall 0 K`. -/
lemma setOf_norm_le_eq_53c (K : ℝ) : {ω : E | ‖ω‖ ≤ K} = closedBall (0 : E) K := by
  ext ω; simp [mem_closedBall, dist_zero_right]

/-- `∫_{|ω|≤K}g ≥ |B₁|K^d` for `g ≥ 1` integrable on the ball. -/
lemma int_ball_ge_53c (hd : 1 ≤ d) {K : ℝ} (hK : 0 ≤ K) {g : E → ℝ} (hg : ∀ ω, 1 ≤ g ω)
    (hgi : IntegrableOn g (closedBall (0 : E) K)) :
    K ^ d * volume.real (ball (0 : E) 1) ≤ ∫ ω in {ω : E | ‖ω‖ ≤ K}, g ω := by
  rw [setOf_norm_le_eq_53c, ← volume_real_ball hd hK]
  have h1 : volume.real (ball (0 : E) K) = ∫ ω in ball (0 : E) K, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1]
  have hfin : volume (closedBall (0 : E) K) ≠ ⊤ := measure_closedBall_lt_top.ne
  calc ∫ ω in ball (0 : E) K, (1 : ℝ) ≤ ∫ ω in ball (0 : E) K, g ω :=
        setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
          (hgi.mono_set ball_subset_closedBall) measurableSet_ball fun ω _ => hg ω
    _ ≤ ∫ ω in closedBall (0 : E) K, g ω :=
        setIntegral_mono_set hgi (Eventually.of_forall fun ω => le_trans zero_le_one (hg ω))
          (Eventually.of_forall ball_subset_closedBall)

/-- `∫_{|ω|≤K}w_γ² ≥ b_γ(K)²` (`γ ≥ 0`). -/
lemma int_ball_wP_ge_53c {K γ : ℝ} (hγ : 0 ≤ γ) :
    bSqP d γ K ≤ ∫ ω in {ω : E | ‖ω‖ ≤ K}, wQ γ ω ^ 2 := by
  rw [setOf_norm_le_eq_53c]
  unfold bSqP
  have hb : ∀ ω : E, wQ γ ω ^ 2 ≤ 1 := fun ω => by
    have h0 : 0 ≤ wQ γ ω := by unfold GaussianLean.R1.wP; positivity
    have h1 : wQ γ ω ≤ 1 := by
      unfold GaussianLean.R1.wP
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
    nlinarith
  have hint : IntegrableOn (fun ω : E => wQ γ ω ^ 2) (closedBall (0 : E) K) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne ?_ ?_
    · exact ((measurable_const.add measurable_norm).pow_const _).pow_const 2 |>.aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb ω
  exact setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _)
    (Eventually.of_forall fun ω hω => by
      rw [mem_closedBall, dist_zero_right]; exact hω.2)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- Integrability of the envelopes of `Q^{(K)}` on the ball. -/
lemma envK_int_53c (γ : Fin q → ℝ) (hγ0 : ∀ j, 0 ≤ γ j) {K : ℝ} (hK : 0 < K) (a : Fin q) :
    IntegrableOn (fun ω => P.envK_52m γ K a ω ^ 2) (closedBall (0 : E) K) := by
  refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (Continuous.continuousOn ?_)
  unfold envK_52m
  split_ifs with h1 h2
  · exact continuous_const
  · refine (continuous_const.add (Continuous.abs ?_)).pow 2
    refine Continuous.log ((continuous_const.add continuous_norm).div_const _) fun ω => ?_
    have : 0 < 1 + ‖ω‖ := by positivity
    exact (div_pos this hK).ne'
  · unfold GaussianLean.R1.wP
    refine Continuous.pow (Continuous.rpow_const (continuous_const.add continuous_norm) fun ω => ?_) 2
    left; have : 0 < 1 + ‖ω‖ := by positivity
    exact this.ne'

set_option maxHeartbeats 1000000 in
/-- **`Q^{(K)} ≥ min(|B₁|,1)·Q^p_K`**: `QK_52m` of the package dominates the form `QpT` of `band_of_ball`. -/
theorem QK_ge_QpT_53c (hd : 1 ≤ d) (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (γ : Fin q → ℝ)
    (hγ0 : ∀ j, 0 ≤ γ j) {K : ℝ} (hK : 1 ≤ K) :
    min (volume.real (ball (0 : E) 1)) 1 * P.QpT L Δ n u γ K ≤ P.QK_52m γ K (P.cptN L Δ n u) := by
  classical
  have hK0 : 0 < K := by linarith
  set V := volume.real (ball (0 : E) 1)
  set mV := min V 1
  have hmV : mV ≤ V := min_le_left _ _
  have hm1 : mV ≤ 1 := min_le_right _ _
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hmV0 : 0 ≤ mV := le_min hV0 zero_le_one
  set δ := P.dlt L Δ n u
  set x0 := δ P.iτ - 2 * δ P.iβ * Real.log K
  set T : Fin q → ℝ := fun a => (if a = P.iτ then x0 ^ 2 * K ^ d else 0) +
    (if a = P.iβ then δ P.iβ ^ 2 * K ^ d else 0) + P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K
  have hQ : P.QpT L Δ n u γ K = ∑ a, T a := by
    simp only [T, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, QpT]
    simp only [δ, x0]
    ring
  rw [hQ, Finset.mul_sum]
  unfold QK_52m
  refine Finset.sum_le_sum fun a _ => ?_
  have hJ := envK_int_53c P γ hγ0 hK0 a
  have hKd : 0 ≤ K ^ d := pow_nonneg hK0.le _
  by_cases haτ : a = P.iτ
  · subst haτ
    have hT : T P.iτ = x0 ^ 2 * K ^ d := by simp [T, P.τβ, BvT]
    have hc : P.centK_52m K (P.cptN L Δ n u) P.iτ - P.centK_52m K P.ϑ0 P.iτ = x0 := by
      simp only [centK_52m, ite_true, x0, δ, dlt]; ring
    have henv : ∀ ω, 1 ≤ P.envK_52m γ K P.iτ ω ^ 2 := by intro ω; simp [envK_52m]
    have hI := int_ball_ge_53c hd hK0.le henv hJ
    rw [hT, hc]
    have h1 := mul_le_mul_of_nonneg_right hmV (by positivity : 0 ≤ x0 ^ 2 * K ^ d)
    calc mV * (x0 ^ 2 * K ^ d) ≤ x0 ^ 2 * (K ^ d * V) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (sq_nonneg _)
  by_cases haβ : a = P.iβ
  · subst haβ
    have hT : T P.iβ = δ P.iβ ^ 2 * K ^ d := by simp [T, P.τβ.symm, BvT]
    have hc : P.centK_52m K (P.cptN L Δ n u) P.iβ - P.centK_52m K P.ϑ0 P.iβ = δ P.iβ := by
      simp only [centK_52m, if_neg P.τβ.symm, δ, dlt]
    have henv : ∀ ω, 1 ≤ P.envK_52m γ K P.iβ ω ^ 2 := by
      intro ω
      simp only [envK_52m, if_neg P.τβ.symm, ite_true]
      have : 1 ≤ 1 + |Real.log ((1 + ‖ω‖) / K)| := by linarith [abs_nonneg (Real.log ((1 + ‖ω‖) / K))]
      nlinarith
    have hI := int_ball_ge_53c hd hK0.le henv hJ
    rw [hT, hc]
    have h1 := mul_le_mul_of_nonneg_right hmV (by positivity : 0 ≤ δ P.iβ ^ 2 * K ^ d)
    calc mV * (δ P.iβ ^ 2 * K ^ d) ≤ δ P.iβ ^ 2 * (K ^ d * V) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (sq_nonneg _)
  · have hT : T a = δ a ^ 2 * bSqP d (γ a) K := by
      simp [T, haτ, haβ, BvT, γT, δ, sq_abs]
    have hc : P.centK_52m K (P.cptN L Δ n u) a - P.centK_52m K P.ϑ0 a = δ a := by
      simp only [centK_52m, if_neg haτ, δ, dlt]
    have hI : bSqP d (γ a) K ≤ ∫ ω in {ω : E | ‖ω‖ ≤ K}, P.envK_52m γ K a ω ^ 2 := by
      simp only [envK_52m, if_neg haτ, if_neg haβ]
      exact int_ball_wP_ge_53c (hγ0 a)
    rw [hT, hc]
    have hb0 : 0 ≤ bSqP d (γ a) K := bSqP_nonneg' _ _
    have h1 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ δ a ^ 2 * bSqP d (γ a) K)
    calc mV * (δ a ^ 2 * bSqP d (γ a) K) ≤ δ a ^ 2 * bSqP d (γ a) K := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (sq_nonneg _)

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

/-- `r = e^{ℓ_ϑ − ℓ₀} − 1` for the noiseless model in centred coordinates. -/
lemma rE_eq_53c (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (ω : E) :
    (P.p1CovC L K xd Δ).rE n u P.η0 ω = Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := by
  show Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / Real.exp (P.ℓ P.ϑ0 P.η0 ω) - 1 = _
  rw [Real.exp_sub]

/-- `|B₁| > 0` in dimension `d ≥ 1`. -/
lemma vol_ball_pos_53c (hd : 1 ≤ d) : 0 < volume.real (ball (0 : E) 1) := by
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

set_option maxHeartbeats 4000000 in
/-- **The band bound from `ass:nlbeta`(iv)** (`nearID`, via `band_of_ball` and `QK_ge_QpT_53c`), eventually on the
near set `P2near(raw Θ × S)` at `K'ₙ` (see the module docstring). -/
theorem band_of_nearID_53c (hd : 1 ≤ d)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    (Kp ρ Atr : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop) (hρ0 : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n) (hKA : ∀ᶠ n in atTop, Kp n ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb)
    {C0 : ℝ} (hC0 : ∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n))
    (hρ1 : ∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d)
    (hρ2 : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) :
    ∃ cB CB : ℝ, 0 < cB ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cB * ((P.cKT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) (Kp n) ^ 2 + P.dlt L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) P.iβ ^ 2) * Kp n ^ d +
        ∑ b, P.BvT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) b ^ 2 * bSqP d (P.γT γ b) (Kp n)) ≤
        (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) + CB := by
  classical
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  obtain ⟨c', C1, hc', hC1, hiv⟩ := h.nearID C0
  set Bm : ℝ := (1 + (C + Real.log 2)) * R + BH + 2 * Bb
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := vol_ball_pos_53c hd
  set mV := min V 1
  have hmV : 0 < mV := lt_min hV one_pos
  set c4 : ℝ := c' * mV
  have hc4 : 0 < c4 := mul_pos hc' hmV
  set Mc : ℝ := 6 * Real.exp Bm ^ 2 * (2 + (C + Real.log 2)) ^ 2 * (1 + q) * V / c4
  refine ⟨c4 / (2 * Real.exp Bm ^ 2), C1, by positivity, ?_⟩
  filter_upwards [hKpT.eventually hiv, hρ1 Mc, hρ2 Mc, hC0, hKpT.eventually_ge_atTop 1, hρ0, hρK, hKA, hbA]
    with n hivn hρ1n hρ2n hC0n hK1 hρ0n hρKn hKAn hbAn u hu
  have hu' := P.nearSym_calU_53c L K xd D2ℓ σ0sq hσ h.sub γ κ Cs A0 wN Cn hu
  have hθ : P.cptN L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) ∈ Θ := hu.1.1
  have hβ : |P.cptN L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) P.iβ - P.β0| ≤
      C0 / Real.log (Kp n) := by
    rw [P.cptN_beta, ← P.β0_eq, add_sub_cancel_left]
    exact (le_of_lt hu.2).trans hC0n
  have hI := hivn _ hθ hβ
  have hQ := P.QK_ge_QpT_53c hd L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) γ h.γ_nonneg hK1
  have hiv' : c4 * P.QpT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) γ (Kp n) ≤
      (∫ ω in closedBall (0 : E) (Kp n),
        (P.p1CovC L K xd (jetΔ (P.natΔ L K xd σ0sq))).rE n (jetRest q u.ofLp) P.η0 ω ^ 2) + C1 := by
    simp_rw [P.rE_eq_53c L K xd]
    rw [← setOf_norm_le_eq_53c]
    have := mul_le_mul_of_nonneg_left hQ hc'.le
    simp only [c4]
    nlinarith
  exact P.band_of_ball hd L K xd (jetΔ (P.natΔ L K xd σ0sq)) γ hN (fun n => 2 / L n) hu' hbAn hK1 hKAn hρ0n
    hρKn hc4 hρ1n hρ2n hiv'

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family: (ID1) reduced to the identification bound and the truncation
remainder** (the band bound derived from `ass:nlbeta`(iv), `band_of_nearID_53c`). `nlbeta_c_eta0_paper_B_53c` with the truncated symbol `r^≤` (truncation radius `Aₙ`) and
its `QuSymEnv` derived (`noisy_quSymEnv_53c`, `QuNearG` from `ass:F`(iii) at every point, `QuNearF3w`). -/
theorem nlbeta_c_eta0_paper_D_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- Construction 2 data
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    ∀ (hf : ℕ → ℝ), (∀ n, 0 < hf n) → Tendsto hf atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ hf n) →
    ∀ (Kp : ℕ → ℝ), (∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m))) → Tendsto Kp atTop atTop →
    ∀ {CK : ℝ}, (∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK) →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      P.truncRem_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u (P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u) ≤ CT) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_C_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cU CU CT hcU hI hY hfar hb hdes
  have hKA' : ∀ᶠ n in atTop, Kp n ≤ Atr n := by
    filter_upwards [hKA, hKpT.eventually_ge_atTop 0] with n h1 h2
    linarith
  obtain ⟨cB, CB, hcB, hband⟩ := P.band_of_nearID_53c L K xd hd D2ℓ σ0sq hσ h (S := S) κ Cs A0 wN Cn Kp ρ Atr
    hKpT (hρT.eventually_ge_atTop 0) hρK hKA' hbA hC0 hρ1 hρ2
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK Atr hbA hKA hcB hband hcU hI hY hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
