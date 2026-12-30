import MLEJets.Bridge.Main1c_56p

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.NlBeta.RevS

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1
open scoped ENNReal

variable {d q r : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:ellip` and `ass:score`(a), smoothness unknown, for `log f = ℓ` on `U × H'`**, `U` any neighbourhood of `ϑ₀`.
No invariance in `τ`, no domination hypothesis; `Dℓ`, `D2ℓ` the first and second derivatives in `ϑ`. -/
structure RawAss (ℓ : (Fin q → ℝ) → P2Vec r → E → ℝ) (Dℓ : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (ϑ0 : Fin q → ℝ) (η0 : P2Vec r)
    (iτ iβ : Fin q) (U : Set (Fin q → ℝ)) (H' : Set (P2Vec r)) (γ : Fin q → ℝ) (γ' C c0 C0 : ℝ) : Prop where
  τβ : iτ ≠ iβ
  U_nhds : U ∈ 𝓝 ϑ0
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  η0_mem : η0 ∈ H'
  -- `ass:ellip`
  dim_lt : (d : ℝ) < 2 * ϑ0 iβ
  c0_pos : 0 < c0
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * ϑ0 iβ)) ≤ Real.exp (ℓ ϑ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ ϑ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-(2 * ϑ0 iβ))
  even : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ℓ θ η (-ω) = ℓ θ η ω
  meas : ∀ θ ∈ U, ∀ η ∈ H', Measurable (ℓ θ η)
  -- `ass:score`(a)
  γ_nonneg : ∀ j, 0 ≤ γ j
  γ_le : ∀ j, 2 * γ j ≤ d
  γ'_gt : (d : ℝ) < 2 * γ'
  d1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => ℓ t η ω) (Dℓ θ η ω) θ
  score_τ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, Dℓ θ η ω (Pi.single iτ 1) = 1
  Fβ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, |Dℓ θ η ω (Pi.single iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ C
  Fj : ∀ θ ∈ U, ∀ η ∈ H', ∀ j, j ≠ iτ → j ≠ iβ → ∀ ω, |Dℓ θ η ω (Pi.single j 1)| ≤ C * wP (γ j) ω
  D2 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω a, HasFDerivAt (fun t => Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ
  D2cont : ∀ η ∈ H', ∀ ω a, ContinuousOn (fun θ => D2ℓ θ η ω a) U
  F2jk : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω j k, j ≠ iτ → j ≠ iβ → k ≠ iτ → k ≠ iβ →
    |D2ℓ θ η ω j (Pi.single k 1)| ≤ C * (wP (γ j) ω * wP (γ k) ω)
  F2jβ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω j, j ≠ iτ → j ≠ iβ →
    |D2ℓ θ η ω j (Pi.single iβ 1)| ≤ C * wP (γ j) ω ∧ |D2ℓ θ η ω iβ (Pi.single j 1)| ≤ C * wP (γ j) ω
  F2ββ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, |D2ℓ θ η ω iβ (Pi.single iβ 1)| ≤ C
  nuis : ∀ η ∈ H', ∀ ω, ∃ G : P2Vec r →L[ℝ] ℝ, HasFDerivAt (fun e => ℓ ϑ0 e ω) G η ∧ ‖G‖ ≤ C * wP γ' ω
  nuisMixed : ∀ η ∈ H', ∀ ω a, ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivAt (fun e => Dℓ ϑ0 e ω (Pi.single a 1)) G η ∧
      ‖G‖ ≤ C * ((if a = iτ ∨ a = iβ then 1 else wP (γ a) ω) * wP γ' ω)

/-- linear part of the map resetting the `τ` coordinate -/
def Pl (iτ : Fin q) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) := NlBetaLocal.piτ iτ

/-- reset `τ` to its true value -/
def rs (iτ : Fin q) (ϑ0 θ : Fin q → ℝ) : Fin q → ℝ := Pl iτ θ + ϑ0 iτ • (Pi.single iτ (1 : ℝ) : Fin q → ℝ)

lemma rs_apply (iτ : Fin q) (ϑ0 θ : Fin q → ℝ) (i : Fin q) : rs iτ ϑ0 θ i = if i = iτ then ϑ0 iτ else θ i := by
  by_cases h : i = iτ
  · subst h; simp [rs, Pl, NlBetaLocal.piτ_apply]
  · simp [rs, Pl, NlBetaLocal.piτ_apply, h]

lemma rs_mem {iτ : Fin q} {ϑ0 θ : Fin q → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : θ ∈ ball ϑ0 ρ) : rs iτ ϑ0 θ ∈ ball ϑ0 ρ := by
  rw [mem_ball, dist_pi_lt_iff hρ] at h ⊢
  intro i
  rw [rs_apply]; split_ifs with hi
  · subst hi; simpa using hρ
  · exact h i

lemma rs_add (iτ : Fin q) (ϑ0 θ : Fin q → ℝ) :
    θ = rs iτ ϑ0 θ + (θ iτ - ϑ0 iτ) • (Pi.single iτ (1 : ℝ) : Fin q → ℝ) := by
  funext i
  simp only [Pi.add_apply, rs_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = iτ
  · subst h; simp
  · simp [h]

lemma hasFDerivAt_rs (iτ : Fin q) (ϑ0 θ : Fin q → ℝ) : HasFDerivAt (rs iτ ϑ0) (Pl iτ) θ :=
  (Pl iτ).hasFDerivAt.add_const _

lemma Pl_single (iτ a : Fin q) : Pl iτ (Pi.single a 1) = if a = iτ then 0 else (Pi.single a 1 : Fin q → ℝ) := by
  by_cases h : a = iτ
  · subst h; funext i; simp [Pl, NlBetaLocal.piτ_apply]
  · rw [ite_eq_right h, Pl, NlBetaLocal.piτ_apply, Pi.single_eq_of_ne (Ne.symm h), zero_smul, sub_zero]

lemma wP_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : E) : wP γ ω ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

lemma wP_nonneg (γ : ℝ) (ω : E) : 0 ≤ wP γ ω := Real.rpow_nonneg (by positivity) _

lemma log_sq_bounds (ω : E) : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) ∧ Real.log (1 + ‖ω‖ ^ 2) ≤ 2 * Real.log (1 + ‖ω‖) ∧
    2 * Real.log (1 + ‖ω‖) ≤ Real.log (1 + ‖ω‖ ^ 2) + Real.log 2 := by
  have h0 := norm_nonneg ω
  have e : 2 * Real.log (1 + ‖ω‖) = Real.log ((1 + ‖ω‖) ^ 2) := by rw [Real.log_pow]; norm_num
  refine ⟨Real.log_nonneg (by nlinarith), ?_, ?_⟩
  · rw [e]; exact Real.log_le_log (by positivity) (by nlinarith)
  · rw [e, ← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (1 - ‖ω‖)])

lemma norm_clm_le {L : (Fin q → ℝ) →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ a, |L (Pi.single a 1)| ≤ K) :
    ‖L‖ ≤ q * K := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖L (v a • (Pi.single a 1 : Fin q → ℝ))‖ ≤ ∑ _a : Fin q, ‖v‖ * K := Finset.sum_le_sum fun a _ => by
        rw [map_smul, norm_smul]
        exact mul_le_mul (norm_le_pi_norm v a) (h a) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

section Build

variable {ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ℝ} {Dℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {ϑ0 : Fin q → ℝ} {η0 : P2Vec r}
  {iτ iβ : Fin q} {U : Set (Fin q → ℝ)} {H' : Set (P2Vec r)} {γ : Fin q → ℝ} {γ' C c0 C0 : ℝ}

lemma RawAss.C_nonneg (h : RawAss ℓ Dℓ D2ℓ ϑ0 η0 iτ iβ U H' γ γ' C c0 C0) : 0 ≤ C :=
  (abs_nonneg _).trans (h.Fβ _ (mem_of_mem_nhds h.U_nhds) _ h.η0_mem 0)

/-- Growth of the family on a ball, from the score bounds. -/
lemma RawAss.growth (h : RawAss ℓ Dℓ D2ℓ ϑ0 η0 iτ iβ U H' γ γ' C c0 C0) {ρ : ℝ} (hρ : 0 < ρ) (hρU : ball ϑ0 ρ ⊆ U)
    {η : P2Vec r} (hη : η ∈ H') : ∃ K : ℝ, ∀ θ ∈ ball ϑ0 ρ, ∀ ω,
      ℓ θ η ω ≤ ℓ ϑ0 η0 ω + ρ * Real.log (1 + ‖ω‖ ^ 2) + K := by
  have hC := h.C_nonneg
  refine ⟨q * (C + 1) * ρ + C * ‖η - η0‖, fun θ hθ ω => ?_⟩
  set b := Real.log (1 + ‖ω‖ ^ 2)
  have hb : 0 ≤ b := (log_sq_bounds ω).1
  have h1 : ‖(ℓ θ η ω + θ iβ * b) - (ℓ ϑ0 η ω + ϑ0 iβ * b)‖ ≤ q * (C + 1) * ‖θ - ϑ0‖ := by
    refine (convex_ball ϑ0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun t => ℓ t η ω + t iβ * b)
      (f' := fun t => Dℓ t η ω + b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) iβ)
      (fun t ht => ?_) (fun t ht => ?_) (mem_ball_self hρ) hθ
    · refine ((h.d1 t (hρU ht) η hη ω).add ?_).hasFDerivWithinAt
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) iβ).hasFDerivAt.mul_const b
    · refine norm_clm_le (by linarith) fun a => ?_
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      by_cases ha : a = iβ
      · subst ha; simp only [Pi.single_eq_same, mul_one]; linarith [h.Fβ t (hρU ht) η hη ω]
      · rw [Pi.single_eq_of_ne (Ne.symm ha), mul_zero, add_zero]
        by_cases ha' : a = iτ
        · subst ha'; rw [h.score_τ t (hρU ht) η hη ω, abs_one]; linarith
        · exact (h.Fj t (hρU ht) η hη a ha' ha ω).trans
            ((mul_le_of_le_one_right hC (wP_le_one (h.γ_nonneg a) ω)).trans (by linarith))
  have h2 : ‖ℓ ϑ0 η ω - ℓ ϑ0 η0 ω‖ ≤ C * ‖η - η0‖ := by
    choose! G hG hGb using fun e he => h.nuis e he ω
    have hg' : 0 ≤ γ' := by have := h.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    exact h.H'_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun e => ℓ ϑ0 e ω) (f' := G)
      (fun e he => (hG e he).hasFDerivWithinAt)
      (fun e he => (hGb e he).trans (mul_le_of_le_one_right hC (wP_le_one hg' ω))) h.η0_mem hη
  rw [Real.norm_eq_abs] at h1 h2
  have hn : ‖θ - ϑ0‖ ≤ ρ := (mem_ball_iff_norm.1 hθ).le
  have h3 : |θ iβ - ϑ0 iβ| ≤ ρ := (norm_le_pi_norm (θ - ϑ0) iβ).trans hn
  have h4 : -(θ iβ - ϑ0 iβ) * b ≤ ρ * b := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 h3).1]) hb
  have h5 : (q : ℝ) * (C + 1) * ‖θ - ϑ0‖ ≤ q * (C + 1) * ρ := mul_le_mul_of_nonneg_left hn (by positivity)
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]

/-- derivative symbols are measurable, as limits of difference quotients -/
lemma RawAss.measD (h : RawAss ℓ Dℓ D2ℓ ϑ0 η0 iτ iβ U H' γ γ' C c0 C0) {ρ : ℝ} (hρU : ball ϑ0 ρ ⊆ U)
    {θ : Fin q → ℝ} (hθ : θ ∈ ball ϑ0 ρ) {η : P2Vec r} (hη : η ∈ H') (a : Fin q) :
    Measurable fun ω => Dℓ θ η ω (Pi.single a 1) := by
  set e : Fin q → ℝ := Pi.single a 1
  have hu : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun k : ℕ => θ + (1 / ((k : ℝ) + 1)) • e) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.add (hu.smul_const e)
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hl.eventually (isOpen_ball.mem_nhds hθ))
  refine measurable_of_tendsto_metrizable
    (f := fun k : ℕ => fun ω => ((k + k0 : ℕ) + 1 : ℝ) * (ℓ (θ + (1 / (((k + k0 : ℕ) : ℝ) + 1)) • e) η ω - ℓ θ η ω))
    (fun k => ((h.meas _ (hρU (hk0 _ (Nat.le_add_left _ _))) η hη).sub (h.meas θ (hρU hθ) η hη)).const_mul _) ?_
  rw [tendsto_pi_nhds]
  intro ω
  have h1 : HasDerivAt (fun t : ℝ => ℓ (θ + t • e) η ω) (Dℓ θ η ω e) 0 := by
    have hl : HasDerivAt (fun t : ℝ => θ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    exact (h.d1 θ (hρU hθ) η hη ω).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := h1.tendsto_slope_zero
  have h3 : Tendsto (fun k : ℕ => (1 / (((k + k0 : ℕ) : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu.comp (tendsto_add_atTop_nat k0), Eventually.of_forall fun k => by
      simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  refine (h2.comp h3).congr fun k => ?_
  simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul, one_div, inv_inv]

/-- **The two extra clauses of `NlBetaLocal` lose nothing**: a family satisfying `ass:ellip` and `ass:score`(a) near the
truth agrees, on a ball around `ϑ₀` and for every `η ∈ H'`, with an `NlBetaLocal`. -/
theorem RawAss.exists_local (h : RawAss ℓ Dℓ D2ℓ ϑ0 η0 iτ iβ U H' γ γ' C c0 C0) :
    ∃ Lf : NlBetaLocal q r d, ∃ ρ > 0, ball ϑ0 ρ ⊆ U ∧ Lf.ϑ0 = ϑ0 ∧ Lf.η0 = η0 ∧ Lf.iτ = iτ ∧ Lf.iβ = iβ ∧
      Lf.β0 = ϑ0 iβ ∧ Lf.H' = H' ∧
      (∀ θ ∈ ball ϑ0 ρ, ∀ η ∈ H', ∀ ω, Lf.ℓ θ η ω = ℓ θ η ω ∧ Lf.Dℓ θ η ω = Dℓ θ η ω) ∧
      Lf.ScoreAss_56p (ball ϑ0 ρ) γ γ' C D2ℓ := by
  obtain ⟨ρ1, hρ1, hU1⟩ := Metric.mem_nhds_iff.1 h.U_nhds
  have hdim := h.dim_lt
  set ρ := min ρ1 ((2 * ϑ0 iβ - d) / 4) with hρdef
  have hρ : 0 < ρ := lt_min hρ1 (by linarith)
  have hρU : ball ϑ0 ρ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hU1
  have hρ2 : 2 * ρ < 2 * ϑ0 iβ - d := by have := min_le_right ρ1 ((2 * ϑ0 iβ - d) / 4); linarith
  have hC := h.C_nonneg
  have h0 : ϑ0 ∈ ball ϑ0 ρ := mem_ball_self hρ
  set prτ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) iτ
  set ℓt : (Fin q → ℝ) → P2Vec r → E → ℝ := fun θ η ω => ℓ (rs iτ ϑ0 θ) η ω + (θ iτ - ϑ0 iτ) with hℓt
  set Dt : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ) := fun θ η ω =>
    (Dℓ (rs iτ ϑ0 θ) η ω).comp (Pl iτ) + prτ with hDt
  set U' : Set (Fin q → ℝ) := rs iτ ϑ0 ⁻¹' ball ϑ0 ρ with hU'
  have hrc : Continuous (rs iτ ϑ0) := (Pl iτ).continuous.add continuous_const
  have hU'o : IsOpen U' := isOpen_ball.preimage hrc
  have hbU' : ball ϑ0 ρ ⊆ U' := fun θ hθ => rs_mem hρ hθ
  have hdt : ∀ θ ∈ U', ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => ℓt t η ω) (Dt θ η ω) θ := fun θ hθ η hη ω =>
    ((h.d1 _ (hρU hθ) η hη ω).comp θ (hasFDerivAt_rs iτ ϑ0 θ)).add (prτ.hasFDerivAt.sub_const _)
  have hag : ∀ θ ∈ ball ϑ0 ρ, ∀ η ∈ H', ∀ ω, ℓt θ η ω = ℓ θ η ω := by
    intro θ hθ η hη ω
    set e : Fin q → ℝ := Pi.single iτ 1
    -- both have derivative with the same `τ` part; compare along the `τ` segment
    set s := θ iτ - ϑ0 iτ
    have hz : θ = rs iτ ϑ0 θ + s • e := rs_add iτ ϑ0 θ
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, rs iτ ϑ0 θ + t • (s • e) ∈ ball ϑ0 ρ := fun t ht => by
      have := (convex_ball ϑ0 ρ).add_smul_sub_mem (rs_mem (iτ := iτ) hρ hθ) hθ ht
      have e1 : θ - rs iτ ϑ0 θ = s • e := by rw [sub_eq_iff_eq_add, add_comm]; exact hz
      rwa [e1] at this
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => ℓ (rs iτ ϑ0 θ + t • (s • e)) η ω - t * s) 0
        (Icc 0 1) t := fun t ht => by
      have hl : HasDerivAt (fun t : ℝ => rs iτ ϑ0 θ + t • (s • e)) (s • e) t := by
        simpa using ((hasDerivAt_id t).smul_const (s • e)).const_add (rs iτ ϑ0 θ)
      have h1 := (h.d1 _ (hρU (hmem t ht)) η hη ω).comp_hasDerivAt t hl
      have h2 := h1.sub ((hasDerivAt_id t).mul_const s)
      rw [map_smul, h.score_τ _ (hρU (hmem t ht)) η hη ω, smul_eq_mul, mul_one, one_mul, sub_self] at h2
      exact h2.hasDerivWithinAt
    have hc := constant_of_has_deriv_right_zero
      (f := fun t => ℓ (rs iτ ϑ0 θ + t • (s • e)) η ω - t * s) (a := 0) (b := 1)
      (fun t ht => (hder t ht).continuousWithinAt)
      (fun t ht => ((hder t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)))
      1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero] at hc
    rw [← hz] at hc
    show ℓ (rs iτ ϑ0 θ) η ω + s = _
    linarith
  have hagD : ∀ θ ∈ ball ϑ0 ρ, ∀ η ∈ H', ∀ ω, Dt θ η ω = Dℓ θ η ω := fun θ hθ η hη ω => by
    refine (hdt θ (hbU' hθ) η hη ω).unique ((h.d1 θ (hρU hθ) η hη ω).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds hθ] with t ht using hag t ht η hη ω
  have hDta : ∀ θ η ω a, Dt θ η ω (Pi.single a 1) = if a = iτ then 1 else Dℓ (rs iτ ϑ0 θ) η ω (Pi.single a 1) := by
    intro θ η ω a
    simp only [hDt, _root_.add_apply, ContinuousLinearMap.comp_apply, Pl_single, prτ, ContinuousLinearMap.proj_apply]
    by_cases ha : a = iτ
    · subst ha; simp
    · simp [ha, Pi.single_eq_of_ne (Ne.symm ha)]
  let Lf : NlBetaLocal q r d :=
    { ℓ := ℓt, Dℓ := Dt, ϑ0 := ϑ0, η0 := η0, iτ := iτ, iβ := iβ, τβ := h.τβ, β0 := ϑ0 iβ, β0_eq := rfl
      dim_lt := h.dim_lt, U := U', U_open := hU'o
      U_convex := fun x hx y hy a b ha hb hab => by
        have := (convex_ball ϑ0 ρ) hx hy ha hb hab
        show rs iτ ϑ0 (a • x + b • y) ∈ ball ϑ0 ρ
        have e : rs iτ ϑ0 (a • x + b • y) = a • rs iτ ϑ0 x + b • rs iτ ϑ0 y := by
          funext i; simp only [rs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs
          · rw [← add_mul, hab, one_mul]
          · rfl
        rw [e]; exact this
      U_tau := fun θ hθ t => by
        show rs iτ ϑ0 (θ + t • (Pi.single iτ 1 : Fin q → ℝ)) ∈ ball ϑ0 ρ
        have e : rs iτ ϑ0 (θ + t • (Pi.single iτ 1 : Fin q → ℝ)) = rs iτ ϑ0 θ := by
          funext i; simp only [rs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with hi
          · rfl
          · simp [hi]
        rw [e]; exact hθ
      H' := H', ϑ0_mem := hbU' h0, η0_mem := h.η0_mem, d1 := hdt
      meas := fun θ hθ η hη => (h.meas _ (hρU hθ) η hη).add_const _
      measD := fun θ hθ η hη a => by
        simp only [hDta]
        by_cases ha : a = iτ
        · simp only [ha, ite_true]; exact measurable_const
        · simp only [ha, ite_false]; exact h.measD hρU hθ hη a
      even := fun θ hθ η hη ω => by show _ + _ = _ + _; rw [h.even _ (hρU hθ) η hη ω]
      c0 := c0, C0 := C0, c0_pos := h.c0_pos
      lo := fun ω => by rw [hag ϑ0 h0 η0 h.η0_mem]; exact h.lo ω
      hi := fun ω => by rw [hag ϑ0 h0 η0 h.η0_mem]; exact h.hi ω
      score_τ := fun θ _ η _ ω => by rw [hDta, ite_eq_left rfl]
      Cβ := C + Real.log 2
      score_β := fun ω => by
        rw [hagD ϑ0 h0 η0 h.η0_mem]
        have h1 := h.Fβ ϑ0 (hρU h0) η0 h.η0_mem ω
        obtain ⟨-, h2, h3⟩ := log_sq_bounds ω
        rw [abs_le] at h1 ⊢
        constructor <;> linarith [h1.1, h1.2, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      locDom := fun θ hθ η hη => by
        obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU'o θ hθ
        obtain ⟨K, hK⟩ := h.growth hρ hρU hη
        have hC0 : 0 ≤ C0 := by
          have h1 := (Real.exp_pos _).trans_le (h.hi 0)
          simpa using h1.le
        set K1 := C0 * Real.exp (K + (|θ iτ - ϑ0 iτ| + ε)) with hK1
        refine ⟨ε, hε, K1 + (C + 2), 2 * ϑ0 iβ - 2 * ρ, by linarith, fun t ht ω => ?_⟩
        have hx : 0 < 1 + ‖ω‖ := by positivity
        have hlog : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
        have hK10 : 0 ≤ K1 := by positivity
        have hts : rs iτ ϑ0 t ∈ ball ϑ0 ρ := hεU ht
        constructor
        · have h1 := hK _ hts ω
          have h2 : t iτ - ϑ0 iτ ≤ |θ iτ - ϑ0 iτ| + ε := by
            have h3 := (norm_le_pi_norm (t - θ) iτ).trans (mem_ball_iff_norm.1 ht).le
            rw [Pi.sub_apply, Real.norm_eq_abs] at h3
            linarith [(abs_le.1 h3).2, le_abs_self (θ iτ - ϑ0 iτ)]
          have h4 := (log_sq_bounds ω).2.1
          have h5 : ℓt t η ω ≤ ℓ ϑ0 η0 ω + Real.log (1 + ‖ω‖) * (2 * ρ) + (K + (|θ iτ - ϑ0 iτ| + ε)) := by
            show ℓ _ η ω + _ ≤ _
            nlinarith [mul_le_mul_of_nonneg_left h4 hρ.le]
          calc Real.exp (ℓt t η ω) ≤ Real.exp (ℓ ϑ0 η0 ω) * (1 + ‖ω‖) ^ (2 * ρ) *
                Real.exp (K + (|θ iτ - ϑ0 iτ| + ε)) := by
                rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 h5
            _ ≤ C0 * (1 + ‖ω‖) ^ (-(2 * ϑ0 iβ)) * (1 + ‖ω‖) ^ (2 * ρ) *
                Real.exp (K + (|θ iτ - ϑ0 iτ| + ε)) := by gcongr; exact h.hi ω
            _ = K1 * (1 + ‖ω‖) ^ (-(2 * ϑ0 iβ - 2 * ρ)) := by
                rw [show -(2 * ϑ0 iβ - 2 * ρ) = -(2 * ϑ0 iβ) + 2 * ρ by ring, Real.rpow_add hx]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _)
        · intro a
          rw [hDta]
          have hbig : (C + 2) * (1 + Real.log (1 + ‖ω‖)) ≤ (K1 + (C + 2)) * (1 + Real.log (1 + ‖ω‖)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          refine le_trans ?_ hbig
          split_ifs with ha
          · rw [abs_one]; nlinarith [mul_nonneg hC hlog]
          · by_cases hb : a = iβ
            · subst hb
              have h1 := h.Fβ _ (hρU hts) η hη ω
              have h2 := log_sq_bounds ω
              rw [abs_le] at h1 ⊢
              constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2.1, mul_nonneg hC hlog]
            · have h1 := (h.Fj _ (hρU hts) η hη a ha hb ω).trans
                (mul_le_of_le_one_right hC (wP_le_one (h.γ_nonneg a) ω))
              nlinarith [mul_nonneg hC hlog] }
  refine ⟨Lf, ρ, hρ, hρU, rfl, rfl, rfl, rfl, rfl, rfl, fun θ hθ η hη ω => ⟨hag θ hθ η hη ω, hagD θ hθ η hη ω⟩, ?_⟩
  exact
    { U_nhds := ball_mem_nhds _ hρ
      H'_open := h.H'_open
      H'_convex := h.H'_convex
      γ_nonneg := h.γ_nonneg
      γ_le := h.γ_le
      γ'_gt := h.γ'_gt
      Fβ := fun θ hθ η hη ω => by
        show |Dt θ η ω _ + _| ≤ _
        rw [hagD θ hθ η hη ω]; exact h.Fβ θ (hρU hθ) η hη ω
      Fj := fun θ hθ η hη j h1 h2 ω => by
        show |Dt θ η ω _| ≤ _
        rw [hagD θ hθ η hη ω]; exact h.Fj θ (hρU hθ) η hη j h1 h2 ω
      D2 := fun θ hθ η hη ω a => (h.D2 θ (hρU hθ) η hη ω a).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hθ] with t ht
        show Dt t η ω _ = _
        rw [hagD t ht η hη ω])
      D2cont := fun η hη ω a => (h.D2cont η hη ω a).mono hρU
      F2jk := fun θ hθ => h.F2jk θ (hρU hθ)
      F2jβ := fun θ hθ => h.F2jβ θ (hρU hθ)
      F2ββ := fun θ hθ => h.F2ββ θ (hρU hθ)
      nuis := fun η hη ω => by
        obtain ⟨G, hG, hb⟩ := h.nuis η hη ω
        refine ⟨G, hG.congr_of_eventuallyEq ?_, hb⟩
        filter_upwards [h.H'_open.mem_nhds hη] with e he using hag ϑ0 h0 e he ω
      nuisMixed := fun η hη ω a => by
        obtain ⟨G, hG, hb⟩ := h.nuisMixed η hη ω a
        refine ⟨G, hG.congr_of_eventuallyEq ?_, hb⟩
        filter_upwards [h.H'_open.mem_nhds hη] with e he
        show Dt ϑ0 e ω _ = _
        rw [hagD ϑ0 h0 e he ω] }

end Build

section Main

/-- Fisher information about `ϑ^c` at the truth, for `f₀ = e^{ℓ₀}` and score symbols `s₀`. -/
def rawInfo (ℓ0 : E → ℝ) (s0 : E → ((Fin q → ℝ) →L[ℝ] ℝ)) (iβ : Fin q) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  let S : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ := specCov volume (x n) fun ω => Real.exp (ℓ0 ω)
  let dS : Fin q → Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ := fun a => specCov volume (x n) fun ω =>
    (s0 ω (Pi.single a 1) + if a = iβ then 2 * (Real.log (Kd n) / d) else 0) * Real.exp (ℓ0 ω)
  Matrix.of fun a b => (S⁻¹ * dS a * S⁻¹ * dS b).trace / 2

/-- `ass:info`, smoothness unknown. -/
structure RawInfoAss (ℓ0 : E → ℝ) (s0 : E → ((Fin q → ℝ) →L[ℝ] ℝ)) (iτ iβ : Fin q) (γ : Fin q → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) : Prop where
  diag : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a, c * ∫ ω in ball (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
    (if a = iτ then 1 else if a = iβ then MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω else wP (γ a) ω) ^ 2 ≤
      rawInfo ℓ0 s0 iβ Kd x n a a
  eig : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤
    quad (diagonal (fun a => 1 / √(rawInfo ℓ0 s0 iβ Kd x n a a)) * rawInfo ℓ0 s0 iβ Kd x n *
      diagonal (fun a => 1 / √(rawInfo ℓ0 s0 iβ Kd x n a a))) u
  moment : ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
    ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume (x n) (fun ω => Real.exp (ℓ0 ω)) ω)) ≤
      ENNReal.ofReal (Cm * Kd n)
  sep : ∃ A : ℝ, ∀ᶠ n in atTop, ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-A) ≤ dist (x n j) (x n k)

/-- raw parameter with centred coordinates `ϑ₀ + Δₙu` -/
def rawParam (ℓ0 : E → ℝ) (s0 : E → ((Fin q → ℝ) →L[ℝ] ℝ)) (ϑ0 : Fin q → ℝ) (iτ iβ : Fin q) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) (n : ℕ) (u : Fin q → ℝ) : Fin q → ℝ :=
  uncentre iτ iβ (ϑ0 iβ) (Real.log (Kd n) / d) (ϑ0 + fun a => 1 / √(rawInfo ℓ0 s0 iβ Kd x n a a) * u a)

variable {ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ℝ} {Dℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {ϑ0 : Fin q → ℝ} {η0 : P2Vec r}
  {iτ iβ : Fin q} {U : Set (Fin q → ℝ)} {H' : Set (P2Vec r)} {γ : Fin q → ℝ} {γ' C c0 C0 : ℝ}

/-- **`thm:main1`(c), one-step part, from `ass:ellip`, `ass:score`(a), `ass:info` only.** -/
theorem main1c_raw (h : RawAss ℓ Dℓ D2ℓ ϑ0 η0 iτ iβ U H' γ γ' C c0 C0) (hd : 1 ≤ d) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hI : RawInfoAss (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iτ iβ γ Kd x) :
    ∃ Cv : CovData Kd q (P2Vec r), Cv.η₀ = η0 ∧ Cv.IsDeriv ∧
      (∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
        rawParam (ℓ ϑ0 η0) (Dℓ ϑ0 η0) ϑ0 iτ iβ Kd x n u ∈ U ∧ ∀ η ∈ H', Cv.Sig n u η = specCov volume (x n) fun ω =>
          Real.exp (ℓ (rawParam (ℓ ϑ0 η0) (Dℓ ϑ0 η0) ϑ0 iτ iβ Kd x n u) η ω)) ∧
      (∀ n, Cv.info n η0 = diagonal (fun a => 1 / √(rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n a a)) *
        rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n *
        diagonal (fun a => 1 / √(rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n a a))) ∧
      NlBetaFamily.Main1c_56p Cv.toExper H' := by
  obtain ⟨Lf, ρ, hρ, hρU, e1, e2, e3, e4, e5, e6, hag, hS⟩ := h.exists_local
  have h0 : ϑ0 ∈ ball ϑ0 ρ := mem_ball_self hρ
  have hℓ : Lf.ℓ Lf.ϑ0 Lf.η0 = ℓ ϑ0 η0 := funext fun ω => by rw [e1, e2]; exact (hag ϑ0 h0 η0 h.η0_mem ω).1
  have hD : Lf.Dℓ Lf.ϑ0 Lf.η0 = Dℓ ϑ0 η0 := funext fun ω => by rw [e1, e2]; exact (hag ϑ0 h0 η0 h.η0_mem ω).2
  have hinf : ∀ n, Lf.infoMat_56p Kd x n = rawInfo (ℓ ϑ0 η0) (Dℓ ϑ0 η0) iβ Kd x n := fun n => by
    simp only [NlBetaLocal.infoMat_56p, rawInfo, hℓ, hD, e4]
  have hpar : ∀ n u, Lf.param_56p Kd x n u = rawParam (ℓ ϑ0 η0) (Dℓ ϑ0 η0) ϑ0 iτ iβ Kd x n u := fun n u => by
    simp only [NlBetaLocal.param_56p, rawParam, hinf, e1, e3, e4, e5]
  have hI' : Lf.InfoAss_56p γ Kd x :=
    { diag := by simp only [hinf, e3, e4]; exact hI.diag
      eig := by simp only [hinf]; exact hI.eig
      moment := by simp only [hℓ]; exact hI.moment
      sep := hI.sep }
  obtain ⟨Cv, h1, h2, h3, h4, h5⟩ := Lf.thm_main1c_paper_56p hS hd Kd x hx hK1 hK hDb hxD hI'
  refine ⟨Cv, h1.trans e2, h2, fun T => ?_, fun n => ?_, e6 ▸ h5⟩
  · filter_upwards [h3 T] with n hn u hu
    obtain ⟨hm, hs⟩ := hn u hu
    rw [hpar] at hm
    refine ⟨hρU hm, fun η hη => ?_⟩
    rw [hs η (e6 ▸ hη), hpar]
    congr 1; funext ω; rw [(hag _ hm η hη ω).1]
  · have := h4 n
    rw [hinf, e2] at this
    exact this

end Main
end MLEJets.NlBeta.RevS

