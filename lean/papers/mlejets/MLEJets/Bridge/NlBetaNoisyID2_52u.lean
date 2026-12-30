import MLEJets.Bridge.NlBetaNoisyHtr_52u
import MLEJets.Bridge.NlBetaNoisyV3_52m
import MLEJets.Bridge.P2FieldHS
import MLEJets.NlBetaUpper

/-!
# `prop:nlbeta`(c), general family: (ID2) on the near region from (V2) and the (V3) envelope integrals

Paper: `supp/part2.tex`, proof of the near region of `prop:nlbeta`(c) (l.616–619): "In (ID2),
`∫(r^≤_p)²dμ^ε_T ≤ ∫_{|ω|≤A}r_p²dμ^ε_T + c_p²μ^ε_T{|ω|>A} ≤ C(Q_n+1)`, because `|r_p| ≤ C|log(f_p/f_0)| ≤
C∑ₐ|ϑ^c_a − ϑ^c_{0a}|mₐ`".

For a GENERAL `NlBetaFamily` (with any norming `Δ`):

* **`absr_calU_52u`**: on the near region `𝒰ₙ` (convex, `0 ∈ 𝒰ₙ`) the field symbol satisfies
  `|f_{ϑ(n,u)}/f₀ − 1| ≤ ∑ₐ|uₐ|·e^{B₀}max(C_F,2)|Δₐ|mₐ(ω)(1+|ω|)^{2bₙ}` at every frequency (mean value theorem along
  `t ↦ tu` with the (V2) bound `dr_calU`);
* **`nlbeta_ID2_52u`**: for designs in a bounded set there is `C₀` such that, whenever the (V3) envelope integrals
  `Δₐ²∫envFₐ²min(C₀, Kₙf₀/σ₀²) ≤ C'` hold (the second clause of the (V3) input `hω` of the `_ev_52u` theorems, at this `C₀`),
  `tr(G⁻¹X_fG⁻¹X_f) ≤ C₂∑ₐuₐ²` on `𝒰ₙ` (`X_f = Σ[f_u − f₀]`, `G = Σₙ(0)`; `P2CovData.trace_field_sq_le` with the noisy
  design density `k^ε ≤ min(C₀, Kₙf₀/σ₀²)`). This is the input `hID2` of `nlbeta_htr_of_field_rem_52u`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- A linear functional on `ℝ^q` in coordinates. -/
lemma clm_apply_sum_52u (f : (Fin q → ℝ) →L[ℝ] ℝ) (v : Fin q → ℝ) : f v = ∑ a, v a * f (Pi.single a 1) := by
  conv_lhs => rw [show v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; simp [map_smul]

/-- **The field symbol on the near region, every frequency** (mean value theorem with (V2)). -/
theorem absr_calU_52u (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δj : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {R CF BH : ℝ} (hN : P.QuNearF Θc H w R CF BH)
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {n : ℕ} {v : Fin q → ℝ} (hv : v ∈ P.calU L Δj Θc b n)
    (ω : EuclideanSpace ℝ (Fin d)) :
    |Real.exp (P.ℓ (P.cptN L Δj n v) P.η0 ω) / P.f0 ω - 1| ≤
      ∑ a, |v a| * (Real.exp ((1 + CF) * R + BH) * max CF 2 * (|Δj n a| * P.menvC w L n a ω) *
        (1 + ‖ω‖) ^ (2 * b n)) := by
  classical
  set rr : (Fin q → ℝ) → ℝ := fun u' => (P.p1CovC L K x Δj).F n u' P.η0 ω / (P.p1CovC L K x Δj).f0 ω - 1
  have hconv := P.convex_calU L Δj hN.conv b n
  have h0 : (0 : Fin q → ℝ) ∈ P.calU L Δj Θc b n :=
    ⟨by rw [P.cptN_zero]; exact hN.mem0, by simpa using hb0 n⟩
  set G := ∑ a, |v a| * (Real.exp ((1 + CF) * R + BH) * max CF 2 * (|Δj n a| * P.menvC w L n a ω) *
        (1 + ‖ω‖) ^ (2 * b n))
  set g : ℝ → ℝ := fun t => rr (t • v)
  have hpath : ∀ t ∈ Icc (0:ℝ) 1, t • v ∈ P.calU L Δj Θc b n := fun t ht => by
    have := hconv.add_smul_sub_mem h0 hv ht
    simpa using this
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (P.DrC L Δj n (t • v) P.η0 ω v) (Icc 0 1) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ => s • v) v t := by simpa using (hasDerivAt_id t).smul_const v
    exact ((P.hasFDerivAt_r L K x Δj n (t • v) P.η0 ω).comp_hasDerivAt t hp).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ‖P.DrC L Δj n (t • v) P.η0 ω v‖ ≤ G := by
    intro t ht
    have hp := hpath t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    have e : P.DrC L Δj n (t • v) P.η0 ω v = ∑ a, v a * P.DrC L Δj n (t • v) P.η0 ω (Pi.single a 1) :=
      clm_apply_sum_52u _ v
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.dr_calU L K x Δj hN b hp hN.η0mem ω a) (abs_nonneg _)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = Real.exp (P.ℓ (P.cptN L Δj n v) P.η0 ω) / P.f0 ω - 1 := by
    simp [g, rr, p1CovC]
  have hg0 : g 0 = 0 := by
    simp only [g, rr, zero_smul]
    show Real.exp (P.ℓ (P.cptN L Δj n 0) P.η0 ω) / P.f0 ω - 1 = 0
    rw [P.cptN_zero]
    have : P.f0 ω = Real.exp (P.ℓ P.ϑ0 P.η0 ω) := rfl
    rw [← this, div_self (show P.f0 ω ≠ 0 from (Real.exp_pos _).ne'), sub_self]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, sub_zero, mul_one] at hmv
  exact hmv

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The field envelope of a jet coordinate: `envF_{castSucc a} = menvC_a·(1+|ω|)^{2bₙ}`. -/
lemma envF_castSucc_52u (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (b : ℕ → ℝ) (n : ℕ) (a : Fin q)
    (ω : EuclideanSpace ℝ (Fin d)) :
    P.envF_52m w L b n (Fin.castSucc a) ω = P.menvC w L n a ω * (1 + ‖ω‖) ^ (2 * b n) := by
  simp [envF_52m, Fin.castSucc_ne_last a]

set_option maxHeartbeats 2000000 in
/-- **(ID2) on the near region `𝒰ₙ`, general family** (see the module doc). -/
theorem nlbeta_ID2_52u {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
      {R CF BH : ℝ}, P.QuNearF Θc H w R CF BH → ∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → ∀ {C' : ℝ},
    (∀ᶠ n in atTop, 1 ≤ K n) →
    (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m w L b n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) →
    (∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m w L b n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') →
    ∀ᶠ n in atTop, ∀ u : P2Vec (q + 1), jetRest q u.ofLp ∈ P.calU L (jetΔ Δ) Θc b n →
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n u P.η0 ω -
            (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n 0 P.η0 ω) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n u P.η0 ω -
            (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n 0 P.η0 ω)).trace ≤
        ((q : ℝ) * (Real.exp ((1 + CF) * R + BH) * max CF 2) ^ 2 * max C' 0) *
          ∑ a : Fin q, u (Fin.castSucc a) ^ 2 := by
  classical
  have hc := P.c0_pos
  have hC := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  set C₁ := max C₀ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₁, hC₁, ?_⟩
  intro Θc H w R CF BH hN b hb0 C' hK1 hint hbd
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set Cd := Real.exp ((1 + CF) * R + BH) * max CF 2
  have hCd : 0 ≤ Cd := mul_nonneg (Real.exp_pos _).le (le_trans (by norm_num) (le_max_right CF 2))
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  filter_upwards [hbd, hK1, hint] with n hn hKn hintn u hu
  set v : Fin q → ℝ := jetRest q u.ofLp
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    Real.exp (P.ℓ (P.cptN L (jetΔ Δ) n v) P.η0 ω) / P.f0 ω - 1
  set mn : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min C₁ ((K n : ℝ) * P.f0 ω / σ0sq)
  have hmn0 : ∀ ω, 0 ≤ mn ω := fun ω => le_min hC₁.le (by have := hf0 ω; positivity)
  set S : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    ∑ a : Fin q, ((q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2 * Δ n (Fin.castSucc a) ^ 2) *
      P.envF_52m w L b n (Fin.castSucc a) ω ^ 2
  -- the pointwise bound `g² ≤ S`
  have hgS : ∀ ω, g ω ^ 2 ≤ S ω := fun ω => by
    have h1 := P.absr_calU_52u L K xd (jetΔ Δ) hN b hb0 hu ω
    have e : ∀ a : Fin q, |v a| * (Real.exp ((1 + CF) * R + BH) * max CF 2 * (|jetΔ Δ n a| * P.menvC w L n a ω) *
        (1 + ‖ω‖) ^ (2 * b n)) = Cd * (|u (Fin.castSucc a)| * (Δ n (Fin.castSucc a) *
          P.envF_52m w L b n (Fin.castSucc a) ω)) := fun a => by
      rw [P.envF_castSucc_52u L w b n a ω]
      have hj : |jetΔ Δ n a| = Δ n (Fin.castSucc a) := abs_of_pos (hΔ n _)
      rw [hj]
      simp only [v, jetRest_apply, Cd]
      ring
    simp only [e] at h1
    rw [← Finset.mul_sum] at h1
    have hsq : g ω ^ 2 ≤ (Cd * ∑ a : Fin q, |u (Fin.castSucc a)| * (Δ n (Fin.castSucc a) *
        P.envF_52m w L b n (Fin.castSucc a) ω)) ^ 2 := by
      rw [← sq_abs (g ω)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine hsq.trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun a => |u (Fin.castSucc a)| * (Δ n (Fin.castSucc a) * P.envF_52m w L b n (Fin.castSucc a) ω))
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    rw [mul_pow]
    calc Cd ^ 2 * (∑ a : Fin q, |u (Fin.castSucc a)| * (Δ n (Fin.castSucc a) *
          P.envF_52m w L b n (Fin.castSucc a) ω)) ^ 2
        ≤ Cd ^ 2 * ((q : ℝ) * ∑ a : Fin q, (|u (Fin.castSucc a)| * (Δ n (Fin.castSucc a) *
          P.envF_52m w L b n (Fin.castSucc a) ω)) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = S ω := by
          simp only [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_pow, mul_pow, sq_abs]; ring
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => (sq_nonneg _).trans (hgS ω)
  -- the noisy design density
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (xd n) P.f0_meas σ0sq
  have hkC : ∀ ω, k ω ≤ C₁ := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact ((ENNReal.ofReal_le_ofReal_iff hC₀).1 h1).trans (le_max_left _ _)
  have hkN : ∀ ω, k ω ≤ (K n : ℝ) * P.f0 ω / σ0sq := fun ω =>
    gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω
  have hkmn : ∀ ω, k ω ≤ mn ω := fun ω => le_min (hkC ω) (hkN ω)
  -- `f₀ ≤ c'·mn` (for `Kₙ ≥ 1`)
  set c' : ℝ := P.C0 / C₁ + σ0sq
  have hf0mn : ∀ ω, P.f0 ω ≤ c' * mn ω := fun ω => by
    have hfC : P.f0 ω ≤ P.C0 := by
      refine (P.hi ω).trans (mul_le_of_le_one_right hC.le ?_)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (by linarith [P.dim_lt, (Nat.cast_nonneg d : (0:ℝ) ≤ d)])
    have hK1r : (1 : ℝ) ≤ K n := by exact_mod_cast hKn
    rcases min_choice C₁ ((K n : ℝ) * P.f0 ω / σ0sq) with h | h
    · simp only [mn]; rw [h]
      have : P.f0 ω ≤ P.C0 / C₁ * C₁ := by rw [div_mul_cancel₀ _ hC₁.ne']; exact hfC
      nlinarith [hσ]
    · simp only [mn]; rw [h]
      have h2 : P.f0 ω ≤ σ0sq * ((K n : ℝ) * P.f0 ω / σ0sq) := by
        rw [mul_div_cancel₀ _ hσ.ne']; nlinarith [hf0 ω]
      have h3 : 0 ≤ P.C0 / C₁ * ((K n : ℝ) * P.f0 ω / σ0sq) := by have := hf0 ω; positivity
      nlinarith
  have hc'0 : 0 ≤ c' := by positivity
  -- integrability
  have hSi : Integrable (fun ω => S ω * mn ω) := by
    have : (fun ω => S ω * mn ω) = fun ω => ∑ a : Fin q,
        ((q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2 * Δ n (Fin.castSucc a) ^ 2) *
          (P.envF_52m w L b n (Fin.castSucc a) ω ^ 2 * mn ω) := by
      funext ω; simp only [S, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun a _ => (hintn (Fin.castSucc a)).const_mul _
  have hgm : Measurable g :=
    ((Real.measurable_exp.comp (P.meas _ _)).div P.f0_meas).sub_const 1
  have hg : ∀ ω, C.F n u C.η0 ω - C.F n 0 C.η0 ω = g ω * P.f0 ω := fun ω => by
    have h0 : C.F n 0 C.η0 ω = P.f0 ω := congrFun (P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n) ω
    have hu' : C.F n u C.η0 ω = Real.exp (P.ℓ (P.cptN L (jetΔ Δ) n v) P.η0 ω) := by
      show Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) = _
      have := P.cpt_toLp_52m L Δ n u.ofLp
      simp only [WithLp.toLp_ofLp] at this
      rw [this]
    rw [h0, hu']
    simp only [g]
    field_simp [(hf0 ω).ne']
  have hg2 : Integrable (fun ω => g ω ^ 2 * P.f0 ω) := by
    refine (hSi.const_mul c').mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g ω ^ 2 * P.f0 ω ≤ S ω * (c' * mn ω) :=
          mul_le_mul (hgS ω) (hf0mn ω) (hf0 ω).le (hS0 ω)
      _ = c' * (S ω * mn ω) := by ring
  have htr := C.trace_field_sq_le n u (P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n) hf0 P.f0_meas hgm hg hg2
  refine htr.trans ?_
  -- `∫g²k ≤ ∫S·mn = Σₐ(…)Δₐ²∫envFₐ²mn ≤ (…)C'`
  have h1 : ∫ ω, g ω ^ 2 * gramDensEps volume (C.x n) P.f0 C.σ0sq ω ≤ ∫ ω, S ω * mn ω := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω)) hSi
      (Eventually.of_forall fun ω => ?_)
    exact mul_le_mul (hgS ω) (hkmn ω) (hk0 ω) (hS0 ω)
  have hEq : ∫ ω, S ω * mn ω = ∑ a : Fin q, ((q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2) *
      (Δ n (Fin.castSucc a) ^ 2 * ∫ ω, P.envF_52m w L b n (Fin.castSucc a) ω ^ 2 * mn ω) := by
    have : (fun ω => S ω * mn ω) = fun ω => ∑ a : Fin q,
        ((q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2 * Δ n (Fin.castSucc a) ^ 2) *
          (P.envF_52m w L b n (Fin.castSucc a) ω ^ 2 * mn ω) := by
      funext ω; simp only [S, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [this, integral_finsetSum _ fun a _ => (hintn (Fin.castSucc a)).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]; ring
  have hLe : ∑ a : Fin q, ((q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2) *
      (Δ n (Fin.castSucc a) ^ 2 * ∫ ω, P.envF_52m w L b n (Fin.castSucc a) ω ^ 2 * mn ω) ≤
      ((q : ℝ) * Cd ^ 2 * max C' 0) * ∑ a : Fin q, u (Fin.castSucc a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h2 : Δ n (Fin.castSucc a) ^ 2 * ∫ ω, P.envF_52m w L b n (Fin.castSucc a) ω ^ 2 * mn ω ≤ max C' 0 :=
      (hn (Fin.castSucc a)).trans (le_max_left _ _)
    have h3 : 0 ≤ (q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2 := by positivity
    calc (q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2 *
          (Δ n (Fin.castSucc a) ^ 2 * ∫ ω, P.envF_52m w L b n (Fin.castSucc a) ω ^ 2 * mn ω)
        ≤ (q : ℝ) * Cd ^ 2 * u (Fin.castSucc a) ^ 2 * max C' 0 := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  exact h1.trans (hEq.le.trans hLe)

end NlBetaFamily

end MLEJets.NlBeta
