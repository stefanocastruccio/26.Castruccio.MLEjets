import MLEJets.NlBetaJetLower
import MLEJets.Bridge.NlBetaMixedAsymp_53d

/-!
# `prop:nlbeta`(a), lower bound on the jet block with per-coordinate weights

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*: "with
`B(v) = (v'^2_τ + v_β²)K'^d + Σ_a v_a²b_a(K')²`, `E_diag ≤ (Cτ_R² + o(1))B(v) + CR²|v|²`, `E_lat = o(B(v)) + C_ρ|v|²`
and `∫_{1≤|ω|≤K'} s_v² ≥ cB(v)` [...] Lemma `lem:tv-sum`(d) with `η = ½`, `R` large and `κ_Uϖ⁻¹ ≥ c` gives
`vᵀIₙv ≥ cB(v)`."

`nlbeta_jet_lower` (`NlBetaJetLower`) gives `vᵀIₙv ≥ c(c_v² + Σ_{b≠τ}|v_b|²)K'^d`, i.e. every non-`τ` coordinate with
the weight `K'^d` of a logarithmic envelope. Here a set `S` of coordinates carries power envelopes `w_{γ_b}` and the
weight `b_{γ_b}(K')² = ∫_{|ω|≤K'}w_{γ_b}²` (`powW_53d`):

* `jetB_53d`: `B(v) = (c_v² + (Σ_{b≠τ,b∉S}|v_b|)²)K'^d + Σ_{b∈S}v_b²b_{γ_b}(K')²`.
* **`nlbeta_jet_lower_53d`**: from the mixed envelope systems (`hmlow`, `hmA`, `hoA` with the power part
  `C_AΣ_{b∈S}|v_b|w_{γ_b}`), the power-coordinate bounds `|s_b| ≤ C_pw_{γ_b}` (`hpow`), the band ratios of the
  power weights (`hPrat`: `powLat_b/b_{γ_b}(K'_n)² → 0`, `ρ_n → ∞` slowly) and `∫_{ρ_n≤|ω|≤K'_n}s_v² ≥ c₀B(v)`
  (`hnd`): eventually `c'B(v) ≤ vᵀIₙv` for every jet direction.
* **`nlbeta_jet_lower_of_53d`**: with `S = ∅` this is `nlbeta_jet_lower` (the old theorem as a special case).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `B(v) = (c_v² + Σ_L²)K^d + Σ_{b∈S}v_b²b_{γ_b}(K)²` (the paper's `B(v)`, `Σ_L` the logarithmic part). -/
def jetB_53d (d : ℕ) {q : ℕ} (S : Finset (Fin q)) (γ : Fin q → ℝ) (cc SL : ℝ) (vj : Fin q → ℝ) (K : ℝ) : ℝ :=
  (cc ^ 2 + SL ^ 2) * K ^ d + ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) K

lemma jetB_empty_53d (d : ℕ) {q : ℕ} (γ : Fin q → ℝ) (cc SL : ℝ) (vj : Fin q → ℝ) (K : ℝ) :
    jetB_53d d ∅ γ cc SL vj K = (cc ^ 2 + SL ^ 2) * K ^ d := by
  simp [jetB_53d]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), lower bound on the jet block, per-coordinate weights** (see the module docstring). -/
theorem nlbeta_jet_lower_53d (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    (hPrat : ∀ b ∈ S, ∀ r0 : ℝ, 0 ≤ r0 →
      Tendsto (fun n => powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hnd : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * jetB_53d d S γ (c n v) (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        ∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * jetB_53d d S γ (c n v) (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v) := by
  classical
  obtain ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', hfix⟩ :=
    P.nlbeta_pb_lower_asymp_53d L K xd Δ hΔ σ0sq hσ hd A hii hDi m hmd hβm h hh hh0 hfill Kp hKp
      (hKpT.eventually_ge_atTop 0) hKpN ρ hρT S hSτ γ hγ hCp hpow Cs c g' mm o hgm hmm hom henv hcg hcm hmlow
  set QS : ℝ := (Fintype.card ↥S : ℝ)
  have hQS : 0 ≤ QS := Nat.cast_nonneg _
  set CA2 : ℝ := max (CA ^ 2) 1
  have hCA2 : 0 < CA2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set CS : ℝ := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  set CP : ℝ := 2 * QS * CA ^ 2 * (1 + 2 ^ d)
  have hCP : 0 ≤ CP := by positivity
  set CS' : ℝ := 2 * CA2 * CS + CP
  have hCS' : 0 ≤ CS' := by positivity
  obtain ⟨R, hR0, Habs⟩ := pb_lower_absorb (κ := κ) (Cb := Cb) (CS := CS') (c₀ := c₀) hκ hCb
    hCS' hc₀ (tauR_taper_tendsto hχ (2 * P.β0 + (d : ℝ) / 2))
  refine ⟨κ * c₀ / 16, by positivity, ?_⟩
  set r0 : ℝ := √d * (2 * Real.pi / Lc)
  have hr0 : 0 ≤ r0 := by positivity
  -- the error ratios
  set brL : ℕ → ℝ := fun n => 2 * (∫ ω in closedBall (0 : E) (2 * Kp n),
      lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
        (2 * (Part1Lower.Vd d * ((2 * r0 + 1) * (2 + Kp n + r0) ^ max ((d : ℝ) - 1 - 0) 0)))
  set ratP : ℕ → ℝ := fun n => ∑ b ∈ S, powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)
  set oL : ℕ → ℝ := fun n => 2 * Cc * CA2 * (brL n / Kp n ^ d) + 2 * Cc * QS * CA ^ 2 * ratP n
  set Iw : ℕ → ℝ := fun n => ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹
  set oD : ℕ → ℝ := fun n => 2 * CA2 * (Iw n / Kp n ^ d) + CP * (1 + ρ n / 2)⁻¹
  have hratP : Tendsto ratP atTop (𝓝 0) := by
    have := tendsto_finsetSum S fun b hb => hPrat b hb r0 hr0
    simpa only [Finset.sum_const_zero] using this
  have hoL : Tendsto oL atTop (𝓝 0) := by
    have h1 := ((elat_log_ratio (d := d) hd r0 hr0).comp hKpT).const_mul (2 * Cc * CA2)
    have h2 := hratP.const_mul (2 * Cc * QS * CA ^ 2)
    rw [mul_zero] at h1 h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hρinv : Tendsto (fun n => (1 + ρ n / 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (hρT.atTop_div_const two_pos))
  have hoD : Tendsto oD atTop (𝓝 0) := by
    have h1 := ((intLam_wsq_ratio (d := d) hd).comp hKpT).const_mul (2 * CA2)
    have h2 := hρinv.const_mul CP
    rw [mul_zero] at h1 h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hoD' : Tendsto (fun n => 2 * Cb * R ^ 2 * oD n) atTop (𝓝 0) := by
    simpa using hoD.const_mul (2 * Cb * R ^ 2)
  have hε2 : Tendsto (fun n => 2 * Cb * ε' n ^ 2 * CS') atTop (𝓝 0) := by
    simpa using ((hε'.pow 2).const_mul (2 * Cb)).mul_const CS'
  have c16 : (0 : ℝ) < c₀ / 16 := by positivity
  filter_upwards [hfix R hR0 (1 / 2) (by norm_num) (by norm_num), hnd, hoL.eventually (ge_mem_nhds c16),
    hoD'.eventually (ge_mem_nhds c16), hε2.eventually (ge_mem_nhds c16), hKpT.eventually_ge_atTop 1,
    hρT.eventually_gt_atTop r0, hρK, hKpT.eventually_ge_atTop r0, hρT.eventually_ge_atTop 0]
    with n hfn hndn hoLn hoDn hεn hK1 hρr hρKn hrK hρ0 v hv
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set Sv := P.svL_53d S vj
  have hSv : 0 ≤ Sv := P.svL_nonneg_53d S vj
  have hK0 : 0 < Kp n := by linarith
  have hKd : 0 < Kp n ^ d := by positivity
  set PB : ℝ := ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (Kp n)
  have hpW : ∀ b ∈ S, 0 < powW_53d d (γ b) (Kp n) := fun b hb => powW_pos_53d (hγ b hb).1 hK0 hd
  have hPB : 0 ≤ PB := Finset.sum_nonneg fun b hb => mul_nonneg (sq_nonneg _) (hpW b hb).le
  set BL : ℝ := ((c n v) ^ 2 + Sv ^ 2) * Kp n ^ d
  have hBL : 0 ≤ BL := by positivity
  set B : ℝ := jetB_53d d S γ (c n v) Sv vj (Kp n)
  have hBe : B = BL + PB := rfl
  have hB : 0 ≤ B := by rw [hBe]; positivity
  have hA2 : (CA * Sv) ^ 2 ≤ CA2 * ((c n v) ^ 2 + Sv ^ 2) := by
    rw [mul_pow]
    calc CA ^ 2 * Sv ^ 2 ≤ CA2 * Sv ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c n v)]) hCA2.le
  have hcA : (c n v) ^ 2 + (CA * Sv) ^ 2 ≤ CA2 * ((c n v) ^ 2 + Sv ^ 2) := by
    have : (c n v) ^ 2 ≤ CA2 * (c n v) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
    have h2 : CA ^ 2 * Sv ^ 2 ≤ CA2 * Sv ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    rw [mul_pow]; linarith
  -- the power part in the `ι = ↥S` form of the mixed bookkeeping
  set γS : ↥S → ℝ := fun b => γ b.1
  set AbS : ↥S → ℝ := fun b => CA * |vj b.1|
  have hAbS : ∀ b, 0 ≤ AbS b := fun b => mul_nonneg hCA (abs_nonneg _)
  have hpe : ∀ ω : E, CA * powEnv_53d S γ vj ω = ∑ b : ↥S, AbS b * (1 + ‖ω‖) ^ (-γS b) := fun ω => by
    rw [powEnv_53d, Finset.mul_sum, Finset.sum_coe_sort S (fun b => CA * |vj b| * (1 + ‖ω‖) ^ (-γ b))]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hAbsum : ∀ F : Fin q → ℝ, ∑ b : ↥S, AbS b ^ 2 * F b.1 = CA ^ 2 * ∑ b ∈ S, vj b ^ 2 * F b := fun F => by
    rw [Finset.sum_coe_sort S (fun b => (CA * |vj b|) ^ 2 * F b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_pow, sq_abs]; ring
  have henvn := henv n v Set.univ
  -- `E_lat`
  have hEl := elat_mixed_le_53d (d := d) hd (Cc := Cc) (A := CA * Sv) (c := c n v) hCc hr0 hρr hρKn hrK hK1
    (mul_nonneg hCA hSv) γS AbS hAbS (hmm n v) (hom n v) henvn.m_nonneg henvn.o_nonneg
    (fun ω hω => by rw [← hpe]; exact hmA n v ω hω) (fun ω hω => by rw [← hpe]; exact hoA n v ω hω)
  have hlat : ∑ b : ↥S, AbS b ^ 2 * powLat_53d d (γS b) r0 (ρ n) (Kp n) ≤ CA ^ 2 * (ratP n * PB) := by
    rw [hAbsum (fun b => powLat_53d d (γ b) r0 (ρ n) (Kp n))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hrat0 : ∀ b' ∈ S, 0 ≤ powLat_53d d (γ b') r0 (ρ n) (Kp n) / powW_53d d (γ b') (Kp n) := fun b' hb' => by
      refine div_nonneg ?_ (hpW b' hb').le
      unfold powLat_53d
      have := powW_nonneg_53d (d := d) (γ b') (2 * Kp n)
      have : 0 ≤ ∫ ω in latN d (ρ n) (Kp n) r0, (1 + ‖ω‖) ^ (-(2 * γ b')) :=
        setIntegral_nonneg (Part1Lower.latN_isCompact _ _ _).isClosed.measurableSet fun ω _ => by positivity
      have : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
      positivity
    have hle : powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n) ≤ ratP n :=
      Finset.single_le_sum hrat0 hb
    have e : powLat_53d d (γ b) r0 (ρ n) (Kp n) =
        (powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) * powW_53d d (γ b) (Kp n) := by
      field_simp [(hpW b hb).ne']
    rw [e]
    calc vj b ^ 2 * ((powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) * powW_53d d (γ b) (Kp n))
        = (powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) * (vj b ^ 2 * powW_53d d (γ b) (Kp n)) := by
          ring
      _ ≤ ratP n * (vj b ^ 2 * powW_53d d (γ b) (Kp n)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg _) (hpW b hb).le)
  have hbrL : 0 ≤ brL n := by
    have := Part1Lower.Vd_nonneg d
    have : 0 ≤ ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
    simp only [brL]; positivity
  have hratP0 : 0 ≤ ratP n := by
    refine Finset.sum_nonneg fun b hb => div_nonneg ?_ (hpW b hb).le
    unfold powLat_53d
    have := powW_nonneg_53d (d := d) (γ b) (2 * Kp n)
    have : 0 ≤ ∫ ω in latN d (ρ n) (Kp n) r0, (1 + ‖ω‖) ^ (-(2 * γ b)) :=
      setIntegral_nonneg (Part1Lower.latN_isCompact _ _ _).isClosed.measurableSet fun ω _ => by positivity
    have : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
    positivity
  have hEl' : ElatC d Cc r0 (ρ n) (Kp n) (c n v) (mm n v) (o n v) ≤ oL n * B := by
    have hEl2 : ElatC d Cc r0 (ρ n) (Kp n) (c n v) (mm n v) (o n v) ≤ 2 * (Cc * ((c n v) ^ 2 + (CA * Sv) ^ 2) * brL n) +
        2 * Cc * QS * ∑ b : ↥S, AbS b ^ 2 * powLat_53d d (γS b) r0 (ρ n) (Kp n) := hEl
    have e1 : 2 * (Cc * ((c n v) ^ 2 + (CA * Sv) ^ 2) * brL n) ≤ 2 * Cc * CA2 * (brL n / Kp n ^ d) * BL := by
      have : 2 * Cc * CA2 * (brL n / Kp n ^ d) * BL = 2 * Cc * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) * brL n := by
        simp only [BL]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCc) hbrL
      nlinarith
    have e2 : 2 * Cc * QS * ∑ b : ↥S, AbS b ^ 2 * powLat_53d d (γS b) r0 (ρ n) (Kp n) ≤
        2 * Cc * QS * CA ^ 2 * ratP n * PB := by
      have := mul_le_mul_of_nonneg_left hlat (by positivity : (0 : ℝ) ≤ 2 * Cc * QS)
      calc _ ≤ 2 * Cc * QS * (CA ^ 2 * (ratP n * PB)) := this
        _ = _ := by ring
    have hc1 : 0 ≤ 2 * Cc * CA2 * (brL n / Kp n ^ d) := by positivity
    have hc2 : 0 ≤ 2 * Cc * QS * CA ^ 2 * ratP n := by positivity
    have e3 : 2 * Cc * CA2 * (brL n / Kp n ^ d) * BL ≤ 2 * Cc * CA2 * (brL n / Kp n ^ d) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc1
    have e4 : 2 * Cc * QS * CA ^ 2 * ratP n * PB ≤ 2 * Cc * QS * CA ^ 2 * ratP n * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc2
    have e5 : oL n * B = 2 * Cc * CA2 * (brL n / Kp n ^ d) * B + 2 * Cc * QS * CA ^ 2 * ratP n * B := by
      simp only [oL]; ring
    rw [e5]
    linarith [hEl2, e1, e2, e3, e4]
  -- `E_diag`
  set τR := tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R
  have hEd := ediag_mixed_le_53d (d := d) hd (Cb := Cb) (R := R) (τ := τR) (ε' := ε' n) (A := CA * Sv) hCb hρ0 hK1
    (mul_nonneg hCA hSv) γS AbS hAbS (hmm n v) (hom n v) henvn.m_nonneg henvn.o_nonneg
    (fun ω hω => by rw [← hpe]; exact hmA n v ω hω.2) (fun ω hω => by rw [← hpe]; exact hoA n v ω hω.2)
  have hIw : 0 ≤ Iw n := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  have hpow2 : ∑ b : ↥S, AbS b ^ 2 * powW_53d d (γS b) (2 * Kp n) ≤ CA ^ 2 * ((1 + 2 ^ d) * PB) := by
    rw [hAbsum (fun b => powW_53d d (γ b) (2 * Kp n))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have := powW_two_le_53d (d := d) (hγ b hb).1 hK0.le
    nlinarith [sq_nonneg (vj b)]
  have hEd' : EdiagC d Cb R τR (ε' n) (ρ n) (Kp n) (mm n v) (o n v) ≤
      Cb * (R ^ 2 * oD n * B) + Cb * ((τR ^ 2 + ε' n ^ 2) * CS' * B) := by
    set T := τR ^ 2 + ε' n ^ 2
    have hEd2 : EdiagC d Cb R τR (ε' n) (ρ n) (Kp n) (mm n v) (o n v) ≤
        2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n) + Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) +
        2 * Cb * QS * (R ^ 2 * (1 + ρ n / 2)⁻¹ + T) * ∑ b : ↥S, AbS b ^ 2 * powW_53d d (γS b) (2 * Kp n) := hEd
    have hT : 0 ≤ T := by positivity
    have hρi : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
    have hX := mul_le_mul_of_nonneg_left hpow2 (by positivity : (0 : ℝ) ≤ 2 * Cb * QS * (R ^ 2 * (1 + ρ n / 2)⁻¹ + T))
    have e0 : 2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n) + Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) =
        2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n)) + 2 * (Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) := by ring
    have e1 : 2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n)) ≤ Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * BL := by
      have : Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * BL = 2 * (Cb * R ^ 2 * Iw n) * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) := by
        simp only [BL]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ 2 * (Cb * R ^ 2 * Iw n))
      nlinarith
    have e2 : 2 * (Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) ≤ Cb * T * (2 * CA2 * CS) * BL := by
      have : Cb * T * (2 * CA2 * CS) * BL = 2 * (Cb * T * CS * Kp n ^ d) * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) := by
        simp only [BL]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ 2 * (Cb * T * CS * Kp n ^ d))
      nlinarith
    have e3 : 2 * Cb * QS * (R ^ 2 * (1 + ρ n / 2)⁻¹ + T) * (CA ^ 2 * ((1 + 2 ^ d) * PB)) =
        Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * PB + Cb * T * CP * PB := by
      simp only [CP]; ring
    have hc1 : 0 ≤ Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) := by positivity
    have hc2 : 0 ≤ Cb * T * (2 * CA2 * CS) := by positivity
    have hc3 : 0 ≤ Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) := by positivity
    have hc4 : 0 ≤ Cb * T * CP := by positivity
    have f1 : Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * BL ≤ Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc1
    have f2 : Cb * T * (2 * CA2 * CS) * BL ≤ Cb * T * (2 * CA2 * CS) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc2
    have f3 : Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * PB ≤ Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc3
    have f4 : Cb * T * CP * PB ≤ Cb * T * CP * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc4
    have g : Cb * (R ^ 2 * oD n * B) + Cb * (T * CS' * B) =
        Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * B + Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * B +
          (Cb * T * (2 * CA2 * CS) * B + Cb * T * CP * B) := by
      simp only [oD, CS']; ring
    rw [g]
    linarith [hEd2, e0, e1, e2, e3, hX, f1, f2, f3, f4]
  -- absorption
  have hX := hndn v hv
  have hmain := Habs hB hX hEl' hEd' hoLn hoDn hεn
  have hfin := (hmain.trans (hfn v hv))
  have e : κ * c₀ / 16 * B = (κ * c₀ / 8 * B) / 2 := by ring
  rw [e]
  linarith

end NlBetaFamily

end MLEJets.NlBeta
