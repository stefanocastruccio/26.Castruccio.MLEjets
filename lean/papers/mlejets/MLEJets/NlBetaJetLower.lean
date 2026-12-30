import MLEJets.NlBetaLowerAsymp
import MLEJets.NlBetaLogBook

/-!
# `prop:nlbeta`(a), lower bound on the jet block: `vᵀIₙv ≥ cB(v)` from the nondegeneracy of `∫ s_v²`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*:

> "[…] give, with `B(v) = (v'^2_τ + v_β²)K'^d + Σ_a v_a²b_a(K')²`, `E_diag ≤ (Cτ_R² + o(1))B(v) + CR²|v|²`,
> `E_lat = o(B(v)) + C_ρ|v|²` and `∫_{1≤|ω|≤K'} s_v² ≥ cB(v)`, the band `|ω| ≤ ρ` costing `o(B(v))`. Lemma
> `lem:tv-sum`(d) with `η = ½`, `R` large and `κ_Uϖ⁻¹ ≥ c` gives `vᵀIₙv ≥ cB(v)`."

**`nlbeta_jet_lower`**: on the noisy model with the smoothness as a coordinate, for envelope systems
`(g'_{n,v}, m_{n,v}, o_{n,v})` of `s_v − c_{n,v}` with the logarithmic envelopes
`c_mΣ_v ≤ m ≤ C_AΣ_vΛ_{K'}`, `o ≤ C_AΣ_vΛ_{K'}(1+|ω|)^{-1}` (`Σ_v = Σ_{b≠τ}|v_b|`, `Λ_{K'} = lamE K'⁻¹`), and the
nondegeneracy in the form `∫_{ρ_n≤|ω|≤K'_n} s_v² ≥ c₀(c_{n,v}² + Σ_v²)K'^d_n` (`ass:nlbeta`(ii) with the band; the
hypothesis `hnd`), eventually for every jet direction `v`: `c(c_{n,v}² + Σ_v²)K'^d_n ≤ vᵀIₙv`.

This is `nlbeta_pb_lower_asymp` with the bookkeeping of `NlBetaLogBook` (`elat_log_le`, `ediag_log_le`, the two
ratios) and the absorption `pb_lower_absorb`.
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

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(a), lower bound on the jet block** (see the module docstring). -/
theorem nlbeta_jet_lower_K2r (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : True)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hnd : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        ∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v) := by
  obtain ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', hfix⟩ :=
    P.nlbeta_pb_lower_asymp_K2r L K xd Δ hΔ σ0sq hσ hd A hii hDi hx m hmd hβm h hh hh0 hfill Kp hKp
      (hKpT.eventually_ge_atTop 0) hKpN ρ hρT Cs c g' mm o hgm hmm hom henv hcg hcm hmlow
  set CA2 : ℝ := max (CA ^ 2) 1
  have hCA2 : 0 < CA2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set CS : ℝ := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  obtain ⟨R, hR0, Habs⟩ := pb_lower_absorb (κ := κ) (Cb := Cb) (CS := CA2 * CS) (c₀ := c₀) hκ hCb
    (mul_nonneg hCA2.le hCS) hc₀ (tauR_taper_tendsto hχ (2 * P.β0 + (d : ℝ) / 2))
  refine ⟨κ * c₀ / 16, by positivity, ?_⟩
  set r0 : ℝ := √d * (2 * Real.pi / Lc)
  have hr0 : 0 ≤ r0 := by positivity
  -- the error ratios
  set oL : ℕ → ℝ := fun n => Cc * CA2 * ((2 * (∫ ω in closedBall (0 : E) (2 * Kp n),
      lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
        (2 * (Part1Lower.Vd d * ((2 * r0 + 1) * (2 + Kp n + r0) ^ max ((d : ℝ) - 1 - 0) 0)))) / Kp n ^ d)
  set oD : ℕ → ℝ := fun n => CA2 * ((∫ ω in closedBall (0 : E) (2 * Kp n),
      lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) / Kp n ^ d)
  have hoL : Tendsto oL atTop (𝓝 0) := by
    have := ((elat_log_ratio (d := d) hd r0 hr0).comp hKpT).const_mul (Cc * CA2)
    rw [mul_zero] at this
    exact this
  have hoD : Tendsto oD atTop (𝓝 0) := by
    have := ((intLam_wsq_ratio (d := d) hd).comp hKpT).const_mul CA2
    rw [mul_zero] at this
    exact this
  have hoD' : Tendsto (fun n => 2 * Cb * R ^ 2 * oD n) atTop (𝓝 0) := by
    simpa using hoD.const_mul (2 * Cb * R ^ 2)
  have hε2 : Tendsto (fun n => 2 * Cb * ε' n ^ 2 * (CA2 * CS)) atTop (𝓝 0) := by
    simpa using ((hε'.pow 2).const_mul (2 * Cb)).mul_const (CA2 * CS)
  have c16 : (0 : ℝ) < c₀ / 16 := by positivity
  filter_upwards [hfix R hR0 (1 / 2) (by norm_num) (by norm_num), hnd, hoL.eventually (ge_mem_nhds c16),
    hoD'.eventually (ge_mem_nhds c16), hε2.eventually (ge_mem_nhds c16), hKpT.eventually_ge_atTop 1,
    hρT.eventually_gt_atTop r0, hρK, hKpT.eventually_ge_atTop r0, hρT.eventually_ge_atTop 0]
    with n hfn hndn hoLn hoDn hεn hK1 hρr hρKn hrK hρ0 v hv
  set Sv := ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := ((c n v) ^ 2 + Sv ^ 2) * Kp n ^ d
  have hKd : 0 < Kp n ^ d := by have : 0 < Kp n := by linarith
                                positivity
  have hB : 0 ≤ B := by positivity
  have hA2 : (CA * Sv) ^ 2 ≤ CA2 * ((c n v) ^ 2 + Sv ^ 2) := by
    rw [mul_pow]
    calc CA ^ 2 * Sv ^ 2 ≤ CA2 * Sv ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c n v)]) hCA2.le
  have hcA : (c n v) ^ 2 + (CA * Sv) ^ 2 ≤ CA2 * ((c n v) ^ 2 + Sv ^ 2) := by
    have : (c n v) ^ 2 ≤ CA2 * (c n v) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
    have h2 : CA ^ 2 * Sv ^ 2 ≤ CA2 * Sv ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    rw [mul_pow]; linarith
  have henvn := henv n v Set.univ
  -- `E_lat`
  have hEl := elat_log_le (d := d) hd (Cc := Cc) (A := CA * Sv) (c := c n v) hCc hr0 hρr hρKn hrK hK1 (hmm n v)
    (hom n v) henvn.m_nonneg henvn.o_nonneg (fun ω hω => hmA n v ω hω) (fun ω hω => hoA n v ω hω)
  set brL := 2 * (∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
    (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
      (2 * (Part1Lower.Vd d * ((2 * r0 + 1) * (2 + Kp n + r0) ^ max ((d : ℝ) - 1 - 0) 0)))
  have hbrL : 0 ≤ brL := by
    have := Part1Lower.Vd_nonneg d
    have : 0 ≤ ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
    positivity
  have hEl' : ElatC d Cc r0 (ρ n) (Kp n) (c n v) (mm n v) (o n v) ≤ oL n * B := by
    refine hEl.trans ?_
    have e : oL n * B = Cc * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) * brL := by
      rw [show oL n = Cc * CA2 * (brL / Kp n ^ d) from rfl]
      simp only [B]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCc) hbrL
  -- `E_diag`
  have hEd := ediag_log_le (d := d) hd (Cb := Cb) (R := R) (τ := tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R)
    (ε' := ε' n) (A := CA * Sv) hCb hρ0 hK1 (hmm n v) (hom n v) henvn.m_nonneg henvn.o_nonneg
    (fun ω hω => hmA n v ω hω.2) (fun ω hω => hoA n v ω hω.2)
  set Iw := ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  set τR := tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R
  have hEd' : EdiagC d Cb R τR (ε' n) (ρ n) (Kp n) (mm n v) (o n v) ≤
      Cb * (R ^ 2 * oD n * B) + Cb * ((τR ^ 2 + ε' n ^ 2) * (CA2 * CS) * B) := by
    refine hEd.trans ?_
    have e1 : Cb * (R ^ 2 * oD n * B) = Cb * R ^ 2 * Iw * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) := by
      rw [show oD n = CA2 * (Iw / Kp n ^ d) from rfl]
      simp only [B]; field_simp
    have e2 : Cb * ((τR ^ 2 + ε' n ^ 2) * (CA2 * CS) * B) =
        Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) := by
      simp only [B]; ring
    rw [e1, e2]
    have hX : 0 ≤ Cb * R ^ 2 * Iw := by positivity
    have hY : 0 ≤ Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d := by positivity
    calc Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw) + Cb * (CA * Sv) ^ 2 * ((τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d))
        = Cb * R ^ 2 * Iw * (CA * Sv) ^ 2 + Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d * (CA * Sv) ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA2 hX) (mul_le_mul_of_nonneg_left hA2 hY)
  -- absorption
  have hX := hndn v hv
  have hmain := Habs hB (by simpa only [B, mul_assoc] using hX) hEl' hEd' hoLn hoDn hεn
  have hfin := (hmain.trans (hfn v hv))
  have e : κ * c₀ / 16 * ((c n v) ^ 2 + Sv ^ 2) * Kp n ^ d = (κ * c₀ / 8 * B) / 2 := by
    simp only [B]; ring
  rw [e]
  linarith

set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a), lower bound on the jet block** (see the module docstring). -/
theorem nlbeta_jet_lower (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (xd n))
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hnd : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        ∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v) :=
  nlbeta_jet_lower_K2r P L K xd Δ hΔ σ0sq hσ hd A hii hDi trivial m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN ρ hρT hρK Cs c g' mm o hgm hmm hom henv hcg hcm hmlow hmA hoA hc₀ hnd

end NlBetaFamily

end MLEJets.NlBeta
