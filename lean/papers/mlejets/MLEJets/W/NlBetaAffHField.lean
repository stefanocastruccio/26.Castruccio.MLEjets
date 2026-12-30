import MLEJets.NlBetaAffHField
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffBandU

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the field lower bound `tr(Eₙ(u)²) ≥ c(v₀² + v₁²)K'^d − C`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by `prop:kl-ID`(c), with the bookkeeping of `prop:nlbeta`(a).

* **`aff_field_lower_core`**: `aff_trE_lower_asymp_env` (Construction 2 with the weight `Φ^α_k`, the field symbol
  `e^{s} − 1`, the noise shift absorbed in the envelope `m + |σ_ε²(u) − σ₀²|/θₙ`), the band `aff_band_lower`, the
  logarithmic bookkeeping `elat_log_le`, `ediag_log_le` (through `affEnv_dom`), and `pb_lower_absorb_add` (`η = ½`):
  on any family of sets `Uₙ` on which the jet coordinates `v = (Δ₀u₀, Δ₁u₁)` satisfy the listed scalar conditions
  (`v₁` small, `|v₀| ≤ B₀`, `|s| ≤ B_s` on the band),
  `c(v₀² + v₁²)K'^d − C·N'ₙt² ≤ tr(Eₙ(u)²)` eventually, `t = σ_ε²(u) − σ₀²`, `N'ₙ = K'^d/θₙ²`.

This is the inequality of (ID1) in `prop:kl-ID`(a) (`−C₂N'_nr_n²`, the noise remainder): the part of `E_lat`, `E_diag`
that comes from the noise shift. On the parameter box `t = O(1)`, so this remainder is absorbed only by the noise block
(`lem:kl-main`(d)), with `N'ₙ = o(Kₙ)`; `affL2RepNat_htr_of_field_ID2` takes the field bound without it.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

open MLEJets.Part1Lower in
set_option maxHeartbeats 4000000 in
/-- **The field lower bound for `affModelK`** (see the module docstring). -/
theorem aff_field_lower_core (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (xd n))
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    {α : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Nf : ℕ → ℝ) (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {Λ Λ₁ Λ₂ Λb B0 Bs : ℝ} (hΛ₁ : ∀ᶠ n in atTop, |Real.log (Kp n / Nf n)| ≤ Λ₁)
    (hΛb : ∀ᶠ n in atTop, |2 * (L n - Real.log (Kp n))| ≤ Λb)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : Δ = (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    (U : ℕ → Set (Fin (2 + 1) → ℝ))
    (hU : ∀ᶠ n in atTop, ∀ u ∈ U n, -(Wq.h) ≤ Δ n 1 * u 1 ∧ 2 * |Δ n 1 * u 1| ≤ α ∧
      |Δ n 1 * u 1| ≤ 1 ∧ 2 * maternCa (a η0) * |Δ n 1 * u 1| ≤ 1 ∧
      4 * (2 * maternCa (a η0) * |Δ n 1 * u 1|) ≤ d ∧
      |Δ n 1 * u 1| * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ ∧ |Δ n 0 * u 0| ≤ B0 ∧
      maternCa (a η0) * |Δ n 1 * u 1| * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) ≤ Λ₂ ∧
      (∀ ω ∈ (closedAnnulus (ρ n) (Kp n) : Set E),
        |Δ n 0 * u 0 + Δ n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))| ≤ Bs)) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 ≤ C' ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c' * ((Δ n 0 * u 0) ^ 2 + (Δ n 1 * u 1) ^ 2) * Kp n ^ d -
          C' * ((|(affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).nv n (WithLp.toLp 2 u) - σ0sq| / θ n) ^ 2 *
            Kp n ^ d) ≤
        ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u *
          (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u).trace := by
  subst hΔ
  obtain ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', hfix⟩ :=
    aff_trE_lower_asymp_env a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hDi hx m hmd hβm h hh hh0 hfill Kp hKp
      (hKpT.eventually_ge_atTop 0) hKpN ρ hρT hα hβα Nf hNf hLN Λ θ hθ hθ0
  obtain ⟨c₀b, hc₀b, hband⟩ := aff_band_lower a ha hdm hmβ Wq τ0 η0 hd L Kp ρ hKpT
    (hρT.eventually_ge_atTop 1) hρK hρr
  have haη := ha η0
  set Ca := maternCa (a η0)
  have hCa : 0 < Ca := maternCa_pos haη
  have hΛ₁0 : 0 ≤ Λ₁ := by obtain ⟨n, hn⟩ := hΛ₁.exists; exact (abs_nonneg _).trans hn
  set Cenv : ℝ := (Real.exp 1 * (1 + 4 / (d : ℝ)) * (6 * Ca * (1 + Λ₁)) + Real.exp 2 * (15 + 2 / a η0)) *
    Real.exp B0 * Real.exp Λ₂
  set CA2 : ℝ := max (max (Real.exp (2 * B0)) (2 * Cenv ^ 2)) 1
  have hCA2 : 0 < CA2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set CS : ℝ := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  set c₀ : ℝ := Real.exp (-(2 * Bs)) * c₀b / (2 * Λb ^ 2 + 2)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨R, hR0, Habs⟩ := pb_lower_absorb_add (κ := κ) (Cb := Cb) (CS := CA2 * CS) (c₀ := c₀) hκ hCb
    (mul_nonneg hCA2.le hCS) hc₀ (tauR_taper_tendsto hχ (2 * β0 + (d : ℝ) / 2))
  set τR := tauR (angFT (cplx χ)) (2 * β0 + (d : ℝ) / 2) R
  set C' : ℝ := κ * (Cc + 4 * Cb * (R ^ 2 + (τR ^ 2 + 1) * CS))
  refine ⟨κ * c₀ / 8, C', by positivity, by positivity, ?_⟩
  set r0 : ℝ := √d * (2 * Real.pi / Lc)
  have hr0 : 0 ≤ r0 := by positivity
  -- the error ratios
  set brR : ℕ → ℝ := fun n => (2 * (∫ ω in closedBall (0 : E) (2 * Kp n),
      lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
        (2 * (Part1Lower.Vd d * ((2 * r0 + 1) * (2 + Kp n + r0) ^ max ((d : ℝ) - 1 - 0) 0)))) / Kp n ^ d
  set IwR : ℕ → ℝ := fun n => (∫ ω in closedBall (0 : E) (2 * Kp n),
      lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) / Kp n ^ d
  have hbrR : Tendsto brR atTop (𝓝 0) := (elat_log_ratio (d := d) hd r0 hr0).comp hKpT
  have hIwR : Tendsto IwR atTop (𝓝 0) := (intLam_wsq_ratio (d := d) hd).comp hKpT
  have hoL : Tendsto (fun n => 2 * Cc * CA2 * brR n) atTop (𝓝 0) := by
    simpa using hbrR.const_mul (2 * Cc * CA2)
  have hoD' : Tendsto (fun n => 2 * Cb * R ^ 2 * (CA2 * IwR n)) atTop (𝓝 0) := by
    simpa using (hIwR.const_mul CA2).const_mul (2 * Cb * R ^ 2)
  have hε2 : Tendsto (fun n => 2 * Cb * ε' n ^ 2 * (CA2 * CS)) atTop (𝓝 0) := by
    simpa using ((hε'.pow 2).const_mul (2 * Cb)).mul_const (CA2 * CS)
  have c16 : (0 : ℝ) < c₀ / 16 := by positivity
  filter_upwards [hfix R hR0 (1 / 2) (by norm_num) (by norm_num), hband, hoL.eventually (ge_mem_nhds c16),
    hoD'.eventually (ge_mem_nhds c16), hε2.eventually (ge_mem_nhds c16), hKpT.eventually_ge_atTop 1,
    hρT.eventually_gt_atTop r0, hρK, hKpT.eventually_ge_atTop r0, hρT.eventually_ge_atTop 0,
    hbrR.eventually (ge_mem_nhds one_pos), hIwR.eventually (ge_mem_nhds one_pos),
    hε'.eventually (ge_mem_nhds one_pos), hε'.eventually (le_mem_nhds (neg_lt_zero.2 one_pos)), hΛ₁, hΛb, hU]
    with n hfn hbn hoLn hoDn hεn hK1 hρr0 hρKn hrK hρ0 hbr1 hIw1 hε1 hε1' hΛ₁n hΛbn hUn u hu
  obtain ⟨hv1lo, hv1α, hv11, h2, h8, hΛu, hv0, hΛ₂u, hBs⟩ := hUn u hu
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set v0 := P.natΔ L K xd σ0sq n 0 * u 0
  set v1 := P.natΔ L K xd σ0sq n 1 * u 1
  set t := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).nv n (WithLp.toLp 2 u) - σ0sq
  set δ : ℝ := |t| / θ n
  have hδ : 0 ≤ δ := div_nonneg (abs_nonneg _) (hθ0 n).le
  set W : ℝ := v0 ^ 2 + v1 ^ 2
  have hKd : 0 < Kp n ^ d := by have : 0 < Kp n := by linarith
                                positivity
  set B : ℝ := W * Kp n ^ d
  have hB : 0 ≤ B := by positivity
  set A : ℝ := Cenv * |v1| + δ
  have hCenv : 0 ≤ Cenv := by positivity
  have hA0 : 0 ≤ A := by positivity
  -- `c² ≤ e^{2B₀}v₀²`
  have hc2 : (Real.exp v0 - 1) ^ 2 ≤ Real.exp (2 * B0) * v0 ^ 2 := by
    have h1 := abs_exp_sub_one_le_exp_abs v0
    have hsq : (Real.exp v0 - 1) ^ 2 ≤ (Real.exp |v0| * |v0|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have he : Real.exp |v0| ^ 2 ≤ Real.exp (2 * B0) := by
      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    calc (Real.exp v0 - 1) ^ 2 ≤ (Real.exp |v0| * |v0|) ^ 2 := hsq
      _ = Real.exp |v0| ^ 2 * v0 ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ Real.exp (2 * B0) * v0 ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have hA2 : A ^ 2 ≤ CA2 * W + 2 * δ ^ 2 := by
    have e : A ^ 2 = 2 * (Cenv ^ 2 * v1 ^ 2) + 2 * δ ^ 2 - (Cenv * |v1| - δ) ^ 2 := by
      simp only [A]
      have : |v1| ^ 2 = v1 ^ 2 := sq_abs v1
      linear_combination (2 * Cenv ^ 2) * this
    have hsq := sq_nonneg (Cenv * |v1| - δ)
    have h2' : 2 * (Cenv ^ 2 * v1 ^ 2) ≤ CA2 * W := by
      have h1 : 2 * Cenv ^ 2 ≤ CA2 := (le_max_right _ _).trans (le_max_left _ _)
      have hW : v1 ^ 2 ≤ W := le_add_of_nonneg_left (sq_nonneg v0)
      calc 2 * (Cenv ^ 2 * v1 ^ 2) = (2 * Cenv ^ 2) * v1 ^ 2 := by ring
        _ ≤ CA2 * v1 ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ CA2 * W := mul_le_mul_of_nonneg_left hW hCA2.le
    linarith
  have hcA : (Real.exp v0 - 1) ^ 2 + A ^ 2 ≤ 2 * CA2 * W + 2 * δ ^ 2 := by
    have : Real.exp (2 * B0) * v0 ^ 2 ≤ CA2 * W := by
      have h1 : Real.exp (2 * B0) ≤ CA2 := (le_max_left _ _).trans (le_max_left _ _)
      have hW : v0 ^ 2 ≤ W := le_add_of_nonneg_right (sq_nonneg v1)
      calc Real.exp (2 * B0) * v0 ^ 2 ≤ CA2 * v0 ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ CA2 * W := mul_le_mul_of_nonneg_left hW hCA2.le
    linarith
  -- the envelope
  have henvn := link_expm1_envSys hd haη (hNf n) v0 v1 h2 h8 univ
  have hm0 : ∀ ω, 0 ≤ affEnvM (a η0) (Nf n) v0 v1 ω + δ := fun ω => add_nonneg (henvn.m_nonneg ω) hδ
  have ho0 : ∀ ω, 0 ≤ affEnvO (a η0) (Nf n) v0 v1 ω := henvn.o_nonneg
  have hmA : ∀ ω : E, ‖ω‖ ≤ 2 * Kp n → affEnvM (a η0) (Nf n) v0 v1 ω + δ ≤ A * lamE (Kp n)⁻¹ ω := fun ω hω => by
    have h1 : affEnvM (a η0) (Nf n) v0 v1 ω ≤ Cenv * |v1| * lamE (Kp n)⁻¹ ω :=
      (affEnv_dom haη (hNf n) hK1 hv0 hΛ₁n hΛ₂u ω hω).1
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have : δ ≤ δ * lamE (Kp n)⁻¹ ω := le_mul_of_one_le_right hδ hl
    simp only [A]; rw [add_mul]
    exact add_le_add h1 this
  have hoA : ∀ ω : E, ‖ω‖ ≤ 2 * Kp n → affEnvO (a η0) (Nf n) v0 v1 ω ≤ A * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹ :=
    fun ω hω => by
      have h1 : affEnvO (a η0) (Nf n) v0 v1 ω ≤ Cenv * |v1| * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹ :=
        (affEnv_dom haη (hNf n) hK1 hv0 hΛ₁n hΛ₂u ω hω).2
      refine h1.trans ?_
      have hl : 0 ≤ lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹ := by
        have := one_le_lamE (Kp n)⁻¹ ω; positivity
      have : Cenv * |v1| ≤ A := le_add_of_nonneg_right hδ
      rw [mul_assoc, mul_assoc A]
      exact mul_le_mul_of_nonneg_right this hl
  have hmM : Measurable fun ω => affEnvM (d := d) (a η0) (Nf n) v0 v1 ω + δ :=
    (affEnvM_meas _ _ _ _).add_const _
  -- `E_lat`
  have hEl := elat_log_le (d := d) hd (Cc := Cc) (A := A) (c := Real.exp v0 - 1) hCc hr0 hρr0 hρKn hrK hK1
    hmM (affEnvO_meas _ _ _ _) hm0 ho0 hmA hoA
  set brL := 2 * (∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
    (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
      (2 * (Part1Lower.Vd d * ((2 * r0 + 1) * (2 + Kp n + r0) ^ max ((d : ℝ) - 1 - 0) 0)))
  have hbrL : 0 ≤ brL := by
    have := Part1Lower.Vd_nonneg d
    have : 0 ≤ ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
    positivity
  have hbrLe : brL = brR n * Kp n ^ d := by simp only [brR, brL]; field_simp
  have hEl' : ElatC d Cc r0 (ρ n) (Kp n) (Real.exp v0 - 1) (fun ω => affEnvM (a η0) (Nf n) v0 v1 ω + δ)
      (affEnvO (a η0) (Nf n) v0 v1) ≤ (2 * Cc * CA2 * brR n) * B + 2 * Cc * δ ^ 2 * brL := by
    refine hEl.trans ?_
    have e : (2 * Cc * CA2 * brR n) * B + 2 * Cc * δ ^ 2 * brL = Cc * (2 * CA2 * W + 2 * δ ^ 2) * brL := by
      rw [hbrLe]; simp only [B]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCc) hbrL
  -- `E_diag`
  have hEd := ediag_log_le (d := d) hd (Cb := Cb) (R := R) (τ := τR) (ε' := ε' n) (A := A) hCb hρ0 hK1 hmM
    (affEnvO_meas _ _ _ _) hm0 ho0 (fun ω hω => hmA ω hω.2) (fun ω hω => hoA ω hω.2)
  set Iw := ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  have hIwe : Iw = IwR n * Kp n ^ d := by simp only [IwR, Iw]; field_simp
  set Ed' : ℝ := 2 * Cb * δ ^ 2 * (R ^ 2 * Iw + (τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d))
  have hEd' : EdiagC d Cb R τR (ε' n) (ρ n) (Kp n) (fun ω => affEnvM (a η0) (Nf n) v0 v1 ω + δ)
      (affEnvO (a η0) (Nf n) v0 v1) ≤
      Cb * (R ^ 2 * (CA2 * IwR n) * B) + Cb * ((τR ^ 2 + ε' n ^ 2) * (CA2 * CS) * B) + Ed' := by
    refine hEd.trans ?_
    have e1 : Cb * (R ^ 2 * (CA2 * IwR n) * B) = Cb * R ^ 2 * Iw * (CA2 * W) := by
      rw [hIwe]; simp only [B]; ring
    have e2 : Cb * ((τR ^ 2 + ε' n ^ 2) * (CA2 * CS) * B) =
        Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d * (CA2 * W) := by
      simp only [B]; ring
    rw [e1, e2]
    have hX : 0 ≤ Cb * R ^ 2 * Iw := by positivity
    have hY : 0 ≤ Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d := by positivity
    have h1 := mul_le_mul_of_nonneg_left hA2 hX
    have h2 := mul_le_mul_of_nonneg_left hA2 hY
    calc Cb * A ^ 2 * (R ^ 2 * Iw) + Cb * A ^ 2 * ((τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d))
        = Cb * R ^ 2 * Iw * A ^ 2 + Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d * A ^ 2 := by ring
      _ ≤ Cb * R ^ 2 * Iw * (CA2 * W + 2 * δ ^ 2) +
          Cb * (τR ^ 2 + ε' n ^ 2) * CS * Kp n ^ d * (CA2 * W + 2 * δ ^ 2) := add_le_add h1 h2
      _ = _ := by simp only [Ed']; ring
  -- the band
  have hX := hbn v0 v1 Bs Λb hΛbn hBs
  have hXc : c₀ * B ≤ ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), affG (a η0) v0 v1 (L n) ω ^ 2 := by
    refine le_trans (le_of_eq ?_) hX
    simp only [c₀, B, W]; ring
  -- absorption
  have hmain := Habs (X := ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), affG (a η0) v0 v1 (L n) ω ^ 2)
    hB hXc hEl' hEd' hoLn hoDn hεn
  -- the remainders
  set Cδ : ℝ := δ ^ 2 * Kp n ^ d
  have hδK : δ ^ 2 * Kp n ^ d ≤ Cδ := le_rfl
  have hEl'b : 2 * Cc * δ ^ 2 * brL ≤ 2 * Cc * Cδ := by
    rw [hbrLe]
    have h1 : δ ^ 2 * (brR n * Kp n ^ d) ≤ Cδ :=
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hKd.le hbr1) (sq_nonneg _)).trans hδK
    have h2c : 0 ≤ 2 * Cc := by positivity
    calc 2 * Cc * δ ^ 2 * (brR n * Kp n ^ d) = 2 * Cc * (δ ^ 2 * (brR n * Kp n ^ d)) := by ring
      _ ≤ 2 * Cc * Cδ := mul_le_mul_of_nonneg_left h1 h2c
  have hε'2 : ε' n ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact abs_le.2 ⟨hε1', hε1⟩
  have hEd'b : Ed' ≤ 2 * Cb * Cδ * (R ^ 2 + (τR ^ 2 + 1) * CS) := by
    simp only [Ed']
    rw [hIwe]
    have h1 : δ ^ 2 * (R ^ 2 * (IwR n * Kp n ^ d)) ≤ R ^ 2 * Cδ := by
      have : IwR n * Kp n ^ d ≤ Kp n ^ d := mul_le_of_le_one_left hKd.le hIw1
      calc δ ^ 2 * (R ^ 2 * (IwR n * Kp n ^ d)) ≤ δ ^ 2 * (R ^ 2 * Kp n ^ d) := by gcongr
        _ = R ^ 2 * (δ ^ 2 * Kp n ^ d) := by ring
        _ ≤ R ^ 2 * Cδ := by gcongr
    have h2' : δ ^ 2 * ((τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d)) ≤ (τR ^ 2 + 1) * CS * Cδ := by
      calc δ ^ 2 * ((τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d)) = (τR ^ 2 + ε' n ^ 2) * CS * (δ ^ 2 * Kp n ^ d) := by
            ring
        _ ≤ (τR ^ 2 + 1) * CS * Cδ := by gcongr
    have e : 2 * Cb * δ ^ 2 * (R ^ 2 * (IwR n * Kp n ^ d) + (τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d)) =
        2 * Cb * (δ ^ 2 * (R ^ 2 * (IwR n * Kp n ^ d)) + δ ^ 2 * ((τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d))) := by
      ring
    rw [e]
    have := add_le_add h1 h2'
    have h2c : 0 ≤ 2 * Cb := by positivity
    calc 2 * Cb * (δ ^ 2 * (R ^ 2 * (IwR n * Kp n ^ d)) + δ ^ 2 * ((τR ^ 2 + ε' n ^ 2) * (CS * Kp n ^ d)))
        ≤ 2 * Cb * (R ^ 2 * Cδ + (τR ^ 2 + 1) * CS * Cδ) := mul_le_mul_of_nonneg_left this h2c
      _ = _ := by ring
  have hrem : κ * (2 * Cc * δ ^ 2 * brL / 2 + 2 * Ed') ≤ C' * Cδ := by
    have e : C' * Cδ = κ * (Cc * Cδ + 4 * Cb * Cδ * (R ^ 2 + (τR ^ 2 + 1) * CS)) := by simp only [C']; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    linarith
  have hfin := hmain.trans (hfn u hv1lo hv1α hv11 h2 h8 hΛu)
  have e : κ * c₀ / 8 * W * Kp n ^ d = κ * c₀ / 8 * B := by simp only [B]; ring
  rw [e]
  linarith

end MLEJets.NlBetaW
