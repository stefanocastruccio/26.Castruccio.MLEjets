import Mathlib
import MLEJets.Bridge.IntermediateNl_53k
import MLEJets.Bridge.CorQuadBFamilyDesignI_53k

/-!
# `cor:quad`(b), design (I), almost surely, from the paper's hypotheses of (b) (no `ass:regjet`)

`cor_quad_b_designI_ae_fam_53k` (and 53e's `cor_quad_b_designI_ae_53e`) went through the library's
`designs_paper_F5`, which assumes `ass:regjet` (`s_j² ∼ A_j|ω|^{-2γ_j}`), not part of `cor:quad`(b). Here the same
clause is proved for the family `P` itself, using `designs_ii_intermediate_nl_53k`, from:

* the family's own fields (`ass:ellip` at the truth: `P.lo`, `P.hi`, `P.even`; `ass:scorebounds`: `P.b1` at the
  truth gives `|s_b| ≤ C_ℓ w_{γ_b}`);
* `|∇_ω log f| ≤ Cw₁` at the truth (`hfd`, `hlog`);
* `ass:nlnondeg` for the coordinate `b`: `|∇s_b| ≤ Cw_{γ_b+1}` (`hdiffb`, `hgradb`) and
  `b_b(K)² ≥ c∫_{1≤|ω|≤K}(1+|ω|)^{-2γ_b}` (`hblb`).

* **`info_log_limit_nl_53k`**: `log(I_n)_{bb}/log n → 1 - 2γ_b/d` under `ass:design`;
* **`cor_quad_b_designI_ae_nl_53k`**: almost surely on design (I), `log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadMLR53k

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.QuadCoupR53e
open MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

variable {d q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`gd-cor:intermediate` for the family's information**, under `ass:ellip`/`ass:scorebounds` (the family),
`|∇ log f| ≤ Cw₁` and `ass:nlnondeg` for the coordinate `b`: on designs of `ass:design`,
`log(I_n)_{bb}/log n → 1 - 2γ_b/d`. -/
theorem info_log_limit_nl_53k (P : P1ScoreFamily q N d) (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ D)
    (hdes : Part1Lower.AssDesign D x)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (b : Fin q) (hγb : P.γ b < (d : ℝ) / 2) (hdiffb : Differentiable ℝ (P.sc b)) {Cgr : ℝ}
    (hgradb : ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cgr * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hblb : ∃ cb > 0, ∀ᶠ K : ℝ in atTop,
      cb * ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
        ∫ ω in (closedAnnulus 1 K : Set E), P.sc b ω ^ 2) :
    Tendsto (fun n : ℕ => Real.log (P.Iθ (fun n => n) x hx n b b) / Real.log n) atTop
      (𝓝 (1 - 2 * P.γ b / d)) := by
  set C := P.cov (fun n => n) x one
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hE : Part1Lower.AssEllipP d C.f0 (P.s / 2) :=
    ⟨by linarith [P.s_gt], fun ω => by simp only [C, cov, P.even], hfd.continuous,
      ⟨P.c0, P.C0, P.c0_pos, fun ω => ⟨by rw [show 2 * (P.s / 2) = P.s by ring]; exact P.lo ω,
        by rw [show 2 * (P.s / 2) = P.s by ring]; exact P.hi ω⟩⟩⟩
  have henv : ∀ ω, |P.sc b ω| ≤ P.Cℓ * GaussianLean.R1.wP (P.γ b) ω := fun ω => by
    have h := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem b ω
    simp only [wN, abs_norm] at h
    exact h
  set DrE' : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ) := fun n u _ ω => P.DrE one n u C.η0 ω
  have hDs : ∀ n ω, DrE' n 0 C.η0 ω (Pi.single b 1) = P.sc b ω := fun n ω => P.DrE_one_truth n b ω
  have hDsη : ∀ n (η : N) ω, DrE' n 0 η ω (Pi.single b 1) = P.sc b ω := fun n _ ω => P.DrE_one_truth n b ω
  have hdrm : ∀ n η, Measurable fun ω => DrE' n 0 η ω (Pi.single b 1) := fun n η => by
    have e : (fun ω => DrE' n 0 η ω (Pi.single b 1)) = P.sc b := funext fun ω => hDsη n η ω
    rw [e]; exact hdiffb.continuous.measurable
  have hdri : ∀ n η, Integrable fun ω => DrE' n 0 η ω (Pi.single b 1) * C.f0 ω := fun n η => by
    have e : (fun ω => DrE' n 0 η ω (Pi.single b 1) * C.f0 ω) =
        fun ω => P.sc b ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := funext fun ω => by rw [hDsη n η ω]; rfl
    rw [e]; exact P.integrable_sc_mul b
  have h := Part1Lower.IntR53k.designs_ii_intermediate_nl_53k hd (s := P.sc) (γ := P.γ) C hE hfd hlog b
    (P.γ_nonneg b) hγb henv hdiffb hgradb hblb (fun ω => P.sc_even b ω) hx hpos hdrm hdri hDs hD hfr hvol
    (fun n => rfl) hxD hdes
  exact h

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), design (I), almost surely, from the hypotheses of (b)**: for the family `P` (`ass:ellip`,
`ass:scorebounds`), `|∇ log f| ≤ Cw₁` at the truth and `ass:nlnondeg` for the coordinate `b` of order
`γ_j < d/2`: for almost every i.i.d. design sequence, `log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`,
`I_n = P.Iθ`. -/
theorem cor_quad_b_designI_ae_nl_53k {J : ℕ} {b e : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, V n = L ^ (d : ℝ) / (Dvol * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    (P : P1ScoreFamily q N d)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (bI : Fin q) (hγb : P.γ bI = γ j) (hdiffb : Differentiable ℝ (P.sc bI)) {Cgr : ℝ}
    (hgradb : ∀ ω, ‖fderiv ℝ (P.sc bI) ω‖ ≤ Cgr * GaussianLean.R1.wP (P.γ bI + 1) ω)
    (hblb : ∃ cb > 0, ∀ᶠ K : ℝ in atTop,
      cb * ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ bI)) ≤
        ∫ ω in (closedAnnulus 1 K : Set E), P.sc bI ω ^ 2) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      Tendsto (fun n : ℕ => Real.log (P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n bI bI * V n) /
        Real.log n) atTop (𝓝 ((1 - a) * (1 - 2 * γ j / d))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 (tendsto_hIid_53e hd) j hj hDvol heff hV
  have hVeq : V ~[atTop] fun n : ℕ => K * ((n : ℝ) ^ (a / d)) ^ (-((d : ℝ) - 2 * γ j)) := by
    refine hV'.congr_right (Eventually.of_forall fun n => ?_)
    simp only [K]
    rw [← rpow_mul (Nat.cast_nonneg n), show -(1 / (d : ℝ)) * -a = a / d by field_simp]
  have hgood := (ae_injective_firstN_53e hd hρac).and ((ae_mem_firstN_53e hρD).and
    (ae_assDesign_53e hd hDb hc hlow))
  filter_upwards [hgood] with Θ hΘ
  obtain ⟨hx, hxD, hdes⟩ := hΘ
  refine ⟨hx, ?_⟩
  have hb : P.γ bI < (d : ℝ) / 2 := by rw [hγb]; exact hj
  have hlim := info_log_limit_nl_53k P hd hDb hfr hvol hx hxD hdes hfd hlog bI hb hdiffb hgradb hblb
  rw [hγb] at hlim
  have hc0 : 0 < 1 - 2 * γ j / (d : ℝ) := by
    rw [sub_pos, div_lt_one hdR]; linarith
  have hIpos : ∀ᶠ n : ℕ in atTop, 0 < P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n bI bI := by
    filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hc0)), eventually_gt_atTop 1] with n hn hn1
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hlog' : 0 < Real.log (P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n bI bI) := by
      have h1 := (lt_div_iff₀ hl).1 hn
      have h2 := mul_pos (half_pos hc0) hl
      linarith
    have hnn : 0 ≤ P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n bI bI :=
      (MLEJets.Bridge.CovData.info_posSemidef _ n _).diag_nonneg
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hlog'; exact absurd hlog' (lt_irrefl 0)
  exact MLEJets.Quad.quad_c_iid hdR hKpos hIpos hlim hVeq

end MLEJets.QuadMLR53k
